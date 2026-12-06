/* Dokument-Scanner der Upload-Seite. Wird erst geladen, wenn jemand „Dokument scannen“ tippt.
   Ohne fremde Bibliotheken: eigene Randerkennung (helles Blatt vor dunklerem Untergrund), Entzerrung,
   sanfte Aufhellung (Schatten weg, Papier weiß, Rotstift bleibt rot) und ein schlanker PDF-Bau, der die fertigen
   JPEG-Seiten nur aneinanderhängt (kein Base64, kaum Arbeitsspeicher). Jede Seite wird sofort verkleinert und
   im Browser-Speicher (IndexedDB) abgelegt: Lädt Android den Tab neu, sind die Seiten noch da. */
(function () {
'use strict';
const QUELLE_MAX = 2400;  // gemerktes Foto (zum Nachkorrigieren der Ecken), längste Seite in Pixeln
const SEITE_MAX = 2200;   // fertige Seite im PDF, längste Seite
const JPEG_Q = 0.85;      // Qualität der Seiten im PDF
const ERKENNUNG = 480;    // Bildgröße für die Randerkennung beim Aufnehmen
const LIVE = 300;         // Bildgröße für den Live-Rahmen
const A4 = Math.SQRT2;
const db = window.SAdb || {get: () => Promise.resolve(), set: () => Promise.resolve(), del: () => Promise.resolve()};

let S = null; // offener Scanner

// ---------- kleine Hilfen ----------
function el(tag, cls, txt) { const e = document.createElement(tag); if (cls) e.className = cls; if (txt != null) e.textContent = txt; return e; }
function leinwand(w, h) { const c = document.createElement('canvas'); c.width = Math.max(1, Math.round(w)); c.height = Math.max(1, Math.round(h)); return c; }
function leeren(c) { if (c) { c.width = 0; c.height = 0; } }   // gibt den Speicher der Leinwand sofort frei (wichtig auf iOS/Android)
function alsJpeg(c, q) {
  return new Promise((ok, no) => c.toBlob(b => b ? ok(b) : no(new Error('Bild ließ sich nicht speichern (zu wenig Speicher?)')), 'image/jpeg', q));
}
function ladeImg(blob) {   // <img> beachtet die Drehung aus den Foto-Daten (EXIF) in allen Browsern
  return new Promise((ok, no) => {
    const u = URL.createObjectURL(blob), i = new Image();
    i.onload = () => ok({b: i, w: i.naturalWidth, h: i.naturalHeight, frei() { URL.revokeObjectURL(u); i.removeAttribute('src'); }});
    i.onerror = () => { URL.revokeObjectURL(u); no(new Error('Bild lässt sich nicht öffnen')); };
    i.src = u;
  });
}
function ladeBild(blob) {   // eigene JPEGs (ohne EXIF): createImageBitmap ist schneller
  if (!window.createImageBitmap) return ladeImg(blob);
  return createImageBitmap(blob).then(b => ({b, w: b.width, h: b.height, frei() { if (b.close) b.close(); }}), () => ladeImg(blob));
}
function stempel() {
  const d = new Date(), z = x => ('0' + x).slice(-2);
  return d.getFullYear() + '-' + z(d.getMonth() + 1) + '-' + z(d.getDate()) + '_' + z(d.getHours()) + z(d.getMinutes());
}
function ganz(w, h) { return [[0, 0], [w, 0], [w, h], [0, h]]; }
function drehe(q, n) { q = q.slice(); for (let i = 0; i < (n % 4); i++) q.unshift(q.pop()); return q; }   // je 90° im Uhrzeigersinn

// ---------- Randerkennung ----------
function boxBlur(p, w, h, r) {
  const t = new Float32Array(p.length), n = 2 * r + 1;
  for (let y = 0; y < h; y++) {
    const o = y * w; let s = 0;
    for (let k = -r; k <= r; k++) s += p[o + Math.min(w - 1, Math.max(0, k))];
    for (let x = 0; x < w; x++) {
      t[o + x] = s / n;
      s += p[o + Math.min(w - 1, x + r + 1)] - p[o + Math.max(0, x - r)];
    }
  }
  for (let x = 0; x < w; x++) {
    let s = 0;
    for (let k = -r; k <= r; k++) s += t[Math.min(h - 1, Math.max(0, k)) * w + x];
    for (let y = 0; y < h; y++) {
      p[y * w + x] = s / n;
      s += t[Math.min(h - 1, y + r + 1) * w + x] - t[Math.max(0, y - r) * w + x];
    }
  }
}
function kreuz(o, a, b) { return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]); }
function huelle(pts) {   // konvexe Hülle (Andrew), Punkte [x,y]
  pts.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const u = [], l = [];
  for (const p of pts) { while (l.length >= 2 && kreuz(l[l.length - 2], l[l.length - 1], p) <= 0) l.pop(); l.push(p); }
  for (let i = pts.length - 1; i >= 0; i--) { const p = pts[i]; while (u.length >= 2 && kreuz(u[u.length - 2], u[u.length - 1], p) <= 0) u.pop(); u.push(p); }
  u.pop(); l.pop(); return l.concat(u);
}
function flaeche(q) { let s = 0; for (let i = 0; i < q.length; i++) { const a = q[i], b = q[(i + 1) % q.length]; s += a[0] * b[1] - b[0] * a[1]; } return s / 2; }
function ordne(q) {   // Reihenfolge oben links, oben rechts, unten rechts, unten links
  if (flaeche(q) < 0) q = q.slice().reverse();
  let k = 0; for (let i = 1; i < 4; i++) if (q[i][0] + q[i][1] < q[k][0] + q[k][1]) k = i;
  return q.slice(k).concat(q.slice(0, k));
}
function winkel(a, b, c) {
  const v1 = [a[0] - b[0], a[1] - b[1]], v2 = [c[0] - b[0], c[1] - b[1]];
  const cos = (v1[0] * v2[0] + v1[1] * v2[1]) / (Math.hypot(v1[0], v1[1]) * Math.hypot(v2[0], v2[1]) || 1);
  return Math.acos(Math.max(-1, Math.min(1, cos))) * 180 / Math.PI;
}
// Sucht das Blatt: hell und wenig farbig, größte zusammenhängende Fläche (die Bildmitte zählt doppelt),
// davon das größte Viereck innerhalb der Umrisslinie. Gibt 4 Ecken zurück oder null (dann ganzes Bild).
function erkenne(c, log) {
  const w = c.width, h = c.height, n = w * h, d = c.getContext('2d').getImageData(0, 0, w, h).data;
  const p = new Float32Array(n);
  for (let i = 0, j = 0; i < n; i++, j += 4) {
    const r = d[j], g = d[j + 1], b = d[j + 2];
    p[i] = 0.299 * r + 0.587 * g + 0.114 * b - 0.6 * (Math.max(r, g, b) - Math.min(r, g, b));
  }
  const rad = Math.max(1, Math.round(Math.max(w, h) / 120));
  boxBlur(p, w, h, rad); boxBlur(p, w, h, rad);   // Schrift verschwimmt, das Blatt bleibt eine Fläche
  let lo = Infinity, hi = -Infinity;
  for (let i = 0; i < n; i++) { if (p[i] < lo) lo = p[i]; if (p[i] > hi) hi = p[i]; }
  if (hi - lo < 25) return null;
  const hist = new Float64Array(256), sk = 255 / (hi - lo);
  for (let i = 0; i < n; i++) hist[Math.min(255, (p[i] - lo) * sk | 0)]++;
  let sum = 0; for (let t = 0; t < 256; t++) sum += t * hist[t];
  let sB = 0, wB = 0, best = 0, thr = 128;   // Otsu-Schwelle
  for (let t = 0; t < 256; t++) {
    wB += hist[t]; if (!wB) continue; const wF = n - wB; if (!wF) break; sB += t * hist[t];
    const mB = sB / wB, mF = (sum - sB) / wF, v = wB * wF * (mB - mF) * (mB - mF);
    if (v > best) { best = v; thr = t; }
  }
  const g0 = lo + (thr + 1) / sk;
  // Ist das Blatt ungleich beleuchtet, fällt der dunklere Teil unter die Otsu-Schwelle. Darum auch tiefere
  // Schwellen probieren: Es gewinnt das größte Viereck, das noch gut gefüllt ist (sonst ist es in den Tisch ausgelaufen).
  // Lieber etwas zu groß als ein abgeschnittener Rand mit Korrekturen.
  const lab = new Int32Array(n), st = new Int32Array(n), mitte = (h >> 1) * w + (w >> 1);
  let bestQ = null, bestF = 0, letzte = 0;
  for (let k = 0; k < 0.75; k += 0.1) {
    const g = g0 - k * (g0 - lo);
    const r = viereckBei(p, w, h, g, lab, st, mitte);
    if (log) log.push(r ? [Math.round(k * 10), Math.round(r.flaeche / n * 100), +r.fuell.toFixed(2)] : [Math.round(k * 10), null]);
    // Ausgelaufen: Fläche passt nicht mehr zum Viereck, fast ganzes Bild, oder ein Sprung um mehr als 10 %
    // (dann ist ein Stück Tisch oder Hose dazugekommen). Ab da wird es mit tieferer Schwelle nicht besser.
    const gut = r && r.flaeche <= 0.97 * n && r.fuell >= 0.92 && (!bestQ || r.flaeche <= letzte * 1.1);
    if (!gut) { if (bestQ) break; continue; }
    letzte = r.flaeche;
    if (r.flaeche > bestF * 1.02) { bestF = r.flaeche; bestQ = r.q; }
  }
  return bestQ;
}
function viereckBei(p, w, h, g0, lab, st, mitte) {
  const n = w * h; lab.fill(0);
  let nr = 0, wahl = 0, wahlWert = 0, wahlFl = 0;
  for (let s0 = 0; s0 < n; s0++) {
    if (lab[s0] || p[s0] <= g0) continue;
    nr++; let top = 0, fl = 0, mit = false; st[top++] = s0; lab[s0] = nr;
    while (top) {
      const i = st[--top], x = i % w; fl++; if (i === mitte) mit = true;
      if (x > 0 && !lab[i - 1] && p[i - 1] > g0) { lab[i - 1] = nr; st[top++] = i - 1; }
      if (x < w - 1 && !lab[i + 1] && p[i + 1] > g0) { lab[i + 1] = nr; st[top++] = i + 1; }
      if (i >= w && !lab[i - w] && p[i - w] > g0) { lab[i - w] = nr; st[top++] = i - w; }
      if (i < n - w && !lab[i + w] && p[i + w] > g0) { lab[i + w] = nr; st[top++] = i + w; }
    }
    const wert = fl * (mit ? 2 : 1);
    if (wert > wahlWert) { wahlWert = wert; wahl = nr; wahlFl = fl; }
  }
  if (!wahl || wahlFl < 0.08 * n) return null;
  const pts = []; let spanne = 0;   // Fläche ohne Löcher (Bilder, Schrift auf dem Blatt zählen mit)
  for (let y = 0; y < h; y++) {
    let a = -1, b = -1; const o = y * w;
    for (let x = 0; x < w; x++) if (lab[o + x] === wahl) { if (a < 0) a = x; b = x; }
    if (a >= 0) { spanne += b - a + 1; pts.push([a, y]); pts.push([b + 1, y]); pts.push([a, y + 1]); pts.push([b + 1, y + 1]); }
  }
  const hl = huelle(pts);
  while (hl.length > 24) {   // unwichtigste Punkte weglassen (kleinstes Dreieck), Ecken bleiben
    let mi = 0, mf = Infinity;
    for (let i = 0; i < hl.length; i++) {
      const f = Math.abs(kreuz(hl[(i + hl.length - 1) % hl.length], hl[i], hl[(i + 1) % hl.length]));
      if (f < mf) { mf = f; mi = i; }
    }
    hl.splice(mi, 1);
  }
  if (hl.length < 4) return null;
  let bq = null, bf = 0; const m = hl.length;
  for (let a = 0; a < m; a++) for (let b = a + 1; b < m; b++) for (let e = b + 1; e < m; e++) for (let f = e + 1; f < m; f++) {
    const q = [hl[a], hl[b], hl[e], hl[f]], fl = Math.abs(flaeche(q));
    if (fl > bf) { bf = fl; bq = q; }
  }
  if (!bq || bf < 0.1 * n) return null;
  const q = ordne(bq);
  for (let i = 0; i < 4; i++) { const wi = winkel(q[(i + 3) % 4], q[i], q[(i + 1) % 4]); if (wi < 40 || wi > 140) return null; }
  return {q, flaeche: bf, fuell: 1 - Math.abs(spanne - bf) / bf};   // Fläche und Viereck passen zusammen?
}

// ---------- Entzerren und Aufhellen ----------
function quadrat(q) {   // Abbildung Einheitsquadrat → Viereck (Heckbert)
  const [x0, y0] = q[0], [x1, y1] = q[1], [x2, y2] = q[2], [x3, y3] = q[3];
  const sx = x0 - x1 + x2 - x3, sy = y0 - y1 + y2 - y3;
  if (Math.abs(sx) < 1e-9 && Math.abs(sy) < 1e-9) return [x1 - x0, x2 - x1, x0, y1 - y0, y2 - y1, y0, 0, 0];
  const dx1 = x1 - x2, dx2 = x3 - x2, dy1 = y1 - y2, dy2 = y3 - y2, den = dx1 * dy2 - dx2 * dy1;
  const g = (sx * dy2 - dx2 * sy) / den, h = (dx1 * sy - sx * dy1) / den;
  return [x1 - x0 + g * x1, x3 - x0 + h * x3, x0, y1 - y0 + g * y1, y3 - y0 + h * y3, y0, g, h];
}
function zielGroesse(q) {
  const d = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]);
  const W = Math.max(d(q[0], q[1]), d(q[3], q[2])), H = Math.max(d(q[0], q[3]), d(q[1], q[2]));
  let r = H / W;
  if (Math.abs(r / A4 - 1) < 0.1) r = A4; else if (Math.abs(r * A4 - 1) < 0.1) r = 1 / A4;   // fast A4 → genau A4
  const lang = Math.min(SEITE_MAX, Math.max(W, H));
  return r >= 1 ? {w: Math.round(lang / r), h: Math.round(lang)} : {w: Math.round(lang), h: Math.round(lang * r)};
}
function entzerre(src, q, w, h) {
  const sd = src.data, sw = src.width, sh = src.height, out = new ImageData(w, h), od = out.data;
  const [a, b, c, d, e, f, g, hh] = quadrat(q);
  for (let y = 0; y < h; y++) {
    const v = (y + 0.5) / h, bv = b * v + c, ev = e * v + f, hv = hh * v + 1;
    let o = y * w * 4;
    for (let x = 0; x < w; x++, o += 4) {
      const u = (x + 0.5) / w, den = g * u + hv;
      let X = (a * u + bv) / den - 0.5, Y = (d * u + ev) / den - 0.5;
      if (X < 0) X = 0; else if (X > sw - 1.001) X = sw - 1.001;
      if (Y < 0) Y = 0; else if (Y > sh - 1.001) Y = sh - 1.001;
      const x0 = X | 0, y0 = Y | 0, fx = X - x0, fy = Y - y0;
      const i0 = (y0 * sw + x0) * 4, i2 = i0 + sw * 4;
      const w00 = (1 - fx) * (1 - fy), w10 = fx * (1 - fy), w01 = (1 - fx) * fy, w11 = fx * fy;
      od[o] = sd[i0] * w00 + sd[i0 + 4] * w10 + sd[i2] * w01 + sd[i2 + 4] * w11;
      od[o + 1] = sd[i0 + 1] * w00 + sd[i0 + 5] * w10 + sd[i2 + 1] * w01 + sd[i2 + 5] * w11;
      od[o + 2] = sd[i0 + 2] * w00 + sd[i0 + 6] * w10 + sd[i2 + 2] * w01 + sd[i2 + 6] * w11;
      od[o + 3] = 255;
    }
  }
  return out;
}
// Papierfarbe in Kacheln schätzen (hellste 10 %), Ausreißer (große dunkle Flächen) durch Nachbarn ersetzen, glätten.
// Dann jede Farbe durch die Papierfarbe teilen: Schatten und Gelbstich verschwinden, Schrift und Rotstift bleiben.
function aufhellen(img, sw) {
  const w = img.width, h = img.height, d = img.data;
  const B = Math.max(16, Math.round(Math.max(w, h) / 24)), gw = Math.ceil(w / B), gh = Math.ceil(h / B), gn = gw * gh;
  const R = new Float32Array(gn), G = new Float32Array(gn), Bl = new Float32Array(gn), L = new Float32Array(gn);
  const hist = new Uint32Array(64);
  for (let by = 0; by < gh; by++) for (let bx = 0; bx < gw; bx++) {
    const x0 = bx * B, y0 = by * B, x1 = Math.min(w, x0 + B), y1 = Math.min(h, y0 + B);
    hist.fill(0); let cnt = 0;
    for (let y = y0; y < y1; y += 3) for (let x = x0; x < x1; x += 3) { const i = (y * w + x) * 4; hist[(d[i] * 77 + d[i + 1] * 150 + d[i + 2] * 29) >> 10]++; cnt++; }
    let k = 63, acc = 0; while (k > 0 && acc + hist[k] < cnt * 0.1) { acc += hist[k]; k--; }
    const grenze = k << 2; let sr = 0, sg = 0, sb = 0, m = 0;
    for (let y = y0; y < y1; y += 3) for (let x = x0; x < x1; x += 3) {
      const i = (y * w + x) * 4;
      if (((d[i] * 77 + d[i + 1] * 150 + d[i + 2] * 29) >> 8) >= grenze) { sr += d[i]; sg += d[i + 1]; sb += d[i + 2]; m++; }
    }
    const j = by * gw + bx; m = m || 1;
    R[j] = sr / m; G[j] = sg / m; Bl[j] = sb / m; L[j] = 0.299 * R[j] + 0.587 * G[j] + 0.114 * Bl[j];
  }
  const sortiert = Array.from(L).sort((a, b) => a - b), med = sortiert[gn >> 1];
  const gut = new Uint8Array(gn); for (let j = 0; j < gn; j++) gut[j] = L[j] >= 0.7 * med ? 1 : 0;
  for (let runde = 0; runde < 6; runde++) {
    let offen = 0;
    for (let j = 0; j < gn; j++) {
      if (gut[j]) continue;
      const bx = j % gw, by = (j / gw) | 0; let r = 0, g = 0, b = 0, m = 0;
      for (let yy = Math.max(0, by - 1); yy <= Math.min(gh - 1, by + 1); yy++) for (let xx = Math.max(0, bx - 1); xx <= Math.min(gw - 1, bx + 1); xx++) {
        const k = yy * gw + xx; if (gut[k] === 1) { r += R[k]; g += G[k]; b += Bl[k]; m++; }
      }
      if (m) { R[j] = r / m; G[j] = g / m; Bl[j] = b / m; gut[j] = 2; } else offen++;
    }
    for (let j = 0; j < gn; j++) if (gut[j] === 2) gut[j] = 1;
    if (!offen) break;
  }
  for (let j = 0; j < gn; j++) if (!gut[j]) { R[j] = G[j] = Bl[j] = med; }
  const glatt = A => { const t = new Float32Array(gn);
    for (let j = 0; j < gn; j++) { const bx = j % gw, by = (j / gw) | 0; let s = 0, m = 0;
      for (let yy = Math.max(0, by - 1); yy <= Math.min(gh - 1, by + 1); yy++) for (let xx = Math.max(0, bx - 1); xx <= Math.min(gw - 1, bx + 1); xx++) { s += A[yy * gw + xx]; m++; }
      t[j] = Math.max(70, s / m); }
    return t; };
  const PR = glatt(R), PG = glatt(G), PB = glatt(Bl);
  // Tonkurve: Papier (≥ 92 % der Papierhelligkeit) wird weiß, Schrift etwas kräftiger, nicht hart.
  const N = 1024, lut = new Uint8ClampedArray(N + 1);
  const lo = sw ? 0.2 : 0.1, hi = sw ? 0.88 : 0.92, gam = sw ? 1.5 : 1.2;
  for (let i = 0; i <= N; i++) { const v = Math.min(1, Math.max(0, (i / N - lo) / (hi - lo))); lut[i] = Math.round(255 * Math.pow(v, gam)); }
  const ix = new Int32Array(w), tx = new Float32Array(w);
  for (let x = 0; x < w; x++) { let gx = (x + 0.5) / B - 0.5; gx = Math.max(0, Math.min(gw - 1, gx)); ix[x] = Math.min(gw - 2, gx | 0); tx[x] = gx - ix[x]; if (gw === 1) { ix[x] = 0; tx[x] = 0; } }
  const zr = new Float32Array(gw), zg = new Float32Array(gw), zb = new Float32Array(gw);
  for (let y = 0; y < h; y++) {
    let gy = (y + 0.5) / B - 0.5; gy = Math.max(0, Math.min(gh - 1, gy));
    const j0 = gh === 1 ? 0 : Math.min(gh - 2, gy | 0), j1 = Math.min(gh - 1, j0 + 1), ty = gy - j0;
    for (let k = 0; k < gw; k++) {
      zr[k] = PR[j0 * gw + k] * (1 - ty) + PR[j1 * gw + k] * ty;
      zg[k] = PG[j0 * gw + k] * (1 - ty) + PG[j1 * gw + k] * ty;
      zb[k] = PB[j0 * gw + k] * (1 - ty) + PB[j1 * gw + k] * ty;
    }
    let o = y * w * 4;
    for (let x = 0; x < w; x++, o += 4) {
      const k0 = ix[x], k1 = gw === 1 ? 0 : k0 + 1, t = tx[x];
      const pr = zr[k0] + (zr[k1] - zr[k0]) * t, pg = zg[k0] + (zg[k1] - zg[k0]) * t, pb = zb[k0] + (zb[k1] - zb[k0]) * t;
      if (sw) {
        const v = (0.299 * d[o] + 0.587 * d[o + 1] + 0.114 * d[o + 2]) / (0.299 * pr + 0.587 * pg + 0.114 * pb);
        d[o] = d[o + 1] = d[o + 2] = lut[Math.min(N, v * N | 0)];
      } else {
        let r = lut[Math.min(N, d[o] / pr * N | 0)], g = lut[Math.min(N, d[o + 1] / pg * N | 0)], b = lut[Math.min(N, d[o + 2] / pb * N | 0)];
        const l = (r + g + b) / 3;   // Farben leicht kräftiger, damit Rotstift gut sichtbar bleibt
        d[o] = l + (r - l) * 1.2; d[o + 1] = l + (g - l) * 1.2; d[o + 2] = l + (b - l) * 1.2;
      }
    }
  }
}

// ---------- PDF: JPEG-Seiten direkt einbetten ----------
function bauePdf(seiten) {
  const teile = [], offs = []; let pos = 0;
  const add = x => { teile.push(x); pos += typeof x === 'string' ? x.length : (x.size != null ? x.size : x.byteLength); };
  const zahl = x => (Math.round(x * 100) / 100).toString();
  add('%PDF-1.4\n'); add(new Uint8Array([37, 226, 227, 207, 211, 10]));
  const anz = seiten.length, gesamt = 3 + 3 * anz;
  const kids = seiten.map((s, i) => (3 + 3 * i) + ' 0 R').join(' ');
  offs[1] = pos; add('1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n');
  offs[2] = pos; add('2 0 obj\n<< /Type /Pages /Kids [' + kids + '] /Count ' + anz + ' >>\nendobj\n');
  seiten.forEach((s, i) => {
    const p = 3 + 3 * i, inh = p + 1, bild = p + 2;
    const kurz = 595.28, W = s.w <= s.h ? kurz : kurz * s.w / s.h, H = s.w <= s.h ? kurz * s.h / s.w : kurz;
    const strom = 'q ' + zahl(W) + ' 0 0 ' + zahl(H) + ' 0 0 cm /Im0 Do Q';
    offs[p] = pos; add(p + ' 0 obj\n<< /Type /Page /Parent 2 0 R /MediaBox [0 0 ' + zahl(W) + ' ' + zahl(H) + '] /Resources << /XObject << /Im0 ' + bild + ' 0 R >> >> /Contents ' + inh + ' 0 R >>\nendobj\n');
    offs[inh] = pos; add(inh + ' 0 obj\n<< /Length ' + strom.length + ' >>\nstream\n' + strom + '\nendstream\nendobj\n');
    offs[bild] = pos; add(bild + ' 0 obj\n<< /Type /XObject /Subtype /Image /Width ' + s.w + ' /Height ' + s.h +
      ' /ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /DCTDecode /Length ' + s.bild.size + ' >>\nstream\n');
    add(s.bild); add('\nendstream\nendobj\n');
  });
  const xref = pos; let x = 'xref\n0 ' + gesamt + '\n0000000000 65535 f \n';
  for (let i = 1; i < gesamt; i++) x += ('000000000' + offs[i]).slice(-10) + ' 00000 n \n';
  add(x + 'trailer\n<< /Size ' + gesamt + ' /Root 1 0 R >>\nstartxref\n' + xref + '\n%%EOF\n');
  return new Blob(teile, {type: 'application/pdf'});
}

// ---------- Seiten verarbeiten ----------
let naechsteId = Date.now();
function neueSeite(orig) { return {id: naechsteId++, orig, quad: undefined, dreh: 0, bild: null, w: 0, h: 0, thumb: '', sw: false, arbeit: true, fehler: ''}; }
function speichere(s) {
  if (!S || s.weg) return Promise.resolve();
  return db.set('seite:' + s.id, {id: s.id, orig: s.orig, quad: s.quad === undefined ? 'neu' : s.quad, dreh: s.dreh, bild: s.bild, w: s.w, h: s.h, thumb: s.thumb, sw: s.sw});
}
function merkeListe() { if (S) db.set('seiten', S.seiten.map(s => s.id)); }
function einreihen(s) {
  s.arbeit = true; zeigeLeiste();
  const sc = S;
  sc.kette = sc.kette.then(() => s.weg ? null : verarbeite(s)).catch(() => {});
  return sc.kette;
}
async function verarbeite(s) {
  let bild = null, c = null, k = null, out = null;
  const sw = S.sw;
  try {
    bild = await ladeBild(s.orig);
    c = leinwand(bild.w, bild.h);
    const cx = c.getContext('2d'); cx.drawImage(bild.b, 0, 0); bild.frei(); bild = null;
    if (s.quad === undefined) {
      const f = Math.min(1, ERKENNUNG / Math.max(c.width, c.height));
      k = leinwand(c.width * f, c.height * f); k.getContext('2d').drawImage(c, 0, 0, k.width, k.height);
      const kw = k.width, kh = k.height, q = erkenne(k); leeren(k); k = null;
      s.quad = q ? q.map(p => [p[0] * c.width / kw, p[1] * c.height / kh]) : null;
    }
    const q = drehe(s.quad || ganz(c.width, c.height), s.dreh);
    const z = zielGroesse(q);
    let src = cx.getImageData(0, 0, c.width, c.height); leeren(c); c = null;
    let img = entzerre(src, q, z.w, z.h); src = null;
    await new Promise(r => setTimeout(r, 0));
    aufhellen(img, sw);
    out = leinwand(z.w, z.h); out.getContext('2d').putImageData(img, 0, 0); img = null;
    s.bild = await alsJpeg(out, JPEG_Q); s.w = out.width; s.h = out.height; s.sw = sw;
    const t = leinwand(96, 96 * out.height / out.width); t.getContext('2d').drawImage(out, 0, 0, t.width, t.height);
    s.thumb = t.toDataURL('image/jpeg', 0.7); leeren(t);
    s.fehler = '';
  } catch (e) {
    s.fehler = (e && e.message) || String(e);
  } finally {
    if (bild) bild.frei(); leeren(c); leeren(k); leeren(out);
    s.arbeit = false;
  }
  await speichere(s);
  zeigeLeiste();
}
// Foto aus der Galerie/Datei: erst auf vernünftige Größe bringen, dann wie eine Aufnahme behandeln.
async function ausDatei(file) {
  const b = await ladeImg(file);
  try {
    const f = Math.min(1, QUELLE_MAX / Math.max(b.w, b.h)), c = leinwand(b.w * f, b.h * f);
    c.getContext('2d').drawImage(b.b, 0, 0, c.width, c.height); b.frei();
    try { return await alsJpeg(c, 0.92); } finally { leeren(c); }
  } catch (e) { b.frei(); throw e; }
}

// ---------- Oberfläche ----------
const CSS = `
.sc{position:fixed;inset:0;z-index:1000;background:#000;color:#fff;display:flex;flex-direction:column;
  height:100vh;height:100dvh;font:15px/1.35 -apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif;
  -webkit-user-select:none;user-select:none;touch-action:manipulation}
.sc button{font:inherit;color:inherit;cursor:pointer}
.sc-top{display:flex;align-items:center;justify-content:space-between;gap:8px;padding:calc(8px + env(safe-area-inset-top)) 12px 8px}
.sc-zahl{font-weight:600;font-variant-numeric:tabular-nums}
.sc-k{appearance:none;border:0;background:rgba(255,255,255,.14);border-radius:999px;padding:9px 14px;min-height:40px}
.sc-k:disabled{opacity:.4}
.sc-bild{position:relative;flex:1;min-height:0;overflow:hidden}
.sc-bild video,.sc-bild canvas.sc-rahmen{position:absolute;inset:0;width:100%;height:100%;object-fit:contain}
.sc-hinweis{position:absolute;left:50%;bottom:12px;transform:translateX(-50%);background:rgba(0,0,0,.55);padding:6px 12px;
  border-radius:999px;font-size:14px;white-space:nowrap;max-width:92%;overflow:hidden;text-overflow:ellipsis}
.sc-blitz{position:absolute;inset:0;background:#fff;opacity:0;pointer-events:none;transition:opacity .25s}
.sc-blitz.an{opacity:.75;transition:none}
.sc-ohne{position:absolute;inset:0;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:16px;padding:24px;text-align:center}
.sc-ohne p{margin:0;max-width:340px;color:#ddd}
.sc-gross{appearance:none;border:0;border-radius:14px;background:#7fb5a3;color:#10201b;font-weight:700;font-size:17px;padding:14px 22px;min-height:52px}
.sc-leiste{display:flex;gap:8px;overflow-x:auto;padding:8px 12px;min-height:88px;align-items:center;scrollbar-width:none}
.sc-leiste::-webkit-scrollbar{display:none}
.sc-th{position:relative;flex:none;width:54px;height:72px;border-radius:6px;overflow:hidden;background:#333;border:2px solid transparent;padding:0}
.sc-th img{width:100%;height:100%;object-fit:cover;display:block}
.sc-th b{position:absolute;left:3px;bottom:3px;background:rgba(0,0,0,.65);font-size:11px;padding:1px 5px;border-radius:6px}
.sc-th.fehler{border-color:#ef8a78}
.sc-th .sc-dreh{position:absolute;inset:0;margin:auto;width:22px;height:22px;border-radius:50%;border:3px solid rgba(255,255,255,.3);border-top-color:#fff;animation:scd 0.8s linear infinite}
@keyframes scd{to{transform:rotate(360deg)}}
.sc-unten{display:grid;grid-template-columns:1fr auto 1fr;align-items:center;padding:6px 16px calc(14px + env(safe-area-inset-bottom))}
.sc-unten .sc-k:first-child{justify-self:start}
.sc-unten .sc-fertig{justify-self:end;background:#7fb5a3;color:#10201b;font-weight:700}
.sc-ausl{appearance:none;width:76px;height:76px;border-radius:50%;border:5px solid #fff;background:#fff;box-shadow:inset 0 0 0 4px #000;padding:0}
.sc-ausl:active{transform:scale(.94)}
.sc-ausl:disabled{opacity:.35}
.sc-ed{position:absolute;inset:0;background:#000;display:flex;flex-direction:column;z-index:2}
.sc-ed-bild{position:relative;flex:1;min-height:0;margin:8px 12px;touch-action:none}
.sc-ed-bild img{position:absolute;inset:0;width:100%;height:100%;object-fit:contain;pointer-events:none}
.sc-ed-bild svg{position:absolute;inset:0;width:100%;height:100%;pointer-events:none}
.sc-griff{position:absolute;width:48px;height:48px;margin:-24px 0 0 -24px;border-radius:50%;touch-action:none}
.sc-griff::after{content:"";position:absolute;inset:13px;border-radius:50%;border:3px solid #7fb5a3;background:rgba(127,181,163,.35)}
.sc-lupe{position:absolute;width:110px;height:110px;margin:-150px 0 0 -55px;border-radius:50%;border:3px solid #fff;
  background-color:#222;background-repeat:no-repeat;pointer-events:none;box-shadow:0 4px 18px rgba(0,0,0,.5)}
.sc-lupe::before,.sc-lupe::after{content:"";position:absolute;background:#7fb5a3}
.sc-lupe::before{left:54px;top:35px;width:2px;height:40px}.sc-lupe::after{top:54px;left:35px;height:2px;width:40px}
.sc-ed-k{display:flex;flex-wrap:wrap;justify-content:center;gap:8px;padding:6px 12px}
.sc-ed-ok{margin:6px 16px calc(14px + env(safe-area-inset-bottom));appearance:none;border:0;border-radius:14px;background:#7fb5a3;color:#10201b;font-weight:700;font-size:17px;min-height:52px}
.sc-ed-t{text-align:center;color:#ccc;font-size:14px;padding:calc(10px + env(safe-area-inset-top)) 12px 0}
.sc [hidden]{display:none!important}
`;

function baueOberflaeche() {
  if (!document.getElementById('sc-css')) { const st = el('style'); st.id = 'sc-css'; st.textContent = CSS; document.head.appendChild(st); }
  const r = el('div', 'sc'); r.setAttribute('role', 'dialog'); r.setAttribute('aria-label', 'Dokument scannen');
  const top = el('div', 'sc-top');
  const ab = el('button', 'sc-k', 'Abbrechen'); ab.type = 'button';
  const zahl = el('span', 'sc-zahl', 'Seite 1');
  const modus = el('button', 'sc-k', 'Farbe'); modus.type = 'button'; modus.setAttribute('aria-label', 'Farbe oder Schwarz-Weiß');
  top.append(ab, zahl, modus);
  const bild = el('div', 'sc-bild');
  const video = el('video'); video.setAttribute('playsinline', ''); video.setAttribute('muted', ''); video.muted = true; video.autoplay = true;
  const rahmen = el('canvas', 'sc-rahmen'); const hinweis = el('div', 'sc-hinweis', 'Kamera wird gestartet …'); const blitz = el('div', 'sc-blitz');
  const ohne = el('div', 'sc-ohne'); ohne.hidden = true;
  bild.append(video, rahmen, hinweis, blitz, ohne);
  const leiste = el('div', 'sc-leiste');
  const unten = el('div', 'sc-unten');
  const fotos = el('button', 'sc-k', 'Fotos'); fotos.type = 'button'; fotos.setAttribute('aria-label', 'Fotos aus der Galerie hinzufügen');
  const ausl = el('button', 'sc-ausl'); ausl.type = 'button'; ausl.setAttribute('aria-label', 'Seite aufnehmen'); ausl.disabled = true;
  const fertig = el('button', 'sc-k sc-fertig', 'Fertig'); fertig.type = 'button';
  unten.append(fotos, ausl, fertig);
  const datei = el('input'); datei.type = 'file'; datei.accept = 'image/*'; datei.multiple = true; datei.hidden = true;
  r.append(top, bild, leiste, unten, datei);
  document.body.appendChild(r);
  return {r, ab, zahl, modus, bild, video, rahmen, hinweis, blitz, ohne, leiste, fotos, ausl, fertig, datei};
}

function zeigeLeiste() {
  if (!S) return;
  const u = S.ui, n = S.seiten.length;
  u.zahl.textContent = S.einfuegen != null ? 'Seite ' + (S.einfuegen + 1) + ' neu' : 'Seite ' + (n + 1);
  u.fertig.textContent = n ? 'Fertig (' + n + ')' : 'Fertig';
  u.modus.textContent = S.sw ? 'S/W' : 'Farbe';
  const alt = u.leiste.children.length;
  u.leiste.innerHTML = '';
  S.seiten.forEach((s, i) => {
    const b = el('button', 'sc-th' + (s.fehler ? ' fehler' : '')); b.type = 'button';
    b.setAttribute('aria-label', 'Seite ' + (i + 1) + ' bearbeiten');
    if (s.thumb) { const im = el('img'); im.alt = ''; im.src = s.thumb; b.appendChild(im); }
    if (s.arbeit) b.appendChild(el('span', 'sc-dreh'));
    b.appendChild(el('b', '', String(i + 1)));
    b.onclick = () => { if (!s.arbeit) bearbeite(s); };
    u.leiste.appendChild(b);
  });
  if (S.seiten.length > alt) u.leiste.scrollLeft = u.leiste.scrollWidth;
}
function sagHinweis(t) { if (S) { S.ui.hinweis.textContent = t; S.ui.hinweis.hidden = !t; } }

// Live-Rahmen: alle 0,3 s ein kleines Standbild prüfen und das erkannte Viereck einzeichnen.
function liveSchritt() {
  if (!S || S.editor || document.hidden) return;
  const v = S.video, u = S.ui;
  if (!v.videoWidth) return;
  const cw = u.rahmen.clientWidth, ch = u.rahmen.clientHeight, dpr = Math.min(2, window.devicePixelRatio || 1);
  if (u.rahmen.width !== Math.round(cw * dpr) || u.rahmen.height !== Math.round(ch * dpr)) { u.rahmen.width = Math.round(cw * dpr); u.rahmen.height = Math.round(ch * dpr); }
  const f = LIVE / Math.max(v.videoWidth, v.videoHeight);
  const k = S.klein || (S.klein = document.createElement('canvas'));
  const kw = Math.round(v.videoWidth * f), kh = Math.round(v.videoHeight * f);
  if (k.width !== kw || k.height !== kh) { k.width = kw; k.height = kh; }
  k.getContext('2d').drawImage(v, 0, 0, kw, kh);
  let q = null; try { q = erkenne(k); } catch (e) {}
  const x = u.rahmen.getContext('2d'); x.clearRect(0, 0, u.rahmen.width, u.rahmen.height);
  if (q) {
    const s = Math.min(cw / kw, ch / kh), ox = (cw - kw * s) / 2, oy = (ch - kh * s) / 2;
    x.save(); x.scale(dpr, dpr); x.beginPath();
    q.forEach((p, i) => { const px = ox + p[0] * s, py = oy + p[1] * s; if (i) x.lineTo(px, py); else x.moveTo(px, py); });
    x.closePath(); x.fillStyle = 'rgba(127,181,163,.22)'; x.fill(); x.lineWidth = 3; x.strokeStyle = '#7fb5a3'; x.stroke(); x.restore();
  }
  if (!S.meldung) sagHinweis(q ? 'Blatt erkannt – tippen zum Aufnehmen' : 'Ganzes Blatt ins Bild · dunkler Untergrund hilft');
}
function meldung(t, ms) { if (!S) return; S.meldung = t; sagHinweis(t); clearTimeout(S.meldUhr); S.meldUhr = setTimeout(() => { if (S) { S.meldung = ''; sagHinweis(''); } }, ms || 2500); }

async function kamera() {
  const u = S.ui;
  if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia) return ohneKamera('Dieser Browser lässt die Seite nicht an die Kamera.');
  let st;
  try {
    try {
      st = await navigator.mediaDevices.getUserMedia({audio: false, video: {facingMode: {ideal: 'environment'}, width: {ideal: 3840}, height: {ideal: 2880}}});
    } catch (e) {
      if (e && (e.name === 'NotAllowedError' || e.name === 'SecurityError')) throw e;
      st = await navigator.mediaDevices.getUserMedia({audio: false, video: {facingMode: 'environment'}});
    }
  } catch (e) {
    return ohneKamera(e && e.name === 'NotAllowedError'
      ? 'Die Kamera ist für diese Seite nicht erlaubt (in den Browser-Einstellungen freigeben).'
      : 'Die Kamera lässt sich gerade nicht starten.');
  }
  if (!S || S.ui !== u) { st.getTracks().forEach(t => t.stop()); return; }
  S.stream = st; u.video.srcObject = st;
  try { await u.video.play(); } catch (e) {}
  const t = st.getVideoTracks()[0];
  if (t && t.applyConstraints) t.applyConstraints({advanced: [{focusMode: 'continuous'}]}).catch(() => {});
  if (t) t.onended = () => { if (S && S.stream === st && !document.hidden) { S.stream = null; kamera(); } };
  u.ausl.disabled = false; u.ohne.hidden = true;
  clearInterval(S.liveUhr); S.liveUhr = setInterval(liveSchritt, 300);
}
function stoppeKamera() {
  if (!S) return;
  clearInterval(S.liveUhr);
  if (S.stream) { const st = S.stream; S.stream = null; st.getTracks().forEach(t => { t.onended = null; t.stop(); }); }
  S.ui.video.srcObject = null;
}
function ohneKamera(grund) {
  if (!S) return;
  const u = S.ui; S.ohneKamera = true;
  u.ausl.disabled = true; u.ausl.style.visibility = 'hidden'; u.video.hidden = true; u.rahmen.hidden = true; sagHinweis('');
  u.ohne.innerHTML = '';
  const p = el('p', '', grund + ' Wähle stattdessen Fotos der Seiten: Jedes wird zugeschnitten, und alle kommen in ein PDF.');
  const b = el('button', 'sc-gross', 'Fotos auswählen'); b.type = 'button'; b.onclick = () => u.datei.click();
  u.ohne.append(p, b); u.ohne.hidden = false;
}

async function aufnehmen() {
  if (!S || S.baut) return;
  const v = S.ui.video;
  if (!v.videoWidth) return;
  const f = Math.min(1, QUELLE_MAX / Math.max(v.videoWidth, v.videoHeight));
  let c = leinwand(v.videoWidth * f, v.videoHeight * f);
  c.getContext('2d').drawImage(v, 0, 0, c.width, c.height);
  const bl = S.ui.blitz; bl.classList.add('an'); requestAnimationFrame(() => requestAnimationFrame(() => bl.classList.remove('an')));
  if (navigator.vibrate) try { navigator.vibrate(25); } catch (e) {}
  const s = neueSeite(null);
  fuegeEin(s);
  try { s.orig = await alsJpeg(c, 0.92); }
  catch (e) { entferne(s); meldung('Aufnahme fehlgeschlagen: ' + e.message, 4000); return; }
  finally { leeren(c); c = null; }
  if (!S || s.weg) return;
  einreihen(s);
}
function fuegeEin(s) {
  if (S.einfuegen != null) { S.seiten.splice(Math.min(S.einfuegen, S.seiten.length), 0, s); S.einfuegen = null; }
  else S.seiten.push(s);
  merkeListe(); zeigeLeiste();
}
function entferne(s) {
  s.weg = true;
  const i = S.seiten.indexOf(s); if (i >= 0) S.seiten.splice(i, 1);
  db.del('seite:' + s.id); merkeListe(); zeigeLeiste();
  return i;
}
async function importiere(files) {
  for (const f of files) {
    if (!S) return;
    if (!/^image\//.test(f.type) && !/\.(jpe?g|png|heic|heif|webp)$/i.test(f.name)) continue;
    const s = neueSeite(null); fuegeEin(s);
    try { s.orig = await ausDatei(f); }
    catch (e) { entferne(s); meldung(f.name + ': ' + e.message, 4000); continue; }
    if (!S || s.weg) return;
    await einreihen(s);   // eins nach dem anderen, damit nie mehrere große Fotos gleichzeitig im Speicher sind
  }
}

// ---------- Ecken nachkorrigieren ----------
function bearbeite(s) {
  if (!S || S.editor) return;
  const u = S.ui, ed = el('div', 'sc-ed');
  const titel = el('div', 'sc-ed-t', 'Seite ' + (S.seiten.indexOf(s) + 1) + ': Ecken an den Rand des Blatts ziehen');
  const box = el('div', 'sc-ed-bild'), img = el('img'), url = URL.createObjectURL(s.orig);
  img.alt = ''; img.src = url;
  const ns = 'http://www.w3.org/2000/svg', svg = document.createElementNS(ns, 'svg'), poly = document.createElementNS(ns, 'polygon');
  poly.setAttribute('fill', 'rgba(127,181,163,.18)'); poly.setAttribute('stroke', '#7fb5a3'); poly.setAttribute('stroke-width', '2.5'); svg.appendChild(poly);
  const lupe = el('div', 'sc-lupe'); lupe.hidden = true; lupe.style.backgroundImage = 'url("' + url + '")';
  box.append(img, svg);
  const griffe = [0, 1, 2, 3].map(() => { const g = el('div', 'sc-griff'); box.appendChild(g); return g; });
  box.appendChild(lupe);
  const knoepfe = el('div', 'sc-ed-k');
  const k = (t, fn) => { const b = el('button', 'sc-k', t); b.type = 'button'; b.onclick = fn; knoepfe.appendChild(b); return b; };
  const ok = el('button', 'sc-ed-ok', 'Übernehmen'); ok.type = 'button';
  ed.append(titel, box, knoepfe, ok);
  u.r.appendChild(ed);
  S.editor = ed;
  let q = null, dreh = s.dreh, L = null, iw = 0, ih = 0;
  function layout() {
    if (!iw) return;
    const bw = box.clientWidth, bh = box.clientHeight, sk = Math.min(bw / iw, bh / ih);
    L = {sk, ox: (bw - iw * sk) / 2, oy: (bh - ih * sk) / 2};
    svg.setAttribute('viewBox', '0 0 ' + bw + ' ' + bh);
    poly.setAttribute('points', q.map(p => (L.ox + p[0] * sk) + ',' + (L.oy + p[1] * sk)).join(' '));
    q.forEach((p, i) => { griffe[i].style.left = (L.ox + p[0] * sk) + 'px'; griffe[i].style.top = (L.oy + p[1] * sk) + 'px'; });
  }
  img.onload = () => { iw = img.naturalWidth; ih = img.naturalHeight; q = (s.quad || ganz(iw, ih)).map(p => p.slice()); layout(); };
  const beiGroesse = () => layout(); window.addEventListener('resize', beiGroesse);
  griffe.forEach((g, i) => {
    g.addEventListener('pointerdown', e => {
      if (!L) return; e.preventDefault(); g.setPointerCapture(e.pointerId);
      const z = 2.5;
      const start = {x: e.clientX, y: e.clientY, px: q[i][0], py: q[i][1]};
      const bewege = ev => {
        q[i][0] = Math.max(0, Math.min(iw, start.px + (ev.clientX - start.x) / L.sk));
        q[i][1] = Math.max(0, Math.min(ih, start.py + (ev.clientY - start.y) / L.sk));
        layout();
        const dx = L.ox + q[i][0] * L.sk, dy = L.oy + q[i][1] * L.sk;
        lupe.hidden = false; lupe.style.left = dx + 'px'; lupe.style.top = Math.max(150, dy) + 'px';
        lupe.style.backgroundSize = (iw * L.sk * z) + 'px ' + (ih * L.sk * z) + 'px';
        lupe.style.backgroundPosition = (55 - q[i][0] * L.sk * z) + 'px ' + (55 - q[i][1] * L.sk * z) + 'px';
      };
      const los = () => { lupe.hidden = true; g.removeEventListener('pointermove', bewege); g.removeEventListener('pointerup', los); g.removeEventListener('pointercancel', los); };
      g.addEventListener('pointermove', bewege); g.addEventListener('pointerup', los); g.addEventListener('pointercancel', los);
    });
  });
  function zu() { window.removeEventListener('resize', beiGroesse); URL.revokeObjectURL(url); ed.remove(); if (S) S.editor = null; zeigeLeiste(); }
  const drehK = k('Drehen ↻', () => { dreh = (dreh + 1) % 4; drehK.textContent = dreh ? 'Drehen ↻ (' + dreh * 90 + '°)' : 'Drehen ↻'; });
  if (dreh) drehK.textContent = 'Drehen ↻ (' + dreh * 90 + '°)';
  k('Ganzes Bild', () => { if (!iw) return; q = ganz(iw, ih); layout(); });
  if (!S.ohneKamera) k('Neu aufnehmen', () => { S.einfuegen = entferne(s); zu(); });
  k('Löschen', () => { entferne(s); zu(); });
  ok.onclick = () => {
    const neuQ = q && JSON.stringify(q) !== JSON.stringify(s.quad || ganz(iw, ih));
    if (neuQ) s.quad = q.map(p => [Math.round(p[0]), Math.round(p[1])]);
    const neu = neuQ || dreh !== s.dreh; s.dreh = dreh;
    zu(); if (neu) einreihen(s);
  };
}

// ---------- Öffnen, Fertig, Schließen ----------
async function fertigStellen() {
  if (!S || S.baut) return;
  const sc = S;
  if (!sc.seiten.length) return schliesse(true);
  sc.baut = true; sc.ui.fertig.disabled = true; sc.ui.ausl.disabled = true; sc.ui.fertig.textContent = 'PDF …';
  stoppeKamera(); sagHinweis('PDF wird gebaut …');
  await sc.kette;
  const gute = sc.seiten.filter(s => s.bild);
  if (!gute.length) { sc.baut = false; sc.ui.fertig.disabled = false; zeigeLeiste(); meldung('Keine Seite ließ sich verarbeiten.', 4000); if (!sc.ohneKamera) kamera(); return; }
  const pdf = bauePdf(gute), name = 'Scan_' + stempel() + '.pdf';
  const file = new File([pdf], name, {type: 'application/pdf'});
  const thumb = gute[0].thumb;
  sc.seiten.forEach(s => db.del('seite:' + s.id)); db.del('seiten');
  if (sc.fertig) sc.fertig(file, thumb, gute.length);
  schliesse(true);
}
function schliesse(zurueck) {
  if (!S) return;
  const sc = S;
  stoppeKamera(); leeren(sc.klein);
  window.removeEventListener('popstate', sc.beiZurueck);
  document.removeEventListener('visibilitychange', sc.beiSicht);
  sc.ui.r.remove(); document.documentElement.style.overflow = sc.overflow;
  S = null;
  if (zurueck && history.state && history.state.saScan) history.back();
  if (sc.zu) sc.zu(sc.baut ? 0 : sc.seiten.length);
}
async function oeffne(opts) {
  if (S) return;
  opts = opts || {};
  const ui = baueOberflaeche();
  S = {ui, video: ui.video, seiten: [], kette: Promise.resolve(), sw: false, fertig: opts.fertig, zu: opts.zu, overflow: document.documentElement.style.overflow};
  try { S.sw = localStorage.getItem('sa_scan_sw') === '1'; } catch (e) {}
  document.documentElement.style.overflow = 'hidden';
  // Zurück-Taste (Android) schließt nur den Scanner, nicht die Seite. Angefangene Seiten bleiben gemerkt.
  try { history.pushState({saScan: 1}, ''); } catch (e) {}
  S.beiZurueck = () => schliesse(false); window.addEventListener('popstate', S.beiZurueck);
  S.beiSicht = () => { if (!S || S.ohneKamera || S.baut) return;
    if (document.hidden) stoppeKamera(); else if (!S.stream) kamera(); };
  document.addEventListener('visibilitychange', S.beiSicht);
  ui.ab.onclick = () => {
    if (S.seiten.length && !confirm(S.seiten.length + (S.seiten.length === 1 ? ' Seite' : ' Seiten') + ' verwerfen?')) return;
    S.seiten.slice().forEach(s => { s.weg = true; db.del('seite:' + s.id); }); S.seiten = []; db.del('seiten');
    schliesse(true);
  };
  ui.ausl.onclick = aufnehmen;
  ui.fertig.onclick = fertigStellen;
  ui.fotos.onclick = () => ui.datei.click();
  ui.datei.onchange = () => { const l = Array.from(ui.datei.files); ui.datei.value = ''; importiere(l); };
  ui.modus.onclick = () => {
    S.sw = !S.sw; try { localStorage.setItem('sa_scan_sw', S.sw ? '1' : '0'); } catch (e) {}
    zeigeLeiste(); meldung(S.sw ? 'Schwarz-Weiß' : 'Farbe (Rotstift bleibt rot)', 1500);
    S.seiten.forEach(s => { if (s.sw !== S.sw && !s.weg) einreihen(s); });
  };
  zeigeLeiste();
  // Angefangenen Scan wiederherstellen (z. B. nachdem Android den Tab neu geladen hat)
  const ids = await db.get('seiten');
  if (S && Array.isArray(ids) && ids.length) {
    for (const id of ids) {
      const rec = await db.get('seite:' + id);
      if (!rec || !rec.orig || !S) continue;
      const s = Object.assign(neueSeite(rec.orig), rec, {arbeit: false, fehler: ''});
      if (s.quad === 'neu') s.quad = undefined;
      S.seiten.push(s);
      if (!s.bild || s.sw !== S.sw) einreihen(s);
    }
    if (S) { zeigeLeiste(); if (S.seiten.length) meldung(S.seiten.length + (S.seiten.length === 1 ? ' Seite' : ' Seiten') + ' vom letzten Mal sind noch da', 3500); }
  }
  if (S) kamera();
}

window.Scanner = {oeffne, _test: {erkenne, entzerre, aufhellen, bauePdf, zielGroesse, importiere}};
})();
