// Sealed submissions (contract code: byte-compatible with py/volunteer/crypto.py; see its docstring
// for the scheme).  Works in browsers, Web Workers and Node 22.

const INFO = new TextEncoder().encode('knot-volunteer v1');
export const ALG = 'ECDH-P256+HKDF-SHA256+A256GCM';

function b64(u8) {
  let s = '';
  for (let i = 0; i < u8.length; i += 0x8000) s += String.fromCharCode(...u8.subarray(i, i + 0x8000));
  return btoa(s);
}

async function gzipBytes(u8) {
  const stream = new Blob([u8]).stream().pipeThrough(new CompressionStream('gzip'));
  return new Uint8Array(await new Response(stream).arrayBuffer());
}

/** Encrypt the submission object to the campaign public JWK.  Returns the envelope object. */
export async function seal(pubJwk, campaign, submission) {
  const rpk = await crypto.subtle.importKey('jwk', { kty: 'EC', crv: 'P-256', x: pubJwk.x, y: pubJwk.y },
    { name: 'ECDH', namedCurve: 'P-256' }, false, []);
  const eph = await crypto.subtle.generateKey({ name: 'ECDH', namedCurve: 'P-256' }, true, ['deriveBits']);
  const z = await crypto.subtle.deriveBits({ name: 'ECDH', public: rpk }, eph.privateKey, 256);
  const hk = await crypto.subtle.importKey('raw', z, 'HKDF', false, ['deriveKey']);
  const key = await crypto.subtle.deriveKey({ name: 'HKDF', hash: 'SHA-256', salt: new Uint8Array(0), info: INFO },
    hk, { name: 'AES-GCM', length: 256 }, false, ['encrypt']);
  const iv = crypto.getRandomValues(new Uint8Array(12));
  const pt = await gzipBytes(new TextEncoder().encode(JSON.stringify(submission)));
  const ct = new Uint8Array(await crypto.subtle.encrypt(
    { name: 'AES-GCM', iv, additionalData: new TextEncoder().encode(campaign) }, key, pt));
  const epk = new Uint8Array(await crypto.subtle.exportKey('raw', eph.publicKey));
  return { v: 1, alg: ALG, campaign, epk: b64(epk), iv: b64(iv), ct: b64(ct) };
}
