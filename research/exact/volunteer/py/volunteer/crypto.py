"""Sealed submissions (contract code: must stay byte-compatible with web/js/seal.js).

Scheme: ephemeral ECDH on P-256 with the campaign's public key; the 32-byte shared secret goes
through HKDF-SHA256 (salt empty = 32 zero bytes, info "knot-volunteer v1") to an AES-256-GCM key;
nonce 12 random bytes; additional authenticated data = the campaign id (UTF-8).  The plaintext is
the gzip of the submission JSON.  The envelope is JSON:
  {"v":1, "alg":"ECDH-P256+HKDF-SHA256+A256GCM", "campaign":C,
   "epk":base64(65-byte uncompressed point), "iv":base64(12 bytes), "ct":base64(ciphertext+tag)}
Keys are JWK dicts {"kty":"EC","crv":"P-256","x","y"[,"d"]} with base64url coordinates.
Requires the `cryptography` package (pip install "cryptography>=42").
"""
from __future__ import annotations

import base64
import gzip
import json
import os

from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.hkdf import HKDF

ALG = "ECDH-P256+HKDF-SHA256+A256GCM"
INFO = b"knot-volunteer v1"
MAX_ENVELOPE_BYTES = 16 * 1024 * 1024
MAX_PLAINTEXT_BYTES = 64 * 1024 * 1024


class SealError(Exception):
    pass


def _b64u(b: bytes) -> str:
    return base64.urlsafe_b64encode(b).rstrip(b"=").decode()


def _unb64u(s: str) -> bytes:
    return base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))


def keygen() -> tuple[dict, dict]:
    """A new campaign key pair (public JWK, private JWK)."""
    k = ec.generate_private_key(ec.SECP256R1())
    n = k.private_numbers()
    p = n.public_numbers
    pub = {"kty": "EC", "crv": "P-256", "x": _b64u(p.x.to_bytes(32, "big")), "y": _b64u(p.y.to_bytes(32, "big"))}
    priv = dict(pub, d=_b64u(n.private_value.to_bytes(32, "big")))
    return pub, priv


def _pub_from_jwk(j: dict) -> ec.EllipticCurvePublicKey:
    if j.get("kty") != "EC" or j.get("crv") != "P-256":
        raise SealError("not a P-256 JWK")
    return ec.EllipticCurvePublicNumbers(int.from_bytes(_unb64u(j["x"]), "big"),
                                         int.from_bytes(_unb64u(j["y"]), "big"), ec.SECP256R1()).public_key()


def _priv_from_jwk(j: dict) -> ec.EllipticCurvePrivateKey:
    return ec.derive_private_key(int.from_bytes(_unb64u(j["d"]), "big"), ec.SECP256R1())


def _key(shared: bytes) -> bytes:
    return HKDF(algorithm=hashes.SHA256(), length=32, salt=None, info=INFO).derive(shared)


def seal(pub_jwk: dict, campaign: str, submission_json: dict) -> dict:
    """Encrypt a submission (used by tests and by the native client)."""
    eph = ec.generate_private_key(ec.SECP256R1())
    shared = eph.exchange(ec.ECDH(), _pub_from_jwk(pub_jwk))
    iv = os.urandom(12)
    pt = gzip.compress(json.dumps(submission_json, separators=(",", ":")).encode())
    ct = AESGCM(_key(shared)).encrypt(iv, pt, campaign.encode())
    from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
    epk = eph.public_key().public_bytes(Encoding.X962, PublicFormat.UncompressedPoint)
    return {"v": 1, "alg": ALG, "campaign": campaign, "epk": base64.b64encode(epk).decode(),
            "iv": base64.b64encode(iv).decode(), "ct": base64.b64encode(ct).decode()}


def open_envelope(priv_jwk: dict, envelope_text: str) -> tuple[str, dict]:
    """Decrypt an envelope.  Returns (campaign, submission JSON).  Raises SealError on any problem."""
    if len(envelope_text.encode()) > MAX_ENVELOPE_BYTES:
        raise SealError("envelope too large")
    try:
        env = json.loads(envelope_text)
        if env.get("v") != 1 or env.get("alg") != ALG:
            raise SealError("unknown envelope version or algorithm")
        campaign = str(env["campaign"])
        epk = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256R1(), base64.b64decode(env["epk"], validate=True))
        iv = base64.b64decode(env["iv"], validate=True)
        ct = base64.b64decode(env["ct"], validate=True)
        if len(iv) != 12:
            raise SealError("bad nonce length")
        shared = _priv_from_jwk(priv_jwk).exchange(ec.ECDH(), epk)
        pt = AESGCM(_key(shared)).decrypt(iv, ct, campaign.encode())
        d = gzip.GzipFile(fileobj=__import__("io").BytesIO(pt))
        raw = d.read(MAX_PLAINTEXT_BYTES + 1)
        if len(raw) > MAX_PLAINTEXT_BYTES:
            raise SealError("plaintext too large")
        return campaign, json.loads(raw)
    except SealError:
        raise
    except Exception as e:  # any decoding or authentication failure
        raise SealError(f"cannot open envelope: {type(e).__name__}") from None


def ct_sha256(envelope_text: str) -> str:
    """Hash of the ciphertext field, used to reject copied envelopes."""
    import hashlib
    return hashlib.sha256(json.loads(envelope_text)["ct"].encode()).hexdigest()
