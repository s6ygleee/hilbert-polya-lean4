# Certificate: odd Weil positivity on the window of half-width log 3

Eleven verifiers (`s01_*` ... `s11_*`) certify, with outward-rounded Arb arithmetic, that the
odd Weil form is positive on the window of half-width log 3 (Theorem "certified anchors" of the
paper). The folders `d01_*` ... `d11_*` hold inputs computed by earlier stages of the same
chain; `lib_scripts` and `lib_source` hold the shared assembly code.

Replay (Python 3.12 with mpmath, numpy and python-flint):

    python replay_log3.py REPLAY_DIR          # reuses the stored outward-rounded rows (about 5 minutes)
    python replay_log3.py REPLAY_DIR --fresh  # regenerates them as well

The replay copies this folder to REPLAY_DIR, runs the verifiers in order and compares each
regenerated CERTIFICATE.json with the stored one. SHA256SUMS.json lists the hashes of all
files.
