# A candidate refinement of Wang's lower bound

[Three-page argument](paper/Dyadic-Parity.pdf) · [LaTeX](paper/Dyadic-Parity.tex) · [Audit summary](certificate/summary.txt)

This draft proposes a lower bound of order X^(3/4)/(log X log log X) for even values in every fixed index class modulo any power of two. For odd values the certificate covers powers of two through 4096. Smaller moduli 1 and 2 follow by restricting to a subclass modulo four. The proof is for fixed moduli. Nothing here gives a uniform bound as the modulus grows or a positive limiting density.

For even values, the key step compares the dyadic rational density of a Fourier coefficient correction with the proportion 4/9 of pairs with opposite term-count parity. [Mismatch.lean](lean/Mismatch.lean) checks the elementary finite inequality for this comparison. Its two margins are counts x and y out of n. The proof gives at least n/(27·2^b) disagreements when the observed proportions are each within 1/(27·2^b) of 4/9 and z/2^b respectively. The limiting densities, prime estimates and modular identities in the paper have not been formalized.

## Reproduce

Run from this directory with Python 3.10+ and Lean 4.19.0.

```sh
python3 seeds.py | diff - summary.txt
lean Mismatch.lean
```

[seeds.txt](certificate/seeds.txt) is a complete list of prime-pair certificates. Each row contains modulus, index class, first prime and second prime. The independent verifier checks both orders of the index congruence, prime support, trial division and the correction bit via a truncated Euler product. To regenerate the file and summary run `python3 seeds.py --write`. Generation uses a different theta-series expansion. The small primes need not satisfy the size restriction in the asymptotic proof since Chebotarev supplies the primes in the required intervals.

[AllPowersPlan.md](ALL-POWERS-PLAN.md) explores how one might remove the finite limit. It is speculative. Before circulating the draft, seek a review of the level-nine Galois input, the lifting from a single pair, and the unrestricted exponent version of Wang's Faber calculation. No priority claim is made.
