# Exact reduction for an even quartic coordinate

For Zhi-Wei Sun’s denominator-64 equation, fix the eighth-power contribution $b=ax^8$ and suppose the quartic coordinate is $z=2s$. An exact representation with these choices exists if and only if
$$
4(n-b)=7s^4+u^2+v^2
$$
for nonnegative integers $u,v$. The Lean statement uses the denominator-cleared form so that it does not rely on truncated natural-number subtraction. [OEIS A349957, revision 17, line 8](https://raw.githubusercontent.com/oeis/oeisdata/1e1949b90910bdfb004d00629912506087e5a27a/seq/A349/A349957.seq#L8)

In the original equation, every term other than $w^2$ is divisible by sixteen, so four divides $w$. Set $u=2y$ and $v=w/4$ and divide the equation by sixteen. Conversely, the sum-of-two-squares condition forces at least one of $u,v$ to be even. If both were odd, the two squares would add to two modulo four, and the quartic contribution is either zero or three. After ordering so that $u$ is even, set $y=u/2$ and $w=4v$.

This exact reduction also exposes a limitation of searching only even quartic coordinates.

| Coefficient | Input | Exact witness $(x,y,z,w)$ |
| ---: | ---: | --- |
| 1 | 43 | $(0,6,1,21)$ |
| 3 | 79 | $(0,0,3,67)$ |

At each of those inputs, Lean proves that every exact representation has odd $z$. The two-square condition bounds $x<2$, $s<3$ and $u,v<18$ in the even case, and kernel reduction checks every such tuple. The Rust replay independently compares the reduction against direct exact search at every input from zero to one thousand for each coefficient. It finds four inputs requiring odd $z$ in the first form and eleven in the second form. The first observed inputs are the two in the table.

At fixed eighth-power contribution zero and input 28, the least even quartic coordinate is four, with $y=w=0$. This is a separate boundary case for the even branch. The all-input conjecture remains open. [Earlier congruence work and integral modular solvability](https://github.com/lean4human/L4H-20261225-094540-1EAC-SunEighthQuarticSixtyFour/issues/2)

## Replay

Lean 4.35.0 accepted these results at trust level zero with warnings as errors. The independent kernel replay accepted the resulting module.

```sh
lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true -o EvenQuarticNorm.olean EvenQuarticNorm.lean
LEAN_PATH="$PWD" leanchecker +leanprover/lean4:v4.35.0 EvenQuarticNorm
rustc -O -C debuginfo=0 -o /tmp/replay-even-quartic-norm replay-even-norm.rs
/tmp/replay-even-quartic-norm
```

The new proof and replay are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
