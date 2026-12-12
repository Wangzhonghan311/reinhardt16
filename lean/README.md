# Lean proof of the equilateral 16-gon theorem

Start at [`A16.reinhardt_explicit`](Statement.lean). Its type contains the whole problem in Lean and Mathlib notation. It specifies the polynomial and root interval, all 16 candidate vertices, ordinary Euclidean lengths, metric diameter of the filled convex hull and the equality case. The theorem type has no project-specific predicates to unfold.

Indices are in `Fin 16` with modular addition. The plane is `ℂ` with its usual Euclidean norm. A competing list must be injective, have equal side lengths and have all vertices on the same weak side of each directed edge, with one common orientation. Both orientations and all ties are admitted. The conclusion at equality matches all vertices by one cyclic shift, optional traversal reversal, rotation and translation. This implies the requested congruence. The explicit example is symmetric under reflection in the vertical axis.

## Replay without Mathlib

Use the pinned Lean toolchain `leanprover/lean4:v4.37.0-rc2`, Bash, gzip and Python 3. From the directory containing [REPORT.md](../REPORT.md) run

```sh
bash lean/replay.sh
```

To use all six checkers in the pinned toolchain, or to select one, run

```sh
bash lean/replay.sh --all
bash lean/replay.sh nanoda_bin
```

The [compressed export](reinhardt16.ndjson.gz) contains the proof terms and their transitive dependencies. It was produced by the toolchain's `leanexport` for [eleven targets](targets.txt). The uncompressed file has 3,650,742 newline-delimited JSON records and 195,080,922 bytes. Its [SHA-256](export.sha256) is

```text
881c9d059bae206fa8f4919ff858c9b9f7c2763cc288b2dfa908a78d9ec9469d
```

[replay.sh](replay.sh) unsets `LEAN_PATH`, decompresses into a new temporary directory, checks the digest and inventories the theorem and axiom declarations. [inspect_export.py](inspect_export.py) checks identity and inventory only. The kernel then checks the proof terms. [nanoda.json](nanoda.json) permits only `propext`, `Classical.choice` and `Quot.sound`, and rejects any other axiom. There is no `sorryAx`, `Lean.trustCompiler`, native decision primitive or custom axiom. The small combinatorial core [WordCheck.lean](WordCheck.lean) uses `decide +kernel` and has no axioms.

A minimal manual replay in a scratch directory with the pinned toolchain already selected is

```sh
gzip -dc /path/to/lean/reinhardt16.ndjson.gz > reinhardt16.ndjson
shasum -a 256 -c /path/to/lean/export.sha256
leanchecker --from-export reinhardt16.ndjson
```

The compiler, kernel binaries, Bash, gzip and Python are external tools. No proof input must be fetched for replay. Kernel acceptance proves the exported statements. Reviewing their mathematical meaning and matching the coordinates to the publication remain separate checks.

## Rebuild the source

[check.sh](check.sh) uses a prebuilt Lake package tree only for imports. It never invokes Lake, downloads code or writes into the package tree. Pass the directory containing `mathlib/.lake/build/lib/lean` and its built dependencies. [dependencies.txt](dependencies.txt) lists the pinned revisions, including transitive packages. A dependency with no compiled library is omitted from the search path. Lean itself rejects a missing import.

```sh
PKGS=/path/to/.lake/packages
scratch=$(mktemp -d)
bash lean/check.sh "$PKGS" "$scratch/rebuilt.ndjson"
gzip -dc lean/reinhardt16.ndjson.gz | cmp - "$scratch/rebuilt.ndjson"
```

The second argument is optional and must be a new file. The script puts all 23 locally compiled modules in a fresh temporary directory. It treats warnings as errors, prints the target statements and checks their axiom lists. The source build uses Lean commit `97c12b4b3a30da846df0acb6ea9bedffa21428ea` and Mathlib commit `4ff82958b7858075a295783dd7afde928a214438`. If using a different Mathlib installation, check the commit before interpreting any export differences.

## Proof map

| Source | What is proved |
|---|---|
| [Statement](Statement.lean) and [Vertices](Vertices.lean) | Expanded theorem, both orientations, maximum as an `IsGreatest`, pointwise equality case and metric diameter |
| [Support](Support.lean), [Strict](Strict.lean) | A farthest vertex gives an open fan of rays. The support inequalities imply a single sorted turn. Every nonincident candidate vertex has strict support. |
| [Polygon](Polygon.lean), [Angles](Angles.lean), [Congruence](Congruence.lean) | Projection variation, folding and sorting modulo $\pi$, and recovery of the vertex sequence including ties |
| [Upper](Upper.lean), [Frame](Frame.lean), [Strip](Strip.lean), [ToPolar](ToPolar.lean) | Scaling, construction by half-sums, uniform strip estimate, angle branches, chord law, neighboring support and the forced signed edges |
| [Radial](Radial.lean) | Coarse and sharp deficit bounds, including the estimate of each excess angle |
| [Grid](Grid.lean), [Signs](Signs.lean), [WordCheck](WordCheck.lean) | Grid estimate, choice of cut, rigorous weight errors, exhaustive integer screen and reconstruction |
| [Closure](Closure.lean), [Polar](Polar.lean) | Telescoping tails, strict separation, arbitrary recuts and rigidity of every radius and angle |
| [Root](Root.lean), [Reference](Reference.lean) | Unique root, $10^{-90}$ perimeter enclosure, reference identity, angle bounds and all constants |
| [ReferenceEdges](ReferenceEdges.lean), [Feasibility](Feasibility.lean), [BinganeAudet](BinganeAudet.lean), [Global](Global.lean) | Exact coordinates, direction order, feasibility and the complete theorem for periodic vertex maps |

Two variations on the written proof may aid review.

* For a strip parallel to the initial edge, the function `stripPrimitive` has successive derivatives $\cos(d-v)$, $1$, $\cos(v-(\pi-d))$ on the subintervals cut at $d$ and $\pi-d$. Its sum with a fixed vertex's tangent projection is nondecreasing. Summing over the 16 steps gives $16s\le\pi-2(d-\sin d)$ if the strip has half-width $\cos d$.
* [`secant_gap`](Radial.lean) argues by contradiction with $T>A_*$. Put $u=t+S/2$, $q=V(u)$ and $z=a+b$. The positive difference between $p-(a-b)^2$ and $(1-a)(1-b)(p+z(q-p)/T)$ is
  $$
  \frac zT\big[(T-A_*)(q-T-A_*)+(T-z)(T-(q-p))\big]
    +ab\big[4-p-z(q-p)/T\big]
  $$
  for $z>0$. Convexity of $V$ then gives $E_i>z(u-t)/T$ for those steps, contradicting the half-turn sum.

## Evidence

[Source build](build.txt) records the compilation and axiom reports. A clean rebuild and the original export gave identical bytes under `cmp`. [Kernel replay](replay.txt) records a separate run with only the compressed export, digest, target list, checker configuration and replay scripts. All six invocations passed. Different checkers use different conventions for counting declarations. The export digest identifies the common input. [Third-party notices](NOTICE.md) identify the upstream dependencies.

### Negative control on the main theorem

To test the checkers directly, I used a temporary copy of the uncompressed export. I kept the declaration and its type and replaced the proof expression by the proposition itself. In the unique theorem record with `"name":181882`, I changed `"value":3435513` to `"value":3427262`, the same index as `"type"`. The resulting SHA-256 was `608b08b6fcc6b17dee31beb6dbeb1539bc839eee27c38436ad297b2c197eda79`. I passed this altered copy directly to the same binaries, bypassing the digest check.

| Checker | Exit status on the altered copy | Diagnostic |
|---|---:|---|
| `leanchecker` | 1 | Declaration type mismatch at `A16.reinhardt_explicit` |
| `leanchecker-paranoid` | 1 | Declaration type mismatch at the same theorem |
| `con-ron` | 1 | Type mismatch at the same theorem |
| `con-leche` | 1 | Type mismatch at the same theorem |
| `lean4lean` | 1 | Environment extension panics, followed by a kernel type mismatch at the same theorem |
| `nanoda_bin` | 101 | Panic on a failed `self.def_eq(u, v)` assertion |

The Nanoda failure was an abnormal exit. It gave no theorem-specific diagnostic. All six returned success on the unmodified proof. The altered copy is excluded from the bundle.
