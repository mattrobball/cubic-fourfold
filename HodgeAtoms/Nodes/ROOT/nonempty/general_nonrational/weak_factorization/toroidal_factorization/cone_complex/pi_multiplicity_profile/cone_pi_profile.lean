module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_pi_circuit
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Set.Card
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent

/-!
# The π-multiplicity profile of a simplicial cone

For a simplicial cone `η` in `E × ℝ`, with a lattice map `i : N → E`, the profile `(h, b, c, d)` of
Abramovich, Matsuki and Rashid, Definition 5.2, with values in `ℕ⁴` ordered lexicographically.
-/

public section

namespace HodgeAtoms

variable {N E : Type*} [AddCommGroup N] [AddCommGroup E] [Module ℝ E]

open Classical in
/-- The π-multiplicity of a cone in `E × ℝ`: the multiplicity of its projection to `E` if it is
π-independent, and zero if it is π-dependent. -/
noncomputable def piMultiplicity (i : N →+ E) (γ : PointedCone ℝ (E × ℝ)) : ℕ :=
  if IsPiDependent γ then 0 else coneMultiplicity i (γ.map (LinearMap.fst ℝ E ℝ))

/-- The circuit of a π-dependent simplicial cone: its unique minimal π-dependent face. -/
noncomputable def piCircuit (η : PointedCone ℝ (E × ℝ)) (hη : η.IsSimplicial)
    (hd : IsPiDependent η) : PointedCone ℝ (E × ℝ) :=
  (existsUnique_piCircuit hη hd).choose

/-- The largest π-multiplicity of a π-independent face of a cone. -/
noncomputable def piTopMultiplicity (i : N →+ E) (η : PointedCone ℝ (E × ℝ)) : ℕ :=
  sSup (piMultiplicity i '' {γ | γ.IsFaceOf η ∧ ¬ IsPiDependent γ})

/-- The number of maximal π-independent faces of a cone whose π-multiplicity is the largest
π-multiplicity of a π-independent face. -/
noncomputable def piTopCount (i : N →+ E) (η : PointedCone ℝ (E × ℝ)) : ℕ :=
  {γ | Maximal (fun γ => γ.IsFaceOf η ∧ ¬ IsPiDependent γ) γ ∧
    piMultiplicity i γ = piTopMultiplicity i η}.ncard

open Classical in
/-- The π-multiplicity profile `(h, b, c, d)` of a simplicial cone, in `ℕ⁴` with the
lexicographic order. For a π-dependent cone, `h` is the largest π-multiplicity of a π-independent
face, `k` is the dimension of the circuit, `r` is the number of maximal π-independent faces of
π-multiplicity `h`, `b` is `0` if `r ≤ 1` and `1` otherwise, `c` is `0` if `b = 0` and `k`
otherwise, and `d` is `0` if `c = 0` and `r` otherwise. For a π-independent cone it is
`(π-mult, 0, 0, 0)`. -/
@[blueprint "cone_pi_profile"]
noncomputable def conePiProfile (i : N →+ E) (η : PointedCone ℝ (E × ℝ)) (hη : η.IsSimplicial) :
    ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  if hd : IsPiDependent η then
    let h := piTopMultiplicity i η
    let k := Module.finrank ℝ (Submodule.span ℝ (piCircuit η hη hd : Set (E × ℝ)))
    let r := piTopCount i η
    let b := if r ≤ 1 then 0 else 1
    let c := if b = 0 then 0 else k
    let d := if c = 0 then 0 else r
    toLex (h, toLex (b, toLex (c, d)))
  else toLex (piMultiplicity i η, toLex (0, toLex (0, 0)))

end HodgeAtoms
