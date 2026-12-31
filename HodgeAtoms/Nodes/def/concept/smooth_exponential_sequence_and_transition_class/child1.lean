module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- For a smooth real manifold `M`, the canonical inclusion of the constant sheaf of integers `ℤ_M`
into the sheaf of smooth complex-valued functions `A_M` on `M`, induced by the constant-sheaf
adjunction on `(⊤_ (Opens (TopCat.of M)))` from the additive homomorphism
`k ↦ ContMDiffMap.const (k : ℂ)` sending each integer `k` to the constant smooth complex-valued
function `k`. -/
@[blueprint "def.concept.smooth_exponential_sequence_and_transition_class.child1"]
noncomputable def smoothIntegerInclusion
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M] :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat).obj
      (AddCommGrpCat.of ℤ) ⟶
    smoothSheafAddCommGroup (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ :=
  let hT : Limits.IsTerminal (⊤_ (Opens (TopCat.of M))) := Limits.terminalIsTerminal
  let adj := constantSheafAdj (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat hT
  (adj.homEquiv (AddCommGrpCat.of ℤ)
    (smoothSheafAddCommGroup (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)).symm
    (AddCommGrpCat.ofHom
      { toFun := fun k => Additive.ofMul (ContMDiffMap.const (k : ℂ))
        map_zero' := ContMDiffMap.ext fun _ => by
          change ((0 : ℤ) : ℂ) = 0
          exact Int.cast_zero
        map_add' := fun a b => ContMDiffMap.ext fun _ => by
          change ((a + b : ℤ) : ℂ) = (a : ℂ) + (b : ℂ)
          exact Int.cast_add a b })

end HodgeAtoms
