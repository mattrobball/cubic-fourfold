module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».concept.poincare_dual.cap_coefficient_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism
public import HodgeAtoms.Nodes.def.concept.poincare_dual.child2
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
public import Other.AlgebraicTopology.Singular.Cap.Naturality
public import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import TauCeti.Algebra.Category.ModuleCat.Algebra

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicTopology.Singular

-- As in `poincareCapIsomorphism`: the monoidal-linear structure the cap product needs is stated
-- for this `ℤ`-linear structure on `ModuleCat ℤ`.
attribute [local instance high] ModuleCat.instLinear

namespace HodgeAtoms

/-- For a compact Hausdorff topological manifold `M` of dimension `p + q` with a homological
orientation `o` and a commutative ring `R`, the standard cap product with the `R`-coefficient
fundamental class is a bijection `H^p(M; R) → H_q(M; R)`. -/
@[blueprint "def.concept.poincare_dual.cap_bijective"]
theorem standardCap_coefficientFundamentalClass_bijective
    (R : Type) [CommRing R] (p q : ℕ) (M : Type) [TopologicalSpace M]
    [T2Space M] [ChartedSpace (Fin (p + q) → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin (p + q) → ℝ) (p + q)) :
    Function.Bijective fun α : Cohomology R (TopCat.of M) p =>
      standardCapCohomologyLinear R (TopCat.of M) p q α
        (coefficientFundamentalClass R (p + q) M o) := by
  obtain ⟨A, B, hAB⟩ := capCoefficientComparison R (TopCat.of M) p q
  have hPD := poincareCapIsomorphism o (Module.finrank_fin_fun ℝ) R p q rfl
  have hcomp : (B ∘ fun α : Cohomology R (TopCat.of M) p =>
      standardCapCohomologyLinear R (TopCat.of M) p q α
        (coefficientFundamentalClass R (p + q) M o)) =
      (fun β => ((TopCat.of M).singularCap ℤ (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
        ((ModuleCat.of ℤ R ◁ (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom) ≫
          (ρ_ (ModuleCat.of ℤ R)).hom) p q (p + q) rfl β).hom
        (o.fundamentalClass (Module.finrank_fin_fun ℝ))) ∘ A := by
    funext α
    rw [coefficientFundamentalClass_value R (p + q) M o]
    exact hAB α _
  have hright : Function.Bijective (B ∘ fun α : Cohomology R (TopCat.of M) p =>
      standardCapCohomologyLinear R (TopCat.of M) p q α
        (coefficientFundamentalClass R (p + q) M o)) := by
    rw [hcomp]
    exact hPD.comp A.bijective
  exact (Function.Bijective.of_comp_iff' B.bijective _).1 hright

end HodgeAtoms
