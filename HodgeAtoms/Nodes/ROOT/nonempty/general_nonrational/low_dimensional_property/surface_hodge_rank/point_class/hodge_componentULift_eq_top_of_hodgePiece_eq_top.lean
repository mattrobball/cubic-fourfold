module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.Algebra.Category.ModuleCat.Algebra
public section
open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff
namespace HodgeAtoms
/-- If the algebraic Hodge piece is the whole de Rham cohomology, then the matching smooth-form
Hodge component is the whole complex singular cohomology group. -/
@[blueprint "hodge_componentULift_eq_top_of_hodgePiece_eq_top"]
theorem hodgeComponentULift_eq_top_of_hodgePiece_eq_top
    (S : SmoothProjectiveComplexVariety)
    (d : ℕ) [SmoothOfRelativeDimension d S.over.hom]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint S.over)]
    [CompactSpace (ComplexPoint S.over)]
    (p q : ℕ)
    (hpq : AlgebraicGeometry.ComplexPoint.hodgePiece S.over (p : ℤ) (q : ℤ)
      ((p + q : ℕ) : ℤ) = ⊤) :
    HodgeAtoms.hodgeComponentULift (E := Fin d → ℂ) (ComplexPoint S.over) p q = ⊤ := by
  obtain ⟨Φ, hΦ⟩ := HodgeAtoms.hodgeComponent_hodgePiece_comparison S.over d
  have hΦpq :
      ((HodgeAtoms.deRhamClass (E := Fin d → ℂ) (ComplexPoint S.over)).2 p q).map
          (Φ (p + q)).toLinearMap =
        AlgebraicGeometry.ComplexPoint.hodgePiece S.over (p : ℤ) (q : ℤ)
          ((p + q : ℕ) : ℤ) := by
    simpa using hΦ p q
  have htopD :
      (HodgeAtoms.deRhamClass (E := Fin d → ℂ) (ComplexPoint S.over)).2 p q = ⊤ := by
    apply top_unique
    intro z hz
    have hz' : Φ (p + q) z ∈
        AlgebraicGeometry.ComplexPoint.hodgePiece S.over (p : ℤ) (q : ℤ)
          ((p + q : ℕ) : ℤ) := by
      rw [hpq]
      exact Submodule.mem_top
    rw [← hΦpq] at hz'
    obtain ⟨z', hz', heq⟩ := Submodule.mem_map.mp hz'
    have hzEq : z' = z := (Φ (p + q)).injective heq
    rw [← hzEq]
    exact hz'
  unfold HodgeAtoms.hodgeComponentULift
  let e := (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (p + q)).mapIso
    (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of (ComplexPoint S.over))).1
  rw [htopD]
  change Submodule.map (ModuleCat.Hom.hom e.inv) ⊤ = ⊤
  rw [Submodule.map_top]
  apply LinearMap.range_eq_top.2
  change Function.Surjective (ModuleCat.Hom.hom e.inv)
  intro y
  refine ⟨ModuleCat.Hom.hom e.hom y, ?_⟩
  change ModuleCat.Hom.hom (e.hom ≫ e.inv) y = y
  exact congrArg (fun f => (ModuleCat.Hom.hom f) y) e.hom_inv_id
end HodgeAtoms
