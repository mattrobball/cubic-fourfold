module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.DFinsupp
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ordinary_cohomology_pullback_of
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.point_continuous_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_id

/-!
Bases of the total cohomology made of homogeneous classes, with their coordinates, on a variety and
on the center of a blowup.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- Bases of the pieces of a graded vector space give a basis of the direct sum, and a coordinate of
an element is that of its component. -/
theorem exists_directSum_basis {M : ℕ → Type*} [∀ q, AddCommGroup (M q)] [∀ q, Module ℂ (M q)]
    {ι : ℕ → Type*} (b : ∀ q, Module.Basis (ι q) ℂ (M q)) :
    ∃ B : Module.Basis (Σ q, ι q) ℂ (⨁ q, M q),
      (∀ i, B i = DirectSum.of M i.1 (b i.1 i.2)) ∧
        ∀ y i, B.repr y i = (b i.1).repr (y i.1) i.2 := by
  classical
  let B : Module.Basis (Σ q, ι q) ℂ (⨁ q, M q) := DFinsupp.basis b
  refine ⟨B, fun i => ?_, fun y i => rfl⟩
  obtain ⟨q, i⟩ := i
  refine B.repr.injective ?_
  rw [Module.Basis.repr_self]
  change _ = (sigmaFinsuppLequivDFinsupp ℂ).symm (DFinsupp.mapRange.linearEquiv
    (fun q => (b q).repr) (DFinsupp.single q (b q i)))
  symm
  rw [LinearEquiv.symm_apply_eq]
  simp [DFinsupp.mapRange_single]

private theorem point_continuousMap_id (Y : Over (Spec (CommRingCat.of ℂ))) :
    Point.continuousMap (𝟙 Y) = ContinuousMap.id (ComplexPoint Y) := by
  ext z
  exact Category.comp_id _

/-- The pull-backs to the center of the normal bundle data of the homogeneous classes of a basis
form a basis of its cohomology, and a coordinate of a class is that of its pull-back along the
inverse comparison. -/
theorem exists_center_basis (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) {ι : ℕ → Type}
    (b : ∀ q, Module.Basis (ι q) ℂ ((TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) q)) :
    ∃ B : Module.Basis (Σ q, ι q) ℂ
        (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ),
      (∀ i, B i = ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
        (DirectSum.of _ i.1 (b i.1 i.2))) ∧
      ∀ y i, B.repr y i = (b i.1).repr (ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv) y i.1) i.2 := by
  obtain ⟨B, hB, hrepr⟩ := exists_directSum_basis b
  generalize masterCenterNormalData X I r hr codimension = cn
  have h1 : ∀ x, ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
      (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) x) = x := by
    intro x
    rw [← ordinaryCohomologyPullback_comp, ← Point_continuousMap_comp, cn.2.1.inv_hom_id,
      point_continuousMap_id, ordinaryCohomologyPullback_id]
  have h2 : ∀ x, ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) x) = x := by
    intro x
    rw [← ordinaryCohomologyPullback_comp, ← Point_continuousMap_comp, cn.2.1.hom_inv_id,
      point_continuousMap_id, ordinaryCohomologyPullback_id]
  let e : OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ ≃ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ :=
    { (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)).toLinearMap with
      invFun := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
      left_inv := h1
      right_inv := h2 }
  refine ⟨B.map e, fun i => ?_, fun y i => ?_⟩
  · rw [Module.Basis.map_apply, hB]
    rfl
  · rw [Module.Basis.map_repr]
    exact hrepr _ i

end HodgeAtoms
