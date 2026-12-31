module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.DFinsupp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback

/-!
Bases of the total cohomology made of homogeneous classes, on a variety and on the center.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum
namespace HodgeAtoms

/-- Bases of the pieces of a graded vector space give a basis of the direct sum. -/
theorem directSum_family_basis {M : ℕ → Type*} [∀ q, AddCommGroup (M q)] [∀ q, Module ℂ (M q)]
    {ι : ℕ → Type*} (b : ∀ q, Module.Basis (ι q) ℂ (M q)) :
    LinearIndependent ℂ (fun i : Σ q, ι q => DirectSum.of M i.1 (b i.1 i.2)) ∧
      Submodule.span ℂ (Set.range fun i : Σ q, ι q => DirectSum.of M i.1 (b i.1 i.2)) = ⊤ := by
  classical
  let B : Module.Basis (Σ q, ι q) ℂ (⨁ q, M q) := DFinsupp.basis b
  have hB : (fun i : Σ q, ι q => DirectSum.of M i.1 (b i.1 i.2)) = B := by
    funext ⟨q, i⟩
    refine B.repr.injective ?_
    rw [Module.Basis.repr_self]
    change (sigmaFinsuppLequivDFinsupp ℂ).symm (DFinsupp.mapRange.linearEquiv (fun q => (b q).repr)
      (DFinsupp.single q (b q i))) = _
    rw [LinearEquiv.symm_apply_eq]
    simp [DFinsupp.mapRange_single]
  rw [hB]
  exact ⟨B.linearIndependent, B.span_eq⟩

/-- The pull-backs to the center of the normal bundle data of the homogeneous classes of a basis
are a basis of its cohomology. -/
theorem center_family_basis (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) {ι : ℕ → Type}
    (b : ∀ q, Module.Basis (ι q) ℂ ((TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) q)) :
    let v (i : Σ q, ι q) : OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ :=
      DirectSum.of _ i.1 (b i.1 i.2)
    let toCenter : OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ →ₐ[ℂ]
        OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ :=
      ordinaryCohomologyPullback ℂ (Point.continuousMap
        (masterCenterNormalData X I r hr codimension).2.1.hom)
    LinearIndependent ℂ (fun i => toCenter (v i)) ∧
      Submodule.span ℂ (Set.range fun i => toCenter (v i)) = ⊤ := by
  intro v toCenter
  have h := masterCenterNormalData_pullback_apply X I r hr codimension
  have hinj : Function.Injective toCenter := fun x y hxy =>
    (h x).symm.trans (Eq.trans hxy (h y))
  have hsurj : Function.Surjective toCenter := fun y => ⟨y, h y⟩
  obtain ⟨h1, h2⟩ := directSum_family_basis b
  refine ⟨h1.map' toCenter.toLinearMap (LinearMap.ker_eq_bot.2 hinj), ?_⟩
  have h3 := congrArg (Submodule.map toCenter.toLinearMap) h2
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
    LinearMap.range_eq_top.2 hsurj] at h3
  exact h3

end HodgeAtoms
