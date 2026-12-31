module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_chart_law
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import StacksFrontier.AlgebraicGeometry.ConormalSequenceRight.ConormalStalk

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "IT" j:arg => (Scheme.IdealSheafData.ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩)

open scoped TensorProduct

/-- Scalar extension along a surjection computes the conormal module
in any linear presentation of the ideal. -/
theorem regularSpecialization_tensorConormal {P R M : Type} [CommRing P] [CommRing R]
    [Algebra P R] [AddCommGroup M] [Module P M]
    (h : Function.Surjective (algebraMap P R)) (I : Ideal P)
    (hi : I = RingHom.ker (algebraMap P R)) (f : I ≃ₗ[P] M) :
    ∃ g : I.Cotangent ≃ₗ[P] (R ⊗[P] M), ∀ x : I, g (I.toCotangent x) = 1 ⊗ₜ[P] f x := by
  subst I
  let e := Stacks.ConormalSequenceRight.tensorKerEquivCotangent h
  refine ⟨e.symm.trans (TensorProduct.congr (LinearEquiv.refl P R) f), fun x => ?_⟩
  have ht : e.symm ((RingHom.ker (algebraMap P R)).toCotangent x) = 1 ⊗ₜ[P] x :=
    e.symm_apply_eq.mpr (Stacks.ConormalSequenceRight.tensorKerEquivCotangent_tmul_one h x).symm
  rw [LinearEquiv.trans_apply, ht, TensorProduct.congr_tmul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical affine conormal comparison, with its normalization on ideal sections. -/
theorem regularSpecialization_conormalSections {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q)
    [IsClosedImmersion j] :
    let I := IT j
    ∃ e : I.Cotangent ≃+ Γ(j.conormal.obj, ⊤),
      (∀ (r : Γ(Q, ⊤)) (x : I.Cotangent), let s : Γ(Z, ⊤) := j.appTop r
        e (r • x) = s • e x) ∧
      ∀ x : I, e (I.toCotangent x) =
        Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
          (j.pullbackSections j.ker.sheaf ⊤ (j.ker.sectionMk x
            ((Scheme.IdealSheafData.sections_eq_ideal j.ker ⟨⊤, isAffineOpen_top Q⟩).ge x.property))) := by
  intro I
  let alg : Algebra Γ(Q, ⊤) Γ(Z, ⊤) := (j.app ⊤).hom.toAlgebra
  let f : I ≃ₗ[Γ(Q, ⊤)] Γ(j.ker.sheaf, ⊤) :=
    (LinearEquiv.ofEq _ _ (j.ker.sections_eq_ideal ⟨⊤, isAffineOpen_top Q⟩).symm).trans
      (j.ker.sheafSectionsEquiv ⊤).symm
  have hs : Function.Surjective (algebraMap Γ(Q, ⊤) Γ(Z, ⊤)) :=
    j.app_surjective ⊤ (isAffineOpen_top Q)
  obtain ⟨g, hg⟩ := regularSpecialization_tensorConormal hs I j.ker_appTop_eq_ideal_ker.symm f
  have hv : IsAffineOpen (j ⁻¹ᵁ ⊤) := (isAffineOpen_top Q).preimage j
  let l := j.pullbackSectionsEquiv j.ker.sheaf (isAffineOpen_top Q) hv
  let m : Γ((Scheme.Modules.pullback j).obj j.ker.sheaf, ⊤) ≃+ Γ(j.conormal.obj, ⊤) :=
    { toFun := Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
      invFun := Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.hom ⊤
      left_inv := fun x => by
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id]; rfl
      right_inv := fun x => by
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id]; rfl
      map_add' := fun x y => map_add _ x y }
  refine ⟨(g.toAddEquiv.trans l.toAddEquiv).trans m, ?_, ?_⟩
  · intro r x
    let s : Γ(Z, ⊤) := j.appTop r
    change m (l (g (r • x))) = s • m (l (g x))
    rw [map_smul, ← IsScalarTower.algebraMap_smul Γ(Z, ⊤) r (g x)]
    exact (congrArg m (l.map_smul s (g x))).trans
      (Scheme.Modules.Hom.app_smul (U := ⊤) j.conormalObjIsoPullbackKer.inv s (l (g x)))
  · intro x
    change m (l (g (I.toCotangent x))) = _
    rw [hg]
    refine (congrArg m (j.pullbackSectionsEquiv_one_tmul j.ker.sheaf (isAffineOpen_top Q) hv (f x))).trans ?_
    apply congrArg m
    apply congrArg (j.pullbackSections j.ker.sheaf ⊤)
    dsimp only [f, LinearEquiv.trans_apply]
    rw [Scheme.IdealSheafData.sheafSectionsEquiv_symm_apply]
    rfl

end HodgeAtoms.Stack
