module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.affine_factor
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public section
open CategoryTheory AlgebraicGeometry Opposite
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A test factors through an affine quotient if it does so on the
affine members of a covering sieve for the fppf topology. -/
theorem coneSpecialization_fppfFactor {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) {T : Scheme.{0}} (y : T ⟶ Spec (.of A))
    (S : Sieve T) (hS : S ∈ Scheme.fppfTopology T)
    (h : ∀ ⦃U : Scheme.{0}⦄ (g : U ⟶ T), S g → IsAffine U →
      ∃ z : U ⟶ Spec (.of B), z ≫ Spec.map (CommRingCat.ofHom f) = g ≫ y) :
    ∃ z : T ⟶ Spec (.of B), z ≫ Spec.map (CommRingCat.ofHom f) = y := by
  let u := ((Scheme.ΓSpecIso (.of A)).inv ≫ y.appTop).hom
  have hk : RingHom.ker f ≤ RingHom.ker u := by
    intro x hx
    apply RingHom.mem_ker.mpr
    apply regularSpecialization_affineSections S hS
    intro U g hg ha
    obtain ⟨z,hz⟩ := h g hg ha
    have e : (Scheme.ΓSpecIso (.of A)).inv ≫ y.appTop ≫ g.appTop =
        CommRingCat.ofHom f ≫ (Scheme.ΓSpecIso (.of B)).inv ≫ z.appTop := by
      rw [← Scheme.Hom.comp_appTop, ← hz, Scheme.Hom.comp_appTop,
        ← Scheme.ΓSpecIso_inv_naturality_assoc]
    rw [map_zero]
    refine (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) x).trans ?_
    change z.appTop ((Scheme.ΓSpecIso (.of B)).inv (f x)) = 0
    rw [RingHom.mem_ker.mp hx, map_zero, map_zero]
  let b := f.liftOfSurjective hf ⟨u, hk⟩
  have hy : (ΓSpec.adjunction.homEquiv T (op (.of A))).symm y =
      (CommRingCat.ofHom u).op := by
    let v := (ΓSpec.adjunction.homEquiv T (op (.of A))).symm y
    have e := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv v.unop
    rw [Quiver.Hom.op_unop, show ΓSpec.adjunction.homEquiv T (op (.of A)) v = y from
      Equiv.apply_symm_apply _ _] at e
    exact congrArg Quiver.Hom.op e.symm
  refine ⟨ΓSpec.adjunction.homEquiv T (op (.of B)) (CommRingCat.ofHom b).op, ?_⟩
  apply (ΓSpec.adjunction.homEquiv T (op (.of A))).symm.injective
  rw [hy]
  refine (ΓSpec.adjunction.homEquiv_naturality_right_symm
    (ΓSpec.adjunction.homEquiv T (op (.of B)) (CommRingCat.ofHom b).op)
      (CommRingCat.ofHom f).op).trans ?_
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun a : A →+* Γ(T, ⊤) => (CommRingCat.ofHom a).op)
    (f.liftOfSurjective_comp hf ⟨u, hk⟩)
end HodgeAtoms.Stack
