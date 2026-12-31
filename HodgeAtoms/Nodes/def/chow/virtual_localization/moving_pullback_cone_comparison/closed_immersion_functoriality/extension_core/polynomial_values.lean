module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_point
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_points
public section
open Opposite CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A polynomial point lies on the cone exactly when a geometric normal
cone point supplies its coordinates, over the same base map. -/
theorem coneSpecialization_polynomialValues {R G σ : Type} [CommRing R] [CommRing G]
    {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q) [IsClosedImmersion j]
    (k : Γ(Q, ⊤) ≃+* R) (I : Ideal R)
    (hk : (j.ker.ideal ⟨⊤, isAffineOpen_top Q⟩).map k.toRingHom = I)
    (α : σ → R) (ha : ∀ i, α i ∈ I)
    (π : I.extendedReesAlgebra →+* G) (sur : Function.Surjective π)
    (ker : RingHom.ker π = Ideal.span {tInv I})
    (f : MvPolynomial σ (R ⧸ I) →+* G)
    (fc : ∀ a, f (MvPolynomial.C (Ideal.Quotient.mk I a)) = π (algebraMap R _ a))
    (fx : ∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z)
    (T : Over Z) (y : T.left ⟶ Spec (.of (MvPolynomial σ (R ⧸ I)))) :
    let J := j.ker.ideal ⟨⊤, isAffineOpen_top Q⟩
    let u := ((Scheme.ΓSpecIso (.of (MvPolynomial σ (R ⧸ I)))).inv ≫ y.appTop).hom
    ∀ (h : ∀ a, (T.hom ≫ j).appTop a = u (MvPolynomial.C (Ideal.Quotient.mk I (k a))))
      (m : σ → ↥(J ^ 1)) (_ : ∀ i, k (m i) = α i),
      (∃ b : T.left ⟶ Spec (.of G), b ≫ Spec.map (CommRingCat.ofHom f) = y) ↔
      ∃ z : T ⟶ Over.mk j.normalConeToBase, ∀ i,
        normalConeSectionValue j T z (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
          (j.pullbackSections j.ker.sheaf ⊤ (j.ker.sectionMk (m i).val
            ((Scheme.IdealSheafData.sections_eq_ideal j.ker ⟨⊤, isAffineOpen_top Q⟩).ge
              ((pow_one J).le (m i).property))))) = u (MvPolynomial.X i) := by
  intro J u h m hm
  let P := MvPolynomial σ (R ⧸ I)
  have hy : (ΓSpec.adjunction.homEquiv T.left (op (.of P))).symm y =
      (CommRingCat.ofHom u).op := by
    let v := (ΓSpec.adjunction.homEquiv T.left (op (.of P))).symm y
    have e := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv v.unop
    rw [Quiver.Hom.op_unop, show ΓSpec.adjunction.homEquiv T.left (op (.of P)) v = y from
      Equiv.apply_symm_apply _ _] at e
    exact congrArg Quiver.Hom.op e.symm
  refine Iff.trans (b := ∃ b : G →+* Γ(T.left, ⊤), b.comp f = u) ?_
    ((coneSpecialization_polynomialPoint I α ha π sur ker f fc fx u).trans ?_)
  · constructor
    · rintro ⟨z, hz⟩
      rw [← hz] at hy
      exact ⟨((ΓSpec.adjunction.homEquiv T.left (op (.of G))).symm z).unop.hom,
        congrArg (fun a => a.unop.hom) ((ΓSpec.adjunction.homEquiv_naturality_right_symm z
          (CommRingCat.ofHom f).op).symm.trans hy)⟩
    · rintro ⟨b, hb⟩
      refine ⟨ΓSpec.adjunction.homEquiv T.left (op (.of G)) (CommRingCat.ofHom b).op, ?_⟩
      apply (ΓSpec.adjunction.homEquiv T.left (op (.of P))).symm.injective
      rw [hy]
      refine (ΓSpec.adjunction.homEquiv_naturality_right_symm
        (ΓSpec.adjunction.homEquiv T.left (op (.of G)) (CommRingCat.ofHom b).op)
          (CommRingCat.ofHom f).op).trans ?_
      rw [Equiv.symm_apply_apply]
      exact congrArg (fun a : P →+* Γ(T.left, ⊤) => (CommRingCat.ofHom a).op) hb
  · have h₁ : J ≤ I.comap k.toRingHom := Ideal.map_le_iff_le_comap.mp hk.le
    have h₂ : I ≤ J.comap k.symm.toRingHom := by
      rw [← hk]
      intro x hx
      obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective k.toRingHom k.surjective).mp hx
      change k.symm (k r) ∈ J
      rwa [k.symm_apply_apply]
    constructor
    · rintro ⟨ρ, hc, hx⟩
      let v := ρ.comp (Ideal.AssociatedGraded.map k.toRingHom h₁)
      obtain ⟨z,hz⟩ := (regularSpecialization_gradedPoints j T
        (fun x => v (Ideal.AssociatedGraded.mk J 1 x))).mpr ⟨v, fun a => by
          rw [RingHom.comp_apply, Ideal.AssociatedGraded.map_algebraMap, hc, h]; rfl,
          fun _ => rfl⟩
      refine ⟨z, fun i => (hz (m i)).trans ?_⟩
      rw [RingHom.comp_apply, Ideal.AssociatedGraded.map_mk, ← hx]
      exact congrArg (fun x => ρ (Ideal.AssociatedGraded.mk I 1 x)) (Subtype.ext (hm i))
    · rintro ⟨z,hz⟩
      obtain ⟨ρ,hc,hx⟩ := (regularSpecialization_gradedPoints j T (fun x =>
        normalConeSectionValue j T z (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
          (j.pullbackSections j.ker.sheaf ⊤ (j.ker.sectionMk x.val
            ((Scheme.IdealSheafData.sections_eq_ideal j.ker ⟨⊤, isAffineOpen_top Q⟩).ge
              ((pow_one J).le x.property))))))).mp ⟨z, fun _ => rfl⟩
      refine ⟨ρ.comp (Ideal.AssociatedGraded.map k.symm.toRingHom h₂), ?_, ?_⟩
      · intro a
        rw [RingHom.comp_apply, Ideal.AssociatedGraded.map_algebraMap, hc, h,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, k.apply_symm_apply]
      · intro i
        rw [RingHom.comp_apply, Ideal.AssociatedGraded.map_mk]
        refine Eq.trans ?_ ((hx (m i)).trans (hz i))
        exact congrArg (fun x => ρ (Ideal.AssociatedGraded.mk J 1 x))
          (Subtype.ext (k.symm_apply_eq.mpr (hm i).symm))
end HodgeAtoms.Stack
