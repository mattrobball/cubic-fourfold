module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Scheme

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Transport of invariant global sections along an isomorphism to the spectrum of the
equalizer subring of the source and target pullbacks. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_invariant_sections_affine_coequalizer_sections"]
theorem wellNighAffine_coarseInduced_etale_invariantSections_affineCoequalizer_sections
    {X R U : Scheme.{u}} [IsAffine X]
    (s t : R ⟶ X) (q : X ⟶ U)
    (d : U ⟶ Spec (.of ↥(s.appTop.hom.eqLocus t.appTop.hom))) (hd : IsIso d)
    (hqd : q ≫ d = X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (Subring.subtype (s.appTop.hom.eqLocus t.appTop.hom)))) :
    Function.Injective q.appTop.hom ∧
    (∀ x : ↥(Γ(X, ⊤)), s.appTop.hom x = t.appTop.hom x →
      ∃ a : ↥(Γ(U, ⊤)), q.appTop.hom a = x) ∧
    (∀ a : ↥(Γ(U, ⊤)), s.appTop.hom (q.appTop.hom a) = t.appTop.hom (q.appTop.hom a)) := by
  classical
  let q0 : X ⟶ Spec (.of ↥(s.appTop.hom.eqLocus t.appTop.hom)) :=
    X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (Subring.subtype (s.appTop.hom.eqLocus t.appTop.hom)))
  have hq : q = q0 ≫ inv d := by
    show q = (X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (Subring.subtype (s.appTop.hom.eqLocus t.appTop.hom)))) ≫ inv d
    rw [← hqd, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hd'bij : Function.Bijective (inv d).appTop.hom :=
    have : IsIso (inv d).appTop := by
      change IsIso (Scheme.Γ.map (inv d).op)
      infer_instance
    ConcreteCategory.bijective_of_isIso (inv d).appTop
  let j : CommRingCat.of ↥(s.appTop.hom.eqLocus t.appTop.hom) ⟶ Γ(X, ⊤) :=
    CommRingCat.ofHom (Subring.subtype (s.appTop.hom.eqLocus t.appTop.hom))
  have hq0top : q0.appTop = (Scheme.ΓSpecIso _).hom ≫ j := by
    have h : q0 = X.toSpecΓ ≫ Spec.map j := rfl
    rw [h, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
    exact Scheme.ΓSpecIso_naturality j
  have hqtop : ∀ a, q.appTop.hom a =
      j.hom ((Scheme.ΓSpecIso _).hom.hom ((inv d).appTop.hom a)) := by
    intro a
    rw [hq, Scheme.Hom.comp_appTop, hq0top]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rw [hqtop, hqtop] at hab
    have h1 := Subtype.val_injective hab
    exact hd'bij.1
      ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1 h1)
  · intro c hc
    obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of
      ↥(s.appTop.hom.eqLocus t.appTop.hom))).hom).2 ⟨c, RingHom.mem_eqLocus.mpr hc⟩
    obtain ⟨a, ha⟩ := hd'bij.2 y
    refine ⟨a, ?_⟩
    rw [hqtop, ha]
    exact congrArg Subtype.val hy
  · intro a
    rw [hqtop a]
    exact RingHom.mem_eqLocus.mp
      ((Scheme.ΓSpecIso _).hom.hom ((inv d).appTop.hom a)).2

end HodgeAtoms.Stack
