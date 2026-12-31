module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.integral_etale
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Restrict an ambient comparison to an integral affine neighbourhood, retaining a given
field point on the centre over its original field. -/
theorem coneSpecialization_markedOpen {S R L : Type} [CommRing S] [CommRing R] [Field L]
    (K : Ideal S) (U : Ideal R) (g : R →+* S) (z : S →+* L) (hz : K ≤ RingHom.ker z)
    {B : Scheme.{0}} [Stacks.AlgebraicGeometry.IsNormal B] [IsLocallyNoetherian B]
    (b : Spec (.of R) ⟶ B) (d : ℕ) [SmoothOfRelativeDimension d b]
    [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom g) ≫ b)]
    (q : Spec (.of (S ⧸ K)) ⟶ Spec (.of (R ⧸ U))) [Etale q]
    (sq : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K))) q
        (Spec.map (CommRingCat.ofHom g)) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk U)))) :
    ∃ (T : CommRingCat.{0}) (_ : IsDomain T) (p : S →+* T) (y : T →+* L),
      y.comp p = z ∧ IsOpenImmersion (Spec.map (CommRingCat.ofHom p)) ∧
      Etale (Spec.map (CommRingCat.ofHom (p.comp g))) := by
  let w := Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift K z hz))
  let x := Classical.arbitrary (Spec (CommRingCat.of L))
  obtain ⟨V, hv, av, iv, ev⟩ := coneSpecialization_integralEtale _ _ _ q b d sq (w x)
  let a := Spec.map (CommRingCat.ofHom z)
  have ha : Set.range a ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t x]
    have h : a = w ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) := by
      unfold w
      rw [← Spec.map_comp]
      rfl
    rw [h, Scheme.Hom.comp_apply]
    exact hv
  have : IsAffine (V : Scheme) := av
  let T := Γ((V : Scheme), ⊤)
  let v := (V : Scheme).isoSpec
  let p := Spec.preimage (v.inv ≫ V.ι)
  let y := Spec.preimage (IsOpenImmersion.lift V.ι a ha ≫ v.hom)
  refine ⟨T, inferInstance, p.hom, y.hom, ?_, ?_, ?_⟩
  · have h : p ≫ y = CommRingCat.ofHom z := by
      apply Spec.map_injective
      unfold p y
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc,
        Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
    exact congrArg CommRingCat.Hom.hom h
  · change IsOpenImmersion (Spec.map p)
    unfold p
    rw [Spec.map_preimage]
    infer_instance
  · change Etale (Spec.map (CommRingCat.ofHom g ≫ p))
    unfold p
    rw [Spec.map_comp, Spec.map_preimage, Category.assoc]
    infer_instance

end HodgeAtoms.Stack
