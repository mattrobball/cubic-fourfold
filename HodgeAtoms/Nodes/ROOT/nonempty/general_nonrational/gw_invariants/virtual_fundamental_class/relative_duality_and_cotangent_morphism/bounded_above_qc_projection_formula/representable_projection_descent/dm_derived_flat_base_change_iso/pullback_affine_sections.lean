module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import StacksFrontier.AlgebraicGeometry.RegularImmersion.BaseChange
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.AmbientChart

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to test the affine sections pushout condition on rectangles
covering the actual pullback. -/
theorem isPullback_of_affine_section_pushouts
    {S X Y P : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S} {a : P ⟶ X} {b : P ⟶ Y}
    (w : a ≫ f = b ≫ g)
    (charts : ∀ x : ↥(pullback f g), ∃ (U : S.Opens) (V : X.Opens) (W : Y.Opens)
      (hv : V ≤ f ⁻¹ᵁ U) (hw : W ≤ g ⁻¹ᵁ U),
      IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen W ∧
      x ∈ pullback.fst f g ⁻¹ᵁ V ⊓ pullback.snd f g ⁻¹ᵁ W ∧
      IsAffineOpen (a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ W) ∧
      IsPushout (f.appLE U V hv) (g.appLE U W hw)
        (a.appLE V (a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ W) inf_le_left)
        (b.appLE W (a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ W) inf_le_right)) :
    IsPullback a b f g := by
  let l := pullback.lift a b w
  have h₁ : l ≫ pullback.fst f g = a := pullback.lift_fst _ _ _
  have h₂ : l ≫ pullback.snd f g = b := pullback.lift_snd _ _ _
  have : IsIso l := by
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
      (P := MorphismProperty.isomorphisms Scheme) (f := l)
    intro x
    obtain ⟨U, V, W, hv, hw, hU, hV, hW, hx, ha, hpush⟩ := charts x
    let Q := pullback.fst f g ⁻¹ᵁ V ⊓ pullback.snd f g ⁻¹ᵁ W
    refine ⟨Q, hx, ?_⟩
    have : IsAffine Q.toScheme :=
      Stacks.AlgebraicGeometry.isAffineOpen_inf_preimage_of_isPullback
        (IsPullback.of_hasPullback f g) hU hV hW hv hw
    have eq : l ⁻¹ᵁ Q = a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ W := by
      unfold Q
      rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h₁, h₂]
    have hQ := Stacks.AlgebraicGeometry.isPushout_appLE_of_isPullback_affineOpens
      (IsPullback.of_hasPullback f g) hU hV hW hv hw (Q := Q) rfl
    have h' : IsPushout (f.appLE U V hv) (g.appLE U W hw)
        (a.appLE V (l ⁻¹ᵁ Q) (eq.le.trans inf_le_left))
        (b.appLE W (l ⁻¹ᵁ Q) (eq.le.trans inf_le_right)) := by
      suffices ∀ (R : P.Opens) (eR : R = a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ W),
          IsPushout (f.appLE U V hv) (g.appLE U W hw)
            (a.appLE V R (eR.le.trans inf_le_left))
            (b.appLE W R (eR.le.trans inf_le_right)) from this _ eq
      rintro _ rfl
      exact hpush
    have e : l.app Q = (hQ.isoIsPushout _ _ h').hom := by
      rw [← Scheme.Hom.appLE_eq_app]
      apply hQ.hom_ext
      · rw [hQ.inl_isoIsPushout_hom, Scheme.Hom.appLE_comp_appLE]
        simp only [h₁]
      · rw [hQ.inr_isoIsPushout_hom, Scheme.Hom.appLE_comp_appLE]
        simp only [h₂]
    have : IsIso (l.app Q) := e.symm ▸ inferInstanceAs (IsIso (hQ.isoIsPushout _ _ h').hom)
    apply (HasAffineProperty.iff_of_isAffine
      (P := MorphismProperty.isomorphisms Scheme) (f := l ∣_ Q)).mpr
    refine ⟨show IsAffineOpen (l ⁻¹ᵁ Q) from eq.symm ▸ ha, ?_⟩
    rw [Stacks.Chow.morphismRestrict_appTop']
    infer_instance
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso l) h₁ h₂

end HodgeAtoms.SchemeEtaleZariski
