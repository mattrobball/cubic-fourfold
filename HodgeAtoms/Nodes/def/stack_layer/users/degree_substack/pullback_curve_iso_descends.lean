module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An isomorphism between the pullbacks of two finitely presented schemes to a cofiltered
limit of qcqs schemes with affine transition maps descends to a common stage. -/
@[blueprint "pullback_curve_iso_descends"]
theorem pullback_curve_iso_descends {I : Type u} [Category.{u} I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    {c : Cone D} (hc : IsLimit c) (i : I)
    {X₀ X₁ T₀ T₁ : Scheme.{u}} (g₀ : X₀ ⟶ T₀) (g₁ : X₁ ⟶ T₁)
    [LocallyOfFinitePresentation g₀] [QuasiCompact g₀] [QuasiSeparated g₀]
    [LocallyOfFinitePresentation g₁] [QuasiCompact g₁] [QuasiSeparated g₁]
    (h₀ : D.obj i ⟶ T₀) (h₁ : D.obj i ⟶ T₁)
    (e : pullback g₀ (c.π.app i ≫ h₀) ≅ pullback g₁ (c.π.app i ≫ h₁))
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) :
    ∃ (j : I) (t : j ⟶ i)
      (b : pullback g₀ (D.map t ≫ h₀) ≅ pullback g₁ (D.map t ≫ h₁)),
      b.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      pullback.map g₀ (c.π.app i ≫ h₀) g₀ (D.map t ≫ h₀)
        (𝟙 _) (c.π.app j) (𝟙 _) (by simp) (by simpa only [Category.comp_id] using (c.w_assoc t h₀).symm) ≫
          b.hom ≫ pullback.fst _ _ = e.hom ≫ pullback.fst _ _ := by
  let P₀ := pullback g₀ h₀
  let P₁ := pullback g₁ h₁
  let p₀ := pullback.snd g₀ h₀
  let p₁ := pullback.snd g₁ h₁
  have hP₀ : p₀ ≫ h₀ = pullback.fst g₀ h₀ ≫ g₀ := by
    dsimp [p₀]
    exact pullback.condition.symm
  have hP₁ : p₁ ≫ h₁ = pullback.fst g₁ h₁ ≫ g₁ := by
    dsimp [p₁]
    exact pullback.condition.symm
  let β₀ : pullback (c.π.app i) p₀ ≅ pullback g₀ (c.π.app i ≫ h₀) :=
    (pullbackSymmetry (c.π.app i) p₀).trans
      (pullbackLeftPullbackSndIso g₀ h₀ (c.π.app i))
  let β₁ : pullback (c.π.app i) p₁ ≅ pullback g₁ (c.π.app i ≫ h₁) :=
    (pullbackSymmetry (c.π.app i) p₁).trans
      (pullbackLeftPullbackSndIso g₁ h₁ (c.π.app i))
  have hβ₀ : β₀.hom ≫ pullback.snd g₀ (c.π.app i ≫ h₀) =
      pullback.fst (c.π.app i) p₀ := by
    change (pullbackSymmetry (c.π.app i) p₀).hom ≫
      ((pullbackLeftPullbackSndIso g₀ h₀ (c.π.app i)).hom ≫
        pullback.snd g₀ (c.π.app i ≫ h₀)) = _
    rw [pullbackLeftPullbackSndIso_hom_snd]
    exact pullbackSymmetry_hom_comp_snd _ _
  have hβ₁ : β₁.hom ≫ pullback.snd g₁ (c.π.app i ≫ h₁) =
      pullback.fst (c.π.app i) p₁ := by
    change (pullbackSymmetry (c.π.app i) p₁).hom ≫
      ((pullbackLeftPullbackSndIso g₁ h₁ (c.π.app i)).hom ≫
        pullback.snd g₁ (c.π.app i ≫ h₁)) = _
    rw [pullbackLeftPullbackSndIso_hom_snd]
    exact pullbackSymmetry_hom_comp_snd _ _
  let a := β₀.hom ≫ e.hom ≫ β₁.inv
  have ha : a ≫ pullback.fst (c.π.app i) p₁ = pullback.fst (c.π.app i) p₀ := by
    dsimp [a]
    have hβ₁_inv : β₁.inv ≫ pullback.fst (c.π.app i) p₁ =
        pullback.snd g₁ (c.π.app i ≫ h₁) := by
      calc
        β₁.inv ≫ pullback.fst (c.π.app i) p₁ =
            β₁.inv ≫ (β₁.hom ≫ pullback.snd g₁ (c.π.app i ≫ h₁)) := by rw [hβ₁]
        _ = pullback.snd g₁ (c.π.app i ≫ h₁) := by simp [Category.assoc]
    calc
      β₀.hom ≫ e.hom ≫ β₁.inv ≫ pullback.fst (c.π.app i) p₁ =
          β₀.hom ≫ e.hom ≫ (β₁.inv ≫ pullback.fst (c.π.app i) p₁) := by simp [Category.assoc]
      _ = β₀.hom ≫ e.hom ≫ pullback.snd g₁ (c.π.app i ≫ h₁) := by rw [hβ₁_inv]
      _ = β₀.hom ≫ pullback.snd g₀ (c.π.app i ≫ h₀) := by rw [he]
      _ = pullback.fst (c.π.app i) p₀ := hβ₀
  obtain ⟨j, t, b, hb, hbe⟩ := hc.exists_pullbackMap_comp_eq a ha
  let pⱼ := pullback.fst (D.map t) p₀
  let qⱼ := pullback.fst (D.map t) p₁
  have hb_lfp : LocallyOfFinitePresentation b := by
    have hcomp : LocallyOfFinitePresentation (b ≫ qⱼ) := by
      rw [hb]
      infer_instance
    exact locallyOfFinitePresentation_of_comp b qⱼ
  let m₀ := pullback.map (c.π.app i) p₀ (D.map t) p₀ (c.π.app j) (𝟙 _) (𝟙 _)
    (by simp) (by simp [Category.assoc, c.w t])
  let m₁ := pullback.map (c.π.app i) p₁ (D.map t) p₁ (c.π.app j) (𝟙 _) (𝟙 _)
    (by simp) (by simp [Category.assoc, c.w t])
  let κ₀hom : pullback (c.π.app i) p₀ ⟶ pullback (c.π.app j) pⱼ :=
    pullback.lift (pullback.fst (c.π.app i) p₀) m₀ (by simp [m₀, pⱼ])
  let κ₀inv := pullback.map (c.π.app j) pⱼ (c.π.app i) p₀ (𝟙 _) (pullback.snd (D.map t) p₀) (D.map t)
    (by simp [Category.assoc, c.w t]) (by simp [pⱼ, ← pullback.condition])
  let κ₀ : pullback (c.π.app i) p₀ ≅ pullback (c.π.app j) pⱼ :=
    { hom := κ₀hom
      inv := κ₀inv
      hom_inv_id := by
        apply pullback.hom_ext
        · simp [κ₀hom, κ₀inv, m₀]
        · simp [κ₀hom, κ₀inv, m₀]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp [κ₀hom, κ₀inv, m₀]
        · apply pullback.hom_ext
          · simp [κ₀hom, κ₀inv, m₀, pⱼ, Category.assoc, pullback.condition]
          · simp [κ₀hom, κ₀inv, m₀] }
  let κ₁hom : pullback (c.π.app i) p₁ ⟶ pullback (c.π.app j) qⱼ :=
    pullback.lift (pullback.fst (c.π.app i) p₁) m₁ (by simp [m₁, qⱼ])
  let κ₁inv := pullback.map (c.π.app j) qⱼ (c.π.app i) p₁ (𝟙 _) (pullback.snd (D.map t) p₁) (D.map t)
    (by simp [Category.assoc, c.w t]) (by simp [qⱼ, ← pullback.condition])
  let κ₁ : pullback (c.π.app i) p₁ ≅ pullback (c.π.app j) qⱼ :=
    { hom := κ₁hom
      inv := κ₁inv
      hom_inv_id := by
        apply pullback.hom_ext
        · simp [κ₁hom, κ₁inv, m₁]
        · simp [κ₁hom, κ₁inv, m₁]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp [κ₁hom, κ₁inv, m₁]
        · apply pullback.hom_ext
          · simp [κ₁hom, κ₁inv, m₁, qⱼ, Category.assoc, pullback.condition]
          · simp [κ₁hom, κ₁inv, m₁] }
  let bL := pullback.map (c.π.app j) pⱼ (c.π.app j) qⱼ (𝟙 _) b (𝟙 _) (by simp) (by simpa using hb.symm)
  have hcomm : κ₀.hom ≫ bL = a ≫ κ₁.hom := by
    apply pullback.hom_ext
    · calc
        κ₀.hom ≫ bL ≫ pullback.fst (c.π.app j) qⱼ =
            κ₀.hom ≫ pullback.fst (c.π.app j) pⱼ := by simp [bL, Category.assoc]
        _ = pullback.fst (c.π.app i) p₀ := by simp [κ₀, κ₀hom]
        _ = a ≫ pullback.fst (c.π.app i) p₁ := ha.symm
        _ = a ≫ κ₁.hom ≫ pullback.fst (c.π.app j) qⱼ := by simp [κ₁, κ₁hom]
    · have hκ₀snd : κ₀.hom ≫ pullback.snd (c.π.app j) pⱼ = m₀ := by
        simp [κ₀, κ₀hom]
      have hκ₁snd : κ₁.hom ≫ pullback.snd (c.π.app j) qⱼ = m₁ := by
        simp [κ₁, κ₁hom]
      calc
        κ₀.hom ≫ bL ≫ pullback.snd (c.π.app j) qⱼ =
            κ₀.hom ≫ (pullback.snd (c.π.app j) pⱼ ≫ b) := by simp [bL]
        _ = (κ₀.hom ≫ pullback.snd (c.π.app j) pⱼ) ≫ b := by simp [Category.assoc]
        _ = m₀ ≫ b := by rw [hκ₀snd]
        _ = a ≫ m₁ := hbe
        _ = a ≫ κ₁.hom ≫ pullback.snd (c.π.app j) qⱼ := by rw [← hκ₁snd]
  have ha_iso : IsIso a := by
    dsimp [a]
    infer_instance
  letI : IsIso a := ha_iso
  letI : IsIso κ₀.inv := CategoryTheory.Iso.isIso_inv κ₀
  letI : IsIso κ₁.hom := CategoryTheory.Iso.isIso_hom κ₁
  have hbL_iso : IsIso bL := by
    have h : bL = κ₀.inv ≫ a ≫ κ₁.hom := by
      calc
        bL = κ₀.inv ≫ (κ₀.hom ≫ bL) := by simp [Category.assoc]
        _ = κ₀.inv ≫ (a ≫ κ₁.hom) := by rw [hcomm]
    rw [h]
    infer_instance
  have : CompactSpace ↥P₀ := QuasiCompact.compactSpace_of_compactSpace p₀
  have : CompactSpace ↥P₁ := QuasiCompact.compactSpace_of_compactSpace p₁
  have : CompactSpace ↥(pullback (D.map t) p₀) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map t) p₀)
  have : CompactSpace ↥(pullback (D.map t) p₁) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map t) p₁)
  have : QuasiSeparatedSpace ↥P₁ := quasiSeparatedSpace_of_quasiSeparated p₁
  have : QuasiSeparatedSpace ↥(pullback (D.map t) p₁) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd (D.map t) p₁)
  letI : LocallyOfFinitePresentation b := hb_lfp
  obtain ⟨k, f, hIso⟩ := hc.exists_isIso_pullbackMap (i := j) (X := pullback (D.map t) p₀)
    (Y := pullback (D.map t) p₁) (p := pⱼ) (q := qⱼ) b hb
  let m := pullback.map (D.map f) pⱼ (D.map f) qⱼ (𝟙 _) b (𝟙 _) (by simp) (by simpa using hb.symm)
  letI : IsIso m := hIso
  let mIso := asIso m
  let τ := f ≫ t
  let ψ {Z : Scheme.{u}} (r : Z ⟶ D.obj i) :
      pullback (D.map f) (pullback.fst (D.map t) r) ≅ pullback (D.map τ) r :=
    pullbackRightPullbackFstIso (D.map t) r (D.map f) ≪≫
      pullback.congrHom (D.map_comp f t).symm rfl
  let qτ₀ : pullback (c.π.app i) p₀ ⟶ pullback (D.map τ) p₀ :=
    pullback.map (c.π.app i) p₀ (D.map τ) p₀ (c.π.app k) (𝟙 _) (𝟙 _) (by simp) (by simp)
  let Bτ : pullback (D.map τ) p₀ ≅ pullback (D.map τ) p₁ :=
    (ψ p₀).symm.trans (mIso.trans (ψ p₁))
  let β₀τ : pullback (D.map τ) p₀ ≅ pullback g₀ (D.map τ ≫ h₀) :=
    (pullbackSymmetry (D.map τ) p₀).trans (pullbackLeftPullbackSndIso g₀ h₀ (D.map τ))
  let β₁τ : pullback (D.map τ) p₁ ≅ pullback g₁ (D.map τ ≫ h₁) :=
    (pullbackSymmetry (D.map τ) p₁).trans (pullbackLeftPullbackSndIso g₁ h₁ (D.map τ))
  let bFinal : pullback g₀ (D.map τ ≫ h₀) ≅ pullback g₁ (D.map τ ≫ h₁) :=
    β₀τ.symm.trans (Bτ.trans β₁τ)
  let Qτ := pullback.map g₀ (c.π.app i ≫ h₀) g₀ (D.map τ ≫ h₀)
    (𝟙 _) (c.π.app k) (𝟙 _) (by simp)
    (by simpa only [Category.comp_id] using (c.w_assoc τ h₀).symm)
  have hβ₀τ : β₀τ.hom ≫ pullback.snd g₀ (D.map τ ≫ h₀) = pullback.fst (D.map τ) p₀ := by
    change (pullbackSymmetry (D.map τ) p₀).hom ≫
      ((pullbackLeftPullbackSndIso g₀ h₀ (D.map τ)).hom ≫ pullback.snd g₀ (D.map τ ≫ h₀)) = _
    rw [pullbackLeftPullbackSndIso_hom_snd]
    exact pullbackSymmetry_hom_comp_snd _ _
  have hβ₁τ : β₁τ.hom ≫ pullback.snd g₁ (D.map τ ≫ h₁) = pullback.fst (D.map τ) p₁ := by
    change (pullbackSymmetry (D.map τ) p₁).hom ≫
      ((pullbackLeftPullbackSndIso g₁ h₁ (D.map τ)).hom ≫ pullback.snd g₁ (D.map τ ≫ h₁)) = _
    rw [pullbackLeftPullbackSndIso_hom_snd]
    exact pullbackSymmetry_hom_comp_snd _ _
  have hψ_fst {Z : Scheme.{u}} (r : Z ⟶ D.obj i) :
      (ψ r).hom ≫ pullback.fst (D.map τ) r =
        pullback.fst (D.map f) (pullback.fst (D.map t) r) := by
    dsimp [ψ]
    rw [Category.assoc]
    have hcongr :
        (pullback.congrHom (D.map_comp f t).symm rfl).hom ≫ pullback.fst (D.map τ) r =
          pullback.fst (D.map f ≫ D.map t) r := by
      simp [pullback.congrHom, τ]
    rw [hcongr]
    exact pullbackRightPullbackFstIso_hom_fst (D.map t) r (D.map f)
  have hBτ : Bτ.hom ≫ pullback.fst (D.map τ) p₁ = pullback.fst (D.map τ) p₀ := by
    dsimp [Bτ]
    calc
      (ψ p₀).inv ≫ mIso.hom ≫ (ψ p₁).hom ≫ pullback.fst (D.map τ) p₁ =
          (ψ p₀).inv ≫ m ≫ pullback.fst (D.map f) qⱼ := by
        rw [hψ_fst]
        simp [mIso, qⱼ]
      _ = (ψ p₀).inv ≫ pullback.fst (D.map f) pⱼ := by simp [m, qⱼ]
      _ = pullback.fst (D.map τ) p₀ := by
        calc
          (ψ p₀).inv ≫ pullback.fst (D.map f) pⱼ =
              (ψ p₀).inv ≫ ((ψ p₀).hom ≫ pullback.fst (D.map τ) p₀) := by rw [hψ_fst]
          _ = pullback.fst (D.map τ) p₀ := by simp [Category.assoc]
  have hβ₀τ_inv : β₀τ.inv ≫ pullback.fst (D.map τ) p₀ =
      pullback.snd g₀ (D.map τ ≫ h₀) := by
    calc
      β₀τ.inv ≫ pullback.fst (D.map τ) p₀ =
          β₀τ.inv ≫ (β₀τ.hom ≫ pullback.snd g₀ (D.map τ ≫ h₀)) := by rw [hβ₀τ]
      _ = pullback.snd g₀ (D.map τ ≫ h₀) := by simp [Category.assoc]
  refine ⟨k, τ, bFinal, ?_, ?_⟩
  · dsimp [bFinal]
    calc
      β₀τ.inv ≫ Bτ.hom ≫ β₁τ.hom ≫ pullback.snd g₁ (D.map τ ≫ h₁) =
          β₀τ.inv ≫ Bτ.hom ≫ pullback.fst (D.map τ) p₁ := by rw [hβ₁τ]
      _ = β₀τ.inv ≫ pullback.fst (D.map τ) p₀ := by rw [hBτ]
      _ = pullback.snd g₀ (D.map τ ≫ h₀) := hβ₀τ_inv
  · change Qτ ≫ bFinal.hom ≫ pullback.fst g₁ (D.map τ ≫ h₁) =
      e.hom ≫ pullback.fst g₁ (c.π.app i ≫ h₁)
    have hnat : Qτ ≫ β₀τ.inv = β₀.inv ≫ qτ₀ := by
      have hβ₀_inv : β₀.inv ≫ pullback.fst (c.π.app i) p₀ =
          pullback.snd g₀ (c.π.app i ≫ h₀) := by
        calc
          β₀.inv ≫ pullback.fst (c.π.app i) p₀ =
              β₀.inv ≫ (β₀.hom ≫ pullback.snd g₀ (c.π.app i ≫ h₀)) := by rw [hβ₀]
          _ = pullback.snd g₀ (c.π.app i ≫ h₀) := by simp [Category.assoc]
      apply pullback.hom_ext
      · calc
          Qτ ≫ β₀τ.inv ≫ pullback.fst (D.map τ) p₀ =
              Qτ ≫ pullback.snd g₀ (D.map τ ≫ h₀) := by rw [hβ₀τ_inv]
          _ = pullback.snd g₀ (c.π.app i ≫ h₀) ≫ c.π.app k := by simp [Qτ]
          _ = β₀.inv ≫ pullback.fst (c.π.app i) p₀ ≫ c.π.app k := by
            exact congrArg (fun z => z ≫ c.π.app k) hβ₀_inv.symm
          _ = β₀.inv ≫ qτ₀ ≫ pullback.fst (D.map τ) p₀ := by simp [qτ₀]
      · apply pullback.hom_ext
        · simp [Qτ, qτ₀, β₀τ, β₀, p₀, Category.assoc]
        · simp [Qτ, qτ₀, β₀τ, β₀, p₀, hP₀, Category.assoc]
    have key : qτ₀ ≫ (ψ p₀).inv ≫ pullback.snd (D.map f) pⱼ = m₀ := by
      dsimp [qτ₀, m₀]
      apply pullback.hom_ext <;> simp [ψ, τ, pⱼ]
    have hstage : m₀ ≫ b ≫ pullback.snd (D.map t) p₁ =
        a ≫ m₁ ≫ pullback.snd (D.map t) p₁ := by
      simpa only [m₀, m₁, Category.assoc] using
        congrArg (fun z => z ≫ pullback.snd (D.map t) p₁) hbe
    have hcomb : qτ₀ ≫ (ψ p₀).inv ≫ pullback.snd (D.map f) pⱼ ≫ b ≫
        pullback.snd (D.map t) p₁ = a ≫ m₁ ≫ pullback.snd (D.map t) p₁ := by
      calc
        qτ₀ ≫ (ψ p₀).inv ≫ pullback.snd (D.map f) pⱼ ≫ b ≫
            pullback.snd (D.map t) p₁ = m₀ ≫ b ≫ pullback.snd (D.map t) p₁ := by
          simpa only [Category.assoc] using congrArg
            (fun z => z ≫ b ≫ pullback.snd (D.map t) p₁) key
        _ = a ≫ m₁ ≫ pullback.snd (D.map t) p₁ := hstage
    have hψ_snd {Z : Scheme.{u}} (r : Z ⟶ D.obj i) :
        (ψ r).hom ≫ pullback.snd (D.map τ) r =
          pullback.snd (D.map f) (pullback.fst (D.map t) r) ≫
            pullback.snd (D.map t) r := by
      dsimp [ψ]
      rw [Category.assoc]
      have hcongr :
          (pullback.congrHom (D.map_comp f t).symm rfl).hom ≫
              pullback.snd (D.map τ) r = pullback.snd (D.map f ≫ D.map t) r := by
        simp [pullback.congrHom, τ]
      rw [hcongr]
      exact pullbackRightPullbackFstIso_hom_snd (D.map t) r (D.map f)
    have hβ₁τ_fst : β₁τ.hom ≫ pullback.fst g₁ (D.map τ ≫ h₁) =
        pullback.snd (D.map τ) p₁ ≫ pullback.fst g₁ h₁ := by
      dsimp [β₁τ]
      simp only [Category.assoc, pullbackLeftPullbackSndIso_hom_fst,
        ]
      exact congrArg (fun z => z ≫ pullback.fst g₁ h₁)
        (pullbackSymmetry_hom_comp_fst (D.map τ) p₁)
    have hβ₁_inv_fst : β₁.inv ≫ pullback.snd (c.π.app i) p₁ ≫ pullback.fst g₁ h₁ =
        pullback.fst g₁ (c.π.app i ≫ h₁) := by
      have hsymmInv :
          (pullbackSymmetry (c.π.app i) p₁).inv ≫ pullback.snd (c.π.app i) p₁ ≫
              pullback.fst g₁ h₁ = pullback.fst p₁ (c.π.app i) ≫ pullback.fst g₁ h₁ := by
        simpa only [Category.assoc] using congrArg
          (fun z => z ≫ pullback.fst g₁ h₁)
          (pullbackSymmetry_inv_comp_snd (c.π.app i) p₁)
      dsimp [β₁]
      calc
        (pullbackLeftPullbackSndIso g₁ h₁ (c.π.app i)).inv ≫
            (pullbackSymmetry (c.π.app i) p₁).inv ≫ pullback.snd (c.π.app i) p₁ ≫
              pullback.fst g₁ h₁ =
            (pullbackLeftPullbackSndIso g₁ h₁ (c.π.app i)).inv ≫
              pullback.fst p₁ (c.π.app i) ≫ pullback.fst g₁ h₁ := by
          simpa only [Category.assoc] using congrArg
            (fun z => (pullbackLeftPullbackSndIso g₁ h₁ (c.π.app i)).inv ≫ z) hsymmInv
        _ = pullback.fst g₁ (c.π.app i ≫ h₁) :=
          pullbackLeftPullbackSndIso_inv_fst g₁ h₁ (c.π.app i)
    have hfinal_fst : bFinal.hom ≫ pullback.fst g₁ (D.map τ ≫ h₁) =
        β₀τ.inv ≫ (ψ p₀).inv ≫ pullback.snd (D.map f) pⱼ ≫ b ≫
          pullback.snd (D.map t) p₁ ≫ pullback.fst g₁ h₁ := by
      dsimp [bFinal, Bτ]
      calc
        β₀τ.inv ≫ (ψ p₀).inv ≫ mIso.hom ≫ (ψ p₁).hom ≫ β₁τ.hom ≫
            pullback.fst g₁ (D.map τ ≫ h₁) =
              β₀τ.inv ≫ (ψ p₀).inv ≫ mIso.hom ≫ (ψ p₁).hom ≫
                pullback.snd (D.map τ) p₁ ≫ pullback.fst g₁ h₁ := by rw [hβ₁τ_fst]
        _ = β₀τ.inv ≫ (ψ p₀).inv ≫ m ≫ pullback.snd (D.map f) qⱼ ≫
              pullback.snd (D.map t) p₁ ≫ pullback.fst g₁ h₁ := by
          simpa [Category.assoc, mIso] using congrArg
            (fun z => (β₀τ.inv ≫ (ψ p₀).inv ≫ mIso.hom) ≫ z ≫ pullback.fst g₁ h₁)
            (hψ_snd (r := p₁))
        _ = β₀τ.inv ≫ (ψ p₀).inv ≫ pullback.snd (D.map f) pⱼ ≫ b ≫
              pullback.snd (D.map t) p₁ ≫ pullback.fst g₁ h₁ := by
          simp [m, qⱼ, Category.assoc]
    let tail := (ψ p₀).inv ≫ pullback.snd (D.map f) pⱼ ≫ b ≫
      pullback.snd (D.map t) p₁ ≫ pullback.fst g₁ h₁
    have hnatTail : (Qτ ≫ β₀τ.inv) ≫ tail = (β₀.inv ≫ qτ₀) ≫ tail :=
      congrArg (fun z => z ≫ tail) hnat
    have hproj := congrArg (fun z => (β₀.inv ≫ z) ≫ pullback.fst g₁ h₁) hcomb
    have hproj' : (β₀.inv ≫ qτ₀) ≫ tail = e.hom ≫ pullback.fst g₁ (c.π.app i ≫ h₁) := by
      simpa [tail, a, m₁, β₀, β₁, p₁, Category.assoc,
        hβ₁_inv_fst, pullbackLeftPullbackSndIso_inv_fst] using hproj
    calc
      Qτ ≫ bFinal.hom ≫ pullback.fst g₁ (D.map τ ≫ h₁) =
          (Qτ ≫ β₀τ.inv) ≫ tail := by rw [hfinal_fst]; simp [tail, Category.assoc]
      _ = (β₀.inv ≫ qτ₀) ≫ tail := hnatTail
      _ = e.hom ≫ pullback.fst g₁ (c.π.app i ≫ h₁) := hproj'

end HodgeAtoms.Stack
