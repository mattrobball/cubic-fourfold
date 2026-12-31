module

public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.projective_space_of_forms

attribute [local instance] MvPolynomial.gradedAlgebra

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
open scoped BigOperators TensorProduct

namespace HodgeAtoms

/-- The canonical fiber-chart homomorphism `φ : AwayK →+* Γ(Y, U)` characterized by its
values on `K`-scalars and the coordinate fractions `X_j / X_i` is bijective. -/
theorem fiberSectionChartFormula_chart_ring_bijective
    (y : («def.parameter_space_of_cubics.projective_space_of_forms»).left)
    (i : Fin 6) :
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»;
    let K := PV.left.residueField y;
    let r_y := PV.left.fromSpecResidueField y;
    let ℬ := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ;
    let ℬ_K := MvPolynomial.homogeneousSubmodule (Fin 6) K;
    let P5 := @relativeProjOverComplex ℂ _ (MvPolynomial (Fin 6) ℂ) _ _ ℬ MvPolynomial.gradedAlgebra;
    let p1 := pullback.fst PV.hom P5.hom;
    let p2 := pullback.snd PV.hom P5.hom;
    let Y := pullback r_y p1;
    let p_base : Y ⟶ Spec (CommRingCat.of K) := pullback.fst r_y p1;
    let p_fiber := pullback.snd r_y p1;
    let p_proj : Y ⟶ P5.left := p_fiber ≫ p2;
    let U_P5 := Proj.basicOpen ℬ (MvPolynomial.X i);
    let U : Y.Opens := p_proj ⁻¹ᵁ U_P5;
    let AwayK := HomogeneousLocalization.Away ℬ_K (MvPolynomial.X i);
    let memX_K : (MvPolynomial.X (R := K) i) ∈ ℬ_K 1 := MvPolynomial.isHomogeneous_X K i;
    let memX_C : (MvPolynomial.X (R := ℂ) i) ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ i;
    ∀ (φ : AwayK →+* ↥(Y.presheaf.obj (Opposite.op U))),
      (∀ b : K,
        φ (((fromZeroRingHom ℬ_K (.powers (MvPolynomial.X i))).comp (algebraMap K (ℬ_K 0))) b) =
          Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
            (p_base.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of K)).inv b))) →
      (∀ j : Fin 6,
        φ (HomogeneousLocalization.Away.mk ℬ_K memX_K 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X K j)) =
          p_proj.app U_P5 ((Proj.awayToSection ℬ (MvPolynomial.X i)).hom
            (HomogeneousLocalization.Away.mk ℬ memX_C 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X ℂ j)))) →
      Function.Bijective φ := by
  classical
  intro PV K r_y ℬ ℬ_K P5 p1 p2 Y p_base p_fiber p_proj U_P5 U AwayK memX_K memX_C
    φ hscalar hvariable
  let AwayC := HomogeneousLocalization.Away ℬ (MvPolynomial.X i)
  let a : ℂ →+* K :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (r_y ≫ PV.hom).appTop ≫
      (Scheme.ΓSpecIso K).hom).hom
  let _ : Algebra ℂ K := a.toAlgebra
  -- Step 1: Identify r_y ≫ PV.hom with Spec.map (ofHom a).
  let r_y' : Spec (CommRingCat.of ↑K) ⟶ PV.left := r_y
  have hry_spec : r_y' ≫ PV.hom = Spec.map (CommRingCat.ofHom a) := by
    have hpre : Spec.preimage (r_y' ≫ PV.hom) = CommRingCat.ofHom a := by
      have hnat := Scheme.ΓSpecIso_inv_naturality (Spec.preimage (r_y' ≫ PV.hom))
      rw [Spec.map_preimage] at hnat
      have h1 := congrArg (· ≫ (Scheme.ΓSpecIso (CommRingCat.of ↑K)).hom) hnat
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h1
      exact h1
    rw [← hpre, Spec.map_preimage]
  -- Step 2: Canonical scheme isomorphism U.toScheme ≅ Spec (K ⊗[ℂ] AwayC).
  let U_P5' : P5.left.Opens := U_P5
  let eP5 : U_P5'.toScheme ≅ Spec (CommRingCat.of AwayC) :=
    Proj.basicOpenIsoSpec ℬ (MvPolynomial.X i) memX_C zero_lt_one
  let u_away : Spec (CommRingCat.of AwayC) ⟶ P5.left :=
    Proj.awayι ℬ (MvPolynomial.X i) memX_C zero_lt_one
  have hu_def : eP5.inv ≫ U_P5'.ι = u_away := rfl
  have hu_coeff : u_away ≫ P5.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ AwayC)) :=
    Proj.awayι_toSpecCoeff ℬ memX_C zero_lt_one
  let Z := pullback (Spec.map (CommRingCat.ofHom a))
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ AwayC)))
  let f₁ : U.toScheme ⟶ Spec (CommRingCat.of ↑K) := U.ι ≫ p_base
  let f₂ : U.toScheme ⟶ Spec (CommRingCat.of AwayC) := (p_proj ∣_ U_P5') ≫ eP5.hom
  have hmres : (p_proj ∣_ U_P5') ≫ U_P5'.ι = U.ι ≫ p_proj := morphismRestrict_ι p_proj U_P5'
  have hf_comm : f₁ ≫ Spec.map (CommRingCat.ofHom a) =
      f₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ AwayC)) := by
    rw [← hry_spec, ← hu_coeff]
    calc U.ι ≫ p_base ≫ (r_y' ≫ PV.hom)
        = U.ι ≫ (p_base ≫ r_y') ≫ PV.hom := by simp [Category.assoc]
      _ = U.ι ≫ (p_fiber ≫ p1) ≫ PV.hom := by
          have hcond : p_base ≫ r_y' = p_fiber ≫ p1 := pullback.condition
          rw [hcond]
      _ = U.ι ≫ p_fiber ≫ (p2 ≫ P5.hom) := by
          simp only [Category.assoc]
          have hcond : p1 ≫ PV.hom = p2 ≫ P5.hom := pullback.condition
          rw [hcond]
      _ = (U.ι ≫ p_proj) ≫ P5.hom := by simp [p_proj, Category.assoc]
      _ = ((p_proj ∣_ U_P5') ≫ U_P5'.ι) ≫ P5.hom := by rw [hmres]
      _ = ((p_proj ∣_ U_P5') ≫ eP5.hom) ≫ (eP5.inv ≫ U_P5'.ι) ≫ P5.hom := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = f₂ ≫ u_away ≫ P5.hom := rfl
  let homUZ : U.toScheme ⟶ Z := pullback.lift f₁ f₂ hf_comm
  let z₁ : Z ⟶ Spec (CommRingCat.of ↑K) := pullback.fst _ _
  let z₂ : Z ⟶ Spec (CommRingCat.of AwayC) := pullback.snd _ _
  have hz_prod_comm : (z₁ ≫ r_y') ≫ PV.hom = (z₂ ≫ u_away) ≫ P5.hom := by
    rw [Category.assoc, hry_spec, Category.assoc, hu_coeff, pullback.condition]
  let z_prod : Z ⟶ pullback PV.hom P5.hom :=
    pullback.lift (z₁ ≫ r_y') (z₂ ≫ u_away) hz_prod_comm
  have hz_Y_comm : z₁ ≫ r_y' = z_prod ≫ p1 := (pullback.lift_fst _ _ _).symm
  let z_Y : Z ⟶ Y := pullback.lift z₁ z_prod hz_Y_comm
  have hz_proj : (z₂ ≫ eP5.inv) ≫ U_P5'.ι = z_Y ≫ p_proj := by
    have h1 : z_prod ≫ p2 = z₂ ≫ u_away := pullback.lift_snd _ _ _
    have h2 : z_Y ≫ p_fiber = z_prod := pullback.lift_snd _ _ _
    have h3 : (z₂ ≫ eP5.inv) ≫ U_P5'.ι = z₂ ≫ u_away := by rw [Category.assoc, hu_def]
    have h4 : z_Y ≫ p_proj = z_prod ≫ p2 := by
      change z_Y ≫ (p_fiber ≫ p2) = _
      rw [← Category.assoc, h2]
    exact h3.trans (h1.symm.trans h4.symm)
  let invUZ : Z ⟶ U.toScheme :=
    (isPullback_morphismRestrict p_proj U_P5').lift (z₂ ≫ eP5.inv) z_Y hz_proj
  have hinv_res : invUZ ≫ (p_proj ∣_ U_P5') = z₂ ≫ eP5.inv :=
    (isPullback_morphismRestrict p_proj U_P5').lift_fst _ _ _
  have hinv_ι : invUZ ≫ U.ι = z_Y :=
    (isPullback_morphismRestrict p_proj U_P5').lift_snd _ _ _
  have hhom_z1 : homUZ ≫ z₁ = f₁ := pullback.lift_fst _ _ _
  have hhom_z2 : homUZ ≫ z₂ = f₂ := pullback.lift_snd _ _ _
  let eUZ : U.toScheme ≅ Z :=
    { hom := homUZ
      inv := invUZ
      hom_inv_id := by
        apply (cancel_mono U.ι).1
        rw [Category.assoc, hinv_ι, Category.id_comp]
        apply pullback.hom_ext
        · change (homUZ ≫ z_Y) ≫ p_base = U.ι ≫ p_base
          rw [Category.assoc]
          have h : z_Y ≫ p_base = z₁ := pullback.lift_fst _ _ _
          rw [h, hhom_z1]
        · change (homUZ ≫ z_Y) ≫ p_fiber = U.ι ≫ p_fiber
          rw [Category.assoc]
          have h : z_Y ≫ p_fiber = z_prod := pullback.lift_snd _ _ _
          rw [h]
          apply pullback.hom_ext
          · rw [Category.assoc]
            have hp1 : z_prod ≫ p1 = z₁ ≫ r_y' := pullback.lift_fst _ _ _
            rw [hp1, ← Category.assoc, hhom_z1]
            have hcond : p_base ≫ r_y' = p_fiber ≫ p1 := pullback.condition
            exact (Category.assoc _ _ _).trans
              ((congrArg (U.ι ≫ ·) hcond).trans (Category.assoc _ _ _).symm)
          · rw [Category.assoc]
            have hp2 : z_prod ≫ p2 = z₂ ≫ u_away := pullback.lift_snd _ _ _
            rw [hp2, ← Category.assoc, hhom_z2]
            change ((p_proj ∣_ U_P5') ≫ eP5.hom) ≫ (eP5.inv ≫ U_P5'.ι) = (U.ι ≫ p_fiber) ≫ p2
            rw [Category.assoc, Iso.hom_inv_id_assoc, hmres]
            exact (Category.assoc _ _ _).symm
      inv_hom_id := by
        apply pullback.hom_ext
        · change (invUZ ≫ homUZ) ≫ z₁ = 𝟙 Z ≫ z₁
          rw [Category.assoc, hhom_z1, Category.id_comp]
          change invUZ ≫ U.ι ≫ p_base = z₁
          rw [← Category.assoc, hinv_ι]
          exact pullback.lift_fst _ _ _
        · change (invUZ ≫ homUZ) ≫ z₂ = 𝟙 Z ≫ z₂
          rw [Category.assoc, hhom_z2, Category.id_comp]
          change invUZ ≫ (p_proj ∣_ U_P5') ≫ eP5.hom = z₂
          rw [← Category.assoc, hinv_res, Category.assoc, Iso.inv_hom_id, Category.comp_id] }
  let eSpec : U.toScheme ≅ Spec (CommRingCat.of (K ⊗[ℂ] AwayC)) :=
    eUZ ≪≫ pullbackSpecIso ℂ K AwayC
  -- Step 3: Induced ring isomorphism ψ_ring : K ⊗[ℂ] AwayC ≃+* Γ(Y, U).
  let eΓ : Γ(Spec (CommRingCat.of (K ⊗[ℂ] AwayC)), ⊤) ≅ Γ(U.toScheme, ⊤) :=
    { hom := eSpec.hom.appTop
      inv := eSpec.inv.appTop
      hom_inv_id := by
        rw [← Scheme.Hom.comp_appTop, eSpec.inv_hom_id, Scheme.Hom.id_appTop]
      inv_hom_id := by
        rw [← Scheme.Hom.comp_appTop, eSpec.hom_inv_id, Scheme.Hom.id_appTop] }
  let ψ_cat : CommRingCat.of (K ⊗[ℂ] AwayC) ≅ Γ(Y, U) :=
    (Scheme.ΓSpecIso (CommRingCat.of (K ⊗[ℂ] AwayC))).symm ≪≫ eΓ ≪≫ U.topIso
  let ψ_ring : (K ⊗[ℂ] AwayC) ≃+* ↥(Y.presheaf.obj (Opposite.op U)) :=
    { toFun := ψ_cat.hom.hom
      invFun := ψ_cat.inv.hom
      left_inv := fun x => congrArg (fun f => f.hom x) ψ_cat.hom_inv_id
      right_inv := fun x => congrArg (fun f => f.hom x) ψ_cat.inv_hom_id
      map_mul' := ψ_cat.hom.hom.map_mul'
      map_add' := ψ_cat.hom.hom.map_add' }
  -- Step 4: Verify ψ_ring on includeLeft and includeRight.
  let base : K →+* ↥(Y.presheaf.obj (Opposite.op U)) :=
    (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
      ((p_base.app ⊤).hom.comp (Scheme.ΓSpecIso (CommRingCat.of ↑K)).inv.hom)
  let chart : AwayC →+* ↥(Y.presheaf.obj (Opposite.op U)) :=
    (p_proj.app U_P5).hom.comp (Proj.awayToSection ℬ (MvPolynomial.X i)).hom
  let inclL : (CommRingCat.of ↑K) ⟶ CommRingCat.of (K ⊗[ℂ] AwayC) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : ↑K →+* ↑K ⊗[ℂ] AwayC)
  let inclR : (CommRingCat.of AwayC) ⟶ CommRingCat.of (K ⊗[ℂ] AwayC) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight : AwayC →ₐ[ℂ] ↑K ⊗[ℂ] AwayC).toRingHom
  have hψ_left : ∀ b : K, ψ_ring (b ⊗ₜ[ℂ] 1) = base b := by
    intro b
    have hf1 : eSpec.hom ≫ Spec.map inclL = U.ι ≫ p_base := by
      change (homUZ ≫ (pullbackSpecIso ℂ ↑K AwayC).hom) ≫ Spec.map inclL = f₁
      rw [Category.assoc]
      have hfst : (pullbackSpecIso ℂ ↑K AwayC).inv ≫ z₁ = Spec.map inclL :=
        pullbackSpecIso_inv_fst ℂ ↑K AwayC
      have hfst' : (pullbackSpecIso ℂ ↑K AwayC).hom ≫ Spec.map inclL = z₁ := by
        rw [← hfst, Iso.hom_inv_id_assoc]
      rw [hfst', hhom_z1]
    have happ := congrArg (fun m => U.topIso.hom (m.appTop ((Scheme.ΓSpecIso (CommRingCat.of ↑K)).inv b))) hf1
    have hlhs : U.topIso.hom ((eSpec.hom ≫ Spec.map inclL).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of ↑K)).inv b)) = ψ_ring (b ⊗ₜ[ℂ] 1) := by
      rw [Scheme.Hom.comp_appTop]
      have hnat := congrArg (fun g => g.hom b) (Scheme.ΓSpecIso_inv_naturality inclL)
      change (Scheme.ΓSpecIso (CommRingCat.of (↑K ⊗[ℂ] AwayC))).inv (b ⊗ₜ[ℂ] 1) =
        (Spec.map inclL).appTop ((Scheme.ΓSpecIso (CommRingCat.of ↑K)).inv b) at hnat
      change U.topIso.hom (eSpec.hom.appTop
        ((Spec.map inclL).appTop ((Scheme.ΓSpecIso (CommRingCat.of ↑K)).inv b))) = _
      rw [← hnat]
      rfl
    have hrhs : U.topIso.hom ((U.ι ≫ p_base).appTop ((Scheme.ΓSpecIso (CommRingCat.of ↑K)).inv b)) = base b := by
      rw [Scheme.Hom.comp_appTop]
      change U.topIso.hom (U.ι.appTop (p_base.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of ↑K)).inv b))) = _
      rw [Scheme.Opens.topIso_hom, Scheme.Opens.ι_appTop]
      change (Y.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op ≫
        Y.presheaf.map (eqToHom _).op) (p_base.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of ↑K)).inv b)) = _
      rw [← Y.presheaf.map_comp]
      rfl
    exact hlhs.symm.trans (happ.trans hrhs)
  have hψ_right : ∀ z : AwayC, ψ_ring (1 ⊗ₜ[ℂ] z) = chart z := by
    intro z
    have hf2 : eSpec.hom ≫ Spec.map inclR = (p_proj ∣_ U_P5') ≫ eP5.hom := by
      change (homUZ ≫ (pullbackSpecIso ℂ ↑K AwayC).hom) ≫ Spec.map inclR = f₂
      rw [Category.assoc]
      have hsnd : (pullbackSpecIso ℂ ↑K AwayC).inv ≫ z₂ = Spec.map inclR :=
        pullbackSpecIso_inv_snd ℂ ↑K AwayC
      have hsnd' : (pullbackSpecIso ℂ ↑K AwayC).hom ≫ Spec.map inclR = z₂ := by
        rw [← hsnd, Iso.hom_inv_id_assoc]
      rw [hsnd', hhom_z2]
    have happ := congrArg (fun m => U.topIso.hom (m.appTop ((Scheme.ΓSpecIso (CommRingCat.of AwayC)).inv z))) hf2
    have hlhs : U.topIso.hom ((eSpec.hom ≫ Spec.map inclR).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of AwayC)).inv z)) = ψ_ring (1 ⊗ₜ[ℂ] z) := by
      rw [Scheme.Hom.comp_appTop]
      have hnat := congrArg (fun g => g.hom z) (Scheme.ΓSpecIso_inv_naturality inclR)
      change (Scheme.ΓSpecIso (CommRingCat.of (↑K ⊗[ℂ] AwayC))).inv (1 ⊗ₜ[ℂ] z) =
        (Spec.map inclR).appTop ((Scheme.ΓSpecIso (CommRingCat.of AwayC)).inv z) at hnat
      change U.topIso.hom (eSpec.hom.appTop
        ((Spec.map inclR).appTop ((Scheme.ΓSpecIso (CommRingCat.of AwayC)).inv z))) = _
      rw [← hnat]
      rfl
    have heP5_z : eP5.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of AwayC)).inv z) =
        U_P5'.topIso.inv ((Proj.awayToSection ℬ (MvPolynomial.X i)).hom z) := by
      have h := Proj.basicOpenToSpec_app_top ℬ (MvPolynomial.X i)
      rw [← Proj.basicOpenIsoSpec_hom ℬ (MvPolynomial.X i) memX_C zero_lt_one] at h
      have h' := congrArg (fun g => g.hom ((Scheme.ΓSpecIso (CommRingCat.of AwayC)).inv z)) h
      change eP5.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of AwayC)).inv z) =
        U_P5'.topIso.inv ((Proj.awayToSection ℬ (MvPolynomial.X i)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of AwayC)).hom
            ((Scheme.ΓSpecIso (CommRingCat.of AwayC)).inv z))) at h'
      rw [Iso.inv_hom_id_apply] at h'
      exact h'
    have hrhs : U.topIso.hom (((p_proj ∣_ U_P5') ≫ eP5.hom).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of AwayC)).inv z)) = chart z := by
      rw [Scheme.Hom.comp_appTop]
      change U.topIso.hom ((p_proj ∣_ U_P5').appTop
        (eP5.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of AwayC)).inv z))) = _
      rw [heP5_z]
      have hmor_gen : ∀ {X₁ X₂ : Scheme} (f : X₁ ⟶ X₂) (V : X₂.Opens),
          V.topIso.inv ≫ (f ∣_ V).appTop ≫ (f ⁻¹ᵁ V).topIso.hom = f.app V := by
        intro X₁ X₂ f V
        rw [Scheme.Opens.topIso_inv, morphismRestrict_appTop, Scheme.Opens.topIso_hom]
        have hnat := f.naturality (eqToHom V.ι_image_top).op
        erw [Category.assoc, ← Category.assoc, hnat, Category.assoc,
          ← X₁.presheaf.map_comp, ← X₁.presheaf.map_comp]
        trans f.app V ≫ X₁.presheaf.map (𝟙 (Opposite.op (f ⁻¹ᵁ V)))
        · exact congrArg
            (fun g : Opposite.op (f ⁻¹ᵁ V) ⟶ Opposite.op (f ⁻¹ᵁ V) =>
              f.app V ≫ X₁.presheaf.map g) (Subsingleton.elim _ _)
        · rw [X₁.presheaf.map_id, Category.comp_id]
      have hmor := hmor_gen p_proj U_P5'
      exact congrArg (fun g => g.hom ((Proj.awayToSection ℬ (MvPolynomial.X i)).hom z)) hmor
    exact hlhs.symm.trans (happ.trans hrhs)
  -- Step 5: Pure algebra ring isomorphism AwayK ≃+* K ⊗[ℂ] AwayC.
  let scK : K →+* AwayK :=
    (fromZeroRingHom ℬ_K (.powers (MvPolynomial.X i))).comp (algebraMap K (ℬ_K 0))
  let scC : ℂ →+* AwayC :=
    (fromZeroRingHom ℬ (.powers (MvPolynomial.X i))).comp (algebraMap ℂ (ℬ 0))
  let xK (j : Fin 6) : AwayK :=
    Away.mk ℬ_K memX_K 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X K j)
  let xC (j : Fin 6) : AwayC :=
    Away.mk ℬ memX_C 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X ℂ j)
  have hxK_i : xK i = 1 := by
    apply HomogeneousLocalization.val_injective
    dsimp only [xK]
    erw [Away.val_mk, HomogeneousLocalization.val_one]
    simp [pow_one]
  have hxC_i : xC i = 1 := by
    apply HomogeneousLocalization.val_injective
    dsimp only [xC]
    erw [Away.val_mk, HomogeneousLocalization.val_one]
    simp [pow_one]
  -- Decomposition of any element of Away (homogeneousSubmodule (Fin 6) R) (X i).
  have haway_ext : ∀ {R T : Type} [CommRing R] [CommRing T]
      (f₁ f₂ : Away (MvPolynomial.homogeneousSubmodule (Fin 6) R) (MvPolynomial.X i) →+* T),
      (∀ r : R,
        f₁ (((fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin 6) R)
            (.powers (MvPolynomial.X i))).comp
            (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin 6) R 0))) r) =
        f₂ (((fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin 6) R)
            (.powers (MvPolynomial.X i))).comp
            (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin 6) R 0))) r)) →
      (∀ j : Fin 6,
        f₁ (Away.mk (MvPolynomial.homogeneousSubmodule (Fin 6) R)
            (MvPolynomial.isHomogeneous_X R i) 1 (MvPolynomial.X j)
            (MvPolynomial.isHomogeneous_X R j)) =
        f₂ (Away.mk (MvPolynomial.homogeneousSubmodule (Fin 6) R)
            (MvPolynomial.isHomogeneous_X R i) 1 (MvPolynomial.X j)
            (MvPolynomial.isHomogeneous_X R j))) →
      f₁ = f₂ := by
    intro R T _ _ f₁ f₂ hsc hvar
    ext z
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (MvPolynomial.homogeneousSubmodule (Fin 6) R)
      (MvPolynomial.isHomogeneous_X R i) z
    have hmk_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → MvPolynomial (Fin 6) R)
        (m : Submonoid.powers (MvPolynomial.X (R := R) i)),
        Localization.mk (∑ k ∈ s, g k) m = ∑ k ∈ s, Localization.mk (g k) m := by
      intro ι s g m
      induction s using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, Localization.add_mk_self]
    have hdecomp : Away.mk (MvPolynomial.homogeneousSubmodule (Fin 6) R)
        (MvPolynomial.isHomogeneous_X R i) n p hp =
        ∑ d ∈ p.support,
          (((fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin 6) R)
              (.powers (MvPolynomial.X i))).comp
              (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin 6) R 0))) (p.coeff d)) *
          ∏ j ∈ d.support,
            (Away.mk (MvPolynomial.homogeneousSubmodule (Fin 6) R)
              (MvPolynomial.isHomogeneous_X R i) 1 (MvPolynomial.X j)
              (MvPolynomial.isHomogeneous_X R j)) ^ (d j) := by
      apply HomogeneousLocalization.val_injective
      erw [Away.val_mk]
      simp only [← HomogeneousLocalization.algebraMap_apply, map_sum, map_mul, map_prod, map_pow]
      simp only [HomogeneousLocalization.algebraMap_apply]
      conv_lhs => rw [p.as_sum]
      rw [hmk_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdeg : d.degree = n := by
        have h := hp (MvPolynomial.mem_support_iff.mp hd)
        simpa only [Finsupp.degree_eq_weight_one, Pi.one_def, smul_eq_mul, mul_one] using h
      have hsc_val : (((fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin 6) R)
          (.powers (MvPolynomial.X i))).comp
          (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin 6) R 0))) (p.coeff d)).val =
          Localization.mk (MvPolynomial.C (p.coeff d)) 1 := rfl
      rw [hsc_val]
      have hx_val : ∀ j : Fin 6,
          (Away.mk (MvPolynomial.homogeneousSubmodule (Fin 6) R)
            (MvPolynomial.isHomogeneous_X R i) 1 (MvPolynomial.X j)
            (MvPolynomial.isHomogeneous_X R j)).val =
            Localization.mk (MvPolynomial.X j)
              (⟨MvPolynomial.X i, Submonoid.mem_powers _⟩ : Submonoid.powers (MvPolynomial.X (R := R) i)) := by
        intro j
        erw [Away.val_mk]
        exact congrArg (Localization.mk _) (Subtype.ext (pow_one _))
      simp only [hx_val, Localization.mk_pow, Localization.mk_prod, Finset.prod_pow_eq_pow_sum,
        ← Finsupp.degree_apply, hdeg, Localization.mk_mul, one_mul]
      have hmon : MvPolynomial.monomial d (p.coeff d) =
          MvPolynomial.C (p.coeff d) * ∏ j ∈ d.support, (MvPolynomial.X j) ^ d j := by
        rw [← Finsupp.prod, ← MvPolynomial.monic_monomial_eq, MvPolynomial.C_mul_monomial, mul_one]
      rw [hmon]
      rfl
    rw [hdecomp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_mul, hsc, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, map_pow, hvar]
  -- Forward map fwd : AwayK →+* K ⊗[ℂ] AwayC.
  let evalFwd : MvPolynomial (Fin 6) K →+* (K ⊗[ℂ] AwayC) :=
    MvPolynomial.eval₂Hom Algebra.TensorProduct.includeLeftRingHom
      (fun j => Algebra.TensorProduct.includeRight (xC j))
  have hevalFwd_i : evalFwd (MvPolynomial.X i) = 1 := by
    change MvPolynomial.eval₂Hom Algebra.TensorProduct.includeLeftRingHom
      (fun j => Algebra.TensorProduct.includeRight (xC j)) (MvPolynomial.X i) = 1
    rw [MvPolynomial.eval₂Hom_X', hxC_i, map_one]
  have hunitFwd : IsUnit (evalFwd (MvPolynomial.X i)) := hevalFwd_i.symm ▸ isUnit_one
  let fwd : AwayK →+* (K ⊗[ℂ] AwayC) := Away.lift ℬ_K evalFwd hunitFwd
  have hfwd_sc : ∀ b : K, fwd (scK b) = b ⊗ₜ[ℂ] 1 := by
    intro b
    dsimp only [scK, fwd]
    rw [RingHom.comp_apply, ← HomogeneousLocalization.algebraMap_eq, Away.lift_algebraMap]
    exact MvPolynomial.eval₂Hom_C _ _ _
  have hfwd_x : ∀ j : Fin 6, fwd (xK j) = 1 ⊗ₜ[ℂ] xC j := by
    intro j
    have hu : hunitFwd.unit = 1 := Units.ext (hunitFwd.unit_spec.trans hevalFwd_i)
    change Away.lift ℬ_K evalFwd hunitFwd (Away.mk ℬ_K memX_K 1 (MvPolynomial.X j) _) = _
    erw [Away.lift_mk]
    rw [hu]
    simp [evalFwd]
  -- Backward map bwd : K ⊗[ℂ] AwayC →+* AwayK.
  let evalBwd : MvPolynomial (Fin 6) ℂ →+* AwayK :=
    MvPolynomial.eval₂Hom (scK.comp a) xK
  have hevalBwd_i : evalBwd (MvPolynomial.X i) = 1 := by
    simp [evalBwd, hxK_i]
  have hunitBwd : IsUnit (evalBwd (MvPolynomial.X i)) := hevalBwd_i.symm ▸ isUnit_one
  let bwdR : AwayC →+* AwayK := Away.lift ℬ evalBwd hunitBwd
  let _ : Algebra ℂ AwayK := (scK.comp a).toAlgebra
  let bwdL_alg : K →ₐ[ℂ] AwayK :=
    { scK with commutes' := fun _ => rfl }
  let bwdR_alg : AwayC →ₐ[ℂ] AwayK :=
    { bwdR with
      commutes' := fun r => by
        dsimp only [bwdR]
        change Away.lift ℬ evalBwd hunitBwd
          (algebraMap (ℬ 0) _ (algebraMap ℂ (ℬ 0) r)) = scK (a r)
        rw [Away.lift_algebraMap]
        exact MvPolynomial.eval₂Hom_C _ _ _ }
  let bwd : (K ⊗[ℂ] AwayC) →+* AwayK :=
    (Algebra.TensorProduct.lift bwdL_alg bwdR_alg (fun _ _ => Commute.all _ _)).toRingHom
  have hbwd_left : ∀ b : K, bwd (b ⊗ₜ[ℂ] 1) = scK b := fun b => by
    simp [bwd, bwdL_alg]
  have hbwd_right : ∀ z : AwayC, bwd (1 ⊗ₜ[ℂ] z) = bwdR z := fun z => by
    simp [bwd, bwdL_alg, bwdR_alg]
  have hbwdR_sc : ∀ r : ℂ, bwdR (scC r) = scK (a r) := fun r => by
    dsimp only [scC, bwdR]
    rw [RingHom.comp_apply, ← HomogeneousLocalization.algebraMap_eq, Away.lift_algebraMap]
    exact MvPolynomial.eval₂Hom_C _ _ _
  have hbwdR_x : ∀ j : Fin 6, bwdR (xC j) = xK j := fun j => by
    have hu : hunitBwd.unit = 1 := Units.ext (hunitBwd.unit_spec.trans hevalBwd_i)
    change Away.lift ℬ evalBwd hunitBwd (Away.mk ℬ memX_C 1 (MvPolynomial.X j) _) = _
    erw [Away.lift_mk]
    rw [hu]
    simp [evalBwd]
  have hbwd_fwd : bwd.comp fwd = RingHom.id AwayK := by
    apply haway_ext
    · intro b
      change bwd (fwd (scK b)) = scK b
      rw [hfwd_sc, hbwd_left]
    · intro j
      change bwd (fwd (xK j)) = xK j
      rw [hfwd_x, hbwd_right, hbwdR_x]
  have hfwd_bwd : fwd.comp bwd = RingHom.id (K ⊗[ℂ] AwayC) := by
    have hcompR : fwd.comp bwdR =
        (Algebra.TensorProduct.includeRight : AwayC →ₐ[ℂ] K ⊗[ℂ] AwayC).toRingHom := by
      apply haway_ext
      · intro r
        change fwd (bwdR (scC r)) = 1 ⊗ₜ[ℂ] scC r
        rw [hbwdR_sc, hfwd_sc]
        calc a r ⊗ₜ[ℂ] (1 : AwayC)
            = (r • (1 : K)) ⊗ₜ[ℂ] (1 : AwayC) := by rw [Algebra.smul_def, mul_one]; rfl
          _ = (1 : K) ⊗ₜ[ℂ] (r • (1 : AwayC)) := TensorProduct.smul_tmul r 1 1
          _ = (1 : K) ⊗ₜ[ℂ] scC r := by
              congr 1
              apply HomogeneousLocalization.val_injective
              rw [HomogeneousLocalization.val_smul, HomogeneousLocalization.val_one,
                Algebra.smul_def, mul_one]
              change (algebraMap ℂ (Localization (Submonoid.powers (MvPolynomial.X (R := ℂ) i)))) r =
                Localization.mk (MvPolynomial.C r) 1
              rw [Localization.mk_one_eq_algebraMap]
              rfl
      · intro j
        change fwd (bwdR (xC j)) = 1 ⊗ₜ[ℂ] xC j
        rw [hbwdR_x, hfwd_x]
    apply RingHom.ext
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul b z =>
      have hsplit : (b ⊗ₜ[ℂ] z : K ⊗[ℂ] AwayC) = (b ⊗ₜ[ℂ] 1) * (1 ⊗ₜ[ℂ] z) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      have hz : fwd (bwd (1 ⊗ₜ[ℂ] z)) = 1 ⊗ₜ[ℂ] z := by
        rw [hbwd_right]
        exact RingHom.congr_fun hcompR z
      rw [hsplit, map_mul, RingHom.comp_apply, RingHom.comp_apply, hbwd_left, hfwd_sc,
        ← RingHom.comp_apply, RingHom.comp_apply, hz]
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add w₁ w₂ ih₁ ih₂ =>
      simp only [map_add, RingHom.id_apply] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
  let eAlg : AwayK ≃+* (K ⊗[ℂ] AwayC) :=
    { toFun := fwd
      invFun := bwd
      left_inv := RingHom.congr_fun hbwd_fwd
      right_inv := RingHom.congr_fun hfwd_bwd
      map_mul' := fwd.map_mul'
      map_add' := fwd.map_add' }
  -- Step 6: φ equals ψ_ring ∘ eAlg, hence φ is bijective.
  have hφ_eq : φ = (eAlg.trans ψ_ring).toRingHom := by
    apply haway_ext
    · intro b
      change φ (scK b) = ψ_ring (fwd (scK b))
      rw [hfwd_sc, hψ_left]
      exact hscalar b
    · intro j
      change φ (xK j) = ψ_ring (fwd (xK j))
      rw [hfwd_x, hψ_right]
      exact hvariable j
  rw [hφ_eq]
  exact (eAlg.trans ψ_ring).bijective

end HodgeAtoms
