module

public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.projective_space_of_forms
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.tensor_generators
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator

attribute [local instance] MvPolynomial.gradedAlgebra

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- On the standard fiber chart `U = p_proj⁻¹ D_+(x_i)`, scalar multiplication by `Γ(Y, U)` on
the local trivialization generator `θ⁻¹(sA ⊗ tB)` is injective. -/
theorem fiberSectionChartFormula_chart_generator_injective
    (y : («def.parameter_space_of_cubics.projective_space_of_forms»).left)
    (e : Module.Basis Unit
        ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)
        ((moduleSpecΓFunctor (R :=
          («def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)).obj
          ((Scheme.Modules.pullback
            ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.fromSpecResidueField y)).obj
            (@Proj.twistingSheaf _ _ _ _ _
              (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
                ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ))
              (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ
                ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1))))
    (i : Fin 6) :
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»;
    let K := PV.left.residueField y;
    let r_y := PV.left.fromSpecResidueField y;
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3);
    let Vdual := V →ₗ[ℂ] ℂ;
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual;
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual;
    let ℬ := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ;
    let O1 := @Proj.twistingSheaf _ _ _ _ _ 𝒜 (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual) 1;
    let O3 := @Proj.twistingSheaf _ _ _ _ _ ℬ MvPolynomial.gradedAlgebra 3;
    let P5 := @relativeProjOverComplex ℂ _ (MvPolynomial (Fin 6) ℂ) _ _ ℬ MvPolynomial.gradedAlgebra;
    let p1 := pullback.fst PV.hom P5.hom;
    let p2 := pullback.snd PV.hom P5.hom;
    let Y := pullback r_y p1;
    let p_base : Y ⟶ Spec (CommRingCat.of K) := pullback.fst r_y p1;
    let p_fiber := pullback.snd r_y p1;
    let p_proj : Y ⟶ P5.left := p_fiber ≫ p2;
    let U_P5 := Proj.basicOpen ℬ (MvPolynomial.X i);
    let U : Y.Opens := p_proj ⁻¹ᵁ U_P5;
    let O1_y := (Scheme.Modules.pullback r_y).obj O1;
    let O1_base := (Scheme.Modules.pullback p_base).obj O1_y;
    let O3_proj := (Scheme.Modules.pullback p_proj).obj O3;
    let A : Y.Modules := (Scheme.Modules.pullback p_fiber).obj ((Scheme.Modules.pullback p1).obj O1);
    let B : Y.Modules := (Scheme.Modules.pullback p_fiber).obj ((Scheme.Modules.pullback p2).obj O3);
    let sA : Γ(A, U) := (((((Scheme.Modules.pullbackComp p_base r_y).app O1) ≪≫
      ((Scheme.Modules.pullbackCongr pullback.condition).app O1) ≪≫
      ((Scheme.Modules.pullbackComp p_fiber p1).app O1).symm) :
      O1_base ≅ A).hom.app U
      ((O1_base.presheaf.map
        (homOfLE (fun _ _ => trivial : U ≤ p_base ⁻¹ᵁ ⊤)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction p_base).unit.app O1_y).app ⊤ (e ()) :
          Γ(O1_base, p_base ⁻¹ᵁ ⊤)))));
    let tB : Γ(B, U) := ((((Scheme.Modules.pullbackComp p_fiber p2).app O3) :
      B ≅ O3_proj).symm.hom.app U
      ((O3_proj.presheaf.map
        (homOfLE (fun _ _ => trivial : U ≤ p_proj ⁻¹ᵁ ⊤)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction p_proj).unit.app O3).app ⊤
          (@AlgebraicGeometry.Proj.toTwistingSheaf _ _ _ _ _ ℬ MvPolynomial.gradedAlgebra _ 3 rfl ⊤
            ⟨MvPolynomial.X i ^ 3, MvPolynomial.isHomogeneous_X_pow i 3⟩) :
          Γ(O3_proj, p_proj ⁻¹ᵁ ⊤)))));
    let P : PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat) :=
      (MonoidalCategory.tensorObj
        (show PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat) from A.val)
        (show PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat) from B.val));
    let h : (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P =
        TauCeti.SheafOfModules.tensorProduct Y.sheaf A B := by
      have e := TauCeti.SheafOfModules.tensorProduct_val Y.sheaf A B;
      revert e; generalize TauCeti.SheafOfModules.tensorProduct Y.sheaf A B = T;
      obtain ⟨_, _⟩ := T; intro e; cases e; rfl;
    Function.Injective (fun g : ↥(Y.presheaf.obj (Opposite.op U)) =>
      g • ((Classical.choose («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor»
        p_fiber ((Scheme.Modules.pullback p1).obj O1) ((Scheme.Modules.pullback p2).obj O3))).inv.app U
        (Scheme.Modules.Hom.app (X := Y) (eqToHom h) U
          (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P).app (Opposite.op U)
            (sA ⊗ₜ[Γ(Y, U)] tB))))) := by
  classical
  intro PV K r_y V Vdual 𝒜 ℬ O1 O3 P5 p1 p2 Y p_base p_fiber p_proj U_P5 U
    O1_y O1_base O3_proj A B sA tB P h
  let θ := Classical.choose
    («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor»
      p_fiber ((Scheme.Modules.pullback p1).obj O1) ((Scheme.Modules.pullback p2).obj O3))
  let Ty := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» Y A B
  -- Cancel the isomorphism θ.inv.app U.
  suffices hTy_inj : Function.Injective (fun g : Γ(Y, U) => g • Ty.2 U sA tB) by
    intro g₁ g₂ hEq
    apply hTy_inj
    apply (ConcreteCategory.bijective_of_isIso (θ.inv.app U)).1
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
    exact hEq
  -- Helper: cancel iso inv/hom on sections without unfolding big objects.
  have hcancel : ∀ {X : Scheme} {N N' : X.Modules} (ι : N ≅ N') (V : X.Opens) (s : Γ(N', V)),
      ι.hom.app V (ι.inv.app V s) = s := fun {X} {N} {N'} ι V s =>
    congrArg (fun u : N' ⟶ N' => u.app V s) ι.inv_hom_id
  -- Helper: transport a trivialization generator along an isomorphism of sheaves of modules.
  have hgen_iso : ∀ {X : Scheme} {F G : X.Modules} (ι : F ≅ G) (s : Γ(F, ⊤)),
      (∃ φ : (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶ F,
        φ.app ⊤ (1 : Γ(X, ⊤)) = s ∧ IsIso φ) →
      ∃ φ : (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶ G,
        φ.app ⊤ (1 : Γ(X, ⊤)) = ι.hom.app ⊤ s ∧ IsIso φ := by
    intro X F G ι s ⟨φ, hφ, hIso⟩
    exact ⟨φ ≫ ι.hom, by change ι.hom.app ⊤ (φ.app ⊤ (1 : Γ(X, ⊤))) = _; rw [hφ], inferInstance⟩
  -- Helper: pull back a trivialization generator along a commutative square of schemes.
  have hpull_gen : ∀ {X Z : Scheme} (f : Z ⟶ X) (F : X.Modules) (s : Γ(F, ⊤)),
      (∃ φ : (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶ F,
        φ.app ⊤ (1 : Γ(X, ⊤)) = s ∧ IsIso φ) →
      ∃ φ : (show Z.Modules from SheafOfModules.unit Z.ringCatSheaf) ⟶
          (Scheme.Modules.pullback f).obj F,
        φ.app ⊤ (1 : Γ(Z, ⊤)) =
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app ⊤ s ∧ IsIso φ := by
    intro X Z f F s hs
    have hh := («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator»
      f F).1 s hs
    obtain ⟨φ, hφ⟩ := hh.1
    exact ⟨φ, hφ, hh.2 φ hφ⟩
  -- Step 1: O1_y on Spec K is free of rank 1 with generator e ().
  let e0 : Γ(O1_y, ⊤) := e ()
  have hO1_y_gen : ∃ φ : (show (Spec K).Modules from SheafOfModules.unit (Spec K).ringCatSheaf) ⟶ O1_y,
      φ.app ⊤ (1 : Γ(Spec K, ⊤)) = e0 ∧ IsIso φ := by
    let σ : O1_y.val.sections := PresheafOfModules.sectionsMk
      (fun W => O1_y.presheaf.map (homOfLE le_top : W.unop ⟶ ⊤).op e0)
      (by
        intro W W' u
        change O1_y.presheaf.map u (O1_y.presheaf.map _ _) = _
        rw [← ConcreteCategory.comp_apply, ← O1_y.presheaf.map_comp]
        rfl)
    let φ : (show (Spec K).Modules from SheafOfModules.unit (Spec K).ringCatSheaf) ⟶ O1_y :=
      (SheafOfModules.unitHomEquiv O1_y).symm σ
    have hφ1 : φ.app ⊤ (1 : Γ(Spec K, ⊤)) = e0 := by
      have h1 := SheafOfModules.unitHomEquiv_apply_coe O1_y φ (Opposite.op (⊤ : (Spec K).Opens))
      rw [Equiv.apply_symm_apply] at h1
      change (O1_y.presheaf.map (homOfLE le_top : (⊤ : (Spec K).Opens) ⟶ ⊤).op) e0 = _ at h1
      rw [show (homOfLE le_top : (⊤ : (Spec K).Opens) ⟶ ⊤).op = 𝟙 (Opposite.op (⊤ : (Spec K).Opens)) from rfl,
        O1_y.presheaf.map_id] at h1
      exact h1.symm
    have hIso : IsIso φ := by
      rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
      intro W
      by_cases hW : W = ⊤
      · subst hW
        apply (ConcreteCategory.isIso_iff_bijective _).mpr
        have hφ_eq : ∀ r : Γ(Spec K, ⊤), φ.app ⊤ r = r • e0 := by
          intro r
          rw [← hφ1, ← Scheme.Modules.Hom.app_smul]
          congr 1
          exact (mul_one r).symm
        have hbi_e : Function.Bijective (fun k : K => k • e ()) := by
          refine ⟨fun k₁ k₂ hk => ?_, fun m => ⟨e.repr m (), ?_⟩⟩
          · have h1 := congrArg (fun m => e.repr m ()) hk
            simp only [map_smul, e.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
              smul_eq_mul, mul_one] at h1
            exact h1
          · simpa only [Fintype.sum_unique] using e.sum_repr m
        have hbi_Γ : Function.Bijective (Scheme.ΓSpecIso K).hom :=
          (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
        have hfun : ⇑(φ.app ⊤) = (fun k : K => k • e ()) ∘ (Scheme.ΓSpecIso K).hom := by
          funext r
          let r' : Γ(Spec K, ⊤) := r
          change φ.app ⊤ r' = ((Scheme.ΓSpecIso K).hom r') • e ()
          rw [hφ_eq r']
          change r' • e0 = ((Scheme.ΓSpecIso K).inv ((Scheme.ΓSpecIso K).hom r')) • e0
          rw [Iso.hom_inv_id_apply]
        rw [hfun]
        exact hbi_e.comp hbi_Γ
      · -- Every proper open of Spec K (K a field) is empty.
        have hW_bot : W = ⊥ := by
          apply le_antisymm _ bot_le
          intro x hx
          exfalso
          apply hW
          apply le_antisymm le_top
          intro z _
          have hzx : z = x := by
            apply PrimeSpectrum.ext
            rw [Ideal.eq_bot_of_prime z.asIdeal, Ideal.eq_bot_of_prime x.asIdeal]
          rw [hzx]
          exact hx
        subst hW_bot
        apply (ConcreteCategory.isIso_iff_bijective _).mpr
        have h10 : (1 : Γ(Spec K, ⊥)) = 0 := Subtype.ext (funext fun x => x.2.elim)
        have hsub1 : ∀ (a b : Γ(Spec K, ⊥)), a = b := fun a b =>
          Subtype.ext (funext fun x => x.2.elim)
        have hsub2 : ∀ (m₁ m₂ : Γ(O1_y, ⊥)), m₁ = m₂ := fun m₁ m₂ => by
          have hz : ∀ m : Γ(O1_y, ⊥), m = 0 := fun m =>
            calc m = (1 : Γ(Spec K, ⊥)) • m := (one_smul _ _).symm
              _ = (0 : Γ(Spec K, ⊥)) • m := by rw [h10]
              _ = 0 := zero_smul _ _
          exact (hz m₁).trans (hz m₂).symm
        exact ⟨fun a b _ => hsub1 a b, fun b => ⟨(0 : Γ(Spec K, ⊥)), hsub2 _ b⟩⟩
    exact ⟨φ, hφ1, hIso⟩
  -- Step 2: Global sections sA_top and tB_top restricting to sA and tB on U.
  let ι₁ : O1_base ≅ A :=
    ((Scheme.Modules.pullbackComp p_base r_y).app O1) ≪≫
    ((Scheme.Modules.pullbackCongr pullback.condition).app O1) ≪≫
    ((Scheme.Modules.pullbackComp p_fiber p1).app O1).symm
  let ι₂ : O3_proj ≅ B := ((Scheme.Modules.pullbackComp p_fiber p2).app O3).symm
  let gen : Γ(O3, ⊤) :=
    @AlgebraicGeometry.Proj.toTwistingSheaf _ _ _ _ _ ℬ MvPolynomial.gradedAlgebra _ 3 rfl ⊤
      ⟨MvPolynomial.X i ^ 3, MvPolynomial.isHomogeneous_X_pow i 3⟩
  let sA_top : Γ(A, ⊤) := ι₁.hom.app ⊤
    (((Scheme.Modules.pullbackPushforwardAdjunction p_base).unit.app O1_y).app ⊤ (e ()))
  let tB_top : Γ(B, ⊤) := ι₂.hom.app ⊤
    (((Scheme.Modules.pullbackPushforwardAdjunction p_proj).unit.app O3).app ⊤ gen)
  have hsA_res : A.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op sA_top = sA :=
    (ConcreteCategory.congr_hom (ι₁.hom.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op) _).symm
  have htB_res : B.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op tB_top = tB :=
    (ConcreteCategory.congr_hom (ι₂.hom.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op) _).symm
  have hTy_res : Ty.1.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (Ty.2 ⊤ sA_top tB_top) =
      Ty.2 U sA tB := by
    rw [← hsA_res, ← htB_res]
    let Qsh : Y.Modules := (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P
    let uP := (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P
    let jP : Qsh ⟶ Ty.1 := eqToHom h
    change Ty.1.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (jP.app ⊤ (uP.app (Opposite.op ⊤) (sA_top ⊗ₜ[Γ(Y, ⊤)] tB_top))) =
      jP.app U (uP.app (Opposite.op U) (A.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op sA_top ⊗ₜ[Γ(Y, U)]
        B.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op tB_top))
    have hjnat := (ConcreteCategory.congr_hom (jP.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op)
      (uP.app (Opposite.op ⊤) (sA_top ⊗ₜ[Γ(Y, ⊤)] tB_top))).symm
    refine hjnat.trans ?_
    apply congrArg (jP.app U)
    exact (PresheafOfModules.naturality_apply uP (homOfLE (le_top : U ≤ ⊤)).op
      (sA_top ⊗ₜ[Γ(Y, ⊤)] tB_top)).symm
  -- Step 3: U.ι^* A has trivialization generator U.ι^* sA_top.
  have hA_gen : ∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶ A,
      φ.app ⊤ (1 : Γ(Y, ⊤)) = sA_top ∧ IsIso φ :=
    hgen_iso ι₁ _ (hpull_gen p_base O1_y e0 hO1_y_gen)
  have hUA_gen : ∃ φ : (show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ⟶
      (Scheme.Modules.pullback U.ι).obj A,
      φ.app ⊤ (1 : Γ(U.toScheme, ⊤)) =
        ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app A).app ⊤ sA_top ∧ IsIso φ :=
    hpull_gen U.ι A sA_top hA_gen
  -- Step 4: U.ι^* B has trivialization generator U.ι^* tB_top (via twist_chart_generator).
  have memX_C : (MvPolynomial.X (R := ℂ) i) ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ i
  let AwayC := HomogeneousLocalization.Away ℬ (MvPolynomial.X i)
  let U_P5' : P5.left.Opens := U_P5
  let eP5 : U_P5'.toScheme ≅ Spec (CommRingCat.of AwayC) :=
    Proj.basicOpenIsoSpec ℬ (MvPolynomial.X i) memX_C zero_lt_one
  let u_away : Spec (CommRingCat.of AwayC) ⟶ P5.left :=
    Proj.awayι ℬ (MvPolynomial.X i) memX_C zero_lt_one
  let f₂ : U.toScheme ⟶ Spec (CommRingCat.of AwayC) := (p_proj ∣_ U_P5') ≫ eP5.hom
  have hf₂_eq : U.ι ≫ p_proj = f₂ ≫ u_away := by
    have hm : (p_proj ∣_ U_P5') ≫ U_P5'.ι = U.ι ≫ p_proj := morphismRestrict_ι p_proj U_P5'
    change U.ι ≫ p_proj = ((p_proj ∣_ U_P5') ≫ eP5.hom) ≫ (eP5.inv ≫ U_P5'.ι)
    rw [Category.assoc, Iso.hom_inv_id_assoc, hm]
  have htwist := («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator»
    ℬ memX_C le_rfl 3).1
  have hu_away_gen : ∃ φ : (show (Spec (CommRingCat.of AwayC)).Modules from
      SheafOfModules.unit (Spec (CommRingCat.of AwayC)).ringCatSheaf) ⟶
      (Scheme.Modules.pullback u_away).obj O3,
      φ.app ⊤ (1 : Γ(Spec (CommRingCat.of AwayC), ⊤)) =
        ((Scheme.Modules.pullbackPushforwardAdjunction u_away).unit.app O3).app ⊤ gen ∧ IsIso φ := by
    obtain ⟨φ, hφ⟩ := htwist.1
    exact ⟨φ, hφ, htwist.2 φ hφ⟩
  have hUB_gen : ∃ φ : (show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ⟶
      (Scheme.Modules.pullback U.ι).obj B,
      φ.app ⊤ (1 : Γ(U.toScheme, ⊤)) =
        ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app B).app ⊤ tB_top ∧ IsIso φ := by
    have h1 := hpull_gen f₂ ((Scheme.Modules.pullback u_away).obj O3) _ hu_away_gen
    let α := (Scheme.Modules.pullbackComp f₂ u_away).app O3
    let β := (Scheme.Modules.pullbackCongr hf₂_eq.symm).app O3
    let γ := (Scheme.Modules.pullbackComp U.ι p_proj).app O3
    let iso_sq : (Scheme.Modules.pullback f₂).obj ((Scheme.Modules.pullback u_away).obj O3) ≅
        (Scheme.Modules.pullback U.ι).obj B :=
      α ≪≫ β ≪≫ γ.symm ≪≫ (Scheme.Modules.pullback U.ι).mapIso ι₂
    have hiso_gen : iso_sq.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction f₂).unit.app
          ((Scheme.Modules.pullback u_away).obj O3)).app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction u_away).unit.app O3).app ⊤ gen)) =
        ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app B).app ⊤ tB_top := by
      have ha := («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator»
        u_away O3).2.2 f₂ gen
      have hb := («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator»
        p_proj O3).2.2 U.ι gen
      change α.inv.app ⊤ _ = _ at ha
      change γ.inv.app ⊤ _ = _ at hb
      have hcongr : ∀ {g₁ g₂ : U.toScheme ⟶ P5.left} (hg : g₁ = g₂),
          ((Scheme.Modules.pullbackCongr hg).hom.app O3).app ⊤
            (((Scheme.Modules.pullbackPushforwardAdjunction g₁).unit.app O3).app ⊤ gen) =
            ((Scheme.Modules.pullbackPushforwardAdjunction g₂).unit.app O3).app ⊤ gen := by
        intro g₁ g₂ hg; subst hg; rfl
      have hnat_ι₂ : ((Scheme.Modules.pullback U.ι).map ι₂.hom).app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app O3_proj).app ⊤
            (((Scheme.Modules.pullbackPushforwardAdjunction p_proj).unit.app O3).app ⊤ gen)) =
          ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app B).app ⊤ tB_top :=
        (congrArg (fun u => u.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction p_proj).unit.app O3).app ⊤ gen))
          ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.naturality ι₂.hom)).symm
      have hc : α.hom.app ⊤ (α.inv.app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction (f₂ ≫ u_away)).unit.app O3).app ⊤ gen)) =
          ((Scheme.Modules.pullbackPushforwardAdjunction (f₂ ≫ u_away)).unit.app O3).app ⊤ gen :=
        hcancel α ⊤ _
      change ((Scheme.Modules.pullback U.ι).map ι₂.hom).app ⊤
        (γ.inv.app ⊤ (β.hom.app ⊤ (α.hom.app ⊤ _))) = _
      refine (congrArg (fun z => ((Scheme.Modules.pullback U.ι).map ι₂.hom).app ⊤
        (γ.inv.app ⊤ (β.hom.app ⊤ (α.hom.app ⊤ z)))) ha.symm).trans ?_
      refine (congrArg (fun z => ((Scheme.Modules.pullback U.ι).map ι₂.hom).app ⊤
        (γ.inv.app ⊤ (β.hom.app ⊤ z))) hc).trans ?_
      refine (congrArg (fun z => ((Scheme.Modules.pullback U.ι).map ι₂.hom).app ⊤
        (γ.inv.app ⊤ z)) (hcongr hf₂_eq.symm)).trans ?_
      exact (congrArg (fun z => ((Scheme.Modules.pullback U.ι).map ι₂.hom).app ⊤ z) hb).trans hnat_ι₂
    rw [← hiso_gen]
    exact hgen_iso iso_sq _ h1
  -- Step 5: Tensor the two trivializations on U.toScheme and transport to U.ι^* Ty.1.
  have htens := («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.tensor_generators»
    U.toScheme ((Scheme.Modules.pullback U.ι).obj A) ((Scheme.Modules.pullback U.ι).obj B)
    (((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app A).app ⊤ sA_top)
    (((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app B).app ⊤ tB_top)
    hUA_gen hUB_gen).1
  obtain ⟨χ₀, hχ₀⟩ := htens.1
  have hχ₀_iso : IsIso χ₀ := htens.2 χ₀ hχ₀
  obtain ⟨θU, hθU⟩ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor»
    U.ι A B
  let χ : (show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ⟶
      (Scheme.Modules.pullback U.ι).obj Ty.1 := χ₀ ≫ θU.inv
  have hχ_iso : IsIso χ := IsIso.comp_isIso
  have hχ1 : χ.app ⊤ (1 : Γ(U.toScheme, ⊤)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app Ty.1).app ⊤ (Ty.2 ⊤ sA_top tB_top) := by
    change θU.inv.app ⊤ (χ₀.app ⊤ (1 : Γ(U.toScheme, ⊤))) = _
    rw [hχ₀, ← hθU sA_top tB_top]
    exact hcancel θU.symm ⊤ _
  -- Step 6: Compare U.ι^* Ty.1 on ⊤ with Ty.1 on U via restrictFunctorIsoPullback U.ι.
  let ρ := Scheme.Modules.restrictFunctorIsoPullback U.ι
  have hkey : ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app Ty.1).app ⊤ (Ty.2 ⊤ sA_top tB_top) =
      (ρ.hom.app Ty.1).app ⊤
        (Ty.1.presheaf.map (homOfLE le_top : U.ι ''ᵁ ⊤ ⟶ ⊤).op (Ty.2 ⊤ sA_top tB_top)) := by
    have hk := Adjunction.unit_leftAdjointUniq_hom_app
      (Scheme.Modules.restrictAdjunction U.ι) (Scheme.Modules.pullbackPushforwardAdjunction U.ι) Ty.1
    exact (congrArg (fun u => u.app ⊤ (Ty.2 ⊤ sA_top tB_top)) hk).symm
  have him_eq : U.ι ''ᵁ ⊤ = U := U.ι_image_top
  intro g₁ g₂ hEq
  dsimp only at hEq
  -- Transport g₁ • Ty.2 U sA tB = g₂ • Ty.2 U sA tB from U to U.ι ''ᵁ ⊤, then via ρ.hom and χ⁻¹.
  let eIm : U.ι ''ᵁ ⊤ ⟶ U := eqToHom him_eq
  have hres_im : Ty.1.presheaf.map eIm.op (Ty.2 U sA tB) =
      Ty.1.presheaf.map (homOfLE le_top : U.ι ''ᵁ ⊤ ⟶ ⊤).op (Ty.2 ⊤ sA_top tB_top) := by
    rw [← hTy_res]
    change (Ty.1.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ Ty.1.presheaf.map eIm.op) _ = _
    rw [← Ty.1.presheaf.map_comp]
    rfl
  have h1 : (Y.presheaf.map eIm.op g₁) •
      Ty.1.presheaf.map (homOfLE le_top : U.ι ''ᵁ ⊤ ⟶ ⊤).op (Ty.2 ⊤ sA_top tB_top) =
      (Y.presheaf.map eIm.op g₂) •
      Ty.1.presheaf.map (homOfLE le_top : U.ι ''ᵁ ⊤ ⟶ ⊤).op (Ty.2 ⊤ sA_top tB_top) := by
    rw [← hres_im, ← Scheme.Modules.map_smul, ← Scheme.Modules.map_smul, hEq]
  have h2 := congrArg ((ρ.hom.app Ty.1).app ⊤) h1
  have h2' : ((U.ι.appIso ⊤).hom (Y.presheaf.map eIm.op g₁)) • χ.app ⊤ (1 : Γ(U.toScheme, ⊤)) =
      ((U.ι.appIso ⊤).hom (Y.presheaf.map eIm.op g₂)) • χ.app ⊤ (1 : Γ(U.toScheme, ⊤)) := by
    rw [hχ1, hkey]
    have hsm : ∀ (c : Γ(Y, U.ι ''ᵁ ⊤)) (s : Γ(Ty.1, U.ι ''ᵁ ⊤)),
        (ρ.hom.app Ty.1).app ⊤ (c • s) = (U.ι.appIso ⊤).hom c • (ρ.hom.app Ty.1).app ⊤ s := by
      intro c s
      have := Scheme.Modules.Hom.app_smul (ρ.hom.app Ty.1) ((U.ι.appIso ⊤).hom c) s
      exact (congrArg ((ρ.hom.app Ty.1).app ⊤)
        (by change c • s = (U.ι.appIso ⊤).inv ((U.ι.appIso ⊤).hom c) • s; rw [Iso.hom_inv_id_apply])).trans this
    rw [← hsm, ← hsm]
    exact h2
  have h3 : χ.app ⊤ ((U.ι.appIso ⊤).hom (Y.presheaf.map eIm.op g₁)) =
      χ.app ⊤ ((U.ι.appIso ⊤).hom (Y.presheaf.map eIm.op g₂)) := by
    have hch : ∀ r : Γ(U.toScheme, ⊤), χ.app ⊤ r = r • χ.app ⊤ (1 : Γ(U.toScheme, ⊤)) := by
      intro r
      rw [← Scheme.Modules.Hom.app_smul]
      congr 1
      exact (mul_one r).symm
    rw [hch ((U.ι.appIso ⊤).hom (Y.presheaf.map eIm.op g₁)),
      hch ((U.ι.appIso ⊤).hom (Y.presheaf.map eIm.op g₂))]
    exact h2'
  have h4 := (ConcreteCategory.bijective_of_isIso (χ.app ⊤)).1 h3
  have h5 := (ConcreteCategory.bijective_of_isIso (U.ι.appIso ⊤).hom).1 h4
  have h6 : IsIso (Y.presheaf.map eIm.op) := inferInstance
  exact (ConcreteCategory.bijective_of_isIso (Y.presheaf.map eIm.op)).1 h5

end HodgeAtoms
