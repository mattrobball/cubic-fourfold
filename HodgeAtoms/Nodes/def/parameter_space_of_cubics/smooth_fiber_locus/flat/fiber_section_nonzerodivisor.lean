module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.chart_multiplication_injective
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.mono_local_on_open_cover
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator.local_trivialization

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open scoped MonoidalCategory

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For every point `y` of `P(V)`, the pullback of the tautological evaluation
section `σ` to the scheme-theoretic fiber `P_y = P ×_{P(V)} Spec κ(y)` defines
a monomorphism of `𝒪_{P_y}`-modules `𝒪_{P_y} ⟶ L_y` sending `1` to `σ_y`. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor» :
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let p1 : P ⟶ PV.left := pullback.fst PV.hom P5.hom
    let E := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section»
    ∀ y : PV.left,
      let P_y := p1.fiber y
      let j : P_y ⟶ P := p1.fiberι y
      let L_y : P_y.Modules := (Scheme.Modules.pullback j).obj E.1
      let σ_y : Γ(L_y, ⊤) :=
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app E.1).app ⊤ E.2
      Mono ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop L_y).symm σ_y) := by
  have h_affine_mono : ∀ {Z : Scheme} [IsAffine Z] (ψ : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules),
      Function.Injective (ψ.app ⊤) → Mono ψ := by
    intro Z _ ψ hψ_top_inj
    let a : Γ(Z, ⊤) := ψ.app ⊤ (1 : Γ(Z, ⊤))
    have hψ_app : ∀ (V : Z.Opens) (s : Γ(Z, V)),
        ψ.app V s = s * Z.presheaf.map V.leTop.op a := by
      intro V s
      have hsmul : ψ.app V s = s • ψ.app V (1 : Γ(Z, V)) := by
        have h := (ψ.val.app (Opposite.op V)).hom.map_smul s (1 : Γ(Z, V))
        change ψ.app V (s * (1 : Γ(Z, V))) = s • ψ.app V (1 : Γ(Z, V)) at h
        rw [mul_one] at h
        exact h
      have hnat : ψ.app V (Z.presheaf.map V.leTop.op (1 : Γ(Z, ⊤))) =
          Z.presheaf.map V.leTop.op (ψ.app ⊤ (1 : Γ(Z, ⊤))) :=
        ConcreteCategory.congr_hom (ψ.mapPresheaf.naturality V.leTop.op) (1 : Γ(Z, ⊤))
      rw [map_one] at hnat
      rw [hsmul, hnat]
      rfl
    have ha_inj : Function.Injective (fun s : Γ(Z, ⊤) => s * a) := by
      intro s₁ s₂ h
      apply hψ_top_inj
      rw [hψ_app ⊤ s₁, hψ_app ⊤ s₂]
      have htop : (⊤ : Z.Opens).leTop = 𝟙 ⊤ := rfl
      rw [htop, op_id, CategoryTheory.Functor.map_id]
      exact h
    constructor
    intro W g₁ g₂ hg
    ext V x
    have hdiff : ψ.app V (g₁.app V x - g₂.app V x) = 0 := by
      rw [map_sub]
      change (g₁ ≫ ψ).app V x - (g₂ ≫ ψ).app V x = 0
      rw [hg, sub_self]
    suffices h0 : g₁.app V x - g₂.app V x = 0 from sub_eq_zero.mp h0
    let s : Γ(Z, V) := g₁.app V x - g₂.app V x
    change ψ.app V s = 0 at hdiff
    refine TopCat.Presheaf.IsSheaf.section_ext Z.sheaf.property fun z hz => ?_
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hzr, hrV : Z.basicOpen r ≤ V⟩ :=
      (isBasis_basicOpen Z).exists_subset_of_mem_open hz V.is_open'
    refine ⟨Z.basicOpen r, hrV, hzr, ?_⟩
    change Z.presheaf.map (homOfLE hrV).op s = Z.presheaf.map (homOfLE hrV).op 0
    rw [map_zero]
    let t : Γ(Z, Z.basicOpen r) := Z.presheaf.map (homOfLE hrV).op s
    have ht_mul : t * Z.presheaf.map (Z.basicOpen r).leTop.op a = 0 := by
      have hdiff' : s * Z.presheaf.map V.leTop.op a = 0 := (hψ_app V s).symm.trans hdiff
      have := congrArg (Z.presheaf.map (homOfLE hrV).op) hdiff'
      rw [map_mul, map_zero] at this
      have hcomp : Z.presheaf.map (homOfLE hrV).op (Z.presheaf.map V.leTop.op a) =
          Z.presheaf.map (Z.basicOpen r).leTop.op a := by
        change (Z.presheaf.map V.leTop.op ≫ Z.presheaf.map (homOfLE hrV).op) a = _
        rw [← CategoryTheory.Functor.map_comp]
        rfl
      rw [hcomp] at this
      exact this
    have : IsLocalization.Away r Γ(Z, Z.basicOpen r) :=
      (isAffineOpen_top Z).isLocalization_basicOpen r
    obtain ⟨⟨b, ⟨rn, n, hrn⟩⟩, ht_eq⟩ := IsLocalization.surj (Submonoid.powers r) t
    have hba0 : algebraMap Γ(Z, ⊤) Γ(Z, Z.basicOpen r) (b * a) = 0 := by
      rw [map_mul, ← ht_eq, mul_assoc, mul_comm (algebraMap _ _ rn), ← mul_assoc]
      erw [ht_mul]
      exact zero_mul _
    obtain ⟨⟨rk, k, hrk⟩, hba_zero⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers r) Γ(Z, Z.basicOpen r) (b * a)).mp hba0
    have hrb_zero : rk * b = 0 := by
      apply ha_inj
      dsimp only
      rw [mul_assoc, hba_zero, zero_mul]
    have hmul_zero : algebraMap Γ(Z, ⊤) Γ(Z, Z.basicOpen r) rn * t = 0 := by
      rw [mul_comm, ht_eq]
      exact (IsLocalization.map_eq_zero_iff (Submonoid.powers r) Γ(Z, Z.basicOpen r) b).mpr
        ⟨⟨rk, k, hrk⟩, hrb_zero⟩
    have hunit : IsUnit (algebraMap Γ(Z, ⊤) Γ(Z, Z.basicOpen r) rn) :=
      IsLocalization.map_units (M := Submonoid.powers r) Γ(Z, Z.basicOpen r) ⟨rn, n, hrn⟩
    exact hunit.mul_right_eq_zero.mp hmul_zero
  intro PV ℬ P5 P p1 E y P_y j L_y σ_y
  -- Step 1: Pass to the swapped fiber `Y = pullback (fromSpecResidueField y) p1`
  -- matching `fiber_section_chart_formula`, via `pullbackSymmetry`.
  let r_y := PV.left.fromSpecResidueField y
  let Y := pullback r_y p1
  let p_fiber : Y ⟶ P := pullback.snd r_y p1
  let p2 : P ⟶ P5.left := pullback.snd PV.hom P5.hom
  let p_proj : Y ⟶ P5.left := p_fiber ≫ p2
  let L_Y : Y.Modules := (Scheme.Modules.pullback p_fiber).obj E.1
  let σ_Y : Γ(L_Y, ⊤) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction p_fiber).unit.app E.1).app ⊤ E.2
  let fE : 𝟙_ P.Modules ⟶ E.1 := (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E.1).symm E.2
  let fY : 𝟙_ Y.Modules ⟶ L_Y := (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop L_Y).symm σ_Y
  let fy : 𝟙_ P_y.Modules ⟶ L_y := (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop L_y).symm σ_y
  have hpull_eq : ∀ {Z : Scheme} (g : Z ⟶ P),
      let Lg : Z.Modules := (Scheme.Modules.pullback g).obj E.1
      let σg : Γ(Lg, ⊤) :=
        ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app E.1).app ⊤ E.2
      (Scheme.Modules.pullbackObjUnitIso g).hom ≫
        (show 𝟙_ Z.Modules ⟶ Lg from (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop Lg).symm σg) =
      (Scheme.Modules.pullback g).map fE := by
    intro Z g Lg σg
    apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right,
      Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
      Adjunction.homEquiv_unit, Adjunction.unit_naturality]
    apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pushforward g).obj Lg)).injective
    erw [Scheme.Modules.unitHomEquivTop_apply, Scheme.Modules.unitHomEquivTop_apply]
    have hlhs : (((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop Lg).symm σg).val.app (Opposite.op (g ⁻¹ᵁ ⊤)))
        (g.app ⊤ (1 : Γ(P, ⊤))) = σg := by
      rw [map_one]
      have h := (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop Lg).apply_symm_apply σg
      rw [Scheme.Modules.unitHomEquivTop_apply] at h
      exact h
    have hrhs : (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app E.1).val.app (Opposite.op ⊤))
        (fE.val.app (Opposite.op ⊤) (1 : P.ringCatSheaf.obj.obj (Opposite.op ⊤))) = σg := by
      have h := (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E.1).apply_symm_apply E.2
      rw [Scheme.Modules.unitHomEquivTop_apply] at h
      exact congrArg
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app E.1).app ⊤) h
    exact hlhs.trans hrhs.symm
  have hY : Mono fY → Mono fy := by
    intro hmono
    have hmono_pf : Mono ((Scheme.Modules.pullback p_fiber).map fE) := by
      rw [← hpull_eq p_fiber]
      exact mono_comp _ _
    let e_sym : P_y ≅ Y := pullbackSymmetry p1 r_y
    have hcomp : e_sym.hom ≫ p_fiber = j := pullbackSymmetry_hom_comp_snd p1 r_y
    have hmono_sym : Mono ((Scheme.Modules.pullback e_sym.hom).map
        ((Scheme.Modules.pullback p_fiber).map fE)) := by
      let f0 := (Scheme.Modules.pullback p_fiber).map fE
      have : Mono f0 := hmono_pf
      let η : Scheme.Modules.pullback e_sym.hom ⋙ Scheme.Modules.pullback e_sym.inv ≅ 𝟭 Y.Modules :=
        Scheme.Modules.pullbackComp e_sym.inv e_sym.hom ≪≫
          Scheme.Modules.pullbackCongr e_sym.inv_hom_id ≪≫
          Scheme.Modules.pullbackId Y
      let ε : Scheme.Modules.pullback e_sym.inv ⋙ Scheme.Modules.pullback e_sym.hom ≅ 𝟭 P_y.Modules :=
        Scheme.Modules.pullbackComp e_sym.hom e_sym.inv ≪≫
          Scheme.Modules.pullbackCongr e_sym.hom_inv_id ≪≫
          Scheme.Modules.pullbackId P_y
      constructor
      intro W g₁ g₂ hg
      have hg' : (Scheme.Modules.pullback e_sym.inv).map g₁ ≫
          (Scheme.Modules.pullback e_sym.inv).map ((Scheme.Modules.pullback e_sym.hom).map f0) =
          (Scheme.Modules.pullback e_sym.inv).map g₂ ≫
          (Scheme.Modules.pullback e_sym.inv).map ((Scheme.Modules.pullback e_sym.hom).map f0) := by
        rw [← Functor.map_comp, ← Functor.map_comp, hg]
      have hnat : (Scheme.Modules.pullback e_sym.inv).map ((Scheme.Modules.pullback e_sym.hom).map f0) ≫
          η.hom.app _ = η.hom.app _ ≫ f0 := η.hom.naturality f0
      have h1 : (Scheme.Modules.pullback e_sym.inv).map g₁ ≫ η.hom.app _ ≫ f0 =
          (Scheme.Modules.pullback e_sym.inv).map g₂ ≫ η.hom.app _ ≫ f0 := by
        rw [← hnat, ← Category.assoc, ← Category.assoc, hg']
      have h2 : (Scheme.Modules.pullback e_sym.inv).map g₁ ≫ η.hom.app _ =
          (Scheme.Modules.pullback e_sym.inv).map g₂ ≫ η.hom.app _ := by
        rw [← Category.assoc, ← Category.assoc] at h1
        exact (cancel_mono f0).mp h1
      have h3 : (Scheme.Modules.pullback e_sym.inv).map g₁ =
          (Scheme.Modules.pullback e_sym.inv).map g₂ :=
        (cancel_mono (η.hom.app _)).mp h2
      have h4 : (Scheme.Modules.pullback e_sym.hom).map ((Scheme.Modules.pullback e_sym.inv).map g₁) ≫
          ε.hom.app _ =
          (Scheme.Modules.pullback e_sym.hom).map ((Scheme.Modules.pullback e_sym.inv).map g₂) ≫
          ε.hom.app _ := by
        rw [h3]
      have hn1 : (Scheme.Modules.pullback e_sym.hom).map ((Scheme.Modules.pullback e_sym.inv).map g₁) ≫
          ε.hom.app _ = ε.hom.app W ≫ g₁ := ε.hom.naturality g₁
      have hn2 : (Scheme.Modules.pullback e_sym.hom).map ((Scheme.Modules.pullback e_sym.inv).map g₂) ≫
          ε.hom.app _ = ε.hom.app W ≫ g₂ := ε.hom.naturality g₂
      rw [hn1, hn2] at h4
      exact (cancel_epi (ε.hom.app W)).mp h4
    let α : Scheme.Modules.pullback p_fiber ⋙ Scheme.Modules.pullback e_sym.hom ≅
        Scheme.Modules.pullback j :=
      Scheme.Modules.pullbackComp e_sym.hom p_fiber ≪≫ Scheme.Modules.pullbackCongr hcomp
    have hmono_j : Mono ((Scheme.Modules.pullback j).map fE) := by
      have : Mono ((Scheme.Modules.pullback e_sym.hom).map ((Scheme.Modules.pullback p_fiber).map fE)) :=
        hmono_sym
      have heq : (Scheme.Modules.pullback j).map fE =
          α.inv.app (𝟙_ P.Modules) ≫ (Scheme.Modules.pullback e_sym.hom).map
            ((Scheme.Modules.pullback p_fiber).map fE) ≫ α.hom.app E.1 := by
        have hnat : (Scheme.Modules.pullback e_sym.hom).map ((Scheme.Modules.pullback p_fiber).map fE) ≫
            α.hom.app E.1 = α.hom.app (𝟙_ P.Modules) ≫ (Scheme.Modules.pullback j).map fE :=
          α.hom.naturality fE
        rw [hnat, Iso.inv_hom_id_app_assoc]
      rw [heq]
      exact mono_comp _ _
    have : Mono ((Scheme.Modules.pullbackObjUnitIso j).hom ≫ fy) := by
      rw [hpull_eq j]
      exact hmono_j
    have hfy_eq : fy = (Scheme.Modules.pullbackObjUnitIso j).inv ≫
        ((Scheme.Modules.pullbackObjUnitIso j).hom ≫ fy) := by
      rw [Iso.inv_hom_id_assoc]
    rw [hfy_eq]
    exact mono_comp _ _
  change Mono fy
  apply hY
  -- Step 2: Trivialize `O(1)|_y` via `twist_chart_generator.local_trivialization`
  -- to obtain both an isomorphism `iso_O1 : 𝒪_{Spec κ(y)} ≅ O(1)|_y` and a basis `e`.
  let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
  let Vdual := V →ₗ[ℂ] ℂ
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
  let _ : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  let O1 : PV.left.Modules := @Proj.twistingSheaf _ _ _ _ _ 𝒜
    (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual) 1
  have hiso_O1 : Nonempty (𝟙_ (Spec (PV.left.residueField y)).Modules ≅
      (Scheme.Modules.pullback r_y).obj O1) := by
    have hψ₀ : ∃ ψ₀ : Vdual, y ∈ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι ℂ Vdual ψ₀) := by
      by_contra hnone
      push Not at hnone
      apply y.not_irrelevant_le
      rw [HomogeneousIdeal.irrelevant_le]
      intro n hn f hf
      have hrange_le : LinearMap.range (SymmetricAlgebra.ι ℂ Vdual) ≤
          y.asHomogeneousIdeal.toIdeal.restrictScalars ℂ := by
        rintro _ ⟨ψ, rfl⟩
        specialize hnone ψ
        change ¬ (SymmetricAlgebra.ι ℂ Vdual ψ ∉ y.asHomogeneousIdeal.toIdeal) at hnone
        exact not_not.mp hnone
      have hpow_le : ∀ k : ℕ, 0 < k →
          LinearMap.range (SymmetricAlgebra.ι ℂ Vdual) ^ k ≤
            y.asHomogeneousIdeal.toIdeal.restrictScalars ℂ := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => simpa using hrange_le
          | succ k =>
            rw [pow_succ, Submodule.mul_le]
            intro a ha b hb
            exact Ideal.mul_mem_right b y.asHomogeneousIdeal.toIdeal (ih (by omega) ha)
      exact hpow_le n hn hf
    obtain ⟨ψ₀, hyU₀⟩ := hψ₀
    let f₀ := SymmetricAlgebra.ι ℂ Vdual ψ₀
    have hf₀ : f₀ ∈ 𝒜 1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ₀
    let U₀ : PV.left.Opens := Proj.basicOpen 𝒜 f₀
    let fr : Γ(O1, ⊤) :=
      AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := (1 * 1 : ℕ)) rfl ⊤ ⟨f₀ ^ 1, by
        simpa only [smul_eq_mul] using SetLike.pow_mem_graded 1 hf₀⟩
    have htriv :=
      (HodgeAtoms.«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator.local_trivialization»
        𝒜 hf₀ 1 fr (fun _ => rfl) le_rfl).1
    let φ_O1 : (Scheme.Modules.restrictFunctor U₀.ι).obj (𝟙_ PV.left.Modules) ⟶
        (Scheme.Modules.restrictFunctor U₀.ι).obj O1 :=
      (Scheme.Modules.restrictFunctor U₀.ι).map
        (show 𝟙_ PV.left.Modules ⟶ O1 from (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop O1).symm fr)
    have hφ_iso : IsIso φ_O1 := by
      have : ∀ W : Opposite U₀.toScheme.Opens,
          IsIso (((Scheme.Modules.toPresheaf _).map φ_O1).app W) := by
        intro W
        have hWle : U₀.ι ''ᵁ W.unop ≤ U₀ := by
          intro x hx
          rcases hx with ⟨z, _, rfl⟩
          exact z.2
        have hbij := htriv (U₀.ι ''ᵁ W.unop) hWle
        refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
        have hfun : ⇑(ConcreteCategory.hom (((Scheme.Modules.toPresheaf ↑U₀).map φ_O1).app W)) =
            fun e : Γ(PV.left, U₀.ι ''ᵁ W.unop) =>
              e • O1.presheaf.map (homOfLE le_top : U₀.ι ''ᵁ W.unop ⟶ ⊤).op fr := by
          funext e
          exact Scheme.Modules.unitHomEquivTop_symm_val_app O1 fr (U₀.ι ''ᵁ W.unop) e
        rw [hfun]
        exact hbij
      have : IsIso ((Scheme.Modules.toPresheaf _).map φ_O1) :=
        NatIso.isIso_of_isIso_app _
      exact isIso_of_reflects_iso φ_O1 (Scheme.Modules.toPresheaf _)
    have hrange : Set.range r_y ⊆ U₀.ι.opensRange := by
      rintro x ⟨z, rfl⟩
      rw [Scheme.Opens.opensRange_ι]
      have hz : r_y z = y := by
        have hmem : r_y z ∈ Set.range r_y := Set.mem_range_self z
        rw [Scheme.range_fromSpecResidueField] at hmem
        exact Set.mem_singleton_iff.mp hmem
      rw [hz]
      exact hyU₀
    let r_y' : Spec (PV.left.residueField y) ⟶ U₀.toScheme :=
      IsOpenImmersion.lift U₀.ι r_y hrange
    have hr_y' : r_y' ≫ U₀.ι = r_y := IsOpenImmersion.lift_fac U₀.ι r_y hrange
    exact ⟨(Scheme.Modules.pullbackObjUnitIso r_y).symm ≪≫
        ((Scheme.Modules.pullbackCongr hr_y'.symm).app (𝟙_ PV.left.Modules)) ≪≫
        ((Scheme.Modules.pullbackComp r_y' U₀.ι).symm.app (𝟙_ PV.left.Modules)) ≪≫
        (Scheme.Modules.pullback r_y').mapIso
          (((Scheme.Modules.restrictFunctorIsoPullback U₀.ι).symm.app (𝟙_ PV.left.Modules)) ≪≫
            asIso φ_O1 ≪≫
            ((Scheme.Modules.restrictFunctorIsoPullback U₀.ι).app O1)) ≪≫
        ((Scheme.Modules.pullbackComp r_y' U₀.ι).app O1) ≪≫
        ((Scheme.Modules.pullbackCongr hr_y').app O1)⟩
  obtain ⟨iso_O1⟩ := hiso_O1
  let K := PV.left.residueField y
  let eΓ : K ≃ₗ[K] (moduleSpecΓFunctor (R := K)).obj (𝟙_ (Spec K).Modules) :=
    { toFun := (Scheme.ΓSpecIso K).inv.hom
      invFun := (Scheme.ΓSpecIso K).hom.hom
      map_add' := map_add _
      map_smul' := fun c x => by
        change (Scheme.ΓSpecIso K).inv.hom (c * x) =
          ((Scheme.ΓSpecIso K).inv.hom c) * ((Scheme.ΓSpecIso K).inv.hom x)
        exact map_mul _ c x
      left_inv := fun x => ConcreteCategory.congr_hom (Scheme.ΓSpecIso K).inv_hom_id x
      right_inv := fun x => ConcreteCategory.congr_hom (Scheme.ΓSpecIso K).hom_inv_id x }
  let eM : (moduleSpecΓFunctor (R := K)).obj (𝟙_ (Spec K).Modules) ≃ₗ[K]
      (moduleSpecΓFunctor (R := K)).obj ((Scheme.Modules.pullback r_y).obj O1) :=
    ((moduleSpecΓFunctor (R := K)).mapIso iso_O1).toLinearEquiv
  let e : Module.Basis Unit K
      ((moduleSpecΓFunctor (R := K)).obj ((Scheme.Modules.pullback r_y).obj O1)) :=
    (Module.Basis.singleton Unit K).map (eΓ.trans eM)
  -- Step 3: Form the standard open cover of `Y` pulled back from the 6 basic opens `D_+(x_i)` of `P5`.
  let U_P5 (i : Fin 6) : P5.left.Opens := Proj.basicOpen ℬ (MvPolynomial.X i)
  let U (i : Fin 6) : Y.Opens := p_proj ⁻¹ᵁ U_P5 i
  have hU_cover : TopologicalSpace.IsOpenCover U := by
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    intro z _
    rw [TopologicalSpace.Opens.mem_iSup]
    let x : ProjectiveSpectrum ℬ := p_proj z
    by_contra hnone
    push Not at hnone
    apply x.not_irrelevant_le
    rw [HomogeneousIdeal.irrelevant_le]
    intro n hn f hf
    have hmem : ∀ i : Fin 6, MvPolynomial.X (R := ℂ) i ∈ x.asHomogeneousIdeal.toIdeal := by
      intro i
      specialize hnone i
      change ¬ (MvPolynomial.X (R := ℂ) i ∉ x.asHomogeneousIdeal.toIdeal) at hnone
      exact not_not.mp hnone
    change f ∈ x.asHomogeneousIdeal.toIdeal
    rw [MvPolynomial.as_sum f]
    apply Ideal.sum_mem
    intro d hd
    have hd_deg : (Finsupp.weight 1) d = n := hf (MvPolynomial.mem_support_iff.mp hd)
    have hd0 : d ≠ 0 := by
      intro h
      subst h
      simp at hd_deg
      omega
    obtain ⟨i, hi⟩ : ∃ i : Fin 6, d i ≠ 0 := by
      by_contra h
      push Not at h
      exact hd0 (Finsupp.ext h)
    have hmon : MvPolynomial.monomial d (MvPolynomial.lcoeff ℂ d f) =
        MvPolynomial.X i * MvPolynomial.monomial (d - Finsupp.single i 1) (MvPolynomial.lcoeff ℂ d f) := by
      change MvPolynomial.monomial d (MvPolynomial.lcoeff ℂ d f) =
        MvPolynomial.monomial (Finsupp.single i 1) (1 : ℂ) *
          MvPolynomial.monomial (d - Finsupp.single i 1) (MvPolynomial.lcoeff ℂ d f)
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun e => MvPolynomial.monomial e (MvPolynomial.lcoeff ℂ d f)) (Finsupp.ext fun k => ?_)
      by_cases hki : k = i
      · subst hki; simp [Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.mpr hi)]
      · simp [Ne.symm hki]
    exact hmon ▸ Ideal.mul_mem_right _ _ (hmem i)
  let 𝒰 : Y.OpenCover.{0} := Y.openCoverOfIsOpenCover U hU_cover
  refine «def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.mono_local_on_open_cover»
    _ _ fY 𝒰 (fun i => ?_)
  -- Apply `fiber_section_chart_formula` on chart `i : Fin 6`.
  have hchart :=
    HodgeAtoms.«def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula»
      y 0 e i
  dsimp only at hchart
  obtain ⟨_, _, φ, _, _, _, F, hF, c, _, hQeq, hc_eq, _, _, _, h_inj_iff⟩ := hchart
  have hF_ne : (⟨F, hF⟩ : ↥(MvPolynomial.homogeneousSubmodule (Fin 6)
      («def.parameter_space_of_cubics.projective_space_of_forms».left.residueField y) 3)) ≠ 0 := by
    intro hF0
    have hF0' : F = 0 := congrArg Subtype.val hF0
    have hQ0 : HodgeAtoms.residueCubicCoefficientMap y (e.dualBasis ()) = 0 := by
      rw [hQeq, hF0']
      apply Finset.sum_eq_zero
      intro d _
      erw [map_zero]
      let _ : Module ℂ («def.parameter_space_of_cubics.projective_space_of_forms».left.residueField y) :=
        Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
          (r_y ≫ PV.hom).appTop ≫
          (Scheme.ΓSpecIso (PV.left.residueField y)).hom).hom
      exact TensorProduct.zero_tmul _ _
    have hed0 : e.dualBasis () = 0 :=
      HodgeAtoms.residueCubicCoefficientMap_injective y (hQ0.trans (map_zero _).symm)
    have h10 : (1 : PV.left.residueField y) = 0 := by
      have := congrArg (fun g => g (e ())) hed0
      simp at this
    exact one_ne_zero h10
  have hc_inj : Function.Injective (fun g => c * g) := by
    rw [hc_eq]
    exact «def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.chart_multiplication_injective»
      («def.parameter_space_of_cubics.projective_space_of_forms».left.residueField y) ⟨F, hF⟩ hF_ne i
  have h_inj_top := h_inj_iff.mpr hc_inj
  -- Step 4: On chart `U i`, show `U i` is affine and `L_Y|_{U i} ≅ 𝒪_{U i}`,
  -- then propagate injectivity from `Γ(Y, U i)` to all opens of `U i` via localization.
  let Z : Scheme := (U i).toScheme
  let p_base : Y ⟶ Spec (PV.left.residueField y) := pullback.fst r_y p1
  -- 4a: `Z = (U i).toScheme` is affine because `Z ≅ pullback (r_y ≫ PV.hom) ((U_P5 i).ι ≫ P5.hom)`
  -- and both `Spec K` and `U_P5 i` are affine over `Spec ℂ`.
  have hU_P5_aff : IsAffineOpen (U_P5 i) :=
    @Proj.isAffineOpen_basicOpen _ _ _ _ _ ℬ MvPolynomial.gradedAlgebra (MvPolynomial.X i) 1
      (MvPolynomial.isHomogeneous_X ℂ i) Nat.zero_lt_one
  have : IsAffine (U_P5 i).toScheme := hU_P5_aff
  have hrange3 : Set.range ((U i).ι ≫ p_proj) ⊆ (U_P5 i).ι.opensRange := by
    rintro x ⟨z, rfl⟩
    rw [Scheme.Opens.opensRange_ι]
    exact z.2
  let p_proj_i : Z ⟶ (U_P5 i).toScheme :=
    IsOpenImmersion.lift (U_P5 i).ι ((U i).ι ≫ p_proj) hrange3
  have hp_proj_i : p_proj_i ≫ (U_P5 i).ι = (U i).ι ≫ p_proj :=
    IsOpenImmersion.lift_fac (U_P5 i).ι ((U i).ι ≫ p_proj) hrange3
  have hZ_aff : IsAffine Z := by
    let Q := pullback (r_y ≫ PV.hom) ((U_P5 i).ι ≫ P5.hom)
    have hsq1 : ((U i).ι ≫ p_base) ≫ (r_y ≫ PV.hom) = p_proj_i ≫ ((U_P5 i).ι ≫ P5.hom) := by
      rw [Category.assoc, ← Category.assoc p_base, pullback.condition,
        Category.assoc p_fiber, pullback.condition, ← Category.assoc, ← Category.assoc,
        ← Category.assoc p_proj_i, hp_proj_i]
      rfl
    let toQ : Z ⟶ Q := pullback.lift ((U i).ι ≫ p_base) p_proj_i hsq1
    have hsq2 : (pullback.fst (r_y ≫ PV.hom) ((U_P5 i).ι ≫ P5.hom) ≫ r_y) ≫ PV.hom =
        (pullback.snd (r_y ≫ PV.hom) ((U_P5 i).ι ≫ P5.hom) ≫ (U_P5 i).ι) ≫ P5.hom := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    let toP : Q ⟶ P := pullback.lift (pullback.fst _ _ ≫ r_y) (pullback.snd _ _ ≫ (U_P5 i).ι) hsq2
    have hsq3 : pullback.fst (r_y ≫ PV.hom) ((U_P5 i).ι ≫ P5.hom) ≫ r_y = toP ≫ p1 := by
      simp [toP, p1]
    let toY : Q ⟶ Y := pullback.lift (pullback.fst _ _) toP hsq3
    have htoY_proj : toY ≫ p_proj = pullback.snd _ _ ≫ (U_P5 i).ι := by
      simp [toY, toP, p_proj, p_fiber, p2]
    have hrangeQ : Set.range toY ⊆ (U i).ι.opensRange := by
      rintro x ⟨q, rfl⟩
      rw [Scheme.Opens.opensRange_ι]
      change p_proj (toY q) ∈ U_P5 i
      have hq : p_proj (toY q) = (U_P5 i).ι (pullback.snd (r_y ≫ PV.hom) ((U_P5 i).ι ≫ P5.hom) q) :=
        congrArg (fun f => f q) htoY_proj
      rw [hq]
      exact (pullback.snd (r_y ≫ PV.hom) ((U_P5 i).ι ≫ P5.hom) q).2
    let fromQ : Q ⟶ Z := IsOpenImmersion.lift (U i).ι toY hrangeQ
    have hfromQ : fromQ ≫ (U i).ι = toY := IsOpenImmersion.lift_fac (U i).ι toY hrangeQ
    let eQ : Z ≅ Q :=
      { hom := toQ
        inv := fromQ
        hom_inv_id := by
          rw [← cancel_mono (U i).ι, Category.assoc, hfromQ, Category.id_comp]
          apply pullback.hom_ext
          · simp [toQ, toY, p_base]
          · apply pullback.hom_ext
            · simp [toQ, toY, toP, p1, p_base, pullback.condition]
            · simp [toQ, toY, toP, p2, p_fiber, hp_proj_i, p_proj]
        inv_hom_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hfromQ]
            simp [toY, p_base]
          · rw [Category.assoc, pullback.lift_snd, ← cancel_mono (U_P5 i).ι, Category.assoc,
              hp_proj_i, ← Category.assoc, hfromQ, htoY_proj, Category.id_comp] }
    have : IsAffineHom (r_y ≫ PV.hom) := inferInstance
    have : IsAffine Q := inferInstance
    exact @IsAffine.of_isIso _ _ eQ.hom eQ.isIso_hom inferInstance
  have : IsAffine Z := hZ_aff
  -- 4b: Trivialize `L_Y|_{U i} ≅ 𝟙_ Z.Modules` using `iso_O1`, `local_trivialization` on `O3`,
  -- and `pullback_tensor`.
  let O3 : P5.left.Modules := @Proj.twistingSheaf _ _ _ _ _ ℬ MvPolynomial.gradedAlgebra 3
  let fr3 : Γ(O3, ⊤) :=
    AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := (3 * 1 : ℕ)) rfl ⊤
      ⟨(MvPolynomial.X i) ^ 3, MvPolynomial.isHomogeneous_X_pow i 3⟩
  have htriv3 :=
    (HodgeAtoms.«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator.local_trivialization»
      ℬ (MvPolynomial.isHomogeneous_X ℂ i) 3 fr3 (fun _ => rfl) le_rfl).1
  let φ_O3 : (Scheme.Modules.restrictFunctor (U_P5 i).ι).obj (𝟙_ P5.left.Modules) ⟶
      (Scheme.Modules.restrictFunctor (U_P5 i).ι).obj O3 :=
    (Scheme.Modules.restrictFunctor (U_P5 i).ι).map
      (show 𝟙_ P5.left.Modules ⟶ O3 from (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop O3).symm fr3)
  have hφ3_iso : IsIso φ_O3 := by
    have : ∀ W : Opposite (U_P5 i).toScheme.Opens,
        IsIso (((Scheme.Modules.toPresheaf _).map φ_O3).app W) := by
      intro W
      have hWle : (U_P5 i).ι ''ᵁ W.unop ≤ U_P5 i := by
        intro x hx
        rcases hx with ⟨z, _, rfl⟩
        exact z.2
      have hbij := htriv3 ((U_P5 i).ι ''ᵁ W.unop) hWle
      refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
      have hfun : ⇑(ConcreteCategory.hom (((Scheme.Modules.toPresheaf ↑(U_P5 i)).map φ_O3).app W)) =
          fun s : Γ(P5.left, (U_P5 i).ι ''ᵁ W.unop) =>
            s • O3.presheaf.map (homOfLE le_top : (U_P5 i).ι ''ᵁ W.unop ⟶ ⊤).op fr3 := by
        funext s
        exact Scheme.Modules.unitHomEquivTop_symm_val_app O3 fr3 ((U_P5 i).ι ''ᵁ W.unop) s
      rw [hfun]
      exact hbij
    have : IsIso ((Scheme.Modules.toPresheaf _).map φ_O3) :=
      NatIso.isIso_of_isIso_app _
    exact isIso_of_reflects_iso φ_O3 (Scheme.Modules.toPresheaf _)
  let g_i : Z ⟶ P := (U i).ι ≫ p_fiber
  have hg1 : g_i ≫ p1 = ((U i).ι ≫ p_base) ≫ r_y := by
    simp only [g_i, Category.assoc, p_base, p_fiber, pullback.condition]
  have hg2 : g_i ≫ p2 = p_proj_i ≫ (U_P5 i).ι := by
    rw [hp_proj_i]; rfl
  let A_i : Z.Modules := (Scheme.Modules.pullback g_i).obj ((Scheme.Modules.pullback p1).obj O1)
  let B_i : Z.Modules := (Scheme.Modules.pullback g_i).obj ((Scheme.Modules.pullback p2).obj O3)
  let eA_i : A_i ≅ 𝟙_ Z.Modules :=
    ((Scheme.Modules.pullbackComp g_i p1).app O1) ≪≫
      ((Scheme.Modules.pullbackCongr hg1).app O1) ≪≫
      ((Scheme.Modules.pullbackComp ((U i).ι ≫ p_base) r_y).symm.app O1) ≪≫
      (Scheme.Modules.pullback ((U i).ι ≫ p_base)).mapIso iso_O1.symm ≪≫
      Scheme.Modules.pullbackObjUnitIso ((U i).ι ≫ p_base)
  let eB_i : B_i ≅ 𝟙_ Z.Modules :=
    ((Scheme.Modules.pullbackComp g_i p2).app O3) ≪≫
      ((Scheme.Modules.pullbackCongr hg2).app O3) ≪≫
      ((Scheme.Modules.pullbackComp p_proj_i (U_P5 i).ι).symm.app O3) ≪≫
      (Scheme.Modules.pullback p_proj_i).mapIso
        (((Scheme.Modules.restrictFunctorIsoPullback (U_P5 i).ι).symm.app O3) ≪≫
          (asIso φ_O3).symm ≪≫
          ((Scheme.Modules.restrictFunctorIsoPullback (U_P5 i).ι).app (𝟙_ P5.left.Modules))) ≪≫
      ((Scheme.Modules.pullbackComp p_proj_i (U_P5 i).ι).app (𝟙_ P5.left.Modules)) ≪≫
      Scheme.Modules.pullbackObjUnitIso (p_proj_i ≫ (U_P5 i).ι)
  obtain ⟨θ_tensor, _⟩ :=
    «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor»
      g_i ((Scheme.Modules.pullback p1).obj O1) ((Scheme.Modules.pullback p2).obj O3)
  let eL : (Scheme.Modules.restrictFunctor (U i).ι).obj L_Y ≅ 𝟙_ Z.Modules :=
    ((Scheme.Modules.restrictFunctorIsoPullback (U i).ι).app L_Y) ≪≫
      ((Scheme.Modules.pullbackComp (U i).ι p_fiber).app E.1) ≪≫
      θ_tensor ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft Z.sheaf eA_i ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight Z.sheaf eB_i ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoLeft Z.sheaf (𝟙_ Z.Modules)
  -- 4c: Conjugate `(restrictFunctor (U i).ι).map fY` to `ψ : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules`
  -- and apply `h_affine_mono`.
  let u_iso : 𝟙_ Z.Modules ≅ (Scheme.Modules.restrictFunctor (U i).ι).obj (𝟙_ Y.Modules) :=
    (Scheme.Modules.pullbackObjUnitIso (U i).ι).symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback (U i).ι).symm.app (𝟙_ Y.Modules))
  let ψ : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules :=
    u_iso.hom ≫ (Scheme.Modules.restrictFunctor (U i).ι).map fY ≫ eL.hom
  have hψ_top_inj : Function.Injective (ψ.app ⊤) := by
    have hu_inj : Function.Injective (u_iso.hom.app ⊤) :=
      ((ConcreteCategory.isIso_iff_bijective _).mp
        (inferInstance : IsIso (((Scheme.Modules.toPresheaf Z).map u_iso.hom).app (Opposite.op ⊤)))).1
    have heL_inj : Function.Injective (eL.hom.app ⊤) :=
      ((ConcreteCategory.isIso_iff_bijective _).mp
        (inferInstance : IsIso (((Scheme.Modules.toPresheaf Z).map eL.hom).app (Opposite.op ⊤)))).1
    have hfY_top_inj : Function.Injective (((Scheme.Modules.restrictFunctor (U i).ι).map fY).app ⊤) := by
      intro g₁ g₂ hg
      let eTop : (U i).ι ''ᵁ (⊤ : Z.Opens) = U i := (U i).ι_image_top
      have h1 : Y.presheaf.map (eqToHom eTop.symm).op g₁ =
          Y.presheaf.map (eqToHom eTop.symm).op g₂ := by
        apply h_inj_top
        have hnat : ∀ g : Γ(Y, (U i).ι ''ᵁ ⊤),
            L_Y.presheaf.map (eqToHom eTop.symm).op
              (((Scheme.Modules.restrictFunctor (U i).ι).map fY).app ⊤ g) =
            (Y.presheaf.map (eqToHom eTop.symm).op g) •
              L_Y.presheaf.map (homOfLE le_top : U i ⟶ ⊤).op σ_Y := by
          intro g
          have hval : ((Scheme.Modules.restrictFunctor (U i).ι).map fY).app ⊤ g =
              g • L_Y.presheaf.map (homOfLE le_top : (U i).ι ''ᵁ ⊤ ⟶ ⊤).op σ_Y :=
            Scheme.Modules.unitHomEquivTop_symm_val_app L_Y σ_Y ((U i).ι ''ᵁ ⊤) g
          rw [hval]
          erw [L_Y.val.map_smul]
          congr 1
          change (L_Y.presheaf.map (homOfLE le_top : (U i).ι ''ᵁ ⊤ ⟶ ⊤).op ≫
            L_Y.presheaf.map (eqToHom eTop.symm).op) σ_Y = _
          rw [← Functor.map_comp]
          rfl
        have := congrArg (L_Y.presheaf.map (eqToHom eTop.symm).op) hg
        rw [hnat g₁, hnat g₂] at this
        exact this
      have h2 := congrArg (Y.presheaf.map (eqToHom eTop).op) h1
      change (Y.presheaf.map (eqToHom eTop.symm).op ≫ Y.presheaf.map (eqToHom eTop).op) g₁ =
        (Y.presheaf.map (eqToHom eTop.symm).op ≫ Y.presheaf.map (eqToHom eTop).op) g₂ at h2
      rw [← CategoryTheory.Functor.map_comp] at h2
      simp only [← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id] at h2
      exact h2
    have hcomp_app : ⇑(ψ.app ⊤) = (eL.hom.app ⊤) ∘
        (((Scheme.Modules.restrictFunctor (U i).ι).map fY).app ⊤) ∘ (u_iso.hom.app ⊤) := by
      funext x
      simp [ψ]
    rw [hcomp_app]
    exact heL_inj.comp (hfY_top_inj.comp hu_inj)
  have hψ_mono : Mono ψ := h_affine_mono ψ hψ_top_inj
  have hfac : (Scheme.Modules.restrictFunctor (U i).ι).map fY =
      u_iso.inv ≫ ψ ≫ eL.inv := by
    simp [ψ]
  change Mono ((Scheme.Modules.restrictFunctor (U i).ι).map fY)
  rw [hfac]
  exact mono_comp _ _

end
