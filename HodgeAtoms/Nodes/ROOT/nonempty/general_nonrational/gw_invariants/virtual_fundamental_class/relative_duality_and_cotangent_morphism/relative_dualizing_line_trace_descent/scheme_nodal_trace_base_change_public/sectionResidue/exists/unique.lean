module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.residue

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.frameChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.baseChangeIsoOpenImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.quotientSnoc

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))


set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "U[" X "]" => SheafOfModules.unit (X).ringCatSheaf


/-- Two differential presentations on a fixed affine open give the same Koszul map. -/
theorem sectionResidueChart_unique {R : Type u} [CommRing R] {C : Scheme.{u}}
    (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f] (s : Spec (CommRingCat.of R) ⟶ C)
    (hs : s ≫ f = 𝟙 _) {B : CommRingCat.{u}} (a : Spec B ⟶ C) [IsOpenImmersion a]
    (τ τ' : L[a].obj (R[s].obj ((D[Spec (CommRingCat.of R), -1]).obj U[Spec (CommRingCat.of R)])) ⟶ L[a].obj ((D[C, -1 - (1 : ℕ)]).obj ω[f]))
    (h : ∃ (j : Spec B ⟶ f.smoothLocus.toScheme) (_ : IsOpenImmersion j)
      (e : a = j ≫ f.smoothLocus.ι) (t : B)
      (k : V[B, fun _ : Fin 1 => t] ⟶ Spec (CommRingCat.of R))
      (sq : IsPullback k quot[B, fun _ : Fin 1 => t] s a)
      (ℓ : (pullback a).obj ω[f] ≅ tilde (ModuleCat.of B B)),
      t ∈ nonZeroDivisors B ∧
      IsNodalFrameOfDifferential f j ((Scheme.Modules.pullbackCongr e.symm).app ω[f] ≪≫ ℓ) t ∧
      IsSchemeAffineKoszulMap s _ ω[f] (fun _ : Fin 1 => t) a k sq (structureSheafFrame k) ℓ τ)
    (h' : ∃ (j : Spec B ⟶ f.smoothLocus.toScheme) (_ : IsOpenImmersion j)
      (e : a = j ≫ f.smoothLocus.ι) (t : B)
      (k : V[B, fun _ : Fin 1 => t] ⟶ Spec (CommRingCat.of R))
      (sq : IsPullback k quot[B, fun _ : Fin 1 => t] s a)
      (ℓ : (pullback a).obj ω[f] ≅ tilde (ModuleCat.of B B)),
      t ∈ nonZeroDivisors B ∧
      IsNodalFrameOfDifferential f j ((Scheme.Modules.pullbackCongr e.symm).app ω[f] ≪≫ ℓ) t ∧
      IsSchemeAffineKoszulMap s _ ω[f] (fun _ : Fin 1 => t) a k sq (structureSheafFrame k) ℓ τ') : τ = τ' := by
  rcases h with ⟨j₁, hj₁, e₁, t₁, k₁, sq₁, ℓ₁, ht₁, hf₁, hτ₁⟩
  rcases h' with ⟨j₂, hj₂, e₂, t₂, k₂, sq₂, ℓ₂, ht₂, hf₂, hτ₂⟩
  -- Step 1a: Identify j₁ = j₂ by cancellation of the monomorphism f.smoothLocus.ι.
  obtain rfl : j₁ = j₂ := (cancel_mono f.smoothLocus.ι).mp (e₁.symm.trans e₂)
  -- Step 1b: Identify the two ideals via the unique pullback isomorphism over Spec B.
  let r₁ : Fin 1 → B := fun _ => t₁
  let r₂ : Fin 1 → B := fun _ => t₂
  let I₁ : Ideal B := Ideal.span (Set.range (dotProductEquiv B (Fin 1) r₁))
  let I₂ : Ideal B := Ideal.span (Set.range (dotProductEquiv B (Fin 1) r₂))
  have hI : I₁ = I₂ := by
    let eV : V[B, r₁] ≅ V[B, r₂] := IsPullback.isoIsPullback _ _ sq₁ sq₂
    have hV_hom : eV.hom ≫ quot[B, r₂] = quot[B, r₁] :=
      IsPullback.isoIsPullback_hom_snd _ _ sq₁ sq₂
    have hV_inv : eV.inv ≫ quot[B, r₁] = quot[B, r₂] :=
      IsPullback.isoIsPullback_inv_snd _ _ sq₁ sq₂
    let φ₁ : CommRingCat.of (B ⧸ I₂) ⟶ CommRingCat.of (B ⧸ I₁) :=
      (Spec.fullyFaithful.preimage (X := op (CommRingCat.of (B ⧸ I₁)))
        (Y := op (CommRingCat.of (B ⧸ I₂))) eV.hom).unop
    let φ₂ : CommRingCat.of (B ⧸ I₁) ⟶ CommRingCat.of (B ⧸ I₂) :=
      (Spec.fullyFaithful.preimage (X := op (CommRingCat.of (B ⧸ I₂)))
        (Y := op (CommRingCat.of (B ⧸ I₁))) eV.inv).unop
    have hφ₁_map : Spec.map φ₁ = eV.hom := Spec.fullyFaithful.map_preimage eV.hom
    have hφ₂_map : Spec.map φ₂ = eV.inv := Spec.fullyFaithful.map_preimage eV.inv
    have hφ₁ : CommRingCat.ofHom (Ideal.Quotient.mk I₂) ≫ φ₁ =
        CommRingCat.ofHom (Ideal.Quotient.mk I₁) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hφ₁_map]
      exact hV_hom
    have hφ₂ : CommRingCat.ofHom (Ideal.Quotient.mk I₁) ≫ φ₂ =
        CommRingCat.ofHom (Ideal.Quotient.mk I₂) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hφ₂_map]
      exact hV_inv
    ext x
    constructor
    · intro hx
      rw [← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
      have hx' := ConcreteCategory.congr_hom hφ₂ x
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_ofHom] at hx'
      rw [← hx', hx, map_zero]
    · intro hx
      rw [← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
      have hx' := ConcreteCategory.congr_hom hφ₁ x
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_ofHom] at hx'
      rw [← hx', hx, map_zero]
  -- Step 1c: Transport k and structureSheafFrame along hI using Mono s.
  have : Mono s := (IsSplitMono.mk' ⟨f, hs⟩).mono
  have hk_and_frame :
      ∀ (J₁ J₂ : Ideal B) (hJ : J₁ = J₂)
        (k₁' : Spec (CommRingCat.of (B ⧸ J₁)) ⟶ Spec (CommRingCat.of R))
        (k₂' : Spec (CommRingCat.of (B ⧸ J₂)) ⟶ Spec (CommRingCat.of R)),
        k₁' ≫ s = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J₁)) ≫ a →
        k₂' ≫ s = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J₂)) ≫ a →
        HEq k₁' k₂' ∧ HEq (structureSheafFrame k₁') (structureSheafFrame k₂') := by
    rintro J _ rfl k₁' k₂' h1 h2
    have hk : k₁' = k₂' := (cancel_mono s).mp (h1.trans h2.symm)
    subst hk
    exact ⟨HEq.rfl, HEq.rfl⟩
  obtain ⟨hk, hframe⟩ := hk_and_frame I₁ I₂ hI k₁ k₂ sq₁.w sq₂.w
  -- Step 2a: Write t₂ = u * t₁ and define scalar G on Fin 1 → B with det G = u.
  have hI₁_eq : I₁ = Ideal.span ({t₁} : Set B) := by
    dsimp [I₁, r₁]
    rw [span_range_dotProductEquiv_eq, Set.range_const]
  have hI₂_eq : I₂ = Ideal.span ({t₂} : Set B) := by
    dsimp [I₂, r₂]
    rw [span_range_dotProductEquiv_eq, Set.range_const]
  have ht₂_mem : t₂ ∈ Ideal.span ({t₁} : Set B) := by
    rw [← hI₁_eq, hI, hI₂_eq]
    exact Ideal.subset_span rfl
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ht₂_mem
  have ht₂_eq : t₂ = u * t₁ := by rw [hu, mul_comm]
  let G : (Fin 1 → B) →ₗ[B] (Fin 1 → B) := u • LinearMap.id
  have hG : (dotProductEquiv B (Fin 1) r₁) ∘ₗ G = dotProductEquiv B (Fin 1) r₂ := by
    ext v
    simp only [LinearMap.comp_apply, G, LinearMap.smul_apply, LinearMap.id_apply,
      dotProductEquiv_apply_apply, dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
      r₁, r₂, ht₂_eq]
    ring
  have hdetG : LinearMap.det G = u := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun B (Fin 1)), Matrix.det_fin_one]
    simp [G]
  -- Step 2b: Read ℓ₁⁻¹ ≪≫ ℓ₂ through tilde.fullyFaithfulFunctor as multiplication by y.
  let ψ : ModuleCat.of B B ≅ ModuleCat.of B B :=
    (tilde.fullyFaithfulFunctor (R := CommRingCat.of B)).preimageIso (ℓ₁.symm ≪≫ ℓ₂)
  have hψ_map : (tilde.functor (CommRingCat.of B)).mapIso ψ = ℓ₁.symm ≪≫ ℓ₂ :=
    Iso.ext ((tilde.fullyFaithfulFunctor (R := CommRingCat.of B)).map_preimage (ℓ₁.symm ≪≫ ℓ₂).hom)
  have hℓ₂ : ℓ₁ ≪≫ (tilde.functor (CommRingCat.of B)).mapIso ψ = ℓ₂ := by
    rw [hψ_map]
    exact Iso.ext (ℓ₁.hom_inv_id_assoc ℓ₂.hom)
  let y : B := ψ.hom (1 : B)
  have hψ : ψ.hom = y • 𝟙 (ModuleCat.of B B) := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun b => ?_
    change ψ.hom b = y * b
    have hsm := ψ.hom.hom.map_smul b (1 : B)
    simp only [smul_eq_mul, mul_one] at hsm
    rw [hsm, mul_comm]
  -- Step 2c: Use IsNodalFrameOfDifferential, IsFrameOfSection, affineChartDifferential_eq and
  -- Leibniz to show y * u ≡ 1 mod I₂.
  have hframe_relation :
      ∀ {P : Scheme.{u}} {A : CommRingCat.{u}} (j : Spec A ⟶ P) [IsOpenImmersion j]
        {M : P.Modules}
        (Φ₁ Φ₂ : (pullback j).obj M ≅ tilde (ModuleCat.of A A))
        (ψ' : ModuleCat.of A A ≅ ModuleCat.of A A)
        (_ : Φ₂.hom = Φ₁.hom ≫ (tilde.functor A).map ψ'.hom)
        (u' t' : A) (w₁ w₂ wu : Γ(M, j ''ᵁ ⊤))
        (_ : w₂ = affineChartSection j u' • w₁ + affineChartSection j t' • wu)
        (_ : IsFrameOfSection j Φ₁ w₁) (_ : IsFrameOfSection j Φ₂ w₂),
        ∃ z : A, (1 : A) = u' * ψ'.hom (1 : A) + t' * z := by
    intro P A j _ M Φ₁ Φ₂ ψ' hΦ u' t' w₁ w₂ wu hw h1 h2
    have hf₁' := (isFrameOfSection_iff j Φ₁ w₁).mp h1
    have hf₂' := (isFrameOfSection_iff j Φ₂ w₂).mp h2
    let toTop (x : A) : Γ(tilde (ModuleCat.of A A), ⊤) :=
      tilde.toOpen (ModuleCat.of A A) ⊤ x
    have htoTop_bij : Function.Bijective toTop :=
      (ConcreteCategory.isIso_iff_bijective (tilde.toOpen (ModuleCat.of A A) ⊤)).mp inferInstance
    have htoTop_smul (c x : A) :
        ((Scheme.ΓSpecIso A).inv c) • toTop x = toTop (c * x) := by
      have hsm : ((Scheme.ΓSpecIso A).inv c) • toTop x = c • toTop x := by
        rw [Scheme.Modules.smul_Spec_def,
          show (⊤ : (Spec A).Opens).leTop = 𝟙 ⊤ from Subsingleton.elim _ _, op_id,
          CategoryTheory.Functor.map_id]
        rfl
      rw [hsm]
      exact ((tilde.toOpen (ModuleCat.of A A) ⊤).hom.map_smul c x).symm
    have htoTop_add (x₁ x₂ : A) : toTop x₁ + toTop x₂ = toTop (x₁ + x₂) :=
      ((tilde.toOpen (ModuleCat.of A A) ⊤).hom.map_add x₁ x₂).symm
    have htoTop_map (x : A) :
        ((tilde.functor A).map ψ'.hom).app ⊤ (toTop x) = toTop (ψ'.hom x) :=
      congrArg (fun g : ModuleCat.of A A ⟶ _ => g x) (tilde.toOpen_map_app ψ'.hom ⊤)
    have happLE (c : A) :
        j.appLE (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge (affineChartSection j c) =
          (Scheme.ΓSpecIso A).inv c := by
      rw [affineChartSection_eq]
      change ((j.appIso ⊤).inv ≫ j.appLE (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge)
        ((Scheme.ΓSpecIso A).inv c) = _
      rw [Scheme.Hom.appIso_inv_appLE]
      simp
    let p := j.pullbackSectionsLE M (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge
    have hp₂ : p w₂ = (Scheme.ΓSpecIso A).inv u' • p w₁ + (Scheme.ΓSpecIso A).inv t' • p wu := by
      calc p w₂ = p (affineChartSection j u' • w₁ + affineChartSection j t' • wu) :=
            congrArg p hw
        _ = p (affineChartSection j u' • w₁) + p (affineChartSection j t' • wu) :=
            p.map_add _ _
        _ = (j.appLE (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge (affineChartSection j u')) • p w₁ +
              (j.appLE (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge (affineChartSection j t')) • p wu :=
            congrArg₂ (· + ·) (p.map_smulₛₗ _ _) (p.map_smulₛₗ _ _)
        _ = (Scheme.ΓSpecIso A).inv u' • p w₁ + (Scheme.ΓSpecIso A).inv t' • p wu :=
            congrArg₂ (· + ·) (congrArg (· • p w₁) (happLE u')) (congrArg (· • p wu) (happLE t'))
    have hΦ₂_w₁ : Φ₂.hom.app ⊤ (p w₁) = toTop (ψ'.hom (1 : A)) := by
      have hcomp : Φ₂.hom.app ⊤ (p w₁) =
          ((tilde.functor A).map ψ'.hom).app ⊤ (Φ₁.hom.app ⊤ (p w₁)) := by
        rw [hΦ]
        rfl
      rw [hcomp, hf₁']
      exact htoTop_map (1 : A)
    obtain ⟨z, hz⟩ := htoTop_bij.2 (Φ₂.hom.app ⊤ (p wu))
    have h1_eq : toTop (1 : A) = toTop (u' * ψ'.hom (1 : A) + t' * z) := by
      calc toTop (1 : A)
          = Φ₂.hom.app ⊤ (p w₂) := hf₂'.symm
        _ = Φ₂.hom.app ⊤ ((Scheme.ΓSpecIso A).inv u' • p w₁ +
              (Scheme.ΓSpecIso A).inv t' • p wu) := congrArg (Φ₂.hom.app ⊤) hp₂
        _ = (Scheme.ΓSpecIso A).inv u' • Φ₂.hom.app ⊤ (p w₁) +
              (Scheme.ΓSpecIso A).inv t' • Φ₂.hom.app ⊤ (p wu) := by
            rw [map_add]
            exact congrArg₂ (· + ·)
              ((Φ₂.hom.val.app (op ⊤)).hom.map_smul _ _)
              ((Φ₂.hom.val.app (op ⊤)).hom.map_smul _ _)
        _ = (Scheme.ΓSpecIso A).inv u' • toTop (ψ'.hom (1 : A)) +
              (Scheme.ΓSpecIso A).inv t' • toTop z := by
            rw [hΦ₂_w₁, ← hz]
        _ = toTop (u' * ψ'.hom (1 : A)) + toTop (t' * z) := by
            rw [htoTop_smul, htoTop_smul]
        _ = toTop (u' * ψ'.hom (1 : A) + t' * z) := htoTop_add _ _
    exact ⟨z, htoTop_bij.1 h1_eq⟩
  have hyu : Ideal.Quotient.mk I₂ (y * u) = 1 := by
    let Φ₁ : (pullback j₁).obj ((pullback f.smoothLocus.ι).obj ω[f]) ≅ tilde (ModuleCat.of B B) :=
      (pullbackComp j₁ f.smoothLocus.ι).app ω[f] ≪≫
        ((Scheme.Modules.pullbackCongr e₁.symm).app ω[f] ≪≫ ℓ₁)
    let Φ₂ : (pullback j₁).obj ((pullback f.smoothLocus.ι).obj ω[f]) ≅ tilde (ModuleCat.of B B) :=
      (pullbackComp j₁ f.smoothLocus.ι).app ω[f] ≪≫
        ((Scheme.Modules.pullbackCongr e₂.symm).app ω[f] ≪≫ ℓ₂)
    have hΦ₂ : Φ₂.hom = Φ₁.hom ≫ ((tilde.functor B).map ψ.hom) := by
      have he : e₂ = e₁ := rfl
      dsimp only [Φ₁, Φ₂]
      rw [he, ← hℓ₂]
      exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm
    have hdiff_mul :
        affineChartDifferential (f.smoothLocus.ι ≫ f) j₁ t₂ =
          affineChartSection j₁ u • affineChartDifferential (f.smoothLocus.ι ≫ f) j₁ t₁ +
            affineChartSection j₁ t₁ • affineChartDifferential (f.smoothLocus.ι ≫ f) j₁ u := by
      have hsec : affineChartSection j₁ t₂ =
          affineChartSection j₁ u * affineChartSection j₁ t₁ := by
        rw [ht₂_eq, affineChartSection_eq, affineChartSection_eq, affineChartSection_eq, map_mul]
      refine (affineChartDifferential_eq (f.smoothLocus.ι ≫ f) j₁ t₂).trans ?_
      refine (congrArg _ hsec).trans ?_
      refine (PresheafOfModulesOfCommRing.Derivation.d_mul _ _ _).trans ?_
      exact congrArg₂ (· + ·)
        (congrArg (affineChartSection j₁ u • ·)
          (affineChartDifferential_eq (f.smoothLocus.ι ≫ f) j₁ t₁).symm)
        (congrArg (affineChartSection j₁ t₁ • ·)
          (affineChartDifferential_eq (f.smoothLocus.ι ≫ f) j₁ u).symm)
    let ι₀ := (schemeNodalDualizingLine_smoothLocusIso (𝟙 _) f f (Category.comp_id f)).inv.val.app
      (op (j₁ ''ᵁ ⊤))
    let w₁ := ι₀ (affineChartDifferential (f.smoothLocus.ι ≫ f) j₁ t₁)
    let w₂ := ι₀ (affineChartDifferential (f.smoothLocus.ι ≫ f) j₁ t₂)
    let wu := ι₀ (affineChartDifferential (f.smoothLocus.ι ≫ f) j₁ u)
    have hw₂ : w₂ = affineChartSection j₁ u • w₁ + affineChartSection j₁ t₁ • wu := by
      dsimp only [w₂, w₁, wu]
      exact (congrArg ι₀ hdiff_mul).trans (by rw [map_add, map_smul, map_smul])
    obtain ⟨z, h1_ring⟩ := hframe_relation j₁ Φ₁ Φ₂ ψ hΦ₂ u t₁ w₁ w₂ wu hw₂
      ((isNodalFrameOfDifferential_iff _ _ _ _).mp hf₁)
      ((isNodalFrameOfDifferential_iff _ _ _ _).mp hf₂)
    have hmem : y * u - 1 ∈ I₂ := by
      rw [← hI, hI₁_eq, Ideal.mem_span_singleton]
      refine ⟨-z, ?_⟩
      change y * u - 1 = t₁ * -z
      linear_combination -h1_ring
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I₂), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  -- Step 3: Apply IsSchemeAffineKoszulMap.frameChange and conclude by existsUnique.
  have hreg₂ : RingTheory.Sequence.IsWeaklyRegular B (List.ofFn r₂) := by
    rw [List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isWeaklyRegular_singleton_iff,
      isSMulRegular_iff_right_eq_zero_of_smul]
    exact (mem_nonZeroDivisors_iff.mp ht₂).1
  let θ : ModuleCat.of (B ⧸ I₂) (ULift.{u} (B ⧸ I₂)) ≅
      ModuleCat.of (B ⧸ I₂) (ULift.{u} (B ⧸ I₂)) := Iso.refl _
  have hθ : θ.hom = Ideal.Quotient.mk I₂ (y * LinearMap.det G) • 𝟙 _ := by
    rw [hdetG, hyu, one_smul]
    rfl
  have hτ₁' := IsSchemeAffineKoszulMap.frameChange s _ ω[f] r₁ r₂ hI G hG hreg₂ a k₁ k₂ hk
    sq₁ sq₂ (structureSheafFrame k₁) (structureSheafFrame k₂) hframe ℓ₁ y ψ hψ θ hθ τ hτ₁
  have hθ_map : structureSheafFrame k₂ ≪≫
      (tilde.functor (CommRingCat.of
        (B ⧸ Ideal.span (Set.range (dotProductEquiv B (Fin 1) r₂))))).mapIso θ =
      structureSheafFrame k₂ := by
    apply Iso.ext
    change (structureSheafFrame k₂).hom ≫ tilde.map (𝟙 _) = (structureSheafFrame k₂).hom
    rw [tilde.map_id, Category.comp_id]
  have hτ₁'' : IsSchemeAffineKoszulMap s _ ω[f] r₂ a k₂ sq₂ (structureSheafFrame k₂) ℓ₂ τ :=
    (congrArg₂ (fun α β => IsSchemeAffineKoszulMap s _ ω[f] r₂ a k₂ sq₂ α β τ) hθ_map hℓ₂).mp hτ₁'
  exact (IsSchemeAffineKoszulMap.existsUnique s _ ω[f] r₂ a k₂ sq₂ (structureSheafFrame k₂) ℓ₂
    hreg₂ (isSchemeAffineBaseChangeMap_isIso_of_isOpenImmersion s _ r₂ a k₂ sq₂
      (structureSheafFrame k₂))).unique hτ₁'' hτ₂

end HodgeAtoms
