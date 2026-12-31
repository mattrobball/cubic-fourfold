module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.AlgebraicTopology.Singular.Relative

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.Singular

universe u

namespace HodgeAtoms

/-- A map of pairs `f : (X, A) → (Y, B)` that is surjective on relative cohomology in degree `n`
and injective in degree `n + 1` has this lifting property: a class `y` on `X` whose restriction
to `A` is pulled back from a class on `B` is itself pulled back from `Y`. -/
theorem pair_map_cohomology_lift {R : Type u} [Field R] {P P' : TopPair.{u}} (f : P ⟶ P') (n : ℕ)
    (hn : Function.Surjective (relativeCohomologyMap R n f))
    (hn1 : Function.Injective (relativeCohomologyMap R (n + 1) f))
    (y : Cohomology R P.fst n) (γ : Cohomology R P'.snd n)
    (h : cohomologyMap R n P.map y = cohomologyMap R n (TopPair.Hom.snd f) γ) :
    ∃ a : Cohomology R P'.fst n, cohomologyMap R n (TopPair.Hom.fst f) a = y := by
  have hinj : Function.Injective (relativeHomologyMap R n f) := by
    rw [← LinearMap.dualMap_surjective_iff]
    intro ψ
    obtain ⟨β, hβ⟩ := hn ((relativeCohomologyEquivDualHomology R P n).symm ψ)
    refine ⟨relativeCohomologyEquivDualHomology R P' n β, ?_⟩
    ext z
    have := relativeCohomologyEquivDualHomology_relativeCohomologyMap R n f β z
    rw [hβ, LinearEquiv.apply_symm_apply] at this
    exact this.symm
  have hsurj : Function.Surjective (relativeHomologyMap R (n + 1) f) := by
    rw [← LinearMap.dualMap_injective_iff]
    intro ψ₁ ψ₂ hψ
    apply (relativeCohomologyEquivDualHomology R P' (n + 1)).symm.injective
    apply hn1
    apply (relativeCohomologyEquivDualHomology R P (n + 1)).injective
    ext z
    rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap,
      relativeCohomologyEquivDualHomology_relativeCohomologyMap,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun hψ z
  let τ : relativeChainShortComplex R P ⟶ relativeChainShortComplex R P' :=
    { τ₁ := (SSetPair.chainComplexShortComplexMap (TopPair.toSSetPair.map f) (ModuleCat.of R R)).τ₁
      τ₂ := (SSetPair.chainComplexShortComplexMap (TopPair.toSSetPair.map f) (ModuleCat.of R R)).τ₂
      τ₃ := (relativeChainFunctor R).map f
      comm₁₂ := (SSetPair.chainComplexShortComplexMap (TopPair.toSSetPair.map f) (ModuleCat.of R R)).comm₁₂
      comm₂₃ := by
        rw [SSetPair.chainComplexShortComplexMap_τ₂,
          show SSet.chainComplexMap (TopPair.toSSetPair.map f).right (ModuleCat.of R R) =
            ((chainPairFunctor R).map f).right from rfl]
        simp [relativeChainShortComplex, relativeChainProjection, relativeChainFunctor] }
  have hτ₁ : τ.τ₁ = ((chainPairFunctor R).map f).left :=
    (SSetPair.chainComplexShortComplexMap_τ₁ (TopPair.toSSetPair.map f) (ModuleCat.of R R)).trans rfl
  have hτ₂ : τ.τ₂ = ((chainPairFunctor R).map f).right :=
    (SSetPair.chainComplexShortComplexMap_τ₂ (TopPair.toSSetPair.map f) (ModuleCat.of R R)).trans rfl
  have hS := relativeChainShortComplex_shortExact R P
  have hS' := relativeChainShortComplex_shortExact R P'
  have hrel : (ComplexShape.down ℕ).Rel (n + 1) n := by simp
  have e₂ := (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₂ n)
  have e₁ := (ShortComplex.moduleCat_exact_iff _).1 (hS'.homology_exact₁ (n + 1) n hrel)
  have hδ := HomologicalComplex.HomologySequence.δ_naturality τ hS hS' (n + 1) n hrel
  have hker : LinearMap.ker (homologyMap R n (TopPair.Hom.fst f)) ≤
      LinearMap.ker (cohomologyEquivDualHomology R P.fst n y) := by
    intro u hu
    have hu0 : (HomologicalComplex.homologyMap τ.τ₂ n).hom u = 0 := by
      rw [hτ₂]
      exact hu
    have c₁₂ : ∀ x, (HomologicalComplex.homologyMap τ.τ₂ n).hom
        ((HomologicalComplex.homologyMap (relativeChainShortComplex R P).f n).hom x) =
        (HomologicalComplex.homologyMap (relativeChainShortComplex R P').f n).hom
          ((HomologicalComplex.homologyMap τ.τ₁ n).hom x) := fun x => by
      have hc : HomologicalComplex.homologyMap (relativeChainShortComplex R P).f n ≫
          HomologicalComplex.homologyMap τ.τ₂ n =
          HomologicalComplex.homologyMap τ.τ₁ n ≫
            HomologicalComplex.homologyMap (relativeChainShortComplex R P').f n := by
        rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
          τ.comm₁₂]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) x
    have c₂₃ : ∀ x, (HomologicalComplex.homologyMap τ.τ₃ n).hom
        ((HomologicalComplex.homologyMap (relativeChainShortComplex R P).g n).hom x) =
        (HomologicalComplex.homologyMap (relativeChainShortComplex R P').g n).hom
          ((HomologicalComplex.homologyMap τ.τ₂ n).hom x) := fun x => by
      have hc : HomologicalComplex.homologyMap (relativeChainShortComplex R P).g n ≫
          HomologicalComplex.homologyMap τ.τ₃ n =
          HomologicalComplex.homologyMap τ.τ₂ n ≫
            HomologicalComplex.homologyMap (relativeChainShortComplex R P').g n := by
        rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
          τ.comm₂₃]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) x
    have hδ' : ∀ x, (HomologicalComplex.homologyMap τ.τ₁ n).hom
        ((hS.δ (n + 1) n hrel).hom x) =
        (hS'.δ (n + 1) n hrel).hom ((HomologicalComplex.homologyMap τ.τ₃ (n + 1)).hom x) :=
      fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hδ) x
    have hδf : ∀ x, (HomologicalComplex.homologyMap (relativeChainShortComplex R P).f n).hom
        ((hS.δ (n + 1) n hrel).hom x) = 0 := fun x =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hS.δ_comp (n + 1) n hrel)) x
    have h0 : (HomologicalComplex.homologyMap (relativeChainShortComplex R P).g n).hom u = 0 := by
      have hz : relativeHomologyMap R n f
          ((HomologicalComplex.homologyMap (relativeChainShortComplex R P).g n).hom u) = 0 := by
        refine (c₂₃ u).trans ?_
        exact (congrArg _ hu0).trans (map_zero _)
      exact hinj (hz.trans (map_zero _).symm)
    obtain ⟨v, hv⟩ := e₂ u h0
    have hv : (HomologicalComplex.homologyMap (relativeChainShortComplex R P).f n).hom v = u := hv
    have h1 : (HomologicalComplex.homologyMap (relativeChainShortComplex R P').f n).hom
        ((HomologicalComplex.homologyMap τ.τ₁ n).hom v) = 0 := by
      refine (c₁₂ v).symm.trans ?_
      exact (congrArg _ hv).trans hu0
    obtain ⟨w, hw⟩ := e₁ _ h1
    have hw : (hS'.δ (n + 1) n hrel).hom w = (HomologicalComplex.homologyMap τ.τ₁ n).hom v := hw
    obtain ⟨w', hw'⟩ := hsurj w
    have hw' : (HomologicalComplex.homologyMap τ.τ₃ (n + 1)).hom w' = w := hw'
    let v' := v - (hS.δ (n + 1) n hrel).hom w'
    have hv'1 : (HomologicalComplex.homologyMap τ.τ₁ n).hom v' = 0 := by
      have e : (HomologicalComplex.homologyMap τ.τ₁ n).hom ((hS.δ (n + 1) n hrel).hom w') =
          (HomologicalComplex.homologyMap τ.τ₁ n).hom v :=
        (hδ' w').trans ((congrArg _ hw').trans hw)
      exact (map_sub _ _ _).trans (sub_eq_zero.2 e.symm)
    have hv'2 : (HomologicalComplex.homologyMap (relativeChainShortComplex R P).f n).hom v' = u := by
      refine (map_sub _ _ _).trans ?_
      exact (congrArg₂ (· - ·) hv (hδf w')).trans (sub_zero u)
    have hv'3 : homologyMap R n (TopPair.Hom.snd f) v' = 0 := by
      rw [hτ₁] at hv'1
      exact hv'1
    have hv'4 : homologyMap R n P.map v' = u := hv'2
    change cohomologyEquivDualHomology R P.fst n y u = 0
    have e1 := cohomologyEquivDualHomology_cohomologyMap R n P.map y v'
    have e2 := cohomologyEquivDualHomology_cohomologyMap R n (TopPair.Hom.snd f) γ v'
    refine (congrArg (cohomologyEquivDualHomology R P.fst n y) hv'4.symm).trans ?_
    refine e1.symm.trans ?_
    refine (congrArg (fun c => cohomologyEquivDualHomology R P.snd n c v') h).trans ?_
    refine e2.trans ?_
    exact (congrArg _ hv'3).trans (map_zero _)
  have hmem : cohomologyEquivDualHomology R P.fst n y ∈
      LinearMap.range (homologyMap R n (TopPair.Hom.fst f)).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro u hu
    exact hker hu
  obtain ⟨a', ha'⟩ := hmem
  refine ⟨(cohomologyEquivDualHomology R P'.fst n).symm a', ?_⟩
  apply (cohomologyEquivDualHomology R P.fst n).injective
  ext z
  rw [cohomologyEquivDualHomology_cohomologyMap, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun ha' z

/-- Let `ι : Z → X` and `j : D → B` be embeddings in a commutative square with `φ : B → X` and
`π : D → Z`, with `j(D) = φ⁻¹(ι(Z))`. If the map of pairs `(B, φ⁻¹(ι(Z))) → (X, ι(Z))` given by
`φ` is bijective on relative cohomology in every degree, then a class on `B` whose pullback to
`D` comes from `Z` is itself pulled back from `X`. -/
theorem embedded_square_cohomology_lift {R : Type u} [Field R] {TX TZ TB TD : TopCat.{u}}
    (ι : TZ ⟶ TX) (j : TD ⟶ TB) (φ : TB ⟶ TX) (π : TD ⟶ TZ)
    (hι : Topology.IsEmbedding ι) (hj : Topology.IsEmbedding j)
    (hsq : π ≫ ι = j ≫ φ) (hrange : Set.range j = φ ⁻¹' Set.range ι)
    (f : TopPair.ofSubset (φ ⁻¹' Set.range ι) ⟶ TopPair.ofSubset (Set.range ι))
    (hf : TopPair.Hom.fst f = φ)
    (hrel : ∀ m, Function.Bijective (relativeCohomologyMap R m f))
    (n : ℕ) (y : Cohomology R TB n) (γ : Cohomology R TZ n)
    (h : cohomologyMap R n j y = cohomologyMap R n π γ) :
    ∃ a : Cohomology R TX n, cohomologyMap R n φ a = y := by
  let g : (TopPair.ofSubset (Set.range ι)).snd ⟶ TZ :=
    TopCat.ofHom ⟨hι.toHomeomorph.symm, hι.toHomeomorph.symm.continuous⟩
  have hmem : ∀ a : (φ ⁻¹' Set.range ι : Set TB), a.1 ∈ Set.range j := fun a => by
    rw [hrange]
    exact a.2
  let e : (TopPair.ofSubset (φ ⁻¹' Set.range ι)).snd ⟶ TD :=
    TopCat.ofHom ⟨fun a : (φ ⁻¹' Set.range ι : Set TB) => hj.toHomeomorph.symm ⟨a.1, hmem a⟩,
      hj.toHomeomorph.symm.continuous.comp (continuous_subtypeVal.subtype_mk hmem)⟩
  have hιg : ∀ a, ι (g a) = a.1 := fun a =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply a)
  have hje : ∀ a, j (e a) = a.1 := fun a =>
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨a.1, hmem a⟩)
  have he : e ≫ j = (TopPair.ofSubset (φ ⁻¹' Set.range ι)).map := by
    ext a
    exact hje a
  have hfg : TopPair.Hom.snd f ≫ g = e ≫ π := by
    ext a
    apply hι.injective
    have hw := ConcreteCategory.congr_hom (TopPair.Hom.w f) a
    have hsqa := ConcreteCategory.congr_hom hsq (e a)
    have hfa := ConcreteCategory.congr_hom hf a.1
    exact (hιg _).trans (hw.trans (hfa.trans ((congrArg φ (hje a).symm).trans hsqa.symm)))
  obtain ⟨a, ha⟩ := pair_map_cohomology_lift (R := R) f n (hrel n).2 (hrel (n + 1)).1 y
    (cohomologyMap R n g γ) (by
      have h1 := LinearMap.congr_fun (cohomologyMap_comp R n e j) y
      have h2 := LinearMap.congr_fun (cohomologyMap_comp R n e π) γ
      have h3 := LinearMap.congr_fun (cohomologyMap_comp R n (TopPair.Hom.snd f) g) γ
      rw [he] at h1
      rw [← hfg] at h2
      simp only [LinearMap.comp_apply] at h1 h2 h3
      exact h1.trans ((congrArg (cohomologyMap R n e) h).trans (h2.symm.trans h3)))
  exact ⟨a, by rw [← hf]; exact ha⟩

end HodgeAtoms
