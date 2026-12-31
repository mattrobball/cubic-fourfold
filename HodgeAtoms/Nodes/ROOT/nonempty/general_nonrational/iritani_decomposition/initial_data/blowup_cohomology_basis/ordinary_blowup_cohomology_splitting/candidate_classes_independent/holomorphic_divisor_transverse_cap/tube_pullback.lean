module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Basic
public import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.Normalized
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Slice
import TauCeti.AlgebraicTopology.Cohomology.Excision
import TauCeti.Topology.VectorBundle.Smul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.supported_cap

public section

open CategoryTheory Manifold Bundle Module Set TauCeti MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {E H G V E' H' G' V' P Z X Z' X' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace H'] [TopologicalSpace G']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  {I' : ModelWithCorners ℝ E' H'} {J' : ModelWithCorners ℝ V' G'}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]
  [TopologicalSpace Z'] [ChartedSpace H' Z'] [IsManifold I' ∞ Z']
  [TopologicalSpace X'] [ChartedSpace G' X'] [IsManifold J' ∞ X']

/-- On ambient spaces, a composite of maps of pairs is the composite of the maps. -/
private theorem fst_comp_apply {A B C : TopPair.{0}} (φ : A ⟶ B) (χ : B ⟶ C) (x : A.fst) :
    TopPair.Hom.fst (φ ≫ χ) x = TopPair.Hom.fst χ (TopPair.Hom.fst φ x) := by
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]

/-- Every class of the Thom pair of the normal bundle is the restriction to a given tube of a
relative class of `(X, X ∖ f(Z))`. -/
theorem exists_singularCohomologyMap_tube_eq (f : SmoothEmbedding I J ∞ Z X)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    {W : TopologicalSpace.Opens X}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
    (hΦ : letI := f.normalSpaceFiberBundle hn hdim
      ∀ x, (Φ (zeroSection P _ x) : X) = f x) (hf : IsClosed (range f)) {s : ℕ}
    (c : letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) s) :
    letI := f.normalSpaceFiberBundle hn hdim
    ∃ Θ : (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomology
        (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) s,
      TopPair.singularCohomologyMap ((f.tubePairIso hn hdim Φ hΦ).hom ≫
        TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ) s Θ = c := by
  let := f.normalSpaceFiberBundle hn hdim
  obtain ⟨Θ, hΘ⟩ := TopPair.surjective_singularCohomologyMap_excisionMap_of_isClosed_subset
    (R := 𝟙_ (ModuleCat.{0} ℂ)) (k := ℂ) (M := 𝟙_ (ModuleCat.{0} ℂ)) (X := TopCat.of X) W.isOpen
    hf (SmoothEmbedding.range_subset_of_apply_zeroSection f hn hdim Φ hΦ) s
    (TopPair.singularCohomologyMap (f.tubePairIso hn hdim Φ hΦ).inv s c)
  refine ⟨Θ, ?_⟩
  rw [TopPair.singularCohomologyMap_comp_apply]
  refine (congrArg _ hΘ).trans ?_
  rw [← TopPair.singularCohomologyMap_comp_apply, Iso.hom_inv_id,
    TopPair.singularCohomologyMap_id, CategoryTheory.id_apply]

/-- The restriction to a normalized tube of the relative dual class of `u` is `u`. -/
theorem singularCohomologyMap_normalizedTube_relDualClassOf [I.Boundaryless] [J.Boundaryless]
    [T2Space X] [SecondCountableTopology X] (f : SmoothEmbedding I J ∞ Z X)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    {W : TopologicalSpace.Opens X}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
    (hΦ : f.IsNormalizedTube hn hdim Φ) (hf : IsClosed (range f))
    (u : letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) (finrank ℝ P)) :
    letI := f.normalSpaceFiberBundle hn hdim
    TopPair.singularCohomologyMap ((f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).hom ≫
        TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ) (finrank ℝ P)
        (f.relDualClassOf hn hdim hf u) = u := by
  let := f.normalSpaceFiberBundle hn hdim
  have : Module.Projective ℂ (𝟙_ (ModuleCat.{0} ℂ)) :=
    inferInstanceAs (Module.Projective ℂ ℂ)
  rw [TopPair.singularCohomologyMap_comp_apply]
  refine (congrArg _ (f.singularCohomologyMap_excisionMap_relDualClassOf hn hdim hf hΦ u)).trans ?_
  rw [← TopPair.singularCohomologyMap_comp_apply, Iso.hom_inv_id,
    TopPair.singularCohomologyMap_id, CategoryTheory.id_apply]

/-- **Pullback of a class supported on a tube along a map of submanifolds.** Let `F : X → X'` map
the image `W` of a normalized tube of `f` into the image `W'` of a normalized tube of `f'`,
satisfy `F ∘ f = f' ∘ a` and send the complement of `f(Z)` into that of `f'(Z')`. Suppose `F`
pulls the relative dual class of `u'` back to that of `u`. If a class `Θ` restricts to
`π'^*ψ ⌣ u'` on the tube of `f'`, then `F^*Θ` restricts to `π^*a^*ψ ⌣ u` on the tube of `f`. -/
theorem singularCohomologyMap_tube_pullback
    [I.Boundaryless] [J.Boundaryless] [T2Space X] [SecondCountableTopology X]
    [I'.Boundaryless] [J'.Boundaryless] [T2Space X'] [SecondCountableTopology X']
    (f : SmoothEmbedding I J ∞ Z X) (f' : SmoothEmbedding I' J' ∞ Z' X')
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hdim' : finrank ℝ P = finrank ℝ V' - finrank ℝ E')
    {W : TopologicalSpace.Opens X} {W' : TopologicalSpace.Opens X'}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
    (Φ' : letI := f'.normalSpaceFiberBundle hn hdim'
      TotalSpace P (fun x ↦ f'.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I'.prod 𝓘(ℝ, P), J'⟯ W')
    (hΦ : f.IsNormalizedTube hn hdim Φ) (hΦ' : f'.IsNormalizedTube hn hdim' Φ')
    (hf : IsClosed (range f)) (hf' : IsClosed (range f'))
    {F : X → X'} (hF : Continuous F) (hW : MapsTo F (W : Set X) (W' : Set X'))
    (hmaps : MapsTo F (range f)ᶜ (range f')ᶜ)
    {a : Z → Z'} (ha : Continuous a) (hFa : ∀ x, F (f x) = f' (a x))
    (u : letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) (finrank ℝ P))
    (u' : letI := f'.normalSpaceFiberBundle hn hdim'
      (thomPair P (fun x ↦ f'.isImmersion.NormalSpace x hn)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) (finrank ℝ P))
    (hu : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (X := TopCat.of X)
        (Y := TopCat.of X') (TopCat.ofHom ⟨F, hF⟩) hmaps) (finrank ℝ P)
        (f'.relDualClassOf hn hdim' hf' u') = f.relDualClassOf hn hdim hf u)
    {r s : ℕ} (h₀ : r + finrank ℝ P = s)
    (ψ : (TopCat.of Z').singularCohomology (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) r)
    (Θ : (TopPair.ofSubset (X := TopCat.of X') (range f')ᶜ).singularCohomology
      (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) s)
    (hΘ : letI := f'.normalSpaceFiberBundle hn hdim'
      TopPair.singularCohomologyMap ((f'.tubePairIso hn hdim' Φ' hΦ'.apply_zeroSection).hom ≫
        TopPair.excisionMap (X := TopCat.of X') (W' : Set X') (range f')ᶜ) s Θ =
      (thomPair P (fun x ↦ f'.isImmersion.NormalSpace x hn)).singularCup ℂ
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℂ))).hom r (finrank ℝ P) s h₀
        (TopCat.singularCohomologyMap (TopCat.ofHom
          ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩) r ψ) u') :
    letI := f.normalSpaceFiberBundle hn hdim
    TopPair.singularCohomologyMap ((f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).hom ≫
        TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ) s
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (X := TopCat.of X)
          (Y := TopCat.of X') (TopCat.ofHom ⟨F, hF⟩) hmaps) s Θ) =
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCup ℂ
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℂ))).hom r (finrank ℝ P) s h₀
        (TopCat.singularCohomologyMap (TopCat.ofHom
          ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩) r
          (TopCat.singularCohomologyMap (TopCat.ofHom ⟨a, ha⟩) r ψ)) u := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := f'.normalSpaceFiberBundle hn hdim'
  let := f'.normalSpaceVectorBundle hn hdim'
  let t := (f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).hom ≫
    TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ
  let t' := (f'.tubePairIso hn hdim' Φ' hΦ'.apply_zeroSection).hom ≫
    TopPair.excisionMap (X := TopCat.of X') (W' : Set X') (range f')ᶜ
  let F₀ := TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of X') (TopCat.ofHom ⟨F, hF⟩) hmaps
  let K := TopPair.interPairMap (X := TopCat.of X) (Y := TopCat.of X') (TopCat.ofHom ⟨F, hF⟩)
    (A := (W : Set X)) (A' := (W' : Set X')) hW hmaps
  let G₀ := (f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).hom ≫ K ≫
    (f'.tubePairIso hn hdim' Φ' hΦ'.apply_zeroSection).inv
  have hK : K ≫ TopPair.excisionMap (X := TopCat.of X') (W' : Set X') (range f')ᶜ =
      TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ ≫ F₀ := by
    apply TopPair.hom_ext_of_fst
    apply ConcreteCategory.hom_ext
    intro x
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, TopPair.excisionMap_fst_apply, TopPair.excisionMap_fst_apply]
    refine (TopPair.interPairMap_fst_apply (X := TopCat.of X) (Y := TopCat.of X')
      (TopCat.ofHom ⟨F, hF⟩) hW hmaps x).trans ?_
    exact (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom ⟨F, hF⟩) hmaps x.val).symm
  have hG : t ≫ F₀ = G₀ ≫ t' := by
    simp only [t, t', G₀, Category.assoc, Iso.inv_hom_id_assoc, hK]
  have htG (v : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) :
      ((Φ' (TopPair.Hom.fst G₀ v) : W') : X') = F (Φ v) := by
    have h : TopPair.Hom.fst F₀ (TopPair.Hom.fst t v) =
        TopPair.Hom.fst t' (TopPair.Hom.fst G₀ v) :=
      (fst_comp_apply t F₀ v).symm.trans ((ConcreteCategory.congr_hom
        (congrArg TopPair.Hom.fst hG) v).trans (fst_comp_apply G₀ t' v))
    have ht : TopPair.Hom.fst t v = (Φ v : X) := (fst_comp_apply
        (f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).hom
        (TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ) v).trans
      (f.tubePairIso_hom_fst_comp_excisionMap_fst_apply hn hdim Φ hΦ.apply_zeroSection v)
    have ht' : TopPair.Hom.fst t' (TopPair.Hom.fst G₀ v) =
        ((Φ' (TopPair.Hom.fst G₀ v) : W') : X') := (fst_comp_apply
        (f'.tubePairIso hn hdim' Φ' hΦ'.apply_zeroSection).hom
        (TopPair.excisionMap (X := TopCat.of X') (W' : Set X') (range f')ᶜ) _).trans
      (f'.tubePairIso_hom_fst_comp_excisionMap_fst_apply hn hdim' Φ' hΦ'.apply_zeroSection _)
    exact (ht'.symm.trans h.symm).trans
      ((TopPair.ofSubsetMap_fst_apply (TopCat.ofHom ⟨F, hF⟩) hmaps _).trans (congrArg F ht))
  have hzero (x : Z) : TopPair.Hom.fst G₀ (zeroSection P _ x) = zeroSection P _ (a x) := by
    apply EquivLike.injective Φ'
    apply Subtype.ext
    exact (htG _).trans ((congrArg F (hΦ.apply_zeroSection x)).trans
      ((hFa x).trans (hΦ'.apply_zeroSection (a x)).symm))
  have hπ : (TopPair.Hom.fst G₀ ≫ (TopCat.ofHom
        ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩ :
          (thomPair P (fun x ↦ f'.isImmersion.NormalSpace x hn)).fst ⟶ TopCat.of Z')).hom.Homotopic
      ((TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩ :
          (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).fst ⟶ TopCat.of Z) ≫
        (TopCat.ofHom ⟨a, ha⟩ : TopCat.of Z ⟶ TopCat.of Z')).hom := by
    have hc : Continuous fun p : unitInterval × TotalSpace P
        (fun x ↦ f.isImmersion.NormalSpace x hn) ↦
        (TopPair.Hom.fst G₀ (⟨p.2.proj, (1 - (p.1 : ℝ)) • p.2.snd⟩ :
          TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) :
          TotalSpace P (fun x ↦ f'.isImmersion.NormalSpace x hn)).proj :=
      (FiberBundle.continuous_proj P (fun x ↦ f'.isImmersion.NormalSpace x hn)).comp
        ((TopPair.Hom.fst G₀).hom.continuous.comp
        ((TauCeti.VectorBundle.continuous_smul ℝ P (fun x ↦ f.isImmersion.NormalSpace x hn)).comp
          ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).prodMk
            continuous_snd)))
    refine ⟨⟨⟨_, hc⟩, fun v ↦ ?_, fun v ↦ ?_⟩⟩
    · change (TopPair.Hom.fst G₀ (⟨v.proj, (1 - (0 : ℝ)) • v.snd⟩ :
        TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) :
        TotalSpace P (fun x ↦ f'.isImmersion.NormalSpace x hn)).proj = _
      rw [sub_zero, one_smul]
      rfl
    · change (TopPair.Hom.fst G₀ (⟨v.proj, (1 - (1 : ℝ)) • v.snd⟩ :
        TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) :
        TotalSpace P (fun x ↦ f'.isImmersion.NormalSpace x hn)).proj = a v.proj
      rw [sub_self, zero_smul]
      exact congrArg TotalSpace.proj (hzero v.proj)
  have hu' : TopPair.singularCohomologyMap G₀ (finrank ℝ P) u' = u := by
    have h1 := singularCohomologyMap_normalizedTube_relDualClassOf f' hn hdim' Φ' hΦ' hf' u'
    refine (congrArg (TopPair.singularCohomologyMap G₀ (finrank ℝ P)) h1).symm.trans ?_
    refine (TopPair.singularCohomologyMap_comp_apply G₀ t' _ _).symm.trans ?_
    rw [← hG, TopPair.singularCohomologyMap_comp_apply]
    exact (congrArg _ hu).trans (singularCohomologyMap_normalizedTube_relDualClassOf f hn hdim Φ hΦ hf u)
  exact singularCohomologyMap_of_tube t t' F₀ G₀ hG _ _ (TopCat.ofHom ⟨a, ha⟩) hπ h₀ u u' hu' ψ Θ
    hΘ

end HodgeAtoms
