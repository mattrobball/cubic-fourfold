module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Slice
import SymplecticGeometry.AlgebraicTopology.Cohomology.Local.Restrict

public section

open CategoryTheory Manifold Bundle Module Set TauCeti
open scoped Manifold ContDiff

universe w

namespace HodgeAtoms

section Slice

variable {E H G E' H' G' : Type*} {V V' P Z X Z' X' : Type w}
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

/-- **Normal slices under a transverse map.** Let `F : X → X'` be smooth, send the complement of
the submanifold `f(Z)` into the complement of `f'(Z')`, and let `a : Z → Z'` satisfy
`F ∘ f = f' ∘ a`. Let `x : Z`, let `ψ : ν_x ≃L[ℝ] ν'_{a x}` be a continuous real-linear
isomorphism of normal spaces, and suppose that for every tangent vector `v` at `f x`, the normal
class of `dF v` at `a x` equals `ψ` applied to the normal class of `v` at `x`. Then for every
relative singular cohomology class `c` of `(X', X' ∖ f'(Z'))`, a normal slice of `f` at `x`
followed by `F` pulls `c` back as `ψ` followed by the normal slice of `f'` at `a x` does. -/
theorem singularCohomologyMap_normalSlice_comp {C : Type*} [Category C]
    [Limits.HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}
    {f : SmoothEmbedding I J ∞ Z X} {f' : SmoothEmbedding I' J' ∞ Z' X'}
    {hn : (∞ : ℕ∞ω) ≠ 0} {hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E}
    {hdim' : finrank ℝ P = finrank ℝ V' - finrank ℝ E'}
    {W : TopologicalSpace.Opens X} {W' : TopologicalSpace.Opens X'}
    {Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W}
    {Φ' : letI := f'.normalSpaceFiberBundle hn hdim'
      TotalSpace P (fun x ↦ f'.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I'.prod 𝓘(ℝ, P), J'⟯ W'}
    (hΦ : f.IsNormalizedTube hn hdim Φ) (hΦ' : f'.IsNormalizedTube hn hdim' Φ')
    {F : X → X'} (hF : ContMDiff J J' ∞ F) (hmaps : MapsTo F (range f)ᶜ (range f')ᶜ)
    (a : Z → Z') (hFa : ∀ x, F (f x) = f' (a x)) (x : Z)
    (ψ : f.isImmersion.NormalSpace x hn ≃L[ℝ] f'.isImmersion.NormalSpace (a x) hn)
    (hψ : ∀ v : V, f'.isImmersion.normalClassL (a x) hn
        ((mfderiv J J' F (f x) : V →L[ℝ] V') v) =
      ψ (f.isImmersion.normalClassL x hn v)) {n : ℕ}
    (c : (TopPair.ofSubset (X := TopCat.of X') (range f')ᶜ).singularCohomology R k M n) :
    TopPair.singularCohomologyMap (f.normalSlice hn hdim Φ hΦ.apply_zeroSection x ≫
        TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of X')
          (TopCat.ofHom ⟨F, hF.continuous⟩) hmaps) n c =
      TopPair.singularCohomologyMap (ψ.complZeroPairIso.hom ≫
        f'.normalSlice hn hdim' Φ' hΦ'.apply_zeroSection (a x)) n c := by
  let := f.normalSpaceFiberBundle hn hdim
  have := f.normalSpaceVectorBundle hn hdim
  let := f'.normalSpaceFiberBundle hn hdim'
  have := f'.normalSpaceVectorBundle hn hdim'
  set e := trivializationAt P (fun x ↦ f.isImmersion.NormalSpace x hn) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt P _ x
  set l := (e.continuousLinearEquivAt ℝ x hx).symm
  set m := l.trans ψ
  obtain ⟨hgc', hg0', hgf', A', hg', hA'⟩ := hΦ.exists_hasMFDerivAt_apply_mk x l
  set g' : P → X := fun w ↦ (Φ (TotalSpace.mk' P x (l w)) : X)
  set g : P → X' := fun w ↦ F (g' w)
  have hgc : ContinuousOn g univ := (hF.continuous.comp hgc').continuousOn
  have hg0 : g 0 = f' (a x) := (congrArg F hg0').trans (hFa x)
  have hgf : ∀ w ∈ univ, g w ∈ range f' → w = 0 := by
    intro w _ hw
    exact hgf' w (not_not.1 fun h ↦ hmaps h hw)
  have hFd : HasMFDerivAt J J' F (g' 0) (mfderiv J J' F (g' 0)) :=
    (hF.mdifferentiableAt (by simp)).hasMFDerivAt
  set A := (mfderiv J J' F (g' 0)).comp (A' : P →L[ℝ] TangentSpace J (g' 0))
  have hA (w : P) : f'.isImmersion.normalClassL (a x) hn (A w) = m w := by
    refine (?_ : _ = f'.isImmersion.normalClassL (a x) hn
      ((mfderiv J J' F (f x) : V →L[ℝ] V') (A' w))).trans ((hψ (A' w)).trans ?_)
    · have h0 : ∀ y, y = f x → ∀ v : V,
          ((mfderiv J J' F y : V →L[ℝ] V') v : V') = (mfderiv J J' F (f x) : V →L[ℝ] V') v := by
        rintro y rfl v
        rfl
      exact congrArg (fun v : V' ↦ f'.isImmersion.normalClassL (a x) hn v) (h0 _ hg0' (A' w))
    · exact congrArg ψ (hA' w)
  have h1 := SmoothEmbedding.singularCohomologyMap_slice_eq_of_hasFDerivAt hΦ' (a x) m
    Filter.univ_mem hgc hg0 hgf (hFd.comp 0 hg') hA c
  have hgi := SmoothEmbedding.ofSubsetMap_subtypeVal_comp_complZeroPairIso_hom_comp_normalSlice_comp
    _ hn hdim Φ hΦ.apply_zeroSection x l
    (TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of X')
      (TopCat.ofHom ⟨F, hF.continuous⟩) hmaps) hgc
    (fun w hw h ↦ hw (hgf w (mem_univ w) h)) fun _ ↦ TopPair.ofSubsetMap_fst_apply _ _ _
  have h3 : TopPair.singularCohomologyMap (l.complZeroPairIso.hom ≫
      f.normalSlice hn hdim Φ hΦ.apply_zeroSection x ≫
        TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of X')
          (TopCat.ofHom ⟨F, hF.continuous⟩) hmaps) n c =
      TopPair.singularCohomologyMap (l.complZeroPairIso.hom ≫ ψ.complZeroPairIso.hom ≫
        f'.normalSlice hn hdim' Φ' hΦ'.apply_zeroSection (a x)) n c := by
    refine TopPair.injective_singularCohomologyMap_ofSubsetMap_subtypeVal_univ_comp R k M (0 : P)
      (Iso.refl _) n ?_
    simp only [Iso.refl_hom, Category.comp_id]
    rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
      ← Category.assoc, hgi, h1, ← TopPair.singularCohomologyMap_comp_apply,
      ContinuousLinearEquiv.complZeroPairIso_trans, Iso.trans_hom]
    simp only [Category.assoc]
  rw [TopPair.singularCohomologyMap_comp_apply l.complZeroPairIso.hom,
    TopPair.singularCohomologyMap_comp_apply l.complZeroPairIso.hom] at h3
  exact (ConcreteCategory.injective_of_mono_of_preservesPullback
    (TopPair.singularCohomologyMapIso (R := R) (k := k) (M := M) l.complZeroPairIso n).hom) (by
      rw [TopPair.singularCohomologyMapIso_hom]; exact h3)

variable {k : Type*} [CommRing k] {R M : ModuleCat.{w} k} [Module.Projective k R]
  [I.Boundaryless] [J.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [I'.Boundaryless] [J'.Boundaryless] [T2Space X'] [SecondCountableTopology X']

/-- **The relative dual class under a transverse map.** Let `F : X → X'` be smooth, send the
complement of `f(Z)` into the complement of `f'(Z')`, satisfy `F ∘ f = f' ∘ a`, and induce linear
isomorphisms `ψ x : ν_x ≃ ν'_{a x}` of normal spaces which carry the fibre restrictions of the
class `u'` of the Thom pair of `ν'` to those of the class `u` of the Thom pair of `ν`. Then `F`
pulls the relative dual class of `f'` and `u'` back to that of `f` and `u`. -/
theorem singularCohomologyMap_relDualClassOf
    (f : SmoothEmbedding I J ∞ Z X) (f' : SmoothEmbedding I' J' ∞ Z' X')
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hdim' : finrank ℝ P = finrank ℝ V' - finrank ℝ E')
    (hf : IsClosed (range f)) (hf' : IsClosed (range f'))
    {F : X → X'} (hF : ContMDiff J J' ∞ F) (hmaps : MapsTo F (range f)ᶜ (range f')ᶜ)
    (a : Z → Z') (hFa : ∀ x, F (f x) = f' (a x))
    (ψ : ∀ x, f.isImmersion.NormalSpace x hn ≃L[ℝ] f'.isImmersion.NormalSpace (a x) hn)
    (hψ : ∀ x, ∀ v : V, f'.isImmersion.normalClassL (a x) hn
        ((mfderiv J J' F (f x) : V →L[ℝ] V') v) =
      ψ x (f.isImmersion.normalClassL x hn v))
    (u : letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology R k M
        (finrank ℝ P))
    (u' : letI := f'.normalSpaceFiberBundle hn hdim'
      (thomPair P (fun x ↦ f'.isImmersion.NormalSpace x hn)).singularCohomology R k M
        (finrank ℝ P))
    (hu : letI := f.normalSpaceFiberBundle hn hdim
      letI := f'.normalSpaceFiberBundle hn hdim'
      ∀ x, TopPair.singularCohomologyMap ((ψ x).complZeroPairIso.hom ≫
          fiberThomPairMap P (fun x ↦ f'.isImmersion.NormalSpace x hn) (a x)) _ u' =
        TopPair.singularCohomologyMap
          (fiberThomPairMap P (fun x ↦ f.isImmersion.NormalSpace x hn) x) _ u) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of X')
        (TopCat.ofHom ⟨F, hF.continuous⟩) hmaps) _ (f'.relDualClassOf hn hdim' hf' u') =
      f.relDualClassOf hn hdim hf u := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f'.normalSpaceFiberBundle hn hdim'
  obtain ⟨W, Φ, hΦ, -⟩ :=
    SmoothEmbedding.exists_isNormalizedTube_singularCohomologyMap_excisionMap_relDualClassOf
      (R := R) (k := k) (M := M) f hn hdim hf
  obtain ⟨W', Φ', hΦ', -⟩ :=
    SmoothEmbedding.exists_isNormalizedTube_singularCohomologyMap_excisionMap_relDualClassOf
      (R := R) (k := k) (M := M) f' hn hdim' hf'
  rw [SmoothEmbedding.eq_relDualClassOf_iff_forall_slice f hn hdim hf hΦ]
  intro x
  rw [← TopPair.singularCohomologyMap_comp_apply,
    singularCohomologyMap_normalSlice_comp hΦ hΦ' hF hmaps a hFa x (ψ x) (hψ x), ← hu x,
    TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply,
    (SmoothEmbedding.eq_relDualClassOf_iff_forall_slice f' hn hdim' hf' hΦ' u' _).1 rfl (a x)]

end Slice

end HodgeAtoms
