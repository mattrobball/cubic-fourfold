module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.Orientation.NormalOrientation
public import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.Normalized
public import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_class
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.FundamentalClass
import SymplecticGeometry.Geometry.Manifold.Orientation.Reindex
import TauCeti.Topology.VectorBundle.Smul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.supported_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.cap_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.tube_fundamental

public section

open CategoryTheory Manifold Bundle Module Set TauCeti MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {E H G V P Z X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ V G}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]

/-- A tube of an embedding `f`, as a map from the normal bundle to the ambient manifold, is
homotopic to the projection followed by `f`: shrink the normal vectors to zero. -/
theorem tube_homotopic (f : SmoothEmbedding I J ∞ Z X)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    {W : TopologicalSpace.Opens X}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
    (hΦ : letI := f.normalSpaceFiberBundle hn hdim
      ∀ x, (Φ (zeroSection P _ x) : X) = f x) :
    letI := f.normalSpaceFiberBundle hn hdim
    (TopPair.Hom.fst ((f.tubePairIso hn hdim Φ hΦ).hom ≫
        TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ)).hom.Homotopic
      ((TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩ :
          (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).fst ⟶ TopCat.of Z) ≫
        (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩ : TopCat.of Z ⟶ TopCat.of X)).hom := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hc : Continuous fun p : unitInterval × TotalSpace P
      (fun x ↦ f.isImmersion.NormalSpace x hn) ↦
      ((Φ ⟨p.2.proj, (1 - (p.1 : ℝ)) • p.2.snd⟩ : W) : X) :=
    continuous_subtypeVal.comp (Φ.continuous.comp
      ((TauCeti.VectorBundle.continuous_smul ℝ P (fun x ↦ f.isImmersion.NormalSpace x hn)).comp
        ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).prodMk
          continuous_snd)))
  refine ⟨⟨⟨_, hc⟩, fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · refine Eq.trans ?_ (f.tubePairIso_hom_fst_comp_excisionMap_fst_apply hn hdim Φ hΦ v).symm
    change ((Φ ⟨v.proj, (1 - (0 : ℝ)) • v.snd⟩ : W) : X) = _
    rw [sub_zero, one_smul]
    rfl
  · change ((Φ ⟨v.proj, (1 - (1 : ℝ)) • v.snd⟩ : W) : X) = f v.proj
    rw [sub_self, zero_smul]
    exact hΦ v.proj

variable [ChartedSpace V X] [CompactSpace Z]

/-- **Cap product with a class supported on the tube of a submanifold.** Let `Φ` be a relative
class of `(X, X ∖ f(Z))` whose restriction to the tube is `π^*ψ ⌣ u`, and let `ζ` be the
pushforward along `π` of the cap product of `u` with the fundamental class of the tube. Then the
cap product of `Φ` with the fundamental class of `X` is `f_*(ψ ⌢ ζ)`. -/
theorem singularCap_tube_fundamentalClassOver [T2Space X] [CompactSpace X]
    (f : SmoothEmbedding I J ∞ Z X)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    {W : TopologicalSpace.Opens X}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
    (hΦ : letI := f.normalSpaceFiberBundle hn hdim
      ∀ x, (Φ (zeroSection P _ x) : X) = f x)
    (hK : IsCompact (Subtype.val ⁻¹' range f : Set W))
    {n r q s q' m : ℕ} (hev : Even n) (h₀ : r + n = s) (h₁ : s + q = m) (h₂ : n + q' = m)
    (h₃ : r + q = q')
    (oX : HomologicalOrientation X V m) (hnX : finrank ℝ V = m)
    (u : letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) n)
    (ζ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) q').obj
      (𝟙_ (ModuleCat.{0} ℂ))).obj (TopCat.of Z))
    (hζ : letI := f.normalSpaceFiberBundle hn hdim
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) q').obj
        (𝟙_ (ModuleCat.{0} ℂ))).map (TopCat.ofHom
          ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩)
        ((thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCap ℂ
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom n q' m h₂ u
          (SSetPair.restrictScalarsHomologyMap (Int.castRingHom ℂ)
            (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ))
            (TopPair.toSSetPair.obj (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn))) m
            (f.tubeFundamentalClass hn hdim Φ hΦ oX hnX hK))) = ζ)
    (ψ : (TopCat.of Z).singularCohomology (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) r)
    (Θ : (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomology
      (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) s)
    (hΘ : letI := f.normalSpaceFiberBundle hn hdim
      TopPair.singularCohomologyMap ((f.tubePairIso hn hdim Φ hΦ).hom ≫
        TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ) s Θ =
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCup ℂ
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℂ))).hom r n s h₀
        (TopCat.singularCohomologyMap (TopCat.ofHom
          ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩) r ψ) u) :
    (TopCat.of X).singularCap ℂ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom s q m h₁
        ((TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomologyπ
          (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) s Θ)
        (oX.fundamentalClassOver hnX ℂ) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj
        (𝟙_ (ModuleCat.{0} ℂ))).map (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩)
        ((TopCat.of Z).singularCap ℂ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom r q q' h₃ ψ ζ) := by
  let := f.normalSpaceFiberBundle hn hdim
  rw [← hζ]
  exact singularCap_of_tube _ _ _ (tube_homotopic f hn hdim Φ hΦ) hev h₀ h₁ h₂ h₃ u _ _
    (singularHomologyMap_complexTubeFundamentalClass f hn hdim Φ hΦ oX hnX hK
      (isCompact_range f.isEmbedding.continuous)) ψ Θ hΘ

variable [ChartedSpace E Z] [I.Boundaryless] [J.Boundaryless] [T2Space X] [T2Space Z]
  {f : SmoothEmbedding I J ∞ Z X} {hn : (∞ : ℕ∞ω) ≠ 0}
  {hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E} {W : TopologicalSpace.Opens X}
  (Φ : letI := f.normalSpaceFiberBundle hn hdim
    TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
  (hK : IsCompact (Subtype.val ⁻¹' range f : Set W))

/-- **Thom class and fundamental class of a tube, over the complex numbers.** The projection of a
normalized tube carries the cap product of the complex image of the canonical Thom class with the
class of the tube to the complex fundamental class of the submanifold, in positive dimension. -/
theorem map_proj_complexCap_tubeFundamentalClass
    (hΦ : f.IsNormalizedTube hn hdim Φ) {m r d : ℕ}
    (hE : finrank ℝ E = m + 1) (hP : finrank ℝ P = r + 1) (hV : finrank ℝ V = d + 1)
    (h : finrank ℝ P + (m + 1) = d + 1) (h' : m + 1 + finrank ℝ P = d + 1)
    (oX : Manifold.Orientation J X (Fin (m + 1 + finrank ℝ P)))
    (oZ : Manifold.Orientation I Z (Fin (m + 1))) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) (m + 1)).obj
        (𝟙_ (ModuleCat.{0} ℂ))).map (TopCat.ofHom
          ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩)
        ((thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCap ℂ
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom
          (finrank ℝ P) (m + 1) (d + 1) h
          (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
            (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn))).1.2 (finrank ℝ P)).hom
            (TopPair.singularCohomologyLinearCongr
              (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
              _ _ _ _ ((f.normalOrientation hn hdim oX oZ).canonicalThomClass rfl)))
          (SSetPair.restrictScalarsHomologyMap (Int.castRingHom ℂ)
            (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ))
            (TopPair.toSSetPair.obj (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn))) (d + 1)
            (f.tubeFundamentalClass hn hdim Φ hΦ.apply_zeroSection
              ((oX.reindex (finCongr h')).toHomologicalOrientation hV) hV hK))) =
      (oZ.toHomologicalOrientation hE).fundamentalClassOver hE ℂ := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have h1 := map_singularCap_complex (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn))
    (TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩ : _ ⟶ TopCat.of Z)
    MonoidalPreadditive.monoidalLinearInt (finrank ℝ P) (m + 1) (d + 1) h
    ((f.normalOrientation hn hdim oX oZ).canonicalThomClass rfl)
    (f.tubeFundamentalClass hn hdim Φ hΦ.apply_zeroSection
      ((oX.reindex (finCongr h')).toHomologicalOrientation hV) hV hK)
  refine h1.trans ?_
  rw [HomologicalOrientation.fundamentalClassOver_def]
  exact congrArg _ (f.map_proj_singularCap_tubeFundamentalClass Φ hK hΦ hE hP hV oX oZ)

/-- The case of `map_proj_complexCap_tubeFundamentalClass` where the submanifold has dimension
zero. -/
theorem map_proj_complexCap_tubeFundamentalClass_zero
    (hΦ : f.IsNormalizedTube hn hdim Φ) {r : ℕ}
    (hE : finrank ℝ E = 0) (hP : finrank ℝ P = r + 1) (hV : finrank ℝ V = r + 1)
    (h : finrank ℝ P + 0 = r + 1) (h' : 0 + finrank ℝ P = r + 1)
    (oX : Manifold.Orientation J X (Fin (0 + finrank ℝ P)))
    (oZ : Manifold.Orientation I Z (Fin 0)) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) 0).obj
        (𝟙_ (ModuleCat.{0} ℂ))).map (TopCat.ofHom
          ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩)
        ((thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCap ℂ
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom
          (finrank ℝ P) 0 (r + 1) h
          (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
            (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn))).1.2 (finrank ℝ P)).hom
            (TopPair.singularCohomologyLinearCongr
              (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
              _ _ _ _ ((f.normalOrientation hn hdim oX oZ).canonicalThomClass rfl)))
          (SSetPair.restrictScalarsHomologyMap (Int.castRingHom ℂ)
            (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ))
            (TopPair.toSSetPair.obj (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn))) (r + 1)
            (f.tubeFundamentalClass hn hdim Φ hΦ.apply_zeroSection
              ((oX.reindex (finCongr h')).toHomologicalOrientation hV) hV hK))) =
      oZ.toHomologicalOrientationOfZeroDim.fundamentalClassOver hE ℂ := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have h1 := map_singularCap_complex (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn))
    (TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj P _⟩ : _ ⟶ TopCat.of Z)
    MonoidalPreadditive.monoidalLinearInt (finrank ℝ P) 0 (r + 1) h
    ((f.normalOrientation hn hdim oX oZ).canonicalThomClass rfl)
    (f.tubeFundamentalClass hn hdim Φ hΦ.apply_zeroSection
      ((oX.reindex (finCongr h')).toHomologicalOrientation hV) hV hK)
  refine h1.trans ?_
  rw [HomologicalOrientation.fundamentalClassOver_def]
  exact congrArg _
    (f.map_proj_singularCap_tubeFundamentalClass_of_finrank_eq_zero Φ hK hΦ hE hP hV oX oZ)

end HodgeAtoms
