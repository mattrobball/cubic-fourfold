module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
public import TauCeti.AlgebraicGeometry.VectorBundle.Biprod
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Over a scheme, a split surjection of finite locally free sheaves with rank difference `d`
induces a map of total spaces that is flat of pure relative dimension `d`. -/
theorem locallySplit_totalSpaceMap_scheme
    {A : Scheme.{u}} (N M : FiniteLocallyFreeSheaf A) (φ : N ⟶ M)
    (σ : M ⟶ N) (hσ : σ ≫ φ = 𝟙 M) (d : ℕ)
    (hrank : ∀ a : A, N.rank a = M.rank a + d) :
    Flat ((totalSpaceScheme A).map φ).left ∧
      PureRelativeDimension d ((totalSpaceScheme A).map φ).left := by
  classical
  let f : N.obj ⟶ M.obj := φ.hom
  let s : M.obj ⟶ N.obj := σ.hom
  have hsφ : s ≫ f = 𝟙 M.obj := by
    have := congrArg (fun t : M ⟶ M => t.hom) hσ
    simpa [f, s] using this
  have hEpi : Epi f := by
    haveI : IsSplitEpi f := IsSplitEpi.mk' ⟨s, hsφ⟩
    infer_instance
  have hzero : (𝟙 N.obj - f ≫ s) ≫ f = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hsφ, Category.comp_id,
      sub_self]
  let rAmb : N.obj ⟶ kernel f := kernel.lift f (𝟙 N.obj - f ≫ s) hzero
  have hker : kernel.ι f ≫ rAmb = 𝟙 (kernel f) := by
    apply (cancel_mono (kernel.ι f)).mp
    calc (kernel.ι f ≫ rAmb) ≫ kernel.ι f
        = kernel.ι f ≫ (rAmb ≫ kernel.ι f) := Category.assoc _ _ _
      _ = kernel.ι f ≫ (𝟙 N.obj - f ≫ s) := by rw [kernel.lift_ι]
      _ = kernel.ι f - kernel.ι f ≫ (f ≫ s) := by
            rw [Preadditive.comp_sub, Category.comp_id]
      _ = kernel.ι f - (kernel.ι f ≫ f) ≫ s := by rw [Category.assoc]
      _ = kernel.ι f := by rw [kernel.condition, zero_comp, sub_zero]
      _ = 𝟙 (kernel f) ≫ kernel.ι f := by rw [Category.id_comp]
  have hK : Scheme.Modules.isFiniteLocallyFree A (kernel f) := by
    haveI : (kernel f).IsQuasicoherent := inferInstance
    refine (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen (kernel f)).2 ?_
    intro U hU
    have hS : (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact := by
      simpa [ShortComplex.kernelSequence] using (TauCeti.kernelSequence_shortExact f)
    have hN := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen N.obj).1
      N.property U hU
    have hM := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen M.obj).1
      M.property U hU
    haveI : Module.Finite Γ(A, U) Γ(N.obj, U) := hN.1
    haveI : Module.Projective Γ(A, U) Γ(N.obj, U) := hN.2
    have hscomp : (rAmb.appₗ U).comp ((kernel.ι f).appₗ U) = LinearMap.id := by
      rw [← Scheme.Modules.Hom.appₗ_comp, hker, Scheme.Modules.Hom.appₗ_id]
    refine ⟨Module.Finite.of_surjective (rAmb.appₗ U) ?_,
      Module.Projective.of_split ((kernel.ι f).appₗ U) (rAmb.appₗ U) hscomp⟩
    intro x
    refine ⟨(kernel.ι f).appₗ U x, ?_⟩
    have h := congrArg (fun t => t x) hscomp
    simpa using h
  let K : FiniteLocallyFreeSheaf A := ⟨kernel f, hK⟩
  have hKrank : ∀ a : A, K.rank a = d := by
    intro a
    have hS : (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact := by
      simpa [ShortComplex.kernelSequence] using (TauCeti.kernelSequence_shortExact f)
    have hadd : N.rank a = K.rank a + M.rank a :=
      FiniteLocallyFreeSheaf.rank_apply_of_shortExact (E := K) (F := N) (G := M)
        (f := kernel.ι f) (g := f) (hz := kernel.condition f) hS a
    have hM := hrank a
    have hEq : K.rank a + M.rank a = M.rank a + d := by rw [← hadd, hM]
    omega
  let iK : K ⟶ N := ObjectProperty.homMk (kernel.ι f)
  let r : N ⟶ K := ObjectProperty.homMk rAmb
  let S : ShortComplex (FiniteLocallyFreeSheaf A) :=
    ShortComplex.mk iK φ (by
      apply ObjectProperty.hom_ext
      change kernel.ι f ≫ f = 0
      exact kernel.condition f)
  have hSpl : S.Splitting :=
    { r := r
      s := σ
      f_r := by
        apply ObjectProperty.hom_ext
        change kernel.ι f ≫ rAmb = 𝟙 (kernel f)
        exact hker
      s_g := hσ
      id := by
        apply ObjectProperty.hom_ext
        change rAmb ≫ kernel.ι f + f ≫ s = 𝟙 N.obj
        rw [kernel.lift_ι]
        abel }
  let e : N ≅ K ⊞ M := hSpl.isoBinaryBiproduct
  have hφe : e.hom ≫ biprod.snd = φ := hSpl.isoBinaryBiproduct_hom_snd
  let VN : Scheme.{u} := ((totalSpaceScheme A).obj N).left
  let VM : Scheme.{u} := ((totalSpaceScheme A).obj M).left
  let VKM : Scheme.{u} := ((totalSpaceScheme A).obj (K ⊞ M)).left
  let G : AffineSchemeOver A ⥤ Scheme.{u} :=
    MorphismProperty.Over.forget _ _ A ⋙ Over.forget A
  let F : VN ⟶ VM := G.map ((totalSpaceScheme A).map φ)
  let proj : VKM ⟶ VM :=
    G.map ((totalSpaceScheme A).map (biprod.snd : K ⊞ M ⟶ M))
  have hVK : SmoothOfRelativeDimension d ((totalSpaceScheme A).obj K).hom :=
    totalSpaceScheme_smoothOfRelativeDimension K hKrank
  have hVKsmooth : Smooth ((totalSpaceScheme A).obj K).hom :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hVK).1
  have hVKpure : PureRelativeDimension d ((totalSpaceScheme A).obj K).hom :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hVK).2
  haveI : LocallyOfFiniteType ((totalSpaceScheme A).obj K).hom := by
    haveI : Smooth ((totalSpaceScheme A).obj K).hom := hVKsmooth
    infer_instance
  haveI : PureRelativeDimension d ((totalSpaceScheme A).obj K).hom := hVKpure
  have hPull : IsPullback
      (((totalSpaceScheme A).map (biprod.fst : K ⊞ M ⟶ K)).left)
      proj
      ((totalSpaceScheme A).obj K).hom
      ((totalSpaceScheme A).obj M).hom :=
    isPullback_totalSpaceScheme_biprod K M
  have hprojSmooth : Smooth proj :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hPull hVKsmooth
  have hprojFlat : Flat proj := by
    haveI : Smooth proj := hprojSmooth
    infer_instance
  have hprojPure : PureRelativeDimension d proj :=
    PureRelativeDimension.of_isPullback hPull
  let eBig : (totalSpaceScheme A).obj N ≅ (totalSpaceScheme A).obj (K ⊞ M) :=
    (totalSpaceScheme A).mapIso e
  let eT : VN ≅ VKM := G.mapIso eBig
  have hF : F = eT.hom ≫ proj := by
    have hmapSub : (totalSpaceScheme A).map φ =
        (totalSpaceScheme A).map e.hom ≫
          (totalSpaceScheme A).map (biprod.snd : K ⊞ M ⟶ M) := by
      rw [← hφe, Functor.map_comp]
    have h2 := congrArg (fun m : (totalSpaceScheme A).obj N ⟶ (totalSpaceScheme A).obj M =>
      G.map m) hmapSub
    rw [Functor.map_comp] at h2
    exact h2
  have hFlatF : Flat F := by
    rw [hF]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @Flat) eT.hom proj).mpr hprojFlat
  have hPureF : PureRelativeDimension d F := by
    rw [hF]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @PureRelativeDimension d)
      eT.hom proj).mpr hprojPure
  exact ⟨hFlatF, hPureF⟩

end HodgeAtoms.Stack
