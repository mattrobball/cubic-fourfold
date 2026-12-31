module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
import HodgeAtoms.Nodes.«def».geometry.ample_embedding_forward.ample_generating_sections
import HodgeAtoms.Nodes.«def».geometry.ample_embedding_forward.generating_sections_closed_immersion
import Hironaka.Scheme.ProjectiveBundle.Proper
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Immersion
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Embedding
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeAtoms

/-- Forward (ample implies embedding): if `L` is ample on a proper scheme
over a field then some positive tensor power is the pullback of `𝒪(1)`
for a closed immersion into `ℙⁿ_K` over `K`. -/
@[blueprint "ample_embedding_forward"]
theorem ampleEmbeddingForward (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (h : IsAmple X L) :
    ∃ (m n : ℕ) (_hm : 0 < m)
      (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)),
      IsClosedImmersion j ∧
      j ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K 0))) =
        X ↘ Spec (.of K) ∧
      ∃ Lpow : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
        TauCeti.AlgebraicGeometry.LineBundleClass.mk Lpow =
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ m ∧
        Nonempty (Lpow.obj ≅ (Scheme.Modules.pullback j).obj
          (Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) 1)) := by
  classical
  let f : X ⟶ Spec (.of K) := X ↘ Spec (.of K)
  let c : K →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom
  have hAmple : (TauCeti.AlgebraicGeometry.LineBundleClass.mk L).IsAmple := h
  letI : CompactSpace X := hAmple.compactSpace
  obtain ⟨D, hD, hcoverD⟩ := L.exists_common_power_nonvanishing_cover hAmple
  choose s hs using hcoverD
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ ((TauCeti.tensorPow L.obj D).nonvanishingLocus (s x) : Set X))
    (fun x ↦ ((TauCeti.tensorPow L.obj D).nonvanishingLocus (s x)).is_open')
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, (hs x).1⟩)
  -- Index sections of `L^D` by `↥T ⊕ Fin 1`, padding with a zero section so the
  -- final index type is nonempty even when `X` is empty.
  have hobj : (TauCeti.tensorPow L D).obj = TauCeti.tensorPow L.obj D :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj L D
  have hnonvanish : ∀ t : Γ(TauCeti.tensorPow L.obj D, ⊤),
      (TauCeti.tensorPow L D).obj.nonvanishingLocus
        (cast (congrArg (fun M : X.Modules ↦ (Γ(M, ⊤) : Type _)) hobj.symm) t) =
      (TauCeti.tensorPow L.obj D).nonvanishingLocus t := by
    have gen : ∀ (M2 : X.Modules)
        [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M2]
        (h : M2 = TauCeti.tensorPow L.obj D)
        (t : Γ(TauCeti.tensorPow L.obj D, ⊤)),
        M2.nonvanishingLocus
          (cast (congrArg (fun M : X.Modules ↦ (Γ(M, ⊤) : Type _)) h.symm) t) =
        (TauCeti.tensorPow L.obj D).nonvanishingLocus t := by
      intro M2 _ h t
      cases h
      rfl
    exact gen _ hobj
  let s0 : (↥T ⊕ Fin 1) → Γ((TauCeti.tensorPow L D).obj, ⊤) :=
    Sum.elim (fun i ↦ cast (congrArg (fun M : X.Modules ↦ (Γ(M, ⊤) : Type _)) hobj.symm)
      (s i.val)) (fun _ ↦ 0)
  have ha0 : ∀ i, IsAffineOpen ((TauCeti.tensorPow L D).obj.nonvanishingLocus (s0 i)) := by
    intro i
    cases i with
    | inl i =>
      show IsAffineOpen ((TauCeti.tensorPow L D).obj.nonvanishingLocus
        (cast (congrArg (fun M : X.Modules ↦ (Γ(M, ⊤) : Type _)) hobj.symm) (s i.val)))
      rw [hnonvanish]
      exact (hs i.val).2
    | inr i =>
      show IsAffineOpen ((TauCeti.tensorPow L D).obj.nonvanishingLocus
        (0 : Γ((TauCeti.tensorPow L D).obj, ⊤)))
      rw [Scheme.Modules.nonvanishingLocus_zero]
      exact isAffineOpen_bot _
  have hcover0 : ⨆ i, (TauCeti.tensorPow L D).obj.nonvanishingLocus (s0 i) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨i, hiT, hxi⟩ : ∃ i, i ∈ T ∧
        x ∈ ((TauCeti.tensorPow L.obj D).nonvanishingLocus (s i) : Set X) := by
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ x))
      obtain ⟨hyT, hxy⟩ := Set.mem_iUnion.mp hy
      exact ⟨y, hyT, hxy⟩
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨Sum.inl ⟨i, hiT⟩, ?_⟩
    show x ∈ (TauCeti.tensorPow L D).obj.nonvanishingLocus
      (cast (congrArg (fun M : X.Modules ↦ (Γ(M, ⊤) : Type _)) hobj.symm) (s i))
    rw [hnonvanish]
    exact hxi
  haveI : IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c)) := by
    have hc : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) = f := by
      change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop) = f
      rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
        toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
    rw [hc]
    infer_instance
  haveI : LocallyOfFiniteType (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c)) := by
    have hc : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) = f := by
      change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop) = f
      rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
        toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
    rw [hc]
    infer_instance
  obtain ⟨N, hN, Kx, _hKx, tExt, hu, himm⟩ :=
    (TauCeti.tensorPow L D).exists_isImmersion_of_isAffineOpen s0 c ha0 hcover0
  let M1 : TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
    (TauCeti.tensorPow L D).objTensorPow N
  let aug := (TauCeti.tensorPow L D).augmentedTensorPowSections s0 N tExt
  let g1 : X ⟶ Proj (MvPolynomial.homogeneousSubmodule
      ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) K) :=
    M1.projectiveMap aug c hu
  haveI : IsImmersion g1 := himm
  have hclosed1 : IsClosedImmersion g1 :=
    M1.isClosedImmersion_projectiveMap aug c hu
  haveI : Fintype ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) :=
    Fintype.ofFinite _
  have hpos : 0 < Fintype.card ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) :=
    Fintype.card_pos_iff.mpr ⟨Sum.inl (Sum.inr 0)⟩
  let eFin : Fin (Fintype.card ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) - 1 + 1) ≃
      ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) :=
    (Equiv.cast (congrArg Fin (Nat.sub_add_cancel hpos))).trans
      (Fintype.equivFin _).symm
  let F : MvPolynomial.homogeneousSubmodule
        (Fin (Fintype.card ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) - 1 + 1)) K →+*ᵍ
      MvPolynomial.homogeneousSubmodule ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) K :=
    { toRingHom := (MvPolynomial.rename eFin).toRingHom
      map_mem := by
        intro d x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        exact hx.rename_isHomogeneous }
  let G : MvPolynomial.homogeneousSubmodule ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) K →+*ᵍ
      MvPolynomial.homogeneousSubmodule
        (Fin (Fintype.card ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) - 1 + 1)) K :=
    { toRingHom := (MvPolynomial.rename eFin.symm).toRingHom
      map_mem := by
        intro d x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        exact hx.rename_isHomogeneous }
  have hFG : Function.RightInverse G F := by
    intro x
    show MvPolynomial.rename eFin (MvPolynomial.rename eFin.symm x) = x
    rw [MvPolynomial.rename_rename]
    have hcomp : eFin ∘ eFin.symm = id :=
      funext fun y ↦ Equiv.apply_symm_apply eFin y
    rw [hcomp]
    simp
  have hGF : Function.LeftInverse G F := by
    intro x
    show MvPolynomial.rename eFin.symm (MvPolynomial.rename eFin x) = x
    rw [MvPolynomial.rename_rename]
    have hcomp : eFin.symm ∘ eFin = id :=
      funext fun y ↦ Equiv.symm_apply_apply eFin y
    rw [hcomp]
    simp
  let hF : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule
        ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) K) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule
        (Fin (Fintype.card ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) - 1 + 1)) K)).map F :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective F hFG.surjective
  let p : Proj (MvPolynomial.homogeneousSubmodule
        ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) K) ⟶
      Proj (MvPolynomial.homogeneousSubmodule
        (Fin (Fintype.card ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) - 1 + 1)) K) :=
    Proj.map F hF
  have hpiso : IsIso p := by
    have h := (Proj.mapIso F G hFG hGF).isIso_hom
    rw [Proj.mapIso_hom] at h
    exact h
  let j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule
      (Fin (Fintype.card ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) - 1 + 1)) K) :=
    g1 ≫ p
  refine ⟨D * N, Fintype.card ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) - 1,
    Nat.mul_pos hD hN, j, ?_, ?_, M1, ?_, ?_⟩
  · haveI := hclosed1
    haveI := hpiso
    infer_instance
  · have hR : ∀ r : K, F.gradedZeroRingHom (algebraMap K
        (MvPolynomial.homogeneousSubmodule
          (Fin (Fintype.card ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) - 1 + 1)) K 0) r) =
        algebraMap K (MvPolynomial.homogeneousSubmodule
          ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) K 0) r := by
      intro r
      apply Subtype.ext
      simp only [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
        MvPolynomial.algebraMap_eq]
      show MvPolynomial.rename eFin (MvPolynomial.C r) = MvPolynomial.C r
      rw [MvPolynomial.rename_C]
    have h1 : p ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule
          (Fin (Fintype.card ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) - 1 + 1)) K) =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule
          ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) K) :=
      Proj.map_toSpecCoeff _ F hF hR
    have h2 : g1 ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule
        ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) K) = f :=
      M1.projectiveMap_appTop_toSpecCoeff aug hu f
    show (g1 ≫ p) ≫ Proj.toSpecZero _ ≫ Spec.map _ = f
    rw [Category.assoc, ← Proj.toSpecCoeff_def, h1, h2]
  · show TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.tensorPow L D).objTensorPow N) =
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ (D * N)
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_objTensorPow,
      TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow, ← pow_mul]
  · have htwist : (Scheme.Modules.pullback p).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule
            (Fin (Fintype.card ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) - 1 + 1)) K) 1) ≅
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule
          ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) K) 1 :=
      Proj.pullbackTwistingSheafIso F hF (fun i ↦ MvPolynomial.X i)
        (fun i ↦ MvPolynomial.X_mem_homogeneousSubmodule_one i)
        (by simpa only [ProjectiveSpace.U] using
          ProjectiveSpace.iSup_U (Fintype.card ((↥T ⊕ Fin 1) ⊕ Σ i : (↥T ⊕ Fin 1), Kx i) - 1) K) 1
    refine ⟨(M1.projectiveMapPullbackTwistingSheafIso aug c hu).symm.trans ?_⟩
    exact ((Scheme.Modules.pullback g1).mapIso htwist.symm).trans
      ((Scheme.Modules.pullbackComp g1 p).app _)

end HodgeAtoms
