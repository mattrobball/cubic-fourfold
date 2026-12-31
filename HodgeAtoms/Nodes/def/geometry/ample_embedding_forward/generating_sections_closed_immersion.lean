module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import HodgeAtoms.Nodes.def.geometry.ample_embedding_forward.generating_sections_projective_map
import HodgeAtoms.Nodes.def.geometry.ample_embedding_forward.generating_sections_chart_closed_immersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Immersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic


@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeAtoms

/-- Good sections give a closed embedding (Hartshorne II.7.6, second half): on a scheme `X`
proper over a field `K`, global sections `t 0, ..., t n` of an invertible sheaf `M` such that
every point lies in an affine nonvanishing locus `X_{t i}` whose ring of functions is generated,
over the image of `K`, by the ratios `t j / t i`, give a closed immersion `j : X → ℙⁿ_K` over `K`
with `M ≅ j*𝒪(1)`. -/
@[blueprint "generating_sections_closed_immersion"]
theorem generatingSectionsClosedImmersion (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (n : ℕ) (t : Fin (n + 1) → Γ(M.obj, ⊤))
    (ht : ∀ x : X, ∃ i : Fin (n + 1), x ∈ M.obj.nonvanishingLocus (t i) ∧
      IsAffineOpen (M.obj.nonvanishingLocus (t i)) ∧
      Subring.closure
        (Set.range ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
            X.presheaf.map (M.obj.nonvanishingLocus (t i)).leTop.op).hom ∪
          {f : Γ(X, M.obj.nonvanishingLocus (t i)) | ∃ a : Fin (n + 1),
            f • M.obj.presheaf.map (M.obj.nonvanishingLocus (t i)).leTop.op (t i) =
              M.obj.presheaf.map (M.obj.nonvanishingLocus (t i)).leTop.op (t a)}) = ⊤) :
    ∃ j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K),
      IsClosedImmersion j ∧
      j ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K 0))) =
        X ↘ Spec (.of K) ∧
      Nonempty (M.obj ≅ (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) 1)) := by
  classical
  let f : X ⟶ Spec (.of K) := X ↘ Spec (.of K)
  let c : K →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom
  let sU : ULift (Fin (n + 1)) → Γ(M.obj, ⊤) := fun i ↦ t i.down
  have hcoverU : ⨆ i, M.obj.nonvanishingLocus (sU i) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨i, hi, -, -⟩ := ht x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨ULift.up i, hi⟩
  let g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K) :=
    M.projectiveMap sU c hcoverU
  -- Surjectivity of the coordinate ring hom at a good index, from `ht` generation.
  have hsurj : ∀ (j : ULift (Fin (n + 1))),
      IsAffineOpen (M.obj.nonvanishingLocus (t j.down)) →
      Subring.closure
        (Set.range ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
            X.presheaf.map (M.obj.nonvanishingLocus (t j.down)).leTop.op).hom ∪
          {f' : Γ(X, M.obj.nonvanishingLocus (t j.down)) | ∃ a : Fin (n + 1),
            f' • M.obj.presheaf.map (M.obj.nonvanishingLocus (t j.down)).leTop.op (t j.down) =
              M.obj.presheaf.map (M.obj.nonvanishingLocus (t j.down)).leTop.op (t a)}) = ⊤ →
      Function.Surjective (M.coordinateRingHom sU c j) := by
    intro j _ hgen
    have hmapcongr : ∀ {U V : X.Opens} (f g : Opposite.op U ⟶ Opposite.op V),
        X.presheaf.map f = X.presheaf.map g := fun f g ↦ by rw [Subsingleton.elim f g]
    let W := M.obj.nonvanishingLocus (t j.down)
    let φ : MvPolynomial (ULift (Fin (n + 1))) K →+* Γ(X, W) :=
      W.topIso.hom.hom.comp (M.coordinateRingHom sU c j)
    have hφC : ∀ r : K, φ (MvPolynomial.C r) =
        (X.presheaf.map W.leTop.op).hom (c r) := by
      intro r
      have h1 : φ (MvPolynomial.C r) =
          W.topIso.hom.hom (W.topIso.inv.hom ((X.presheaf.map W.leTop.op).hom (c r))) := by
        simp [φ, M.coordinateRingHom_def]
        rfl
      rw [h1]
      exact ConcreteCategory.congr_hom W.topIso.inv_hom_id _
    have hφX : ∀ u : ULift (Fin (n + 1)), φ (MvPolynomial.X u) =
        M.sectionRatio sU j u := by
      intro u
      have h1 : φ (MvPolynomial.X u) =
          W.topIso.hom.hom (W.topIso.inv (M.sectionRatio sU j u)) := by
        simp [φ, M.coordinateRingHom_X]
      rw [h1]
      exact ConcreteCategory.congr_hom W.topIso.inv_hom_id _
    have hle : Subring.closure
        (Set.range ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
            X.presheaf.map W.leTop.op).hom ∪
          {f' : Γ(X, W) | ∃ a : Fin (n + 1),
            f' • M.obj.presheaf.map W.leTop.op (t j.down) =
              M.obj.presheaf.map W.leTop.op (t a)}) ≤ RingHom.range φ := by
      apply Subring.closure_le.mpr
      rintro b (⟨r, rfl⟩ | ⟨a, ha⟩)
      · refine ⟨MvPolynomial.C r, ?_⟩
        rw [hφC]
        rfl
      · have hb : b = M.sectionRatio sU j (ULift.up a) :=
          (M.eq_sectionRatio_iff sU j (ULift.up a) b).mpr (by
            simp only [M.sectionOnNonvanishing_def]
            exact ha)
        exact ⟨MvPolynomial.X (ULift.up a), by rw [hφX, hb]⟩
    have hφsurj : Function.Surjective φ := by
      intro b
      have hb : b ∈ Subring.closure
          (Set.range ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
              X.presheaf.map W.leTop.op).hom ∪
            {f' : Γ(X, W) | ∃ a : Fin (n + 1),
              f' • M.obj.presheaf.map W.leTop.op (t j.down) =
                M.obj.presheaf.map W.leTop.op (t a)}) := by
        rw [show Subring.closure _ = (⊤ : Subring Γ(X, W)) from hgen]
        exact Subring.mem_top b
      exact hle hb
    intro b'
    obtain ⟨p, hp⟩ := hφsurj (W.topIso.hom.hom b')
    refine ⟨p, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso W.topIso.hom).injective
    exact hp
  haveI : IsImmersion g := by
    apply M.isImmersion_projectiveMap_of_surjective sU c hcoverU
      (J := {j : ULift (Fin (n + 1)) //
        IsAffineOpen (M.obj.nonvanishingLocus (t j.down)) ∧
        Subring.closure
          (Set.range ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
              X.presheaf.map (M.obj.nonvanishingLocus (t j.down)).leTop.op).hom ∪
            {f' : Γ(X, M.obj.nonvanishingLocus (t j.down)) | ∃ a : Fin (n + 1),
              f' • M.obj.presheaf.map (M.obj.nonvanishingLocus (t j.down)).leTop.op (t j.down) =
                M.obj.presheaf.map (M.obj.nonvanishingLocus (t j.down)).leTop.op (t a)}) = ⊤})
      (v := fun j ↦ j.val)
    · apply eq_top_iff.mpr
      intro x _
      obtain ⟨i, hi, haffi, hgen⟩ := ht x
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨ULift.up i, haffi, hgen⟩, hi⟩
    · intro j
      exact j.property.1
    · intro j
      exact hsurj j.val j.property.1 j.property.2
  haveI : IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c)) := by
    have hc : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) = f := by
      change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop) = f
      rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
        toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
    rw [hc]
    infer_instance
  have hclosed : IsClosedImmersion g := M.isClosedImmersion_projectiveMap sU c hcoverU
  -- Transport along the rename equivalence `Fin (n+1) ≃ ULift (Fin (n+1))`.
  let F : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K →+*ᵍ
      MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K :=
    { toRingHom := (MvPolynomial.rename ULift.up).toRingHom
      map_mem := by
        intro d x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        exact hx.rename_isHomogeneous }
  let G : MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K :=
    { toRingHom := (MvPolynomial.rename ULift.down).toRingHom
      map_mem := by
        intro d x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        exact hx.rename_isHomogeneous }
  have hupdown : (ULift.up ∘ ULift.down :
      ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (n + 1))) = id :=
    funext fun ⟨a⟩ ↦ rfl
  have hdownup : (ULift.down ∘ ULift.up : Fin (n + 1) → Fin (n + 1)) = id :=
    funext fun a ↦ rfl
  have hFG : Function.RightInverse G F := by
    intro x
    show MvPolynomial.rename ULift.up (MvPolynomial.rename ULift.down x) = x
    rw [MvPolynomial.rename_rename, hupdown]
    simp
  have hGF : Function.LeftInverse G F := by
    intro x
    show MvPolynomial.rename ULift.down (MvPolynomial.rename ULift.up x) = x
    rw [MvPolynomial.rename_rename, hdownup]
    simp
  let hF : HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K) ≤
      (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)).map F :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective F hFG.surjective
  let p : Proj (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := Proj.map F hF
  have hpiso : IsIso p := by
    have h := (Proj.mapIso F G hFG hGF).isIso_hom
    rw [Proj.mapIso_hom] at h
    exact h
  let j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := g ≫ p
  refine ⟨j, ?_, ?_, ?_⟩
  · haveI := hclosed
    haveI := hpiso
    infer_instance
  · have hR : ∀ r : K, F.gradedZeroRingHom (algebraMap K
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K 0) r) =
        algebraMap K (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K 0) r := by
      intro r
      apply Subtype.ext
      simp only [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
        MvPolynomial.algebraMap_eq]
      show MvPolynomial.rename ULift.up (MvPolynomial.C r) = MvPolynomial.C r
      rw [MvPolynomial.rename_C]
    have h1 : p ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K) :=
      Proj.map_toSpecCoeff _ F hF hR
    have h2 : g ≫ Proj.toSpecCoeff
        (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K) = f :=
      M.projectiveMap_appTop_toSpecCoeff sU hcoverU f
    show (g ≫ p) ≫ Proj.toSpecZero _ ≫ Spec.map _ = f
    rw [Category.assoc, ← Proj.toSpecCoeff_def, h1, h2]
  · have htwist : (Scheme.Modules.pullback p).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) 1) ≅
        Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K) 1 :=
      Proj.pullbackTwistingSheafIso F hF (fun i ↦ MvPolynomial.X i)
        (fun i ↦ MvPolynomial.X_mem_homogeneousSubmodule_one i)
        (by simpa only [ProjectiveSpace.U] using ProjectiveSpace.iSup_U n K) 1
    refine ⟨(M.projectiveMapPullbackTwistingSheafIso sU c hcoverU).symm.trans ?_⟩
    exact ((Scheme.Modules.pullback g).mapIso htwist.symm).trans
      ((Scheme.Modules.pullbackComp g p).app _)

end HodgeAtoms
