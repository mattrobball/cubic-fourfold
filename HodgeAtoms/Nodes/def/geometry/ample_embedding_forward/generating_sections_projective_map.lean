module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import Oka.AlgebraicGeometry.ProjectiveSpace.Twist
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeAtoms

/-- The coordinate morphism associated to a globally generating family of sections. -/
@[blueprint "generating_sections_projective_map"]
theorem generatingSectionsProjectiveMap (K : Type u) [CommRing K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (M : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (n : ℕ) (t : Fin (n + 1) → Γ(M.obj, ⊤))
    (hcover : ∀ x : X, ∃ i : Fin (n + 1), x ∈ M.obj.nonvanishingLocus (t i)) :
    ∃ j : X ⟶ ProjectiveSpace n K,
      j ≫ ProjectiveSpace.toSpec n K = X ↘ Spec (.of K) ∧
      Nonempty (M.obj ≅ (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) 1)) ∧
      ∀ i : Fin (n + 1),
        j ⁻¹ᵁ ProjectiveSpace.U n K i = M.obj.nonvanishingLocus (t i) ∧
        ∀ a : Fin (n + 1),
          M.obj.presheaf.map
              (j ⁻¹ᵁ ProjectiveSpace.U n K i).leTop.op (t a) =
            j.app (ProjectiveSpace.U n K i)
              (ProjectiveSpace.xDiv (R := K) i a) •
            M.obj.presheaf.map
              (j ⁻¹ᵁ ProjectiveSpace.U n K i).leTop.op (t i) := by
  classical
  let f : X ⟶ Spec (.of K) := X ↘ Spec (.of K)
  let c : K →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom
  have hcover' : ⨆ i, M.obj.nonvanishingLocus (t i) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨i, hi⟩ := hcover x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  -- TauCeti's projective map needs the index in `Type u`; lift `Fin (n+1)` and
  -- transport along the rename equivalence of polynomial rings.
  let sU : ULift (Fin (n + 1)) → Γ(M.obj, ⊤) := fun i ↦ t i.down
  have hcoverU : ⨆ i, M.obj.nonvanishingLocus (sU i) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨i, hi⟩ := hcover x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨ULift.up i, hi⟩
  let g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K) :=
    M.projectiveMap sU c hcoverU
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
  have hFX : ∀ i : Fin (n + 1),
      F (MvPolynomial.X i) = MvPolynomial.X (ULift.up i) := by
    intro i
    show MvPolynomial.rename ULift.up (MvPolynomial.X i) = _
    rw [MvPolynomial.rename_X]
  have hp_pre : ∀ i : Fin (n + 1),
      p ⁻¹ᵁ ProjectiveSpace.U n K i =
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K)
          (MvPolynomial.X (ULift.up i)) := by
    intro i
    show p ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i) = _
    rw [show p = Proj.map F hF from rfl, Proj.map_preimage_basicOpen, hFX]
  let j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := g ≫ p
  have hpre : ∀ i : Fin (n + 1),
      j ⁻¹ᵁ ProjectiveSpace.U n K i = M.obj.nonvanishingLocus (t i) := by
    intro i
    show (g ≫ p) ⁻¹ᵁ ProjectiveSpace.U n K i = _
    rw [Scheme.Hom.comp_preimage, hp_pre,
      M.projectiveMap_preimage_basicOpen sU c hcoverU]
  refine ⟨j, ?_, ?_, fun i ↦ ⟨hpre i, fun a ↦ ?_⟩⟩
  · -- structure morphism
    have hR : ∀ r : K, F.gradedZeroRingHom (algebraMap K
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
    have htoSpec : ProjectiveSpace.toSpec n K =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := by
      simp only [ProjectiveSpace.toSpec, Proj.toSpecCoeff_def]
    show j ≫ ProjectiveSpace.toSpec n K = f
    rw [htoSpec]
    show (g ≫ p) ≫ _ = f
    rw [Category.assoc, h1, h2]
  · -- twisting sheaf pullback
    have htwist : (Scheme.Modules.pullback p).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) 1) ≅
        Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K) 1 :=
      Proj.pullbackTwistingSheafIso F hF (fun i ↦ MvPolynomial.X i)
        (fun i ↦ MvPolynomial.X_mem_homogeneousSubmodule_one i)
        (by simpa only [ProjectiveSpace.U] using ProjectiveSpace.iSup_U n K) 1
    refine ⟨(M.projectiveMapPullbackTwistingSheafIso sU c hcoverU).symm.trans ?_⟩
    exact ((Scheme.Modules.pullback g).mapIso htwist.symm).trans
      ((Scheme.Modules.pullbackComp g p).app _)
  · -- coordinate formula
    have h := M.projectiveMap_app_awayToSection_smul sU c hcoverU (ULift.up i) (ULift.up a)
    have happ : j.app (ProjectiveSpace.U n K i) (ProjectiveSpace.xDiv (R := K) i a) =
        g.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K)
          (F (MvPolynomial.X i)))
          (Proj.awayToSection _ _
            (HomogeneousLocalization.Away.map F (MvPolynomial.X i)
              (MvPolynomial.awayXDiv K i a))) := by
      have h3 := ConcreteCategory.congr_hom (Proj.awayToSection_comp_appLE F hF
        (s := MvPolynomial.X i) (MvPolynomial.X_mem_homogeneousSubmodule_one i))
        (MvPolynomial.awayXDiv K i a)
      have happ1 : p.app (ProjectiveSpace.U n K i) (ProjectiveSpace.xDiv (R := K) i a) =
          Proj.awayToSection _ _ (HomogeneousLocalization.Away.map F (MvPolynomial.X i)
            (MvPolynomial.awayXDiv K i a)) := h3
      show (g ≫ p).app _ _ = _
      rw [Scheme.Hom.comp_app]
      show g.app _ (p.app _ _) = _
      rw [happ1]
      rfl
    have key2gen : ∀ (t : MvPolynomial (ULift.{u} (Fin (n + 1))) K)
        (ht : t = F (MvPolynomial.X i))
        (w : HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K) t)
        (hw : HomogeneousLocalization.val w =
          Localization.mk (MvPolynomial.X (ULift.up a)) ⟨t ^ 1, by simp⟩),
        cast (congrArg (fun U : (Proj (MvPolynomial.homogeneousSubmodule
            (ULift.{u} (Fin (n + 1))) K)).Opens ↦ (Γ(X, g ⁻¹ᵁ U) : Type _))
          (congrArg (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
            (ULift.{u} (Fin (n + 1))) K)) ht))
          (g.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
              (ULift.{u} (Fin (n + 1))) K) t)
            (Proj.awayToSection _ t w)) =
        g.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K)
          (F (MvPolynomial.X i)))
          (Proj.awayToSection _ _
            (HomogeneousLocalization.Away.map F (MvPolynomial.X i)
              (MvPolynomial.awayXDiv K i a))) := by
      intro t ht w hw
      subst ht
      show g.app _ (Proj.awayToSection _ _ w) = _
      congr 2
      apply HomogeneousLocalization.val_injective
      rw [hw, HomogeneousLocalization.Away.val_map, MvPolynomial.val_awayXDiv]
      have hFX' : ∀ j : Fin (n + 1), F.toRingHom (MvPolynomial.X j) =
          MvPolynomial.X (ULift.up j) := fun j ↦ hFX j
      simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk',
        Localization.mk_eq_mk', hFX, hFX', map_pow]
      rfl
    have key2 : cast (congrArg (fun U : (Proj (MvPolynomial.homogeneousSubmodule
            (ULift.{u} (Fin (n + 1))) K)).Opens ↦ (Γ(X, g ⁻¹ᵁ U) : Type _))
          (congrArg (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
            (ULift.{u} (Fin (n + 1))) K)) (hFX i).symm))
        (g.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
            (ULift.{u} (Fin (n + 1))) K) (MvPolynomial.X (ULift.up i)))
          (Proj.awayToSection _ _ (TauCeti.MvPolynomial.awayXRatio (ULift.up i) (ULift.up a)))) =
      g.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K)
        (F (MvPolynomial.X i)))
        (Proj.awayToSection _ _
          (HomogeneousLocalization.Away.map F (MvPolynomial.X i)
            (MvPolynomial.awayXDiv K i a))) :=
      key2gen _ (hFX i).symm _ (by
        rw [TauCeti.MvPolynomial.awayXRatio_def, HomogeneousLocalization.Away.val_mk])
    have hopeneq : g ⁻¹ᵁ Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (ULift (Fin (n + 1))) K)
        (MvPolynomial.X (ULift.up i)) = j ⁻¹ᵁ ProjectiveSpace.U n K i := by
      rw [M.projectiveMap_preimage_basicOpen sU c hcoverU, hpre i]
    have h4gen : ∀ (U : X.Opens)
        (hU : g ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule
            (ULift.{u} (Fin (n + 1))) K) (MvPolynomial.X (ULift.up i)) = U),
        M.obj.presheaf.map U.leTop.op (t a) =
        (cast (congrArg (fun V : X.Opens ↦ (Γ(X, V) : Type _)) hU)
          (g.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
              (ULift.{u} (Fin (n + 1))) K) (MvPolynomial.X (ULift.up i)))
            (Proj.awayToSection _ _
              (TauCeti.MvPolynomial.awayXRatio (ULift.up i) (ULift.up a))))) •
        M.obj.presheaf.map U.leTop.op (t i) := by
      intro U hU
      subst hU
      exact h.symm
    have h4 : M.obj.presheaf.map
          (j ⁻¹ᵁ ProjectiveSpace.U n K i).leTop.op (t a) =
        (cast (congrArg (fun U : X.Opens ↦ (Γ(X, U) : Type _)) hopeneq)
          (g.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
              (ULift.{u} (Fin (n + 1))) K) (MvPolynomial.X (ULift.up i)))
            (Proj.awayToSection _ _
              (TauCeti.MvPolynomial.awayXRatio (ULift.up i) (ULift.up a))))) •
        M.obj.presheaf.map (j ⁻¹ᵁ ProjectiveSpace.U n K i).leTop.op (t i) :=
      h4gen _ hopeneq
    rw [happ, ← key2]
    exact h4

end HodgeAtoms
