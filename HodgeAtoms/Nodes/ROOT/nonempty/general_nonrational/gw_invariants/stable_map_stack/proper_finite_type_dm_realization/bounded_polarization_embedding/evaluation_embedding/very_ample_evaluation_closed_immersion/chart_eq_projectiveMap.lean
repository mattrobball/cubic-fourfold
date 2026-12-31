module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- A map to polynomial projective space over `K` whose chart data on a cover by opens
`V i` (each mapping into the `i`-th standard chart, where `s i` trivializes the
invertible sheaf and the other sections are the pulled-back coordinate ratios) agrees
with the projective map of the generating sections `s`. No projective bundles occur. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.chart_eq_projectiveMap"]
theorem veryAmple_chart_eq_projectiveMap
    {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) {I : Type u} (s : I → Γ(L.obj, ⊤)) (c : K →+* Γ(X, ⊤))
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule I K))
    (hjbase : j ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule I K) =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c))
    (V : I → X.Opens) (hVcover : (⨆ i, V i) = ⊤)
    (hVle : ∀ i, V i ≤ j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule I K)
      (MvPolynomial.X i))
    (hchart : ∀ i : I,
      ∃ t : SheafOfModules.free
          (R := X.ringCatSheaf.over (V i)) PUnit ≅ L.obj.over (V i),
        L.obj.presheaf.map (V i).leTop.op (s i) =
          Scheme.Modules.trivializationGenerator L.obj t ∧
        ∀ a : I,
          L.obj.presheaf.map (V i).leTop.op (s a) =
            j.appLE _ (V i) (hVle i)
              (Proj.awayToSection _ (MvPolynomial.X i)
                (TauCeti.MvPolynomial.awayXRatio i a)) •
            L.obj.presheaf.map (V i).leTop.op (s i))
    (hcover' : (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤) :
    j = L.projectiveMap s c hcover' := by
  have hDle : ∀ i : I, V i ≤ L.obj.nonvanishingLocus (s i) := by
    intro i
    obtain ⟨t, htgen, -⟩ := hchart i
    have h1 := Scheme.Modules.nonvanishingLocus_trivializationGenerator (M := L.obj) t
    have h2 := Scheme.Modules.nonvanishingLocus_map (V i).leTop (s i)
    rw [htgen, h1] at h2
    exact inf_eq_left.mp h2.symm
  have hgPM : ∀ i : I, V i ≤ (L.projectiveMap s c hcover') ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule I K) (MvPolynomial.X i) := by
    intro i
    rw [L.projectiveMap_preimage_basicOpen]
    exact hDle i
  refine Scheme.Hom.ext_of_appLE_awayXRatio j (L.projectiveMap s c hcover')
    (by rw [hjbase, L.projectiveMap_toSpecCoeff])
    V hVcover hVle hgPM (fun i a => ?_)
  · obtain ⟨t, htgen, htratio⟩ := hchart i
    have hpm_smul : (L.projectiveMap s c hcover').appLE
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule I K) (MvPolynomial.X i))
          (V i) (hgPM i)
          (Proj.awayToSection _ (MvPolynomial.X i)
            (TauCeti.MvPolynomial.awayXRatio i a)) •
        L.obj.presheaf.map (V i).leTop.op (s i) =
        L.obj.presheaf.map (V i).leTop.op (s a) := by
      have h1 : (L.projectiveMap s c hcover').appLE
            (Proj.basicOpen (MvPolynomial.homogeneousSubmodule I K) (MvPolynomial.X i))
            (V i) (hgPM i)
            (Proj.awayToSection _ (MvPolynomial.X i)
              (TauCeti.MvPolynomial.awayXRatio i a)) =
          X.presheaf.map (homOfLE (hDle i)).op (L.sectionRatio s i a) := by
        have h2 := ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_map (f := L.projectiveMap s c hcover')
            (e := (L.projectiveMap_preimage_basicOpen s c hcover' i).ge)
            (i := (homOfLE (hDle i)).op))
          (Proj.awayToSection _ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i a))
        simp only [ConcreteCategory.comp_apply, L.projectiveMap_appLE_awayXRatio] at h2
        exact h2.symm
      rw [h1]
      exact L.map_sectionRatio_smul s i a (hDle i)
    have huniq := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator L.obj t
      (𝟙 (V i)) (L.obj.presheaf.map (V i).leTop.op (s a))
    refine huniq.unique ?_ ?_
    · simpa [htgen] using htratio a
    · simpa [htgen] using hpm_smul.symm

/-- Pulling a coordinate ratio back along a map to projective space composed with
the rename-down projective map of a graded homomorphism `G` recovers the
ratio of the corresponding Fin coordinates. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.chart_eq_projectiveMap.appLE_awayXRatio_ulift_down"]
theorem projMap_appLE_awayXRatio_ulift_down {K : Type u} [Field K] {X : Scheme.{u}} {r : ℕ}
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K))
    {G : MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K}
    (hG : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≤
      (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)).map
        G)
    (hGX : ∀ c : Fin (r + 1), G (MvPolynomial.X (ULift.up c)) = MvPolynomial.X c)
    (a b : Fin (r + 1))
    (hle : (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
        (MvPolynomial.X a)) ≤
      (j ≫ Proj.map G hG) ⁻¹ᵁ Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
        (MvPolynomial.X (ULift.up a))) :
    (j ≫ Proj.map G hG).appLE
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
          (MvPolynomial.X (ULift.up a)))
        (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
          (MvPolynomial.X a)) hle
        (Proj.awayToSection _ (MvPolynomial.X (ULift.up a))
          (TauCeti.MvPolynomial.awayXRatio (ULift.up a) (ULift.up b))) =
      j.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
          (MvPolynomial.X a))
        (Proj.awayToSection _ (MvPolynomial.X a)
          (HomogeneousLocalization.Away.mk _ (MvPolynomial.isHomogeneous_X K a) 1
            (MvPolynomial.X b)
            (by simpa using MvPolynomial.isHomogeneous_X K b))) := by
  have hAway : HomogeneousLocalization.Away.map G
        (MvPolynomial.X (ULift.up a))
        (TauCeti.MvPolynomial.awayXRatio (ULift.up a) (ULift.up b)) =
      HomogeneousLocalization.Away.mk _
        (show G (MvPolynomial.X (ULift.up a)) ∈
          (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1 from
          (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (by
            rw [hGX a]; exact MvPolynomial.isHomogeneous_X K a)) 1
        (G (MvPolynomial.X (ULift.up b)))
        (show G (MvPolynomial.X (ULift.up b)) ∈
          (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1 from
          (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (by
            rw [hGX b]; exact MvPolynomial.isHomogeneous_X K b)) := by
    rw [TauCeti.MvPolynomial.awayXRatio_def, HomogeneousLocalization.Away.map_mk]
  have hsXa : MvPolynomial.X a ∈ (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X K a)
  have hxG : G (MvPolynomial.X (ULift.up b)) ∈
      (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (by
      rw [hGX b]; exact MvPolynomial.isHomogeneous_X K b)
  have hxXa : MvPolynomial.X b ∈ (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X K b)
  have eXa : Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
        (MvPolynomial.X a) ≤
      (Proj.map G hG) ⁻¹ᵁ Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
        (MvPolynomial.X (ULift.up a)) :=
    le_of_eq (by rw [Proj.map_preimage_basicOpen, hGX a])
  set w : Γ(Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
        (MvPolynomial.X (ULift.up a))) :=
    Proj.awayToSection _ (MvPolynomial.X (ULift.up a))
      (TauCeti.MvPolynomial.awayXRatio (ULift.up a) (ULift.up b)) with hw
  have h3 := ConcreteCategory.congr_hom (Proj.awayToSection_comp_appLE
    G hG
    (s := MvPolynomial.X (ULift.up a)) (MvPolynomial.isHomogeneous_X K (ULift.up a)))
    (TauCeti.MvPolynomial.awayXRatio (ULift.up a) (ULift.up b))
  simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at h3
  rw [hAway] at h3
  have h3'' : (Proj.map G hG).appLE
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
          (MvPolynomial.X (ULift.up a)))
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
          (MvPolynomial.X a)) eXa w =
      Proj.awayToSection _ (MvPolynomial.X a)
        (HomogeneousLocalization.Away.mk _ hsXa 1
          (G (MvPolynomial.X (ULift.up b))) hxG) :=
    cast (congrArg (fun t => ∀ (e : Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) t ≤
        (Proj.map G hG) ⁻¹ᵁ Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
          (MvPolynomial.X (ULift.up a)))
        (hs : t ∈ (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1),
        (Proj.map G hG).appLE
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
            (MvPolynomial.X (ULift.up a)))
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) t) e w =
          Proj.awayToSection _ t (HomogeneousLocalization.Away.mk _ hs 1
            (G (MvPolynomial.X (ULift.up b))) hxG)) (hGX a))
      (fun e hs => h3) eXa hsXa
  have hmk : HomogeneousLocalization.Away.mk _ hsXa 1
        (G (MvPolynomial.X (ULift.up b))) hxG =
      HomogeneousLocalization.Away.mk _ hsXa 1 (MvPolynomial.X b) hxXa := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', hGX b]
  have h4 := ConcreteCategory.congr_hom (Scheme.Hom.comp_appLE j
    (Proj.map G hG)
    (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
      (MvPolynomial.X (ULift.up a)))
    (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
      (MvPolynomial.X a)) hle)
    w
  simp only [ConcreteCategory.comp_apply] at h4
  have hmid : j.appLE (Proj.map G hG ⁻¹ᵁ Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
        (MvPolynomial.X (ULift.up a)))
      (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
        (MvPolynomial.X a)) hle
      ((Proj.map G hG).app _ w) =
    j.appLE (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
        (MvPolynomial.X a))
      (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
        (MvPolynomial.X a)) le_rfl
      ((Proj.map G hG).appLE
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
          (MvPolynomial.X (ULift.up a)))
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
          (MvPolynomial.X a)) eXa w) := by
    have h := ConcreteCategory.congr_hom (Scheme.Hom.map_appLE (f := j) (e := le_rfl)
      (i := (homOfLE eXa).op)) ((Proj.map G hG).app _ w)
    simp only [ConcreteCategory.comp_apply] at h
    exact h.symm
  rw [h4, hmid, congrArg
    (⇑(ConcreteCategory.hom (j.appLE
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
        (MvPolynomial.X a))
      (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
        (MvPolynomial.X a)) le_rfl)))
    (h3''.trans (congrArg _ hmk))]
  simp [Scheme.Hom.appLE]

/-- Chart-side assembly over the ULift index: a map `j` to Fin-indexed projective
space with very ample chart data, composed with the rename isomorphism `isoR`, is
the projective map of the ULift-indexed sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.chart_eq_projectiveMap.ulift_eq_projectiveMap"]
theorem veryAmple_chart_ulift_eq_projectiveMap {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) {r : ℕ} {s : Fin (r + 1) → Γ(L.obj, ⊤)}
    {c : K →+* Γ(X, ⊤)}
    {j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)}
    {isoR : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≅
      Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)}
    {Fdown : MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K}
    {hFdown : HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≤
      (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)).map Fdown}
    (hisoRhom : isoR.hom = Proj.map Fdown hFdown)
    (hFXdown : ∀ a : Fin (r + 1), Fdown (MvPolynomial.X (ULift.up a)) =
      MvPolynomial.X a)
    (hjbaseU : (j ≫ isoR.hom) ≫ Proj.toSpecCoeff
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c))
    (hchart : ∀ i : Fin (r + 1),
      ∃ t : SheafOfModules.free
          (R := X.ringCatSheaf.over
            (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
              (MvPolynomial.X i))) PUnit ≅
          L.obj.over
            (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
              (MvPolynomial.X i)),
        L.obj.presheaf.map
            (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
              (MvPolynomial.X i)).leTop.op (s i) =
          Scheme.Modules.trivializationGenerator L.obj t ∧
        ∀ a : Fin (r + 1),
          L.obj.presheaf.map
              (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
                (MvPolynomial.X i)).leTop.op (s a) =
            j.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
                (MvPolynomial.X i))
              (Proj.awayToSection _ (MvPolynomial.X i)
                (HomogeneousLocalization.Away.mk _ (MvPolynomial.isHomogeneous_X K i) 1
                  (MvPolynomial.X a)
                  (by simpa using MvPolynomial.isHomogeneous_X K a))) •
            L.obj.presheaf.map
              (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
                (MvPolynomial.X i)).leTop.op (s i))
    (hcover : (⨆ i, j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
      (MvPolynomial.X i)) = ⊤)
    (hcoverU' : (⨆ i : ULift.{u} (Fin (r + 1)), L.obj.nonvanishingLocus (s i.down)) = ⊤) :
    j ≫ isoR.hom = L.projectiveMap (fun i => s i.down) c hcoverU' := by
  set V : ULift.{u} (Fin (r + 1)) → X.Opens :=
    fun i => j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
      (MvPolynomial.X i.down) with hV_def
  have hVcover : (⨆ i, V i) = ⊤ := by
    rw [iSup_ulift]
    exact hcover
  have hpre : ∀ a : Fin (r + 1), (j ≫ isoR.hom) ⁻¹ᵁ Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
        (MvPolynomial.X (ULift.up a)) =
      j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
        (MvPolynomial.X a) := by
    intro a
    rw [Scheme.Hom.comp_preimage, hisoRhom, Proj.map_preimage_basicOpen, hFXdown a]
  have hVle : ∀ i, V i ≤ (j ≫ isoR.hom) ⁻¹ᵁ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
      (MvPolynomial.X i) := by
    intro i
    obtain ⟨a⟩ := i
    exact le_of_eq (hpre a).symm
  have hchartU : ∀ i : ULift.{u} (Fin (r + 1)),
      ∃ t : SheafOfModules.free (R := X.ringCatSheaf.over (V i)) PUnit ≅ L.obj.over (V i),
        L.obj.presheaf.map (V i).leTop.op (s i.down) =
          Scheme.Modules.trivializationGenerator L.obj t ∧
        ∀ b : ULift.{u} (Fin (r + 1)),
          L.obj.presheaf.map (V i).leTop.op (s b.down) =
            (j ≫ isoR.hom).appLE _ (V i) (hVle i)
              (Proj.awayToSection _ (MvPolynomial.X i)
                (TauCeti.MvPolynomial.awayXRatio i b)) •
            L.obj.presheaf.map (V i).leTop.op (s i.down) := by
    intro i
    obtain ⟨a⟩ := i
    obtain ⟨t, htgen, htratio⟩ := hchart a
    refine ⟨t, htgen, fun b => ?_⟩
    obtain ⟨b⟩ := b
    have hle' : (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
          (MvPolynomial.X a)) ≤
        (j ≫ Proj.map Fdown hFdown) ⁻¹ᵁ Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
          (MvPolynomial.X (ULift.up a)) := by
      have h1 := hpre a
      rw [hisoRhom] at h1
      exact le_of_eq h1.symm
    have happEq' : (j ≫ Proj.map Fdown hFdown).appLE
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
            (MvPolynomial.X (ULift.up a))) (V (ULift.up a)) hle'
          (Proj.awayToSection _ (MvPolynomial.X (ULift.up a))
            (TauCeti.MvPolynomial.awayXRatio (ULift.up a) (ULift.up b))) =
        j.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
            (MvPolynomial.X a))
          (Proj.awayToSection _ (MvPolynomial.X a)
            (HomogeneousLocalization.Away.mk _ (MvPolynomial.isHomogeneous_X K a) 1
              (MvPolynomial.X b)
              (by simpa using MvPolynomial.isHomogeneous_X K b))) :=
      projMap_appLE_awayXRatio_ulift_down j hFdown hFXdown a b hle'
    exact (htratio b).trans (by
      simp only [← happEq', hisoRhom]
      rfl)
  exact veryAmple_chart_eq_projectiveMap L (fun i => s i.down) c (j ≫ isoR.hom) hjbaseU V
    hVcover hVle hchartU hcoverU'


end HodgeAtoms
