module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Normalization
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.RingTheory.IntegrallyClosed.Stability

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

private instance smoothOfRelativeDimension_pullback_snd_one
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    [SmoothOfRelativeDimension 1 f] :
    SmoothOfRelativeDimension 1 (pullback.snd f g) :=
  (AlgebraicGeometry.smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
    (IsPullback.of_hasPullback f g) ‹_›

private instance smooth_containsIdentities :
    MorphismProperty.ContainsIdentities (@AlgebraicGeometry.Smooth) :=
  ⟨fun _ ↦ inferInstance⟩

/-- For a cartesian square with top `q` and right vertical map `r`, the preimage under `q`
of the smooth locus of the bottom map lies in the smooth locus of the top map. -/
lemma preimage_smoothLocus_le_smoothLocus_of_isPullback
    {X X' S S' : Scheme.{u}} {q : X' ⟶ X} {f : X' ⟶ S'} {g : X ⟶ S} {r : S' ⟶ S}
    (hq : IsPullback q f g r) [LocallyOfFinitePresentation f]
    [LocallyOfFinitePresentation g] :
    q ⁻¹ᵁ g.smoothLocus ≤ f.smoothLocus := by
  haveI := hq.hasPullback
  intro x hx
  change q x ∈ g.smoothLocus at hx
  let e := hq.isoPullback
  have hqfst : q = e.hom ≫ pullback.fst g r :=
    (hq.isoPullback_hom_fst (f := g) (g := r)).symm
  have hfsnd : f = e.hom ≫ pullback.snd g r :=
    (hq.isoPullback_hom_snd (f := g) (g := r)).symm
  have hx' : pullback.fst g r (e.hom x) ∈ g.smoothLocus := by
    have h1 : q x = pullback.fst g r (e.hom x) := by
      simpa only [Scheme.Hom.comp_apply] using
        congrArg (fun φ : X' ⟶ X => φ x) hqfst
    rwa [h1] at hx
  have hbase : e.hom x ∈ (pullback.snd g r).smoothLocus :=
    (AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd g r) hx'
  have hmem' : x ∈ (e.hom ≫ pullback.snd g r).smoothLocus := by
    rw [← AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_eq e.hom
      (pullback.snd g r)]
    exact hbase
  simpa only [hfsnd] using hmem'

/-- The smooth locus of a morphism to the spectrum of a discrete valuation ring is a normal
scheme. -/
lemma isNormalScheme_smoothLocus_dvr
    {R' : Type u} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R')) [LocallyOfFinitePresentation f] :
    TauCeti.AlgebraicGeometry.IsNormalScheme f.smoothLocus.toScheme := by
  haveI hDed : IsDedekindDomain R' := inferInstance
  haveI hRegRing : IsRegularRing R' := inferInstance
  haveI hNoeth : IsLocallyNoetherian (Spec (.of R')) :=
    AlgebraicGeometry.isLocallyNoetherian_Spec.mpr (inferInstance : IsNoetherianRing R')
  haveI hRegStalk : ∀ y : Spec (.of R'),
      IsRegularLocalRing ((Spec (.of R')).presheaf.stalk y) :=
    fun y => TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_Spec (CommRingCat.of R') y
  rw [TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk]
  intro x
  haveI : IsRegularLocalRing ((f.smoothLocus.toScheme).presheaf.stalk x) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth
      (f.smoothLocus.ι ≫ f) x
  exact ⟨inferInstance, Stacks.isIntegrallyClosed_of_isRegularLocalRing _⟩

/-- The extended sections in the normalization of a pullback model stay in the smooth
locus and keep disjoint images. -/
theorem extendSection_normalization_smooth_and_disjoint {R K : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} [SmoothOfRelativeDimension 1 toK]
    (M : TauCeti.Model R K C toK) [M.IsProper] {s : ℕ}
    (p : Fin s → (Spec (.of K) ⟶ C)) (hp : ∀ i, p i ≫ toK = 𝟙 _)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.range (M.extendSection (p i) (hp i)))
      (Set.range (M.extendSection (p j) (hp j))))
    (hmreg : ∀ x : M.total, IsRegularLocalRing (M.total.presheaf.stalk x))
    (E : TauCeti.FiniteDVRExtension R K)
    (M' : TauCeti.Model E.localRing E.extensionField
      (pullback toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))))
      (pullback.snd toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)))))
    [M'.IsProper]
    (q : M'.total ⟶ M.total)
    (hq : IsPullback q M'.toBase M.toBase
      (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))))
    (hgen : M'.genericι ≫ q =
      pullback.fst toK (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))) ≫
        M.genericι) :
    let k := Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
    let r := Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))
    let p' (i : Fin s) : Spec (.of E.extensionField) ⟶ pullback toK k :=
      TauCeti.AlgebraicGeometry.baseChangeSection toK (p i) (hp i) (Over.mk k) ≫
        (pullbackSymmetry k toK).hom
    let hp' (i : Fin s) : p' i ≫ pullback.snd toK k = 𝟙 _ := by
      simpa [p', Category.assoc] using
        TauCeti.AlgebraicGeometry.baseChangeSection_fst toK (p i) (hp i) (Over.mk k)
    (∀ i, Set.range (M'.normalization.extendSection (p' i) (hp' i)) ⊆
      M'.normalization.toBase.smoothLocus) ∧
    Pairwise (fun i j ↦ Disjoint (Set.range (M'.normalization.extendSection (p' i) (hp' i)))
      (Set.range (M'.normalization.extendSection (p' j) (hp' j)))) := by
  classical
  haveI := hmreg
  haveI hNproper : M'.normalization.IsProper :=
    TauCeti.Model.isProper_normalization (M := M')
  let k : Spec (.of E.extensionField) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
  let r : Spec (.of E.localRing) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))
  let p' : Fin s → (Spec (.of E.extensionField) ⟶ pullback toK k) := fun i =>
    TauCeti.AlgebraicGeometry.baseChangeSection toK (p i) (hp i) (Over.mk k) ≫
      (pullbackSymmetry k toK).hom
  have hp' (i : Fin s) : p' i ≫ pullback.snd toK k = 𝟙 _ := by
    simpa [p', Category.assoc] using
      TauCeti.AlgebraicGeometry.baseChangeSection_fst toK (p i) (hp i) (Over.mk k)
  have hσ0 : ∀ i, M'.extendSection (p' i) (hp' i) =
      hq.lift (r ≫ TauCeti.Model.extendSection M (p i) (hp i))
        (𝟙 (Spec (.of E.localRing)))
        (by rw [Category.assoc, TauCeti.Model.extendSection_toBase, Category.comp_id,
          Category.id_comp]) := by
    intro i
    apply (TauCeti.Model.eq_extendSection M' (p' i) (hp' i) _ _ _).symm
    · exact hq.lift_snd _ _ _
    · apply hq.hom_ext
      · calc (Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) ≫
              hq.lift (r ≫ TauCeti.Model.extendSection M (p i) (hp i))
                (𝟙 (Spec (.of E.localRing)))
                (by rw [Category.assoc, TauCeti.Model.extendSection_toBase, Category.comp_id,
                  Category.id_comp])) ≫ q
            = Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) ≫
                (hq.lift (r ≫ TauCeti.Model.extendSection M (p i) (hp i))
                  (𝟙 (Spec (.of E.localRing)))
                  (by rw [Category.assoc, TauCeti.Model.extendSection_toBase, Category.comp_id,
                    Category.id_comp]) ≫ q) := Category.assoc _ _ _
          _ = Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) ≫
                (r ≫ TauCeti.Model.extendSection M (p i) (hp i)) := by
                rw [hq.lift_fst]
          _ = Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) ≫
                r ≫ TauCeti.Model.extendSection M (p i) (hp i) :=
                (Category.assoc _ _ _).symm
          _ = Spec.map (CommRingCat.ofHom (algebraMap R E.extensionField)) ≫
                TauCeti.Model.extendSection M (p i) (hp i) := by
                dsimp only [r]
                rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                  ← IsScalarTower.algebraMap_eq R E.localRing E.extensionField]
          _ = Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
                (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
                  TauCeti.Model.extendSection M (p i) (hp i)) := by
                rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                  ← IsScalarTower.algebraMap_eq R K E.extensionField]
          _ = p' i ≫ (pullback.fst toK k ≫ M.genericι) := by
                rw [TauCeti.Model.specMap_extendSection]
                dsimp only [p']
                rw [Category.assoc (TauCeti.AlgebraicGeometry.baseChangeSection toK
                  (p i) (hp i) (Over.mk k)) (pullbackSymmetry k toK).hom
                  (pullback.fst toK k ≫ M.genericι)]
                rw [← Category.assoc (pullbackSymmetry k toK).hom
                  (pullback.fst toK k) M.genericι]
                rw [CategoryTheory.Limits.pullbackSymmetry_hom_comp_fst]
                rw [← Category.assoc (TauCeti.AlgebraicGeometry.baseChangeSection toK
                  (p i) (hp i) (Over.mk k)) (pullback.snd k toK) M.genericι]
                have hsnd : TauCeti.AlgebraicGeometry.baseChangeSection toK (p i) (hp i)
                    (Over.mk k) ≫ pullback.snd k toK = k ≫ p i := by
                  simpa only [Over.mk_hom] using
                    TauCeti.AlgebraicGeometry.baseChangeSection_snd toK (p i) (hp i) (Over.mk k)
                rw [hsnd]
                rw [Category.assoc]
          _ = p' i ≫ (M'.genericι ≫ q) := by rw [hgen]
          _ = (p' i ≫ M'.genericι) ≫ q := (Category.assoc _ _ _).symm
      · calc (Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) ≫
              hq.lift (r ≫ TauCeti.Model.extendSection M (p i) (hp i))
                (𝟙 (Spec (.of E.localRing)))
                (by rw [Category.assoc, TauCeti.Model.extendSection_toBase, Category.comp_id,
                  Category.id_comp])) ≫ M'.toBase
            = Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) ≫
                (hq.lift (r ≫ TauCeti.Model.extendSection M (p i) (hp i))
                  (𝟙 (Spec (.of E.localRing)))
                  (by rw [Category.assoc, TauCeti.Model.extendSection_toBase, Category.comp_id,
                    Category.id_comp]) ≫ M'.toBase) := Category.assoc _ _ _
          _ = Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) ≫
                (𝟙 (Spec (.of E.localRing))) := by rw [hq.lift_snd]
          _ = Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) :=
                Category.comp_id _
          _ = (p' i ≫ pullback.snd toK k) ≫
                Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) := by
                rw [hp' i, Category.id_comp]
          _ = p' i ≫ (pullback.snd toK k ≫
                Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))) :=
                Category.assoc _ _ _
          _ = p' i ≫ (M'.genericι ≫ M'.toBase) := by
                rw [← TauCeti.Model.genericι_toBase]
          _ = (p' i ≫ M'.genericι) ≫ M'.toBase := (Category.assoc _ _ _).symm
  have hσ' : ∀ i, M'.normalization.extendSection (p' i) (hp' i) ≫
      (M'.normalizationHom.hom ≫ q) = r ≫ TauCeti.Model.extendSection M (p i) (hp i) := by
    intro i
    calc M'.normalization.extendSection (p' i) (hp' i) ≫
          (M'.normalizationHom.hom ≫ q)
        = (M'.normalization.extendSection (p' i) (hp' i) ≫
            M'.normalizationHom.hom) ≫ q := (Category.assoc _ _ _).symm
      _ = M'.extendSection (p' i) (hp' i) ≫ q := by
            rw [TauCeti.Model.extendSection_hom (M := M'.normalization) (N := M')
              M'.normalizationHom]
      _ = (hq.lift (r ≫ TauCeti.Model.extendSection M (p i) (hp i))
            (𝟙 (Spec (.of E.localRing)))
            (by rw [Category.assoc, TauCeti.Model.extendSection_toBase, Category.comp_id,
              Category.id_comp])) ≫ q := by rw [hσ0 i]
      _ = r ≫ TauCeti.Model.extendSection M (p i) (hp i) := hq.lift_fst _ _ _
  have hsmooth0 : ∀ i, ∀ x ∈ Set.range (M'.extendSection (p' i) (hp' i)),
      x ∈ M'.toBase.smoothLocus := by
    intro i x hx
    obtain ⟨y, rfl⟩ := hx
    have hpre : hq.lift (r ≫ TauCeti.Model.extendSection M (p i) (hp i))
        (𝟙 (Spec (.of E.localRing)))
        (by rw [Category.assoc, TauCeti.Model.extendSection_toBase, Category.comp_id,
          Category.id_comp]) y ∈ q ⁻¹ᵁ M.toBase.smoothLocus := by
      change q (hq.lift (r ≫ TauCeti.Model.extendSection M (p i) (hp i))
        (𝟙 (Spec (.of E.localRing)))
        (by rw [Category.assoc, TauCeti.Model.extendSection_toBase, Category.comp_id,
          Category.id_comp]) y) ∈ M.toBase.smoothLocus
      have hqeq : q (hq.lift (r ≫ TauCeti.Model.extendSection M (p i) (hp i))
          (𝟙 (Spec (.of E.localRing)))
          (by rw [Category.assoc, TauCeti.Model.extendSection_toBase, Category.comp_id,
            Category.id_comp]) y) =
          TauCeti.Model.extendSection M (p i) (hp i) (r y) := by
        have h1 := hq.lift_fst (r ≫ TauCeti.Model.extendSection M (p i) (hp i))
          (𝟙 (Spec (.of E.localRing)))
          (by rw [Category.assoc, TauCeti.Model.extendSection_toBase, Category.comp_id,
            Category.id_comp])
        simpa only [Scheme.Hom.comp_apply] using
          congrArg (fun φ : Spec (.of E.localRing) ⟶ M.total => φ y) h1
      rw [hqeq]
      exact M.range_extendSection_subset_smoothLocus (p i) (hp i) ⟨r y, rfl⟩
    have hmem := preimage_smoothLocus_le_smoothLocus_of_isPullback hq hpre
    simpa only [hσ0 i] using hmem
  have hsmooth : ∀ i, ∀ x ∈ Set.range (M'.normalization.extendSection (p' i) (hp' i)),
      x ∈ M'.normalization.toBase.smoothLocus := by
    intro i x hx
    obtain ⟨y, rfl⟩ := hx
    let V : M'.total.Opens := M'.toBase.smoothLocus
    have hνx_pre : M'.normalizationHom.hom
        (M'.normalization.extendSection (p' i) (hp' i) y) ∈ q ⁻¹ᵁ M.toBase.smoothLocus := by
      change q (M'.normalizationHom.hom
        (M'.normalization.extendSection (p' i) (hp' i) y)) ∈ M.toBase.smoothLocus
      have hpt := congrArg
        (fun φ : Spec (.of E.localRing) ⟶ M.total => φ y) (hσ' i)
      have hqeq : q (M'.normalizationHom.hom
          (M'.normalization.extendSection (p' i) (hp' i) y)) =
          TauCeti.Model.extendSection M (p i) (hp i) (r y) := by
        simpa only [Scheme.Hom.comp_apply] using hpt
      rw [hqeq]
      exact M.range_extendSection_subset_smoothLocus (p i) (hp i) ⟨r y, rfl⟩
    have hνx : M'.normalizationHom.hom
        (M'.normalization.extendSection (p' i) (hp' i) y) ∈ V :=
      preimage_smoothLocus_le_smoothLocus_of_isPullback hq hνx_pre
    haveI hVnormal : TauCeti.AlgebraicGeometry.IsNormalScheme V :=
      isNormalScheme_smoothLocus_dvr M'.toBase
    have hle : V ≤ M'.normalizationHom.hom.isoLocus := by
      rw [TauCeti.Model.normalizationHom_hom]
      exact M'.le_isoLocus_fromNormalization_genericι V
    have hiso : IsIso (M'.normalizationHom.hom ∣_ V) :=
      (AlgebraicGeometry.Scheme.Hom.le_isoLocus_iff _).mp hle
    haveI : Smooth (M'.normalizationHom.hom ∣_ V) :=
      MorphismProperty.of_isIso @AlgebraicGeometry.Smooth _
    haveI : Smooth (V.ι ≫ M'.toBase) := inferInstance
    let U : M'.normalization.total.Opens := M'.normalizationHom.hom ⁻¹ᵁ V
    have hxU : M'.normalization.extendSection (p' i) (hp' i) y ∈ U := hνx
    have hUeq : U.ι ≫ M'.normalization.toBase =
        (M'.normalizationHom.hom ∣_ V) ≫ (V.ι ≫ M'.toBase) := by
      rw [show M'.normalization.toBase =
          M'.normalizationHom.hom ≫ M'.toBase from by
        rw [TauCeti.Model.normalization_toBase, TauCeti.Model.normalizationHom_hom]]
      calc U.ι ≫ (M'.normalizationHom.hom ≫ M'.toBase)
          = (U.ι ≫ M'.normalizationHom.hom) ≫ M'.toBase :=
              (Category.assoc _ _ _).symm
        _ = ((M'.normalizationHom.hom ∣_ V) ≫ V.ι) ≫ M'.toBase := by
              rw [AlgebraicGeometry.morphismRestrict_ι]
        _ = (M'.normalizationHom.hom ∣_ V) ≫ (V.ι ≫ M'.toBase) :=
              Category.assoc _ _ _
    have hSmoothU : Smooth (U.ι ≫ M'.normalization.toBase) := by
      rw [hUeq]
      infer_instance
    have hUle : U ≤ M'.normalization.toBase.smoothLocus :=
      (AlgebraicGeometry.Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus
        M'.normalization.toBase U).mp hSmoothU
    exact hUle hxU
  refine ⟨fun i x hx ↦ hsmooth i x hx, fun i j hij ↦ ?_⟩
  dsimp only
  rw [Set.disjoint_left]
  rintro x ⟨y1, rfl⟩ ⟨y2, hy2⟩
  have hpt1 : (M'.normalizationHom.hom ≫ q)
      (M'.normalization.extendSection (p' i) (hp' i) y1) =
      (r ≫ TauCeti.Model.extendSection M (p i) (hp i)) y1 := by
    have h := congrArg
      (fun φ : Spec (.of E.localRing) ⟶ M.total => φ y1) (hσ' i)
    simpa only [Scheme.Hom.comp_apply] using h
  have hpt2 : (M'.normalizationHom.hom ≫ q)
      (M'.normalization.extendSection (p' j) (hp' j) y2) =
      (r ≫ TauCeti.Model.extendSection M (p j) (hp j)) y2 := by
    have h := congrArg
      (fun φ : Spec (.of E.localRing) ⟶ M.total => φ y2) (hσ' j)
    simpa only [Scheme.Hom.comp_apply] using h
  have hcommon : (r ≫ TauCeti.Model.extendSection M (p i) (hp i)) y1 =
      (r ≫ TauCeti.Model.extendSection M (p j) (hp j)) y2 := by
    rw [← hpt1, ← hpt2, hy2]
  exact Set.disjoint_left.mp (hdisj hij)
    ⟨r y1, rfl⟩ ⟨r y2, hcommon.symm⟩

end HodgeAtoms.Stack
