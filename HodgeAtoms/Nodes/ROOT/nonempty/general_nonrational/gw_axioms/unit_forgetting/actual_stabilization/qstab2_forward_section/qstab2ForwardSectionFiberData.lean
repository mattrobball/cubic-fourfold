module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkGeometricFiberDescription
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.SmoothAtIso
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_h1_zero
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_normalization_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.q_slice_components_contra
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.AttachingPointStalk
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReducedOfStalkUnit
import Hironaka.Algebra.RegularSmooth.SchemeForms
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On base-changed pointed prestable curves, the base-changed contraction carries the
forgotten marking to the base-changed section and each remaining marking to the
corresponding marking of the target curve. -/
private theorem pullbackMarking_comp_pullbackMap {S T : Scheme} {n : ℕ}
    {F : PointedPrestableFamily S (n + 1)} {G : PointedPrestableFamily S n}
    {r : F.total ⟶ G.total} (hr : r ≫ G.toBase = F.toBase)
    {δ : S ⟶ G.total} (hδsec : δ ≫ G.toBase = 𝟙 S)
    (hrem : ∀ i : Fin n, F.marking i.succ ≫ r = G.marking i)
    (hδ : δ = F.marking 0 ≫ r) (t : T ⟶ S) :
    let rₜ : (F.pullback t).total ⟶ (G.pullback t).total :=
      pullback.map F.toBase t G.toBase t r (𝟙 _) (𝟙 _)
        (by simpa using hr.symm) (by simp)
    let δₜ : T ⟶ (G.pullback t).total :=
      pullback.lift (t ≫ δ) (𝟙 _)
        (by simp [Category.assoc, hδsec])
    (F.pullback t).marking 0 ≫ rₜ = δₜ ∧
      ∀ i : Fin n, (F.pullback t).marking i.succ ≫ rₜ = (G.pullback t).marking i := by
  have hmapfst : pullback.map F.toBase t G.toBase t r (𝟙 T) (𝟙 S)
        (by simpa using hr.symm) (by simp) ≫ pullback.fst G.toBase t =
      pullback.fst F.toBase t ≫ r :=
    Stacks.CategoryTheory.Limits.pullback.map_fst F.toBase t G.toBase t r (𝟙 T) (𝟙 S)
      (by simpa using hr.symm) (by simp)
  have hmapsnd : pullback.map F.toBase t G.toBase t r (𝟙 T) (𝟙 S)
        (by simpa using hr.symm) (by simp) ≫ pullback.snd G.toBase t =
      pullback.snd F.toBase t := by
    simp
  refine ⟨?_, fun i ↦ ?_⟩
  · apply pullback.hom_ext
    · exact calc ((F.pullback t).marking 0 ≫
            pullback.map F.toBase t G.toBase t r (𝟙 T) (𝟙 S)
              (by simpa using hr.symm) (by simp)) ≫ pullback.fst G.toBase t
          = (F.pullback t).marking 0 ≫ (pullback.fst F.toBase t ≫ r) :=
            (Category.assoc _ _ _).trans (congrArg _ hmapfst)
        _ = (t ≫ F.marking 0) ≫ r :=
            (Category.assoc _ _ _).symm.trans
              (congrArg (fun f ↦ f ≫ r)
                (PointedPrestableFamily.pullback_marking_fst F t 0))
        _ = t ≫ δ :=
            (Category.assoc _ _ _).trans (congrArg _ hδ.symm)
        _ = pullback.lift (t ≫ δ) (𝟙 T) (by simp [Category.assoc, hδsec]) ≫
              pullback.fst G.toBase t :=
            (pullback.lift_fst _ _ _).symm
    · exact calc ((F.pullback t).marking 0 ≫
            pullback.map F.toBase t G.toBase t r (𝟙 T) (𝟙 S)
              (by simpa using hr.symm) (by simp)) ≫ pullback.snd G.toBase t
          = (F.pullback t).marking 0 ≫ pullback.snd F.toBase t :=
            (Category.assoc _ _ _).trans (congrArg _ hmapsnd)
        _ = 𝟙 T := PointedPrestableFamily.pullback_marking_snd F t 0
        _ = pullback.lift (t ≫ δ) (𝟙 T) (by simp [Category.assoc, hδsec]) ≫
              pullback.snd G.toBase t :=
            (pullback.lift_snd _ _ _).symm
  · apply pullback.hom_ext
    · exact calc ((F.pullback t).marking i.succ ≫
            pullback.map F.toBase t G.toBase t r (𝟙 T) (𝟙 S)
              (by simpa using hr.symm) (by simp)) ≫ pullback.fst G.toBase t
          = (F.pullback t).marking i.succ ≫ (pullback.fst F.toBase t ≫ r) :=
            (Category.assoc _ _ _).trans (congrArg _ hmapfst)
        _ = (t ≫ F.marking i.succ) ≫ r :=
            (Category.assoc _ _ _).symm.trans
              (congrArg (fun f ↦ f ≫ r)
                (PointedPrestableFamily.pullback_marking_fst F t i.succ))
        _ = t ≫ G.marking i :=
            (Category.assoc _ _ _).trans (congrArg _ (hrem i))
        _ = (G.pullback t).marking i ≫ pullback.fst G.toBase t :=
            (PointedPrestableFamily.pullback_marking_fst G t i).symm
    · exact calc ((F.pullback t).marking i.succ ≫
            pullback.map F.toBase t G.toBase t r (𝟙 T) (𝟙 S)
              (by simpa using hr.symm) (by simp)) ≫ pullback.snd G.toBase t
          = (F.pullback t).marking i.succ ≫ pullback.snd F.toBase t :=
            (Category.assoc _ _ _).trans (congrArg _ hmapsnd)
        _ = 𝟙 T := PointedPrestableFamily.pullback_marking_snd F t i.succ
        _ = (G.pullback t).marking i ≫ pullback.snd G.toBase t :=
            (PointedPrestableFamily.pullback_marking_snd G t i).symm

/-- If a morphism of pointed prestable curves over a field is an isomorphism over the base,
carries the forgotten marking to the section point and the remaining markings to the
markings of the target, and no remaining marking is the forgotten marking, then the
section point is smooth and is not a marking. -/
private theorem sectionPoint_smooth_unmarked_of_isIso_map
    {K : Type u} [Field K] {m n : ℕ}
    {C' : PointedPrestableFamily (Spec (.of K)) m}
    {C : PointedPrestableFamily (Spec (.of K)) n}
    {r : C'.total ⟶ C.total} [IsIso r] (hr : r ≫ C.toBase = C'.toBase)
    {δ : Spec (.of K) ⟶ C.total} {forgotten : Fin m} {remaining : Fin n → Fin m}
    (hδ : δ = C'.marking forgotten ≫ r)
    (hrem : ∀ i : Fin n, C'.marking (remaining i) ≫ r = C.marking i)
    (hne : ∀ i : Fin n, remaining i ≠ forgotten) :
    δ (IsLocalRing.closedPoint K) ∈ C.toBase.smoothLocus ∧
      ¬ ∃ i : Fin n, C.marking i (IsLocalRing.closedPoint K) =
        δ (IsLocalRing.closedPoint K) := by
  have hq_smooth : C'.marking forgotten (IsLocalRing.closedPoint K) ∈
      C'.toBase.smoothLocus :=
    C'.range_marking_subset_smoothLocus forgotten ⟨IsLocalRing.closedPoint K, rfl⟩
  have hδpt : δ (IsLocalRing.closedPoint K) =
      r (C'.marking forgotten (IsLocalRing.closedPoint K)) := by
    rw [hδ]
    exact Scheme.Hom.comp_apply _ _ _
  have hsmooth : C'.toBase.smoothLocus = r ⁻¹ᵁ C.toBase.smoothLocus := by
    have h := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso (CategoryTheory.asIso r)
      (Iso.refl (Spec (.of K))) C'.toBase C.toBase (by simpa using hr)
    simpa using h
  have hmem : r (C'.marking forgotten (IsLocalRing.closedPoint K)) ∈
      C.toBase.smoothLocus := by
    have h2 : C'.marking forgotten (IsLocalRing.closedPoint K) ∈
        r ⁻¹ᵁ C.toBase.smoothLocus := by
      rw [← hsmooth]
      exact hq_smooth
    exact h2
  refine ⟨?_, ?_⟩
  · rw [hδpt]
    exact hmem
  · rintro ⟨i, hi⟩
    have hrempt : C.marking i (IsLocalRing.closedPoint K) =
        r (C'.marking (remaining i) (IsLocalRing.closedPoint K)) := by
      have h := Scheme.Hom.comp_apply (C'.marking (remaining i)) r
        (IsLocalRing.closedPoint K)
      rw [hrem i] at h
      exact h
    have heq : C'.marking (remaining i) (IsLocalRing.closedPoint K) =
        C'.marking forgotten (IsLocalRing.closedPoint K) := by
      have hinj : Function.Injective r := by
        intro a b hab
        have h := congrArg (⇑(CategoryTheory.inv r)) hab
        simpa [← Scheme.Hom.comp_apply] using h
      apply hinj
      rw [← hrempt, hi, hδpt]
    exact C'.marking_apply_ne (hne i) _ heq

/-- Refine the basic contraction data to the stated geometric description of every fiber. -/
@[blueprint "qstab2_forward_section_fiber_data"]
theorem qstab2ForwardSectionFiberData
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk Y.structureMap)))
    (n : ℕ) (h : β ≠ 0 ∨ 4 ≤ n + 1) :
    let sY := Y.structureMap
    let Stable (S : Over (Spec (.of ℂ))) (m : ℕ) :=
      ((degreeStableMapProperty Y m β).prop
        (LocallyDiscrete.mk (op S))).FullSubcategory
    let curve (S : Over (Spec (.of ℂ))) (m : ℕ) : Stable S m ⥤ Over S.left :=
      ObjectProperty.ι _ ⋙ Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
        PrestableMap.toCurve ⋙ PointedPrestableFamily.toOver
    let Section (S : Over (Spec (.of ℂ))) (m : ℕ) :=
      StructuredArrow (Over.mk (𝟙 S.left)) (curve S m)
    let sectionCurve (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Section S m ⥤ Over S.left := StructuredArrow.proj _ _ ⋙ curve S m
    let underlying {S : Over (Spec (.of ℂ))} {m : ℕ} (η : Stable S m) := η.obj.of.obj
    ∀ (Φ : ∀ S, Stable S (n + 1) ⥤ Section S n)
      (ρ : ∀ S, curve S (n + 1) ⟶ Φ S ⋙ sectionCurve S n),
      (hContraction : ∀ S (η : Stable S (n + 1)),
        IsForgottenMarkFiberContraction (underlying η)
          (underlying ((Φ S).obj η).right) 0 ((ρ S).app η).left
          (Over.w ((ρ S).app η))) →
      (hData : ∀ S (η : Stable S (n + 1)),
        let ξδ := (Φ S).obj η
        let G := underlying ξδ.right
        let F := underlying η
        let r : F.curve.total ⟶ G.curve.total := ((ρ S).app η).left
        let δ : S.left ⟶ G.curve.total := ξδ.hom.left
        r ≫ G.map = F.map ∧
        (∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i) ∧
        δ = F.curve.marking 0 ≫ r) →
      ∀ S (η : Stable S (n + 1)),
        let ξδ := (Φ S).obj η
        let G := underlying ξδ.right
        let F := underlying η
        let r : F.curve.total ⟶ G.curve.total := ((ρ S).app η).left
        let δ : S.left ⟶ G.curve.total := ξδ.hom.left
        ∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S.left),
          let C' := (F.pullback t).curve
          let C := (G.pullback t).curve
          let rₜ : C'.total ⟶ C.total :=
            pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
              (by
                have hr : r ≫ G.curve.toBase = F.curve.toBase := Over.w ((ρ S).app η)
                exact (Category.comp_id F.curve.toBase).trans hr.symm)
              (by simp)
          let δₜ : Spec (.of K) ⟶ C.total :=
            pullback.lift (t ≫ δ) (𝟙 _)
              (by
                have hs : δ ≫ G.curve.toBase = 𝟙 S.left := Over.w ξδ.hom
                calc
                  (t ≫ δ) ≫ G.curve.toBase = t ≫ (δ ≫ G.curve.toBase) :=
                    Category.assoc t δ G.curve.toBase
                  _ = t ≫ 𝟙 S.left := congrArg (fun f : S.left ⟶ S.left => t ≫ f) hs
                  _ = t := Category.comp_id t
                  _ = 𝟙 _ ≫ t := (Category.id_comp t).symm)
          ExtraMarkGeometricFiberDescription C' C rₜ δₜ 0 Fin.succ
            (fun E {_Z} _ _ => (F.pullback t).IsContractedComponent E) := by
  refine fun Φ ρ hContraction hData S η K _ _ t => ?_
  obtain ⟨hmap, hmarks, hsection⟩ := hData S η
  have hbase : ((ρ S).app η).left ≫ (((Φ S).obj η).right.obj.of.obj).curve.toBase =
      (η.obj.of.obj).curve.toBase := Over.w ((ρ S).app η)
  have hδsec : ((Φ S).obj η).hom.left ≫ (((Φ S).obj η).right.obj.of.obj).curve.toBase =
      𝟙 S.left := Over.w ((Φ S).obj η).hom
  obtain ⟨hmark0, hmarkS⟩ :=
    pullbackMarking_comp_pullbackMap hbase hδsec hmarks hsection t
  have hcontr := (isForgottenMarkFiberContraction_iff (η.obj.of.obj)
    (((Φ S).obj η).right.obj.of.obj) 0 ((ρ S).app η).left hbase).mp (hContraction S η)
  obtain ⟨hIsoOrExc, hExcIff, hThird⟩ := hcontr K t
  -- name the pieces of the base-changed picture
  set F' := (η.obj.of.obj).pullback t with hF'def
  set G' := (((Φ S).obj η).right.obj.of.obj).pullback t with hG'def
  set rₜ : F'.curve.total ⟶ G'.curve.total :=
    pullback.map (η.obj.of.obj).curve.toBase t
      (((Φ S).obj η).right.obj.of.obj).curve.toBase t ((ρ S).app η).left
      (𝟙 (Spec (.of K))) (𝟙 S.left) (by with_unfolding_all exact hbase.symm) (by simp)
    with hrₜdef
  set δₜ : Spec (.of K) ⟶ G'.curve.total :=
    pullback.lift (t ≫ ((Φ S).obj η).hom.left) (𝟙 (Spec (.of K)))
      (by
        calc
          (t ≫ ((Φ S).obj η).hom.left) ≫
              (((Φ S).obj η).right.obj.of.obj).curve.toBase =
            t ≫ (((Φ S).obj η).hom.left ≫
              (((Φ S).obj η).right.obj.of.obj).curve.toBase) :=
            Category.assoc t ((Φ S).obj η).hom.left _
          _ = t ≫ 𝟙 S.left :=
            congrArg (fun f : S.left ⟶ S.left => t ≫ f) hδsec
          _ = t := Category.comp_id t
          _ = 𝟙 (Spec (.of K)) ≫ t := (Category.id_comp t).symm)
    with hδₜdef
  have hbase' : rₜ ≫ G'.curve.toBase = F'.curve.toBase := by
    rw [hrₜdef]
    with_unfolding_all
      exact (Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _).trans
        (Category.comp_id _)
  change ExtraMarkGeometricFiberDescription F'.curve G'.curve rₜ δₜ 0 Fin.succ
    (fun E {_Z} _ _ => F'.IsContractedComponent E)
  set F := η.obj.of.obj with hFdef
  set G := ((Φ S).obj η).right.obj.of.obj with hGdef
  have hgenus : GenusZero F.curve.toBase := η.obj.of.property
  have hgenusG : GenusZero G.curve.toBase := ((Φ S).obj η).right.obj.of.property
  have hfiber : IsForgottenMarkFiberContraction F G 0 (((ρ S).app η).left) hbase :=
    hContraction S η
  have hmark0' : F'.curve.marking 0 ≫ rₜ = δₜ := hmark0
  have hmarkS' : ∀ i : Fin n, F'.curve.marking i.succ ≫ rₜ = G'.curve.marking i := hmarkS
  haveI hN : AlgebraicGeometry.IsNoetherian F'.curve.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K F'.curve.toBase
  have core : ∀ (k : ↥(Spec (.of K))) (E : Set F'.curve.total)
      (hE : F'.IsContractedComponent E),
      {F'.curve.marking 0 k} ⊆ E →
      specialPointCount F'.curve hE.mem_irreducibleComponents.1.genericPoint = 3 →
      ∃ (π : G'.curve.total) (hπ : IsClosed ({π} : Set G'.curve.total)),
        rₜ ⁻¹' ({π} : Set G'.curve.total) = E ∧
        (rₜ '' E).Subsingleton ∧
        IsIso (pullback.snd rₜ
          (AlgebraicGeometry.Scheme.Opens.ι
            (⟨{π}ᶜ, hπ.isOpen_compl⟩ : G'.curve.total.Opens))) ∧
        δₜ k = π ∧
        (∀ j : Fin n, F'.curve.marking j.succ k ∈ E ↔ π = G'.curve.marking j k) ∧
        ((E ∩ ⋃ Z : {Z : Set F'.curve.total //
          Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1).ncard +
          (insert (F'.curve.marking 0 k) ((fun j : Fin n => F'.curve.marking j.succ k) ''
            {j : Fin n | F'.curve.marking j.succ k ∈ E})).ncard = 3) ∧
        ((insert (F'.curve.marking 0 k) ((fun j : Fin n => F'.curve.marking j.succ k) ''
          {j : Fin n | F'.curve.marking j.succ k ∈ E})).ncard =
          1 + {j : Fin n | F'.curve.marking j.succ k ∈ E}.ncard) ∧
        (∃ u : F'.curve.total.irreducibleComponent E hE.mem_irreducibleComponents ≅
            projectiveLine K,
          u.hom ≫ (projectiveLine K ↘ Spec (.of K)) =
            F'.curve.total.irreducibleComponentι E hE.mem_irreducibleComponents ≫
              F'.curve.toBase) := by
    intro k E hE hmark hcount
    have hk : k = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    have hmark' :
        {((η.obj.of.obj).pullback t).curve.marking 0 (IsLocalRing.closedPoint K)} ⊆ E := by
      rw [← hk]
      exact hmark
    obtain ⟨π, hπclosed, hpre, hsub, hisoU⟩ := hThird E hE hmark' hcount
    have hEmem : E ∈ irreducibleComponents F'.curve.total := hE.mem_irreducibleComponents
    have hx0mem : F'.curve.marking 0 k ∈ E := Set.singleton_subset_iff.mp hmark
    have hδpt : δₜ k = π := by
      have h1 : F'.curve.marking 0 k ∈ rₜ ⁻¹' ({π} : Set G'.curve.total) := by
        rw [hpre]
        exact hx0mem
      have h2 := Scheme.Hom.comp_apply (F'.curve.marking 0) rₜ k
      rw [hmark0'] at h2
      rw [h2]
      exact Set.mem_singleton_iff.mp h1
    have hX : Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit F'.curve.total.ringCatSheaf) 1) := hgenus K t
    have hinterior : interior E ⊆ F'.curve.toBase.smoothLocus := by
      have _hred : IsReduced F'.curve.total := isReduced_of_prestableFamily_field K F'.curve.toBase
      let i := F'.curve.total.irreducibleComponentι E hEmem
      let U : F'.curve.total.Opens := ⟨interior E, isOpen_interior⟩
      have hsurj : Surjective (pullback.snd i U.ι) := by
        refine ⟨?_⟩
        rw [← Set.range_eq_univ, Scheme.Pullback.range_snd,
          Stacks.AlgebraicGeometry.range_irreducibleComponentι]
        ext y
        simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        have hy : U.ι y ∈ (U : Set F'.curve.total) := by
          rw [← Scheme.Opens.range_ι U]
          exact Set.mem_range_self y
        exact interior_subset (show U.ι y ∈ interior E from hy)
      have _hiso : IsIso (pullback.snd i U.ι) := isIso_of_isClosedImmersion_of_surjective _
      have hsm : Smooth (i ≫ F'.curve.toBase) :=
        smooth_irreducibleComponent_of_prestable_genusZero K F'.curve.toBase hX hEmem
      have hU : Smooth (U.ι ≫ F'.curve.toBase) := by
        have h : U.ι = inv (pullback.snd i U.ι) ≫ pullback.fst i U.ι ≫ i := by
          rw [pullback.condition, IsIso.inv_hom_id_assoc]
        rw [h, Category.assoc, Category.assoc]
        infer_instance
      have hle := (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus F'.curve.toBase U).mp hU
      intro x hx
      exact hle hx
    have hnotatt_interior : ∀ {z : F'.curve.total}, z ∈ E →
        z ∉ E ∩ ⋃ Z : {Z : Set F'.curve.total //
          Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1 →
        z ∈ interior E := by
      intro z hzE hzatt
      haveI : Finite {Z : Set F'.curve.total //
          Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E} := by
        have hfin : (irreducibleComponents F'.curve.total).Finite :=
          TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
        have hfin' : {Z : Set F'.curve.total |
            Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}.Finite :=
          hfin.subset (fun Z hZ => hZ.1)
        haveI := hfin'.fintype
        infer_instance
      have hclosed : IsClosed (⋃ Z : {Z : Set F'.curve.total //
          Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1) :=
        isClosed_iUnion_of_finite (fun Z => isClosed_of_mem_irreducibleComponents Z.1 Z.2.1)
      have hUsub : (⋃ Z : {Z : Set F'.curve.total //
          Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1)ᶜ ⊆ E := by
        intro w hw
        by_contra hwE
        have hcompmem : irreducibleComponent w ∈
            irreducibleComponents F'.curve.total :=
          irreducibleComponent_mem_irreducibleComponents w
        have hne : irreducibleComponent w ≠ E :=
          fun h => hwE (h ▸ mem_irreducibleComponent (x := w))
        exact hw (Set.mem_iUnion.mpr
          ⟨⟨irreducibleComponent w, hcompmem, hne⟩, mem_irreducibleComponent (x := w)⟩)
      exact interior_maximal hUsub hclosed.isOpen_compl (by
        rw [Set.mem_compl_iff]
        intro hzU
        exact hzatt ⟨hzE, hzU⟩)
    have hattach_eq : E ∩ ⋃ Z : {Z : Set F'.curve.total //
        Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1 =
        {z ∈ E | z ∉ F'.curve.toBase.smoothLocus} := by
      ext z
      constructor
      · intro hz
        obtain ⟨hzE, hzU⟩ := hz
        obtain ⟨Z, hzZ⟩ := Set.mem_iUnion.mp hzU
        refine ⟨hzE, ?_⟩
        intro hzsm
        have hreg : IsRegularLocalRing (F'.curve.total.presheaf.stalk z) :=
          AlgebraicGeometry.Scheme.isRegularAt_of_mem_smoothLocus _ hzsm
        obtain ⟨p, q, hpq⟩ :=
          Stacks.AlgebraicGeometry.exists_ne_mem_minimalPrimes_stalk_of_irreducibleComponents
            F'.curve.total z hEmem Z.2.1 (fun h => Z.2.2 h.symm) hzE hzZ
        haveI := hreg
        haveI : IsDomain (F'.curve.total.presheaf.stalk z) := inferInstance
        have hp0 : (p.1 : Ideal _) = ⊥ :=
          le_antisymm (p.2.2 (y := (⊥ : Ideal _)) ⟨by infer_instance, bot_le⟩ bot_le) bot_le
        have hq0 : (q.1 : Ideal _) = ⊥ :=
          le_antisymm (q.2.2 (y := (⊥ : Ideal _)) ⟨by infer_instance, bot_le⟩ bot_le) bot_le
        exact hpq (Subtype.ext (hp0.trans hq0.symm))
      · intro hz
        obtain ⟨hzE, hzsm⟩ := hz
        by_contra hzatt
        exact hzsm (hinterior (hnotatt_interior hzE hzatt))
    have hν := component_fromNormalization_injective_range K F'.curve.toBase hX hEmem
    set ν := (F'.curve.total.fromSpecResidueField hEmem.1.genericPoint).fromNormalization
      with hνdef
    have hScount : {z ∈ E | z ∉ F'.curve.toBase.smoothLocus ∨
        ∃ i, z ∈ Set.range (F'.curve.marking i)}.ncard = 3 := by
      have hseq : {z ∈ E | z ∉ F'.curve.toBase.smoothLocus ∨
            ∃ i, z ∈ Set.range (F'.curve.marking i)} =
          ν '' {y | ν y ∉ F'.curve.toBase.smoothLocus ∨
            ∃ i, ν y ∈ Set.range (F'.curve.marking i)} := by
        ext z
        simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_sep_iff]
        constructor
        · rintro ⟨hzE, hz⟩
          obtain ⟨y, hy⟩ : ∃ y, ν y = z := by
            have hzrange : z ∈ Set.range ν := by
              rw [hν.2]
              exact hzE
            exact hzrange
          exact ⟨y, by rw [hy]; exact hz, hy⟩
        · rintro ⟨y, hy, rfl⟩
          have hmem : ν y ∈ Set.range ν := ⟨y, rfl⟩
          rw [hν.2] at hmem
          exact ⟨hmem, hy⟩
      rw [hseq, Set.ncard_image_of_injective _ hν.1]
      exact hcount
    have hmarksE : ∀ j : Fin n, F'.curve.marking j.succ k ∈ E ↔ π = G'.curve.marking j k := by
      intro j
      have h2 := Scheme.Hom.comp_apply (F'.curve.marking j.succ) rₜ k
      rw [hmarkS' j] at h2
      constructor
      · intro hj
        have h3 : rₜ (F'.curve.marking j.succ k) = π := by
          have h4 : F'.curve.marking j.succ k ∈ rₜ ⁻¹' ({π} : Set G'.curve.total) := by
            rw [hpre]
            exact hj
          exact Set.mem_singleton_iff.mp h4
        rw [h3] at h2
        exact h2.symm
      · intro hj
        have h3 : rₜ (F'.curve.marking j.succ k) = π := by
          rw [← h2]
          exact hj.symm
        have h4 : F'.curve.marking j.succ k ∈ rₜ ⁻¹' ({π} : Set G'.curve.total) :=
          Set.mem_singleton_iff.mpr h3
        rwa [hpre] at h4
    have hSdecomp : {z ∈ E | z ∉ F'.curve.toBase.smoothLocus ∨
          ∃ i, z ∈ Set.range (F'.curve.marking i)} =
        (E ∩ ⋃ Z : {Z : Set F'.curve.total //
          Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1) ∪
          {z ∈ E | ∃ i, z ∈ Set.range (F'.curve.marking i)} := by
      ext z
      constructor
      · rintro ⟨hzE, hz | hz⟩
        · exact Or.inl (by rw [hattach_eq]; exact ⟨hzE, hz⟩)
        · exact Or.inr ⟨hzE, hz⟩
      · rintro (hz | ⟨hzE, hz⟩)
        · have hz' : z ∈ {z ∈ E | z ∉ F'.curve.toBase.smoothLocus} := by
            rw [← hattach_eq]
            exact hz
          exact ⟨hz'.1, Or.inl hz'.2⟩
        · exact ⟨hzE, Or.inr hz⟩
    have hdisj : Disjoint
        (E ∩ ⋃ Z : {Z : Set F'.curve.total //
          Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1)
        {z ∈ E | ∃ i, z ∈ Set.range (F'.curve.marking i)} := by
      rw [Set.disjoint_left]
      rintro z hzattach ⟨_hzE, i, hi⟩
      have hns : z ∉ F'.curve.toBase.smoothLocus := by
        have hz' : z ∈ {z ∈ E | z ∉ F'.curve.toBase.smoothLocus} := by
          rw [← hattach_eq]
          exact hzattach
        exact hz'.2
      obtain ⟨w, rfl⟩ := hi
      exact hns (F'.curve.range_marking_subset_smoothLocus i ⟨w, rfl⟩)
    have hmarkset : {z ∈ E | ∃ i, z ∈ Set.range (F'.curve.marking i)} =
        insert (F'.curve.marking 0 k)
          ((fun j : Fin n => F'.curve.marking j.succ k) ''
            {j : Fin n | F'.curve.marking j.succ k ∈ E}) := by
      ext z
      simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hzE, i, w, rfl⟩
        have hw : w = k := Subsingleton.elim _ _
        rw [hw] at hzE ⊢
        by_cases hi : i = 0
        · subst hi
          exact Or.inl rfl
        · have hiv : i.val ≠ 0 := by
            intro hv
            apply hi
            exact Fin.ext hv
          obtain ⟨j, rfl⟩ : ∃ j : Fin n, j.succ = i := by
            refine ⟨⟨i.val - 1, by have h2 := i.2; omega⟩, ?_⟩
            apply Fin.ext
            simp only [Fin.val_succ]
            omega
          exact Or.inr ⟨j, hzE, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨hx0mem, 0, k, rfl⟩
        · exact ⟨hj, _, k, rfl⟩
    have hinjmark : Function.Injective
        (fun j : Fin n => F'.curve.marking j.succ k) := by
      intro a b hab
      by_contra hne
      have hidx : a.succ ≠ b.succ := fun h => hne (Fin.succ_inj.mp h)
      exact F'.curve.marking_apply_ne hidx _ hab
    have hfinS : {z ∈ E | z ∉ F'.curve.toBase.smoothLocus ∨
        ∃ i, z ∈ Set.range (F'.curve.marking i)}.Finite :=
      Set.finite_of_ncard_pos (by omega)
    have hcountAttach :
        (E ∩ ⋃ Z : {Z : Set F'.curve.total //
          Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1).ncard +
        (insert (F'.curve.marking 0 k)
          ((fun j : Fin n => F'.curve.marking j.succ k) ''
            {j : Fin n | F'.curve.marking j.succ k ∈ E})).ncard = 3 := by
      have hfin1 : (E ∩ ⋃ Z : {Z : Set F'.curve.total //
          Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1).Finite := by
        rw [hattach_eq]
        exact hfinS.subset (fun z hz => ⟨hz.1, Or.inl hz.2⟩)
      have hfin2 : (insert (F'.curve.marking 0 k)
          ((fun j : Fin n => F'.curve.marking j.succ k) ''
            {j : Fin n | F'.curve.marking j.succ k ∈ E})).Finite := by
        rw [← hmarkset]
        exact hfinS.subset (fun z hz => ⟨hz.1, Or.inr hz.2⟩)
      have hfin2' : {z ∈ E | ∃ i, z ∈ Set.range (F'.curve.marking i)}.Finite := by
        rw [hmarkset]
        exact hfin2
      calc (E ∩ ⋃ Z : {Z : Set F'.curve.total //
              Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1).ncard +
            (insert (F'.curve.marking 0 k)
              ((fun j : Fin n => F'.curve.marking j.succ k) ''
                {j : Fin n | F'.curve.marking j.succ k ∈ E})).ncard
          = (E ∩ ⋃ Z : {Z : Set F'.curve.total //
              Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1).ncard +
            {z ∈ E | ∃ i, z ∈ Set.range (F'.curve.marking i)}.ncard :=
            congrArg (fun s => (E ∩ ⋃ Z : {Z : Set F'.curve.total //
              Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1).ncard + s.ncard)
              hmarkset.symm
        _ = ((E ∩ ⋃ Z : {Z : Set F'.curve.total //
              Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1) ∪
              {z ∈ E | ∃ i, z ∈ Set.range (F'.curve.marking i)}).ncard :=
            (Set.ncard_union_eq hdisj hfin1 hfin2').symm
        _ = {z ∈ E | z ∉ F'.curve.toBase.smoothLocus ∨
              ∃ i, z ∈ Set.range (F'.curve.marking i)}.ncard := by
            rw [← hSdecomp]
        _ = 3 := hScount
    have hmarkncard : (insert (F'.curve.marking 0 k)
          ((fun j : Fin n => F'.curve.marking j.succ k) ''
            {j : Fin n | F'.curve.marking j.succ k ∈ E})).ncard =
        1 + {j : Fin n | F'.curve.marking j.succ k ∈ E}.ncard := by
      have hx0not : F'.curve.marking 0 k ∉
          (fun j : Fin n => F'.curve.marking j.succ k) ''
            {j : Fin n | F'.curve.marking j.succ k ∈ E} := by
        rintro ⟨j, _hj, hj⟩
        exact F'.curve.marking_apply_ne (Fin.succ_ne_zero j) _ hj
      have hfinimg : ((fun j : Fin n => F'.curve.marking j.succ k) ''
            {j : Fin n | F'.curve.marking j.succ k ∈ E}).Finite :=
        (Set.toFinite _).image _
      rw [Set.ncard_insert_of_notMem hx0not hfinimg,
        Set.ncard_image_of_injective _ hinjmark, add_comm]
    have hcompIso : ∃ u : F'.curve.total.irreducibleComponent E hEmem ≅ projectiveLine K,
        u.hom ≫ (projectiveLine K ↘ Spec (.of K)) =
          F'.curve.total.irreducibleComponentι E hEmem ≫ F'.curve.toBase := by
      let Z := F'.curve.total.irreducibleComponent E hEmem
      let e := F'.curve.total.irreducibleComponentι E hEmem
      letI : Z.Over (Spec (.of K)) := ⟨e ≫ F'.curve.toBase⟩
      have hsm : Smooth (e ≫ F'.curve.toBase) :=
        smooth_irreducibleComponent_of_prestable_genusZero K F'.curve.toBase hX hEmem
      haveI : Smooth (Z ↘ Spec (.of K)) := inferInstanceAs (Smooth (e ≫ F'.curve.toBase))
      obtain ⟨_νmod, hCcurve, _⟩ :=
        HodgeAtoms.component_generic_normalization_is_modification K F'.curve.toBase hEmem
      haveI : Scheme.IsCurveOver (X := Z) K := hCcurve
      haveI : ∀ y : CodimensionOnePoint Z, IsDiscreteValuationRing (Z.presheaf.stalk (y : Z)) :=
        fun y => TauCeti.AlgebraicGeometry.isDiscreteValuationRing_stalk_of_smooth K y
      have hZcomp : Subsingleton
          (Scheme.Modules.Cohomology (SheafOfModules.unit Z.ringCatSheaf) 1) :=
        HodgeAtoms.subsingleton_cohomology_one_irreducibleComponent_of_subsingleton K
          F'.curve.toBase hX hEmem
      haveI hH1' : Subsingleton
          (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Z).obj 1) :=
        @Equiv.subsingleton _ _
          ((Scheme.Modules.cohomologyFunctor Z 1).mapIso
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit Z)).addCommGroupIsoToAddEquiv.toEquiv
          hZcomp
      obtain ⟨s, hs⟩ := Stacks.AlgebraicGeometry.exists_lift_of_isClosedImmersion e
        (F'.curve.marking 0) (by
          intro y hy
          obtain ⟨w, rfl⟩ := hy
          have hw : w = IsLocalRing.closedPoint K := Subsingleton.elim _ _
          have hrangeι : Set.range e = E :=
            Stacks.AlgebraicGeometry.range_irreducibleComponentι _ _ _
          rw [hw, hrangeι]
          rw [← hk]
          exact Set.singleton_subset_iff.mp hmark)
      have hssec : s ≫ (Z ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
        show s ≫ e ≫ F'.curve.toBase = 𝟙 _
        rw [← Category.assoc, hs]
        exact F'.curve.marking_comp_toBase 0
      obtain ⟨u, hu⟩ := Z.exists_iso_projectiveLine_of_genus_eq_zero_of_section (k := K)
        Module.finrank_zero_of_subsingleton hssec
      exact ⟨u, hu.comp_over⟩
    exact ⟨π, hπclosed, hpre, hsub, hisoU, hδpt, hmarksE, hcountAttach, hmarkncard, hcompIso⟩
  refine ⟨?_, ?_⟩
  · -- Isomorphism over a smooth unmarked section point.
    intro k p h
    obtain ⟨hsmooth, hunmarked⟩ := h
    by_contra hniso
    have hexc : ∃ (E : Set F'.curve.total) (hE : F'.IsContractedComponent E),
        {F'.curve.marking 0 k} ⊆ E ∧
        specialPointCount F'.curve hE.mem_irreducibleComponents.1.genericPoint = 3 :=
      hExcIff.mpr hniso
    obtain ⟨E, hE, hmark, hsp⟩ := hexc
    obtain ⟨π, hπ, hpre, hsub, hisoU, hδpt, hmarksE, hcountAttach, hmarkncard, hcompIso⟩ :=
      core k E hE hmark hsp
    have hpπ : p = π := hδpt
    have hempty : {j : Fin n | F'.curve.marking j.succ k ∈ E} = ∅ := by
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hj
      have hjπ : π = G'.curve.marking j k := (hmarksE j).mp hj
      exact hunmarked ⟨j, hjπ.symm.trans hpπ.symm⟩
    have h2 : (E ∩ ⋃ Z : {Z : Set F'.curve.total //
        Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1).ncard = 2 := by
      have h3 := hcountAttach
      rw [hmarkncard, hempty] at h3
      simp at h3
      omega
    have hπsm : π ∈ G'.curve.toBase.smoothLocus := by
      rw [← hpπ]
      exact hsmooth
    exact not_mem_smoothLocus_of_contraction_two_attachments (n := n + 1) (Nat.succ_pos n)
      hbase hgenus hgenusG hfiber K t hE hmark hsp hπ hpre hsub hisoU h2 hπsm
  · -- Exceptional fibre.
    intro k p hante
    by_cases hiso : IsIso rₜ
    · haveI : IsIso rₜ := hiso
      have hsu := sectionPoint_smooth_unmarked_of_isIso_map hbase' hmark0.symm hmarkS
        (fun i => Fin.succ_ne_zero i)
      have hnot : ¬ (p ∉ G'.curve.toBase.smoothLocus ∨
          ∃ i : Fin n, G'.curve.marking i k = p) := by
        rintro (h | h)
        · exact h hsu.1
        · exact hsu.2 h
      exact absurd hante hnot
    · have hexc : ∃ (E : Set F'.curve.total) (hE : F'.IsContractedComponent E),
          {F'.curve.marking 0 k} ⊆ E ∧
          specialPointCount F'.curve hE.mem_irreducibleComponents.1.genericPoint = 3 :=
        hExcIff.mpr hiso
      obtain ⟨E, hE, hmark, hsp⟩ := hexc
      obtain ⟨π, hπ, hpre, hsub, hisoU, hδpt, hmarksE, hcountAttach, hmarkncard, hcompIso⟩ :=
        core k E hE hmark hsp
      have hpπ : p = π := hδpt
      have hpc : IsClosed ({p} : Set G'.curve.total) := by
        rw [hpπ]
        exact hπ
      have hpre'' : rₜ ⁻¹' ({p} : Set G'.curve.total) = E := by
        rw [hpπ]
        exact hpre
      have hU : (⟨({p} : Set G'.curve.total)ᶜ, hpc.isOpen_compl⟩ : G'.curve.total.Opens) =
          ⟨({π} : Set G'.curve.total)ᶜ, hπ.isOpen_compl⟩ := by
        ext x
        show x ∈ ({p} : Set G'.curve.total)ᶜ ↔ x ∈ ({π} : Set G'.curve.total)ᶜ
        rw [hpπ]
      have hisoU' : IsIso (pullback.snd rₜ
          (AlgebraicGeometry.Scheme.Opens.ι
            ⟨({p} : Set G'.curve.total)ᶜ, hpc.isOpen_compl⟩)) := by
        rw [hU]
        exact hisoU
      refine ⟨E, hE.mem_irreducibleComponents, hpc, hcompIso, ?_, hpre'', hisoU', ?_, ?_, hE⟩
      · exact Set.singleton_subset_iff.mp hmark
      · intro i hi
        have hiπ : π = G'.curve.marking i k := by
          rw [← hpπ]
          exact hi.symm
        refine ⟨(hmarksE i).mpr hiπ, ?_⟩
        have hsett : {j : Fin n | F'.curve.marking j.succ k ∈ E} = {i} := by
          ext j
          simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
          rw [hmarksE j]
          constructor
          · intro hj
            by_contra hji
            exact G'.curve.marking_apply_ne hji _ (hj.symm.trans hiπ)
          · rintro rfl
            exact hiπ
        have h3 : (E ∩ ⋃ Z : {Z : Set F'.curve.total //
            Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1).ncard = 1 := by
          have h4 := hcountAttach
          rw [hmarkncard, hsett, Set.ncard_singleton] at h4
          omega
        exact h3
      · intro hsing
        have hsing' : π ∉ G'.curve.toBase.smoothLocus := by
          rw [hpπ] at hsing
          exact hsing
        have hempty : {j : Fin n | F'.curve.marking j.succ k ∈ E} = ∅ := by
          ext j
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro hj
          apply hsing'
          rw [(hmarksE j).mp hj]
          exact G'.curve.range_marking_subset_smoothLocus j ⟨k, rfl⟩
        have h3 : (E ∩ ⋃ Z : {Z : Set F'.curve.total //
            Z ∈ irreducibleComponents F'.curve.total ∧ Z ≠ E}, Z.1).ncard = 2 := by
          have h4 := hcountAttach
          rw [hmarkncard, hempty, Set.ncard_empty] at h4
          omega
        exact h3

end HodgeAtoms.Stack
