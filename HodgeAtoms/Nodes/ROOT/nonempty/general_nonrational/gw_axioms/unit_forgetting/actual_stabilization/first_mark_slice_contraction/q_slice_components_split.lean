module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_normalization_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth
import Hironaka.Algebra.RegularSmooth.SchemeForms
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.AttachingPointStalk
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- At a nonsmooth point of the target of a forgotten-mark contraction, the exceptional
component meets the other irreducible components of the source curve in exactly two
distinct points, both nonsmooth on the source curve.

The hypotheses record that the pulled-back remaining markings are the markings of the
target curve (`hrem`), which is what excludes the case where a remaining marking lies on
the exceptional component and forces the count to be smaller. An earlier version of this
node additionally claimed an étale chart of the target at the point, étale over the split
node `Spec K[x,y]/(xy)`, whose two split-branch pullbacks cover the contraction. That
clause is false whenever one of the two attachment points is a node of the source curve
lying over a common point that is not a node of any étale chart over the split node; the
family "three projective lines in a chain with the middle contracted to a node of the
target" is a counterexample. The chart clause has been removed; the call site needs only
the two attachment points. -/
@[blueprint "first_mark_slice_contraction.q_slice_components.split_cover"]
theorem attachments_eq_two_of_contraction_nonsmooth
    {S V : Scheme.{0}} {q : V ⟶ S} {n : ℕ} (hn : 1 ≤ n)
    {F : PrestableMap q n} {G : PrestableMap q (n - 1)}
    {r : F.curve.total ⟶ G.curve.total} (hbase : r ≫ G.curve.toBase = F.curve.toBase)
    (hgenus : GenusZero F.curve.toBase) (hgenusG : GenusZero G.curve.toBase)
    (hfiber : IsForgottenMarkFiberContraction F G ⟨0, hn⟩ r hbase)
    (K : Type) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
    {E : Set (F.pullback t).curve.total}
    (hEcontr : (F.pullback t).IsContractedComponent E)
    (hmarkE : {(F.curve.pullback t).marking ⟨0, hn⟩ (IsLocalRing.closedPoint K)} ⊆ E)
    (hcount : specialPointCount (F.pullback t).curve
      hEcontr.mem_irreducibleComponents.1.genericPoint = 3)
    {p : (G.pullback t).curve.total}
    (hp : IsClosed ({p} : Set (G.pullback t).curve.total))
    (hpre : pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
      (by simpa using hbase.symm) (by simp) ⁻¹' ({p} : Set (G.pullback t).curve.total) = E)
    (hsub : (pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
      (by simpa using hbase.symm) (by simp) '' E).Subsingleton)
    (hisoU : IsIso (pullback.snd (pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
      (by simpa using hbase.symm) (by simp))
      (show (G.curve.pullback t).total.Opens from
        ⟨({p}ᶜ : Set (G.pullback t).curve.total), hp.isOpen_compl⟩).ι))
    (hpns : p ∉ (G.curve.pullback t).toBase.smoothLocus)
    (hrem : ∀ i : Fin (n - 1),
      F.curve.marking (Fin.cast (by omega) i.succ) ≫ r = G.curve.marking i) :
    ∃ (q₀ q₁ : (F.curve.pullback t).total), q₀ ≠ q₁ ∧
      (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
        Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1) = {q₀, q₁} ∧
      q₀ ∉ (F.curve.pullback t).toBase.smoothLocus ∧
      q₁ ∉ (F.curve.pullback t).toBase.smoothLocus := by
  set x0 : Fin n := Fin.cast (by omega) (0 : Fin (n - 1 + 1)) with hx0def
  set rₜ : (F.curve.pullback t).total ⟶ (G.curve.pullback t).total :=
    pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
      (by simpa using hbase.symm) (by simp) with hrₜdef
  have hfstcalc : ∀ j : Fin n,
      (((F.curve.pullback t).marking j ≫ rₜ) ≫ pullback.fst G.curve.toBase t) =
        (t ≫ F.curve.marking j) ≫ r := by
    intro j
    have h1 : rₜ ≫ pullback.fst G.curve.toBase t =
        pullback.fst F.curve.toBase t ≫ r := by
      rw [hrₜdef]
      exact Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ _ _ _ _ _
    calc (((F.curve.pullback t).marking j ≫ rₜ) ≫ pullback.fst G.curve.toBase t)
        = (F.curve.pullback t).marking j ≫ (pullback.fst F.curve.toBase t ≫ r) :=
          (Category.assoc _ _ _).trans (congrArg _ h1)
      _ = (t ≫ F.curve.marking j) ≫ r :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (fun f => f ≫ r)
              (PointedPrestableFamily.pullback_marking_fst F.curve t j))
  have hsndcalc : ∀ j : Fin n,
      (((F.curve.pullback t).marking j ≫ rₜ) ≫ pullback.snd G.curve.toBase t) =
        𝟙 (Spec (.of K)) := by
    intro j
    have h1 : rₜ ≫ pullback.snd G.curve.toBase t =
        pullback.snd F.curve.toBase t := by
      rw [hrₜdef]
      exact Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _
    calc (((F.curve.pullback t).marking j ≫ rₜ) ≫ pullback.snd G.curve.toBase t)
        = (F.curve.pullback t).marking j ≫ pullback.snd F.curve.toBase t :=
          (Category.assoc _ _ _).trans (congrArg _ h1)
      _ = 𝟙 (Spec (.of K)) := PointedPrestableFamily.pullback_marking_snd F.curve t j
  have hmarkrem : ∀ i : Fin (n - 1),
      (F.curve.pullback t).marking (Fin.cast (by omega) i.succ) ≫ rₜ =
        (G.curve.pullback t).marking i := by
    intro i
    apply pullback.hom_ext
    · calc (((F.curve.pullback t).marking (Fin.cast (by omega) i.succ) ≫ rₜ) ≫
            pullback.fst G.curve.toBase t)
          = (t ≫ F.curve.marking (Fin.cast (by omega) i.succ)) ≫ r := hfstcalc _
        _ = t ≫ G.curve.marking i :=
            (Category.assoc _ _ _).trans (congrArg _ (hrem i))
        _ = (G.curve.pullback t).marking i ≫ pullback.fst G.curve.toBase t :=
            (PointedPrestableFamily.pullback_marking_fst G.curve t i).symm
    · calc (((F.curve.pullback t).marking (Fin.cast (by omega) i.succ) ≫ rₜ) ≫
            pullback.snd G.curve.toBase t)
          = 𝟙 (Spec (.of K)) := hsndcalc _
        _ = (G.curve.pullback t).marking i ≫ pullback.snd G.curve.toBase t :=
            (PointedPrestableFamily.pullback_marking_snd G.curve t i).symm
  have hpre' : rₜ ⁻¹' {p} = E := hpre
  have hx0mem : (F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K) ∈ E := by
    have hx0eq : x0 = ⟨0, hn⟩ := by
      apply Fin.ext
      simp [hx0def]
    rw [hx0eq]
    exact Set.singleton_subset_iff.mp hmarkE
  have hEmem : E ∈ irreducibleComponents (F.pullback t).curve.total :=
    hEcontr.mem_irreducibleComponents
  haveI : AlgebraicGeometry.IsNoetherian (F.pullback t).curve.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K (F.pullback t).curve.toBase
  have hX : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit (F.pullback t).curve.total.ringCatSheaf) 1) := hgenus K t
  have hinterior : interior E ⊆ (F.pullback t).curve.toBase.smoothLocus := by
    have _hred : AlgebraicGeometry.IsReduced (F.pullback t).curve.total :=
      isReduced_of_prestableFamily_field K (F.pullback t).curve.toBase
    let i := (F.pullback t).curve.total.irreducibleComponentι E hEmem
    let U : (F.pullback t).curve.total.Opens := ⟨interior E, isOpen_interior⟩
    have hsurj : Surjective (pullback.snd i U.ι) := by
      refine ⟨?_⟩
      rw [← Set.range_eq_univ, Scheme.Pullback.range_snd,
        Stacks.AlgebraicGeometry.range_irreducibleComponentι]
      ext y
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      have hy : U.ι y ∈ (U : Set (F.pullback t).curve.total) := by
        rw [← Scheme.Opens.range_ι U]
        exact Set.mem_range_self y
      exact interior_subset (show U.ι y ∈ interior E from hy)
    have _hiso : IsIso (pullback.snd i U.ι) := isIso_of_isClosedImmersion_of_surjective _
    have hsm : Smooth (i ≫ (F.pullback t).curve.toBase) :=
      smooth_irreducibleComponent_of_prestable_genusZero K
        (F.pullback t).curve.toBase hX hEmem
    have hU : Smooth (U.ι ≫ (F.pullback t).curve.toBase) := by
      have h : U.ι = inv (pullback.snd i U.ι) ≫ pullback.fst i U.ι ≫ i := by
        rw [pullback.condition, IsIso.inv_hom_id_assoc]
      rw [h, Category.assoc, Category.assoc]
      infer_instance
    have hle := (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus
      (F.pullback t).curve.toBase U).mp hU
    intro x hx
    exact hle hx
  have hnotatt_interior : ∀ {z : (F.pullback t).curve.total}, z ∈ E →
      z ∉ E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
        Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1 →
      z ∈ interior E := by
    intro z hzE hzatt
    haveI : Finite {Z : Set (F.pullback t).curve.total //
        Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E} := by
      have hfin : (irreducibleComponents (F.pullback t).curve.total).Finite :=
        TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      have hfin' : {Z : Set (F.pullback t).curve.total |
          Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}.Finite :=
        hfin.subset (fun Z hZ => hZ.1)
      haveI := hfin'.fintype
      infer_instance
    have hclosed : IsClosed (⋃ Z : {Z : Set (F.pullback t).curve.total //
        Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1) :=
      isClosed_iUnion_of_finite (fun Z => isClosed_of_mem_irreducibleComponents Z.1 Z.2.1)
    have hUsub : (⋃ Z : {Z : Set (F.pullback t).curve.total //
        Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1)ᶜ ⊆ E := by
      intro w hw
      by_contra hwE
      have hcompmem : irreducibleComponent w ∈
          irreducibleComponents (F.pullback t).curve.total :=
        irreducibleComponent_mem_irreducibleComponents w
      have hne : irreducibleComponent w ≠ E :=
        fun h => hwE (h ▸ mem_irreducibleComponent (x := w))
      exact hw (Set.mem_iUnion.mpr
        ⟨⟨irreducibleComponent w, hcompmem, hne⟩, mem_irreducibleComponent (x := w)⟩)
    exact interior_maximal hUsub hclosed.isOpen_compl (by
      rw [Set.mem_compl_iff]
      intro hzU
      exact hzatt ⟨hzE, hzU⟩)
  have hattach_eq : E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
      Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1 =
      {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzE, hzU⟩ := hz
      obtain ⟨Z, hzZ⟩ := Set.mem_iUnion.mp hzU
      refine ⟨hzE, ?_⟩
      intro hzsm
      have hreg : IsRegularLocalRing ((F.pullback t).curve.total.presheaf.stalk z) :=
        AlgebraicGeometry.Scheme.isRegularAt_of_mem_smoothLocus _ hzsm
      obtain ⟨p, q, hpq⟩ :=
        Stacks.AlgebraicGeometry.exists_ne_mem_minimalPrimes_stalk_of_irreducibleComponents
          (F.pullback t).curve.total z hEmem Z.2.1 (fun h => Z.2.2 h.symm) hzE hzZ
      haveI := hreg
      haveI : IsDomain ((F.pullback t).curve.total.presheaf.stalk z) := inferInstance
      have hp0 : (p.1 : Ideal _) = ⊥ :=
        le_antisymm (p.2.2 (y := (⊥ : Ideal _)) ⟨by infer_instance, bot_le⟩ bot_le) bot_le
      have hq0 : (q.1 : Ideal _) = ⊥ :=
        le_antisymm (q.2.2 (y := (⊥ : Ideal _)) ⟨by infer_instance, bot_le⟩ bot_le) bot_le
      exact hpq (Subtype.ext (hp0.trans hq0.symm))
    · intro hz
      obtain ⟨hzE, hzsm⟩ := hz
      by_contra hzatt
      exact hzsm (hinterior (hnotatt_interior hzE hzatt))
  have hν := component_fromNormalization_injective_range K
    (F.pullback t).curve.toBase hX hEmem
  set ν := ((F.pullback t).curve.total.fromSpecResidueField
    hEmem.1.genericPoint).fromNormalization with hνdef
  have hScount : {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus ∨
      ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)}.ncard = 3 := by
    have hseq : {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus ∨
          ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)} =
        ν '' {y | ν y ∉ (F.pullback t).curve.toBase.smoothLocus ∨
          ∃ i, ν y ∈ Set.range ((F.pullback t).curve.marking i)} := by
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
  have hmarksE : ∀ j : Fin (n - 1),
      (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
          (IsLocalRing.closedPoint K) ∈ E ↔
        p = (G.curve.pullback t).marking j (IsLocalRing.closedPoint K) := by
    intro j
    have h2 := Scheme.Hom.comp_apply
      ((F.curve.pullback t).marking (Fin.cast (by omega) j.succ)) rₜ
      (IsLocalRing.closedPoint K)
    rw [hmarkrem j] at h2
    constructor
    · intro hj
      have h3 : rₜ ((F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
          (IsLocalRing.closedPoint K)) = p := by
        have h4 : (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
            (IsLocalRing.closedPoint K) ∈ rₜ ⁻¹' {p} := by
          rw [hpre']; exact hj
        exact Set.mem_singleton_iff.mp h4
      rw [h3] at h2
      exact h2.symm
    · intro hj
      have h3 : rₜ ((F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
          (IsLocalRing.closedPoint K)) = p := by
        rw [← h2]; exact hj.symm
      have h4 : (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
          (IsLocalRing.closedPoint K) ∈ rₜ ⁻¹' {p} :=
        Set.mem_singleton_iff.mpr h3
      rwa [hpre'] at h4
  have hSdecomp : {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus ∨
        ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)} =
      (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
        Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1) ∪
        {z ∈ E | ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)} := by
    ext z
    constructor
    · rintro ⟨hzE, hz | hz⟩
      · exact Or.inl (by rw [hattach_eq]; exact ⟨hzE, hz⟩)
      · exact Or.inr ⟨hzE, hz⟩
    · rintro (hz | ⟨hzE, hz⟩)
      · have hz' : z ∈ {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus} := by
          rw [← hattach_eq]; exact hz
        exact ⟨hz'.1, Or.inl hz'.2⟩
      · exact ⟨hzE, Or.inr hz⟩
  have hdisj : Disjoint
      (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
        Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1)
      {z ∈ E | ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)} := by
    rw [Set.disjoint_left]
    rintro z hzattach ⟨_hzE, i, hi⟩
    have hns : z ∉ (F.pullback t).curve.toBase.smoothLocus := by
      have hz' : z ∈ {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus} := by
        rw [← hattach_eq]; exact hzattach
      exact hz'.2
    obtain ⟨w, rfl⟩ := hi
    exact hns ((F.curve.pullback t).range_marking_subset_smoothLocus i ⟨w, rfl⟩)
  have hmarkset : {z ∈ E | ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)} =
      insert ((F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K))
        ((fun j : Fin (n - 1) => (F.curve.pullback t).marking
          (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) ''
          {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
            (IsLocalRing.closedPoint K) ∈ E}) := by
    ext z
    simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hzE, i, w, rfl⟩
      have hw : w = IsLocalRing.closedPoint K := Subsingleton.elim _ _
      rw [hw] at hzE ⊢
      by_cases hi : i = x0
      · subst hi
        exact Or.inl rfl
      · have hiv : i.val ≠ 0 := by
          intro hv
          apply hi
          exact Fin.ext hv
        obtain ⟨j, rfl⟩ : ∃ j : Fin (n - 1), Fin.cast (by omega) j.succ = i := by
          refine ⟨⟨i.val - 1, by have h2 := i.2; omega⟩, ?_⟩
          apply Fin.ext
          simp only [Fin.val_cast, Fin.val_succ]
          omega
        exact Or.inr ⟨j, hzE, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨hx0mem, x0, IsLocalRing.closedPoint K, rfl⟩
      · exact ⟨hj, _, IsLocalRing.closedPoint K, rfl⟩
  have hinjmark : Function.Injective
      (fun j : Fin (n - 1) => (F.curve.pullback t).marking
        (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) := by
    intro a b hab
    by_contra hne
    have hidx : Fin.cast (show n - 1 + 1 = n by omega) a.succ ≠ Fin.cast (show n - 1 + 1 = n by omega) b.succ := by
      intro h
      apply hne
      have hv := congrArg Fin.val h
      exact Fin.ext (Nat.add_right_cancel hv)
    exact (F.curve.pullback t).marking_apply_ne hidx _ hab
  have hfinS : {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus ∨
      ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)}.Finite :=
    Set.finite_of_ncard_pos (by omega)
  have hcountAttach : (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
        Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).ncard +
      (insert ((F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K))
        ((fun j : Fin (n - 1) => (F.curve.pullback t).marking
          (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) ''
          {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
            (IsLocalRing.closedPoint K) ∈ E})).ncard = 3 := by
    have hfin1 : (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
        Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).Finite := by
      rw [hattach_eq]
      exact hfinS.subset (fun z hz => ⟨hz.1, Or.inl hz.2⟩)
    have hfin2 : (insert ((F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K))
        ((fun j : Fin (n - 1) => (F.curve.pullback t).marking
          (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) ''
          {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
            (IsLocalRing.closedPoint K) ∈ E})).Finite := by
      rw [← hmarkset]
      exact hfinS.subset (fun z hz => ⟨hz.1, Or.inr hz.2⟩)
    have hfin2' : {z ∈ E | ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)}.Finite := by
      rw [hmarkset]
      exact hfin2
    calc (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
            Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).ncard +
          (insert ((F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K))
            ((fun j : Fin (n - 1) => (F.curve.pullback t).marking
              (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) ''
              {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
                (IsLocalRing.closedPoint K) ∈ E})).ncard
        = (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
            Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).ncard +
          {z ∈ E | ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)}.ncard :=
          congrArg (fun s => (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
            Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).ncard +
            s.ncard) hmarkset.symm
      _ = ((E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
            Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1) ∪
            {z ∈ E | ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)}).ncard :=
          (Set.ncard_union_eq hdisj hfin1 hfin2').symm
      _ = {z ∈ E | z ∉ (F.pullback t).curve.toBase.smoothLocus ∨
            ∃ i, z ∈ Set.range ((F.pullback t).curve.marking i)}.ncard := by
          rw [← hSdecomp]
      _ = 3 := hScount
  have hmarkncard : (insert ((F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K))
        ((fun j : Fin (n - 1) => (F.curve.pullback t).marking
          (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) ''
          {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
            (IsLocalRing.closedPoint K) ∈ E})).ncard =
      1 + {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
        (IsLocalRing.closedPoint K) ∈ E}.ncard := by
    have hx0not : (F.curve.pullback t).marking x0 (IsLocalRing.closedPoint K) ∉
        (fun j : Fin (n - 1) => (F.curve.pullback t).marking
          (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) ''
          {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
            (IsLocalRing.closedPoint K) ∈ E} := by
      rintro ⟨j, _hj, hj⟩
      have hidx : Fin.cast (by omega) j.succ ≠ x0 := by
        rw [hx0def]
        simp [Fin.ext_iff]
      exact (F.curve.pullback t).marking_apply_ne hidx _ hj
    have hfinimg : ((fun j : Fin (n - 1) => (F.curve.pullback t).marking
          (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K)) ''
        {j : Fin (n - 1) | (F.curve.pullback t).marking (Fin.cast (by omega) j.succ)
          (IsLocalRing.closedPoint K) ∈ E}).Finite :=
      (Set.toFinite _).image _
    rw [Set.ncard_insert_of_notMem hx0not hfinimg,
      Set.ncard_image_of_injective _ hinjmark, add_comm]
  have hempty : {j : Fin (n - 1) | (F.curve.pullback t).marking
      (Fin.cast (by omega) j.succ) (IsLocalRing.closedPoint K) ∈ E} = ∅ := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hj
    apply hpns
    rw [(hmarksE j).mp hj]
    exact (G.curve.pullback t).range_marking_subset_smoothLocus j
      ⟨IsLocalRing.closedPoint K, rfl⟩
  have h2 : (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
      Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).ncard = 2 := by
    have h4 := hcountAttach
    rw [hmarkncard, hempty, Set.ncard_empty] at h4
    omega
  obtain ⟨q0, q1, h01, hset⟩ := Set.ncard_eq_two.mp h2
  refine ⟨q0, q1, h01, hset, ?_, ?_⟩
  · have hq0 : q0 ∈ E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
        Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1 := by
      rw [hset]
      exact Set.mem_insert q0 {q1}
    rw [hattach_eq] at hq0
    exact hq0.2
  · have hq1 : q1 ∈ E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
        Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1 := by
      rw [hset]
      simp
    rw [hattach_eq] at hq1
    exact hq1.2

end HodgeAtoms.Stack
