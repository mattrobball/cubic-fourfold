module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BaseChangeTower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contract_component

public section

open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation3 "Sp(" C ", " E ")" =>
  {y : (PointedPrestableFamily.total C) |
    y ∈ E ∧ (y ∉ (PointedPrestableFamily.toBase C).smoothLocus ∨
      ∃ i, y ∈ Set.range (PointedPrestableFamily.marking C i))}

variable {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ} {V : Scheme.{u}} {qK : V ⟶ Spec (.of K)}

set_option backward.isDefEq.respectTransparency false in
/-- **One-fibre stability comparison.** Let `X` be a stable genus-zero `(n+1)`-pointed prestable map
over an algebraically closed field, `Y` an `n`-pointed prestable map of genus zero, and
`d : X.reindex castSuccEmb ⟶ Y` a morphism of prestable maps which on this fibre is either an
isomorphism or a forgotten-mark contraction at the last marking. Then `Y` is a stable fibre. -/
theorem stableFiber_of_contraction_data
    [LocallyOfFiniteType qK]
    {X : PrestableMap qK (n + 1)} {Y : PrestableMap qK n}
    (hX : X.IsStableFiber) (hgX : GenusZero X.curve.toBase)
    (hgY : GenusZero Y.curve.toBase)
    (d : (X.reindex Fin.castSuccEmb) ⟶ Y)
    (hsurj : Function.Surjective d.curve.hom)
    (hcases : IsIso d.curve.hom ∨
      ∃ (E : Set X.curve.total) (hE : X.IsContractedComponent E),
        {X.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E ∧
        specialPointCount X.curve hE.mem_irreducibleComponents.1.genericPoint = 3)
    (hiff : (∃ (E : Set X.curve.total) (hE : X.IsContractedComponent E),
        {X.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E ∧
        specialPointCount X.curve hE.mem_irreducibleComponents.1.genericPoint = 3) ↔
      ¬ IsIso d.curve.hom)
    (hthird : ∀ (E : Set X.curve.total) (hE : X.IsContractedComponent E),
        {X.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E →
        specialPointCount X.curve hE.mem_irreducibleComponents.1.genericPoint = 3 →
        ∃ (p : Y.curve.total) (hp : IsClosed ({p} : Set Y.curve.total)),
          d.curve.hom ⁻¹' {p} = E ∧
          (d.curve.hom '' E).Subsingleton ∧
          let U : Y.curve.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
          IsIso (Limits.pullback.snd d.curve.hom U.ι)) :
    Y.IsStableFiber := by
  classical
  set r := d.curve.hom with hrdef
  have hmap_eq : ∀ z : X.curve.total, Y.map (r z) = X.map z := by
    intro z
    have h := congrArg (fun φ : X.curve.total ⟶ V => φ z) d.hom_comp_map
    rw [Scheme.Hom.comp_apply, PrestableMap.reindex_map] at h
    exact h
  letI : AlgebraicGeometry.IsNoetherian X.curve.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K X.curve.toBase
  have hspCountX : ∀ {E : Set X.curve.total} (hE : E ∈ irreducibleComponents X.curve.total),
      specialPointCount X.curve hE.1.genericPoint = Sp(X.curve, E).ncard := by
    intro E hE
    exact specialPointCount_eq_ncard_of_component (A0 X.curve.toBase hgX) hE
  refine A4 Y ?_
  intro E hEcontr
  by_cases hiso : IsIso r
  · -- Case 1: `r` is an isomorphism.
    haveI : IsIso r := hiso
    let Epre : Set X.curve.total := r ⁻¹' E
    have hEpre_mem : Epre ∈ irreducibleComponents X.curve.total := by
      have h := Stacks.AlgebraicGeometry.preimage_mem_irreducibleComponents_of_iso
        (CategoryTheory.asIso r) hEcontr.mem_irreducibleComponents
      have h' : Epre ∈ irreducibleComponents (X.reindex Fin.castSuccEmb).curve.total := by
        simpa [Epre] using h
      exact h'
    have hEpre_sub : (X.map '' Epre).Subsingleton := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hsub := hEcontr.subsingleton_image ⟨r x, hx, rfl⟩ ⟨r y, hy, rfl⟩
      exact (hmap_eq x).symm.trans (hsub.trans (hmap_eq y))
    have hEpre_contr : X.IsContractedComponent Epre :=
      (PrestableMap.isContractedComponent_iff X).2 ⟨hEpre_mem, hEpre_sub⟩
    have hspX3 : 3 ≤ Sp(X.curve, Epre).ncard :=
      A5 X hgX hX hEpre_contr
    set m : X.curve.total := X.curve.marking (Fin.last n) (IsLocalRing.closedPoint K) with hmdef
    have hD1 := D1 X.curve Epre
    have hD1set : Sp(X.curve, Epre) =
        Sp(X.curve.reindex Fin.castSuccEmb, Epre) ∪
          (Epre ∩ ({m} : Set X.curve.total)) := by
      simpa [hmdef] using hD1.1
    have hD1not : m ∉ Sp(X.curve.reindex Fin.castSuccEmb, Epre) := by
      rw [hmdef]
      exact hD1.2
    have hcard : Sp(X.curve, Epre).ncard =
        Sp(X.curve.reindex Fin.castSuccEmb, Epre).ncard +
          (if m ∈ Epre then 1 else 0) := by
      by_cases hm : m ∈ Epre
      · rw [if_pos hm]
        have hinter : Epre ∩ ({m} : Set X.curve.total) = {m} := by
          ext y
          constructor
          · rintro ⟨hy, rfl⟩; rfl
          · rintro rfl; exact ⟨hm, rfl⟩
        have hdisj : Disjoint (Sp(X.curve.reindex Fin.castSuccEmb, Epre))
            ({m} : Set X.curve.total) := by
          rw [Set.disjoint_singleton_right]
          exact hD1not
        have hfin : (Sp(X.curve.reindex Fin.castSuccEmb, Epre)).Finite := by
          apply (finite_specialSet_of_component hEpre_mem).subset
          intro y hy
          rw [hD1set, hinter]
          exact Or.inl hy
        rw [hD1set, hinter, Set.ncard_union_eq hdisj hfin (Set.finite_singleton m),
          Set.ncard_singleton]
      · rw [if_neg hm]
        have hinter : Epre ∩ ({m} : Set X.curve.total) = ∅ := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]
          rintro ⟨hy, rfl⟩
          exact hm hy
        rw [hD1set, hinter, Set.union_empty, add_zero]
    have hspA3 : 3 ≤ Sp(X.curve.reindex Fin.castSuccEmb, Epre).ncard := by
      by_cases hm : m ∈ Epre
      · rw [if_pos hm] at hcard
        by_contra hlt
        have hle : Sp(X.curve.reindex Fin.castSuccEmb, Epre).ncard ≤ 2 := by omega
        have hXeq3 : Sp(X.curve, Epre).ncard = 3 := by omega
        have hspCount3 : specialPointCount X.curve hEpre_mem.1.genericPoint = 3 := by
          rw [hspCountX hEpre_mem]
          exact hXeq3
        have hexc : ∃ (E' : Set X.curve.total) (hE' : X.IsContractedComponent E'),
            {X.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E' ∧
            specialPointCount X.curve hE'.mem_irreducibleComponents.1.genericPoint = 3 := by
          refine ⟨Epre, hEpre_contr, ?_, ?_⟩
          · rw [Set.singleton_subset_iff]
            exact hm
          · simpa using hspCount3
        exact (hiff.mp hexc) hiso
      · rw [if_neg hm] at hcard
        have := hspX3
        omega
    have hI1 := I1 d.curve hiso E
    have hSp_curve_eq : Sp((X.reindex Fin.castSuccEmb).curve, Epre) =
        Sp(X.curve.reindex Fin.castSuccEmb, Epre) := rfl
    have hcardY : Sp(Y.curve, E).ncard =
        Sp(X.curve.reindex Fin.castSuccEmb, Epre).ncard := by
      rw [← hSp_curve_eq]
      exact hI1.2.symm
    rw [hcardY]
    exact hspA3
  · -- Case 2: the exceptional component through the last marking is contracted.
    have hexc := hiff.mpr hiso
    obtain ⟨E0, hE0, hmark0, hsp0count⟩ := hexc
    set m : X.curve.total := X.curve.marking (Fin.last n) (IsLocalRing.closedPoint K) with hmdef
    have hmE0 : m ∈ E0 := Set.singleton_subset_iff.mp hmark0
    have hD1E0 := D1 X.curve E0
    have hD1E0set : Sp(X.curve, E0) =
        Sp(X.curve.reindex Fin.castSuccEmb, E0) ∪
          (E0 ∩ ({m} : Set X.curve.total)) := by
      simpa [hmdef] using hD1E0.1
    have hD1E0not : m ∉ Sp(X.curve.reindex Fin.castSuccEmb, E0) := by
      rw [hmdef]
      exact hD1E0.2
    have hspXE0_eq : Sp(X.curve, E0) = Sp(X.curve.reindex Fin.castSuccEmb, E0) ∪ {m} := by
      have hinter : E0 ∩ ({m} : Set X.curve.total) = {m} := by
        ext y
        constructor
        · rintro ⟨hy, rfl⟩; rfl
        · rintro rfl; exact ⟨hmE0, rfl⟩
      rw [hD1E0set, hinter]
    have hspXE0_3 : Sp(X.curve, E0).ncard = 3 := by
      rw [← hspCountX hE0.mem_irreducibleComponents]
      exact hsp0count
    have hdisj : Disjoint (Sp(X.curve.reindex Fin.castSuccEmb, E0))
        ({m} : Set X.curve.total) := by
      rw [Set.disjoint_singleton_right]
      exact hD1E0not
    have hfin : (Sp(X.curve.reindex Fin.castSuccEmb, E0)).Finite := by
      apply (finite_specialSet_of_component hE0.mem_irreducibleComponents).subset
      intro y hy
      rw [hspXE0_eq]
      exact Or.inl hy
    have hcardE0 : Sp(X.curve, E0).ncard =
        Sp(X.curve.reindex Fin.castSuccEmb, E0).ncard + 1 := by
      rw [hspXE0_eq, Set.ncard_union_eq hdisj hfin (Set.finite_singleton m), Set.ncard_singleton]
    have hspAE0_2 : Sp(X.curve.reindex Fin.castSuccEmb, E0).ncard = 2 := by
      omega
    have hSpE0_eq : Sp((X.reindex Fin.castSuccEmb).curve, E0) =
        Sp(X.curve.reindex Fin.castSuccEmb, E0) := rfl
    obtain ⟨p, hpclosed, hpre, hsubimg, hisoU0⟩ := hthird E0 hE0 hmark0 hsp0count
    let U : Y.curve.total.Opens := ⟨{p}ᶜ, hpclosed.isOpen_compl⟩
    have hisoU : IsIso (r ∣_ U) := by
      haveI : IsIso (Limits.pullback.snd r U.ι) := hisoU0
      show IsIso ((pullbackRestrictIsoRestrict r U).inv ≫ Limits.pullback.snd r U.ι)
      infer_instance
    have hE0memA : E0 ∈ irreducibleComponents
        (X.reindex Fin.castSuccEmb).curve.total := hE0.mem_irreducibleComponents
    have hps : p ∉ Y.curve.toBase.smoothLocus ∨ ∃ i, p ∈ Set.range (Y.curve.marking i) := by
      refine B4 d.curve hE0memA hpclosed hpre hsurj hisoU ?_ ?_
      · exact hgX
      · rw [hSpE0_eq, hspAE0_2]
    obtain ⟨C, hCmem, hCne, hCC'⟩ :=
      B3 d.curve hE0memA hpclosed hpre hsurj hisoU hEcontr.mem_irreducibleComponents
    have hCmemX : C ∈ irreducibleComponents X.curve.total := hCmem
    have hXC : X.IsContractedComponent C := by
      refine (PrestableMap.isContractedComponent_iff X).2 ⟨hCmemX, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have haE : r a ∈ E := by
        rw [← hCC']
        exact ⟨a, ha, rfl⟩
      have hbE : r b ∈ E := by
        rw [← hCC']
        exact ⟨b, hb, rfl⟩
      have hsub := hEcontr.subsingleton_image ⟨r a, haE, rfl⟩ ⟨r b, hbE, rfl⟩
      exact (hmap_eq a).symm.trans (hsub.trans (hmap_eq b))
    have hspXC3 : 3 ≤ Sp(X.curve, C).ncard := A5 X hgX hX hXC
    have hmC : m ∉ C := by
      intro hmC
      have hm_smooth : m ∈ X.curve.toBase.smoothLocus := by
        exact X.curve.range_marking_subset_smoothLocus (Fin.last n)
          ⟨IsLocalRing.closedPoint K, rfl⟩
      haveI : LocallyOfFinitePresentation X.curve.toBase :=
        (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := X.curve.toBase)).syntomic.locallyOfFinitePresentation
      have hCe0 : C = E0 :=
        (eq_of_mem_smoothLocus_irreducibleComponents (Z₁ := E0) (Z₂ := C) (x := m)
          X.curve.toBase hm_smooth hE0.mem_irreducibleComponents hCmemX hmE0 hmC).symm
      exact hCne hCe0
    have hspAXC : Sp(X.curve.reindex Fin.castSuccEmb, C).ncard = Sp(X.curve, C).ncard := by
      have hD1C := D1 X.curve C
      have hset : Sp(X.curve, C) =
          Sp(X.curve.reindex Fin.castSuccEmb, C) ∪
            (C ∩ ({m} : Set X.curve.total)) := by
        simpa [hmdef] using hD1C.1
      have hinter : C ∩ ({m} : Set X.curve.total) = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨hy, rfl⟩
        exact hmC hy
      rw [hset, hinter, Set.union_empty]
    have hB5 := B5 d.curve hE0memA hpclosed hpre hsurj hisoU hgX hps
      hCmem hCne hEcontr.mem_irreducibleComponents hCC'
    have hSpC_eq : Sp((X.reindex Fin.castSuccEmb).curve, C) =
        Sp(X.curve.reindex Fin.castSuccEmb, C) := rfl
    calc 3 ≤ Sp(X.curve, C).ncard := hspXC3
      _ = Sp(X.curve.reindex Fin.castSuccEmb, C).ncard := hspAXC.symm
      _ ≤ Sp(Y.curve, E).ncard := by
        rw [← hSpC_eq]
        exact hB5

set_option backward.isDefEq.respectTransparency false in
/-- **Target stability of a forgotten-mark fibre contraction over a field.** Let `K` be an
algebraically closed field, `X : PrestableMap qK (n + 1)` a stable fibre of genus zero,
`Y : PrestableMap qK n` of genus zero, and `d : X.reindex Fin.castSuccEmb ⟶ Y` a morphism of
prestable maps whose underlying curve map is a forgotten-mark fibre contraction relative to the
last marking. Then `Y` is a stable fibre. -/
theorem isStableFiber_target_of_isForgottenMarkFiberContraction
    {X : PrestableMap qK (n + 1)} {Y : PrestableMap qK n}
    [LocallyOfFiniteType qK]
    (hX : X.IsStableFiber) (hgX : GenusZero X.curve.toBase)
    (hgY : GenusZero Y.curve.toBase)
    (d : (X.reindex Fin.castSuccEmb) ⟶ Y)
    (hfib : IsForgottenMarkFiberContraction X Y (Fin.last n) d.curve.hom d.curve.hom_comp_toBase) :
    Y.IsStableFiber := by
  let t : Spec (.of K) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K K))
  let Xt := X.pullback t
  let Yt := Y.pullback t
  let dt : (Xt.reindex Fin.castSuccEmb) ⟶ Yt := PrestableMap.pullbackMap t d
  have hXt : Xt.IsStableFiber :=
    (TauCeti.AlgebraicGeometry.PrestableMap.isStableFiber_pullback_iff
      (K := K) (L := K) (F := X)).2 hX
  have hgXt : GenusZero Xt.curve.toBase :=
    GenusZero.of_isPullback (IsPullback.of_hasPullback X.curve.toBase t) hgX
  have hgYt : GenusZero Yt.curve.toBase :=
    GenusZero.of_isPullback (IsPullback.of_hasPullback Y.curve.toBase t) hgY
  have hbase : X.curve.toBase = d.curve.hom ≫ Y.curve.toBase :=
    d.curve.hom_comp_toBase.symm
  have hdt_curve : dt.curve.hom =
      pullback.map X.curve.toBase t Y.curve.toBase t d.curve.hom (𝟙 _) (𝟙 _)
        hbase (by simp) := by
    simp only [dt, PrestableMap.pullbackMap_curve, PointedPrestableFamily.pullbackMap_hom]
    rfl
  have hsurjt : Function.Surjective dt.curve.hom := by
    rw [hdt_curve]
    exact IsForgottenMarkFiberContraction.pullback_surjective X Y (Fin.last n)
      d.curve.hom d.curve.hom_comp_toBase hfib K t
  have hdata := (HodgeAtoms.isForgottenMarkFiberContraction_iff X Y (Fin.last n)
    d.curve.hom d.curve.hom_comp_toBase).1 hfib K t
  dsimp only at hdata
  obtain ⟨hcases, hiff, hthird⟩ := hdata
  have hcases' : IsIso dt.curve.hom ∨
      ∃ (E : Set Xt.curve.total) (hE : Xt.IsContractedComponent E),
        {Xt.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E ∧
        specialPointCount Xt.curve hE.mem_irreducibleComponents.1.genericPoint = 3 := by
    simpa [hdt_curve] using hcases
  have hiff' : (∃ (E : Set Xt.curve.total) (hE : Xt.IsContractedComponent E),
        {Xt.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E ∧
        specialPointCount Xt.curve hE.mem_irreducibleComponents.1.genericPoint = 3) ↔
      ¬ IsIso dt.curve.hom := by
    simpa [hdt_curve] using hiff
  have hthird' : ∀ (E : Set Xt.curve.total) (hE : Xt.IsContractedComponent E),
      {Xt.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ E →
      specialPointCount Xt.curve hE.mem_irreducibleComponents.1.genericPoint = 3 →
      ∃ (p : Yt.curve.total) (hp : IsClosed ({p} : Set Yt.curve.total)),
        dt.curve.hom ⁻¹' {p} = E ∧
        (dt.curve.hom '' E).Subsingleton ∧
        let U : Yt.curve.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
        IsIso (Limits.pullback.snd dt.curve.hom U.ι) := by
    intro E hE hm hc
    obtain ⟨p, hp, hpre, hsub, hiso⟩ := hthird E hE hm hc
    refine ⟨p, hp, ?_, ?_, ?_⟩
    · rw [hdt_curve]
      exact hpre
    · rw [hdt_curve]
      exact hsub
    · dsimp only
      rw [hdt_curve]
      exact hiso
  have hYt : Yt.IsStableFiber :=
    stableFiber_of_contraction_data hXt hgXt hgYt dt hsurjt hcases' hiff' hthird'
  exact (TauCeti.AlgebraicGeometry.PrestableMap.isStableFiber_pullback_iff
    (K := K) (L := K) (F := Y)).1 hYt

end HodgeAtoms.Stack
