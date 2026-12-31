module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.stable_map_family_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Map
import TauCeti.AlgebraicGeometry.ResidueField
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift
import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Vertex

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization_seminormal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.basics
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contract_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.step_empty_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.exists_stable_map_family_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.constant_map_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.contracted_component_fibre_special_points
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic
import Hironaka.Scheme.ProjectiveBundle.Proper
import Hironaka.Resolution.Algebraic.Kol07.IsoRestrict

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry HodgeAtoms.StableMapContraction

namespace HodgeAtoms.Stack

universe u

local notation3 "Sp(" C ", " E ")" =>
  {y : (PointedPrestableFamily.total C) |
    y ∈ E ∧ (y ∉ (PointedPrestableFamily.toBase C).smoothLocus ∨
      ∃ i, y ∈ Set.range (PointedPrestableFamily.marking C i))}

set_option backward.isDefEq.respectTransparency false in
/-- A stable-map family contraction of the map obtained from a stable genus-zero map by
forgetting the last marking is a forgotten-mark fibre contraction from the original map
relative to the last marking: on each geometric fibre it is an isomorphism, or it contracts
exactly the contracted component through the last marking, which then has three special
points. -/
theorem isForgottenMarkFiberContraction_of_stableMapFamilyContraction {S V : Scheme.{u}}
    (q : V ⟶ S) (n : ℕ) [IsSeparated q] [IsGrothendieckProjective q]
    (F : PrestableMap q (n + 1)) (hF : PrestableMap.IsStableMap F)
    (hg : GenusZero F.curve.toBase)
    (hstableRange : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      3 ≤ n ∨ ¬ (Set.range (F.pullback s).map).Subsingleton)
    (c : StableMapFamilyContraction q n (F.reindex Fin.castSuccEmb)) :
    IsForgottenMarkFiberContraction F c.target (Fin.last n) c.c.curve.hom
      c.c.curve.hom_comp_toBase := by
  refine (isForgottenMarkFiberContraction_iff F c.target (Fin.last n)
    c.c.curve.hom c.c.curve.hom_comp_toBase).2 ?_
  intro K _ _ t
  dsimp only
  let Ft : PrestableMap (pullback.snd q t) (n + 1) := F.pullback t
  let Gt : PrestableMap (pullback.snd q t) n := c.target.pullback t
  let H : PrestableMap (pullback.snd q t) n := Ft.reindex Fin.castSuccEmb
  let r : Ft.curve.total ⟶ Gt.curve.total :=
    pullback.map F.curve.toBase t c.target.curve.toBase t c.c.curve.hom (𝟙 _) (𝟙 _)
      (by exact c.c.curve.hom_comp_toBase.symm) (by simp)
  have hH_eq : H = (F.reindex Fin.castSuccEmb).pullback t := rfl
  obtain ⟨M, X, d, p, e₀, e, hp0, hs, hcomp, hstep, hlast⟩ := c.iteration K t
  have haIso : IsIso (e₀.inv.curve.hom) :=
    (PrestableMap.isIso_iff_isIso_hom e₀.inv).mp inferInstance
  let a : H.curve.total ⟶ (X 0).curve.total := e₀.inv.curve.hom
  have haIso' : IsIso a := haIso
  have hr_eq : r = a ≫ (p (Fin.last M)).curve.hom ≫ e.hom.curve.hom := by
    have h := congrArg (fun φ : H ⟶ Gt => φ.curve.hom) hcomp
    simp only [PrestableMap.comp_curve, PointedPrestableFamily.comp_hom,
      PrestableMap.pullbackMap_curve, PointedPrestableFamily.pullbackMap_hom] at h
    dsimp only [r, a]
    exact h.symm
  have isIso_inj : ∀ {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f],
      Function.Injective (⇑f) := by
    intro A B f _
    intro x y hxy
    have hx : (CategoryTheory.inv f) (f x) = x := by
      have h := congrArg (fun φ : A ⟶ A => φ x) (CategoryTheory.IsIso.hom_inv_id f)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.id_base] at h
      simpa using h
    have hy : (CategoryTheory.inv f) (f y) = y := by
      have h := congrArg (fun φ : A ⟶ A => φ y) (CategoryTheory.IsIso.hom_inv_id f)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.id_base] at h
      simpa using h
    exact hx.symm.trans ((congrArg (fun z => (CategoryTheory.inv f) z) hxy).trans hy)
  have isIso_surj : ∀ {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f],
      Function.Surjective (⇑f) := by
    intro A B f _
    intro y
    refine ⟨(CategoryTheory.inv f) y, ?_⟩
    have h := congrArg (fun φ : B ⟶ B => φ y) (CategoryTheory.IsIso.inv_hom_id f)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.id_base] at h
    simpa using h
  have isIso_restrict_of_isIso : ∀ {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] (W : B.Opens),
      IsIso (f ∣_ W) := by
    intro A B f _ W
    haveI : IsIso (pullback.snd f W.ι) := inferInstance
    have h := pullbackRestrictIsoRestrict_hom_morphismRestrict f W
    haveI : IsIso ((pullbackRestrictIsoRestrict f W).hom ≫ f ∣_ W) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_left (pullbackRestrictIsoRestrict f W).hom (f ∣_ W)
  have hgFt : GenusZero Ft.curve.toBase :=
    GenusZero.of_isPullback (IsPullback.of_hasPullback F.curve.toBase t) hg
  have hgH : GenusZero H.curve.toBase := by
    have hgr : GenusZero (F.reindex Fin.castSuccEmb).curve.toBase := hg
    exact GenusZero.of_isPullback
      (IsPullback.of_hasPullback (F.reindex Fin.castSuccEmb).curve.toBase t) hgr
  have hgX0 : GenusZero (X 0).curve.toBase :=
    genusZero_of_iso e₀.symm hgH
  have hLoc : LocallyOfFiniteType (pullback.snd q t) := inferInstance
  let m : Ft.curve.total := Ft.curve.marking (Fin.last n) (IsLocalRing.closedPoint K)
  have hm_def : m = Ft.curve.marking (Fin.last n) (IsLocalRing.closedPoint K) := rfl
  have hNoethFt : AlgebraicGeometry.IsNoetherian Ft.curve.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K Ft.curve.toBase
  have hsp_eq : ∀ {E : Set Ft.curve.total} (hE : E ∈ irreducibleComponents Ft.curve.total),
      specialPointCount Ft.curve hE.1.genericPoint = Sp(Ft.curve, E).ncard := by
    intro E hE
    exact specialPointCount_eq_ncard_of_component (A0 Ft.curve.toBase hgFt) hE
  have Ft_of_H : ∀ {E : Set Ft.curve.total}, H.IsContractedComponent E →
      Ft.IsContractedComponent E := by
    intro E hE
    refine (PrestableMap.isContractedComponent_iff Ft).2 ⟨?_, ?_⟩
    · exact hE.mem_irreducibleComponents
    · exact hE.subsingleton_image
  have H_of_Ft : ∀ {E : Set Ft.curve.total}, Ft.IsContractedComponent E →
      H.IsContractedComponent E := by
    intro E hE
    refine (PrestableMap.isContractedComponent_iff H).2 ⟨?_, ?_⟩
    · exact hE.mem_irreducibleComponents
    · exact hE.subsingleton_image
  have hEW_ft : ∀ W : Set (X 0).curve.total, (X 0).IsContractedComponent W →
      Ft.IsContractedComponent (a ⁻¹' W) := by
    intro W hW
    exact Ft_of_H ((I2 e₀.inv haIso' W).1 hW)
  have hSp_W_re : ∀ W : Set (X 0).curve.total,
      Sp((X 0).curve, W).ncard = Sp(Ft.curve.reindex Fin.castSuccEmb, a ⁻¹' W).ncard := by
    intro W
    have h1 := (I1 e₀.inv.curve haIso' W).2
    have h2 : Sp(H.curve, a ⁻¹' W).ncard =
        Sp(Ft.curve.reindex Fin.castSuccEmb, a ⁻¹' W).ncard := by
      congr 1
    exact h1.symm.trans h2.symm
  have hD1_ncard_mem : ∀ {E : Set Ft.curve.total} (hE : Ft.IsContractedComponent E),
      m ∈ E → Sp(Ft.curve, E).ncard =
        Sp(Ft.curve.reindex Fin.castSuccEmb, E).ncard + 1 := by
    intro E hE hmE
    have h := D1 Ft.curve E
    have h1 : Sp(Ft.curve, E) = Sp(Ft.curve.reindex Fin.castSuccEmb, E) ∪
        (E ∩ ({m} : Set Ft.curve.total)) := by
      rw [hm_def]
      exact h.1
    have h2 : m ∉ Sp(Ft.curve.reindex Fin.castSuccEmb, E) := by
      rw [hm_def]
      exact h.2
    have hinter : E ∩ ({m} : Set Ft.curve.total) = {m} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, rfl⟩; rfl
      · rintro rfl; exact ⟨hmE, rfl⟩
    have heq : Sp(Ft.curve, E) = Sp(Ft.curve.reindex Fin.castSuccEmb, E) ∪ {m} := by
      rw [h1, hinter]
    have hfinFt : Sp(Ft.curve, E).Finite :=
      finite_specialSet_of_component hE.mem_irreducibleComponents
    have hdisj : Disjoint (Sp(Ft.curve.reindex Fin.castSuccEmb, E)) ({m} : Set Ft.curve.total) := by
      rw [Set.disjoint_singleton_right]
      exact h2
    have hfinRe : Sp(Ft.curve.reindex Fin.castSuccEmb, E).Finite := by
      apply hfinFt.subset
      intro y hy
      rw [heq]
      exact Or.inl hy
    rw [heq, Set.ncard_union_eq hdisj hfinRe (Set.finite_singleton m), Set.ncard_singleton]
  have hD1_eq_no : ∀ {E : Set Ft.curve.total} (hE : Ft.IsContractedComponent E),
      m ∉ E → Sp(Ft.curve, E) = Sp(Ft.curve.reindex Fin.castSuccEmb, E) := by
    intro E hE hmE
    have h := D1 Ft.curve E
    have h1 : Sp(Ft.curve, E) = Sp(Ft.curve.reindex Fin.castSuccEmb, E) ∪
        (E ∩ ({m} : Set Ft.curve.total)) := by
      rw [hm_def]
      exact h.1
    have hinter : E ∩ ({m} : Set Ft.curve.total) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, Set.mem_singleton_iff, iff_false]
      rintro ⟨hyE, rfl⟩
      exact hmE hyE
    rw [h1, hinter, Set.union_empty]
  have hexceptional_def : (∃ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E),
        {m} ⊆ E ∧ specialPointCount Ft.curve hE.mem_irreducibleComponents.1.genericPoint = 3) ↔
      ∃ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E), m ∈ E ∧ Sp(Ft.curve, E).ncard = 3 := by
    constructor
    · rintro ⟨E, hE, hmE, hsp⟩
      refine ⟨E, hE, hmE (Set.mem_singleton m), ?_⟩
      rw [← hsp_eq hE.mem_irreducibleComponents]
      exact hsp
    · rintro ⟨E, hE, hmE, hcard⟩
      refine ⟨E, hE, ?_, ?_⟩
      · intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact hmE
      · rw [hsp_eq hE.mem_irreducibleComponents]
        exact hcard
  have h3_for : ∀ W : Set (X 0).curve.total, (X 0).IsContractedComponent W →
      3 ≤ Sp(Ft.curve, a ⁻¹' W).ncard := by
    intro W hW
    exact contractedComponent_fibre_specialPoint_ncard_ge_three F hg hF K t (hEW_ft W hW)
  have hcard0_re : ∀ W : Set (X 0).curve.total,
      Sp((X 0).curve, W).ncard = Sp(Ft.curve.reindex Fin.castSuccEmb, a ⁻¹' W).ncard :=
    hSp_W_re
  have hn5 : ¬ (∃ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E),
        {m} ⊆ E ∧ specialPointCount Ft.curve hE.mem_irreducibleComponents.1.genericPoint = 3) →
      IsIso r := by
    intro hnotExc
    have hstable0 : (X 0).IsStableFiber := by
      apply A4 (X 0)
      intro W hW
      let EW : Set Ft.curve.total := a ⁻¹' W
      have hEW : Ft.IsContractedComponent EW := hEW_ft W hW
      have h3 := h3_for W hW
      have hX0_re := hcard0_re W
      by_cases hmW : m ∈ EW
      · have hcard_ft_ne : Sp(Ft.curve, EW).ncard ≠ 3 := by
          intro hc
          apply hnotExc
          rw [hexceptional_def]
          exact ⟨EW, hEW, hmW, hc⟩
        have hcard_ft_ge4 : 4 ≤ Sp(Ft.curve, EW).ncard := by
          have h3' : 3 ≤ Sp(Ft.curve, EW).ncard := by simpa only [EW] using h3
          omega
        have hcard_rel := hD1_ncard_mem hEW hmW
        have hre_ge3 : 3 ≤ Sp(Ft.curve.reindex Fin.castSuccEmb, EW).ncard := by omega
        rw [hX0_re]
        exact hre_ge3
      · have heq := hD1_eq_no hEW hmW
        have hft_eq : Sp(Ft.curve, EW).ncard =
            Sp(Ft.curve.reindex Fin.castSuccEmb, EW).ncard := by rw [heq]
        rw [hX0_re, ← hft_eq]
        exact h3
    obtain ⟨t', ht'Iso, hp_last, -⟩ :=
      TAIL X d p hs (by
        intro j U hU
        have hj := hstep j
        dsimp only at hj
        exact hj.2.2.2 U hU) (0 : Fin (M + 1)) hstable0 (Fin.last M)
        (Fin.le_def.mpr (Nat.zero_le M))
    have hp_last' : p (Fin.last M) = t' := by
      rw [hp_last, hp0]
      exact Category.id_comp t'
    rw [hr_eq, hp_last']
    haveI : IsIso a := haIso'
    haveI : IsIso t'.curve.hom := (PrestableMap.isIso_iff_isIso_hom t').mp ht'Iso
    haveI : IsIso e.hom.curve.hom := (PrestableMap.isIso_iff_isIso_hom e.hom).mp inferInstance
    infer_instance
  have n6 : ∀ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E),
      m ∈ E → Sp(Ft.curve, E).ncard = 3 →
      ∃ (pt : Gt.curve.total) (hpt : IsClosed ({pt} : Set Gt.curve.total)),
        r ⁻¹' {pt} = E ∧ (r '' E).Subsingleton ∧
        let U : Gt.curve.total.Opens := ⟨{pt}ᶜ, hpt.isOpen_compl⟩
        IsIso (pullback.snd r U.ι) := by
    intro E hE hmE hcardE
    let Z : Set (X 0).curve.total := a '' E
    have hinj_a : Function.Injective (⇑a) := isIso_inj a
    have hapreZ : a ⁻¹' Z = E := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hyE, hyx⟩ := hx
        have hxy : y = x := hinj_a hyx
        rwa [← hxy]
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hEH : H.IsContractedComponent E := H_of_Ft hE
    have hZ0 : (X 0).IsContractedComponent Z := by
      apply (I2 e₀.inv haIso' Z).2
      change H.IsContractedComponent (a ⁻¹' Z)
      rw [hapreZ]
      exact hEH
    have hcardH : Sp(H.curve, E).ncard = 2 := by
      have hcardRe : Sp(Ft.curve.reindex Fin.castSuccEmb, E).ncard = 2 := by
        have h := hD1_ncard_mem hE hmE
        omega
      have hcurve : H.curve = Ft.curve.reindex Fin.castSuccEmb := by
        exact PrestableMap.reindex_curve Ft Fin.castSuccEmb
      have : Sp(H.curve, E).ncard = Sp(Ft.curve.reindex Fin.castSuccEmb, E).ncard := by
        congr 1
      rw [this]
      exact hcardRe
    have hcardZ : Sp((X 0).curve, Z).ncard = 2 := by
      have h1 := (I1 e₀.inv.curve haIso' Z).2
      change Sp(H.curve, a ⁻¹' Z).ncard = Sp((X 0).curve, Z).ncard at h1
      rw [hapreZ] at h1
      rw [← h1]
      exact hcardH
    have hM : M ≠ 0 := by
      intro hM0
      have hlast0_index : Fin.last M = (0 : Fin (M + 1)) := by
        apply Fin.ext
        simp only [Fin.val_last, Fin.val_zero, hM0]
      have hlast0 : (X 0).IsStableFiber := by
        have h := hlast
        rwa [hlast0_index] at h
      have h3 := A5 (X 0) hgX0 hlast0 hZ0
      omega
    have hm_smooth : m ∈ Ft.curve.toBase.smoothLocus :=
      Ft.curve.range_marking_subset_smoothLocus (Fin.last n)
        ⟨IsLocalRing.closedPoint K, rfl⟩
    have hsurj_a : Function.Surjective (⇑a) := isIso_surj a
    have hothers0 : ∀ W : Set (X 0).curve.total, (X 0).IsContractedComponent W →
        W ≠ Z → 3 ≤ Sp((X 0).curve, W).ncard := by
      intro W hW hWZ
      let EW : Set Ft.curve.total := a ⁻¹' W
      have hEW : Ft.IsContractedComponent EW := hEW_ft W hW
      have h3 := h3_for W hW
      have hX0_re := hcard0_re W
      have hmW : m ∉ EW := by
        intro hmW
        have hEWmem := hEW.mem_irreducibleComponents
        have hEmem := hE.mem_irreducibleComponents
        have hEeq : EW = E :=
          eq_of_mem_smoothLocus_irreducibleComponents Ft.curve.toBase hm_smooth
            hEWmem hEmem hmW hmE
        have haW : a '' EW = W := by
          ext y
          constructor
          · rintro ⟨x, hxEW, rfl⟩
            exact hxEW
          · intro hy
            obtain ⟨x, hx⟩ := hsurj_a y
            exact ⟨x, by show a x ∈ W; rw [hx]; exact hy, hx⟩
        have : W = Z := by
          rw [← haW, hEeq]
        exact hWZ this
      have heq := hD1_eq_no hEW hmW
      have hft_eq : Sp(Ft.curve, EW).ncard =
          Sp(Ft.curve.reindex Fin.castSuccEmb, EW).ncard := by rw [heq]
      rw [hX0_re, ← hft_eq]
      exact h3
    haveI : NeZero M := ⟨hM⟩
    let jfirst : Fin M := (0 : Fin M)
    have hjcast : jfirst.castSucc = (0 : Fin (M + 1)) := Fin.ext rfl
    have hZ_step : (X jfirst.castSucc).IsContractedComponent Z := hZ0
    have h2_step : Sp((X jfirst.castSucc).curve, Z).ncard = 2 := hcardZ
    have hg_step : GenusZero (X jfirst.castSucc).curve.toBase := hgX0
    have hothers_step : ∀ W, (X jfirst.castSucc).IsContractedComponent W → W ≠ Z →
        3 ≤ Sp((X jfirst.castSucc).curve, W).ncard :=
      fun W hW hWZ => hothers0 W hW hWZ
    obtain ⟨hX1stab, p0, hp0closed, hdpre0, hdiso0, hstep_extra0⟩ :=
      STEP (d jfirst) hg_step hZ_step h2_step hothers_step (hstep jfirst)
    have hle_last : jfirst.succ ≤ Fin.last M := by
      apply Fin.le_def.mpr
      have hpos : 0 < M := Nat.pos_of_ne_zero hM
      simp only [Fin.val_succ, Fin.val_last, jfirst]
      omega
    obtain ⟨t', ht'Iso, hp_last, -⟩ :=
      TAIL X d p hs (by
        intro j U hU
        have hj := hstep j
        dsimp only at hj
        exact hj.2.2.2 U hU) jfirst.succ hX1stab (Fin.last M) hle_last
    have hp1_d : p jfirst.succ = d jfirst := by
      have h := hs jfirst
      have hpc : p jfirst.castSucc = 𝟙 (X jfirst.castSucc) := hp0
      rw [hpc] at h
      exact h.trans (Category.id_comp _)
    let b : (X jfirst.succ).curve.total ⟶ Gt.curve.total :=
      (t' ≫ e.hom).curve.hom
    have hbIso : IsIso b := by
      haveI : IsIso t' := ht'Iso
      haveI : IsIso e.hom := inferInstance
      exact (PrestableMap.isIso_iff_isIso_hom (t' ≫ e.hom)).mp inferInstance
    have hr_eq2 : r = a ≫ (d jfirst).curve.hom ≫ b := by
      rw [hr_eq, hp_last, hp1_d]
      simp only [PrestableMap.comp_curve, PointedPrestableFamily.comp_hom, b, Category.assoc]
    let pt : Gt.curve.total := b p0
    have hptclosed : IsClosed ({pt} : Set Gt.curve.total) := by
      haveI : IsIso b := hbIso
      have h := (Scheme.homeoOfIso (asIso b)).isClosed_image.mpr hp0closed
      simpa [Scheme.homeoOfIso_apply, pt] using h
    have hpre_r : r ⁻¹' {pt} = E := by
      let Upt : Gt.curve.total.Opens := ⟨{pt}ᶜ, hptclosed.isOpen_compl⟩
      have hbpre : b ⁻¹' {pt} = {p0} := by
        ext y
        constructor
        · intro hy
          have hy' : b y = b p0 := by simpa [pt] using hy
          exact Set.mem_singleton_iff.mpr (isIso_inj b hy')
        · intro hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          simpa [pt]
      have hpre_calc : r ⁻¹' {pt} = a ⁻¹' ((d jfirst).curve.hom ⁻¹' (b ⁻¹' {pt})) := by
        rw [hr_eq2]
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hx
          exact hx
        · intro hx
          exact hx
      rw [hpre_calc, hbpre, hdpre0, hapreZ]
    have hsub_r : (r '' E).Subsingleton := by
      rintro _ ⟨x, hxE, rfl⟩ _ ⟨y, hyE, rfl⟩
      have hx : x ∈ r ⁻¹' {pt} := by rw [hpre_r]; exact hxE
      have hy : y ∈ r ⁻¹' {pt} := by rw [hpre_r]; exact hyE
      have hxp : r x = pt := by simpa using hx
      have hyp : r y = pt := by simpa using hy
      exact hxp.trans hyp.symm
    let U : Gt.curve.total.Opens := ⟨{pt}ᶜ, hptclosed.isOpen_compl⟩
    have hbUnot : p0 ∉ ((b ⁻¹ᵁ U : (X jfirst.succ).curve.total.Opens) : Set (X jfirst.succ).curve.total) := by
      change ¬ (b p0 ∈ (U : Set Gt.curve.total))
      rw [show b p0 = pt from rfl]
      simp [U]
    have hd_restrict_iso : IsIso ((d jfirst).curve.hom ∣_ (b ⁻¹ᵁ U)) :=
      hstep_extra0 (b ⁻¹ᵁ U) hbUnot
    have ha_restrict_iso : IsIso (a ∣_ ((d jfirst).curve.hom ⁻¹ᵁ (b ⁻¹ᵁ U))) := by
      haveI : IsIso a := haIso'
      exact isIso_restrict_of_isIso a _
    have hb_restrict_iso : IsIso (b ∣_ U) := by
      haveI : IsIso b := hbIso
      exact isIso_restrict_of_isIso b U
    have hr_restrict_iso : IsIso (r ∣_ U) := by
      have hcomp : IsIso (((a ≫ (d jfirst).curve.hom) ≫ b) ∣_ U) := by
        rw [morphismRestrict_comp (a ≫ (d jfirst).curve.hom) b U,
          morphismRestrict_comp a (d jfirst).curve.hom (b ⁻¹ᵁ U)]
        haveI : IsIso (a ∣_ ((d jfirst).curve.hom ⁻¹ᵁ (b ⁻¹ᵁ U))) := ha_restrict_iso
        haveI : IsIso ((d jfirst).curve.hom ∣_ (b ⁻¹ᵁ U)) := hd_restrict_iso
        haveI : IsIso (b ∣_ U) := hb_restrict_iso
        infer_instance
      haveI : IsIso (((a ≫ (d jfirst).curve.hom) ≫ b) ∣_ U) := hcomp
      exact Hironaka.Sequence.isIso_restrict_congr
        (f := (a ≫ (d jfirst).curve.hom) ≫ b) (g := r)
        ((Category.assoc a (d jfirst).curve.hom b).trans hr_eq2.symm) U
    have hriso_pullback : IsIso (pullback.snd r U.ι) := by
      haveI : IsIso (r ∣_ U) := hr_restrict_iso
      rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict r U]
      infer_instance
    exact ⟨pt, hptclosed, hpre_r, hsub_r, hriso_pullback⟩
  have hn7 : (∃ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E),
        {m} ⊆ E ∧ specialPointCount Ft.curve hE.mem_irreducibleComponents.1.genericPoint = 3) →
      ¬ IsIso r := by
    rintro ⟨E, hE, hmE, hsp⟩
    have hcardE : Sp(Ft.curve, E).ncard = 3 := by
      rw [← hsp_eq hE.mem_irreducibleComponents]
      exact hsp
    obtain ⟨pt, hpt, hpre, hsubE, hisoU⟩ := n6 E hE (hmE (Set.mem_singleton m)) hcardE
    intro hrIso
    have hfin : Sp(Ft.curve, E).Finite :=
      finite_specialSet_of_component hE.mem_irreducibleComponents
    obtain ⟨x, y, hx, hy, hxy⟩ :=
      (Set.one_lt_ncard_iff hfin).mp (by omega : 1 < Sp(Ft.curve, E).ncard)
    have hrxy : r x = r y := hsubE ⟨x, hx.1, rfl⟩ ⟨y, hy.1, rfl⟩
    haveI : IsIso r := hrIso
    exact hxy (isIso_inj r hrxy)
  refine ⟨?_, ?_, ?_⟩
  · by_cases hExc : ∃ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E),
        {m} ⊆ E ∧ specialPointCount Ft.curve hE.mem_irreducibleComponents.1.genericPoint = 3
    · exact Or.inr hExc
    · exact Or.inl (hn5 hExc)
  · constructor
    · exact hn7
    · intro hnotIso
      by_contra hno
      exact hnotIso (hn5 hno)
  · intro E hE hm hsp
    have hcardE : Sp(Ft.curve, E).ncard = 3 := by
      rw [← hsp_eq hE.mem_irreducibleComponents]
      exact hsp
    exact n6 E hE (hm (Set.mem_singleton m)) hcardE

/-- Two contractions of the same forgotten mark, out of the same genus-zero prestable map and with
genus-zero targets, are uniquely isomorphic under the source: the target and its map to the base are
determined by the contraction. -/
theorem existsUnique_iso_of_isForgottenMarkFiberContraction {S V : Scheme.{u}}
    {q : V ⟶ S} {n m : ℕ} [IsSeparated q] (F : PrestableMap q n) (hg : GenusZero F.curve.toBase) (x : Fin n)
    {G G' : PrestableMap q m} (hG : GenusZero G.curve.toBase) (hG' : GenusZero G'.curve.toBase)
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    {ρ' : F.curve.total ⟶ G'.curve.total} {hρ' : ρ' ≫ G'.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    (hfiber' : IsForgottenMarkFiberContraction F G' x ρ' hρ')
    (hmap : ρ ≫ G.map = F.map) (hmap' : ρ' ≫ G'.map = F.map)
    (μ : Fin m → (S ⟶ F.curve.total))
    (hmarks : ∀ i, μ i ≫ ρ = G.curve.marking i) (hmarks' : ∀ i, μ i ≫ ρ' = G'.curve.marking i) :
    ∃! e : G ≅ G', ρ ≫ e.hom.curve.hom = ρ' := by
  haveI : IsProper ρ := by
    haveI : IsProper (ρ ≫ G.curve.toBase) := by rw [hρ]; infer_instance
    exact IsProper.of_comp ρ G.curve.toBase
  haveI : IsProper ρ' := by
    haveI : IsProper (ρ' ≫ G'.curve.toBase) := by rw [hρ']; infer_instance
    exact IsProper.of_comp ρ' G'.curve.toBase
  haveI : Surjective ρ := ⟨isForgottenMarkFiberContraction_surjective hfiber⟩
  haveI : Surjective ρ' := ⟨isForgottenMarkFiberContraction_surjective hfiber'⟩
  obtain ⟨⟨eS, heS, _heSu⟩, hepi, _hepi'⟩ :=
    schemeIsoOfMutualFactorsThrough ρ ρ'
      (fun U => Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit
        ρ
        (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction (F := F) hfiber hg hG) U)
      (fun U => Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit
        ρ'
        (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction (F := F) hfiber' hg hG') U)
      (by
        intro a b hab
        exact factorsThrough_of_isForgottenMarkFiberContraction hfiber hfiber' hab)
      (by
        intro a b hab
        exact factorsThrough_of_isForgottenMarkFiberContraction hfiber' hfiber hab)
  have hbase_e : eS.hom ≫ G'.curve.toBase = G.curve.toBase := by
    apply hepi
    rw [← Category.assoc, heS, hρ', hρ]
  have hmap_e : eS.hom ≫ G'.map = G.map := by
    apply hepi
    rw [← Category.assoc, heS, hmap', hmap]
  have hmarks_e : ∀ i : Fin m,
      G.curve.marking i ≫ eS.hom = G'.curve.marking i := by
    intro i
    rw [← hmarks i, Category.assoc, heS,
      hmarks' i]
  set e : G ≅ G' := PrestableMap.isoMk
    (PointedPrestableFamily.isoMk eS hbase_e hmarks_e)
    (by rw [PointedPrestableFamily.isoMk_hom_hom]; exact hmap_e) with hedef
  have hcurve : e.hom.curve.hom = eS.hom := by
    rw [hedef, PrestableMap.isoMk_hom_curve]
    exact PointedPrestableFamily.isoMk_hom_hom eS hbase_e hmarks_e
  refine ⟨e, (congrArg (fun k => ρ ≫ k) hcurve).trans heS, ?_⟩
  intro e' he'
  apply CategoryTheory.Iso.ext
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  rw [hcurve]
  apply hepi
  rw [he', heS]

/-- Any two stable-map family contractions of the forgotten-last-mark map of a stable
genus-zero map are uniquely isomorphic over the contraction maps. -/
theorem existsUnique_iso_stableMapFamilyContraction_reindex {S V : Scheme.{u}}
    (q : V ⟶ S) (n : ℕ) [IsSeparated q] [IsGrothendieckProjective q]
    (F : PrestableMap q (n + 1)) (hF : PrestableMap.IsStableMap F)
    (hg : GenusZero F.curve.toBase)
    (hstableRange : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      3 ≤ n ∨ ¬ (Set.range (F.pullback s).map).Subsingleton)
    (c c' : StableMapFamilyContraction q n (F.reindex Fin.castSuccEmb)) :
    ∃! e : c.target ≅ c'.target, c.c ≫ e.hom = c'.c := by
  have hfiber := isForgottenMarkFiberContraction_of_stableMapFamilyContraction
    q n F hF hg hstableRange c
  have hfiber' := isForgottenMarkFiberContraction_of_stableMapFamilyContraction
    q n F hF hg hstableRange c'
  have hG := genusZero_target_of_stableMapFamilyContraction_reindex hfiber hg
  have hG' := genusZero_target_of_stableMapFamilyContraction_reindex hfiber' hg
  obtain ⟨e, he, heu⟩ := existsUnique_iso_of_isForgottenMarkFiberContraction F hg (Fin.last n)
    hG hG' hfiber hfiber' c.c.hom_comp_map c'.c.hom_comp_map
    (fun i => F.curve.marking i.castSucc) c.c.curve.marking_comp_hom c'.c.curve.marking_comp_hom
  refine ⟨e, ?_, fun e' he' => heu e' ?_⟩
  · apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    rw [PrestableMap.comp_curve, PointedPrestableFamily.comp_hom]
    exact he
  · have h2 := congrArg
      (fun φ : (F.reindex Fin.castSuccEmb) ⟶ c'.target => φ.curve.hom) he'
    rw [PrestableMap.comp_curve, PointedPrestableFamily.comp_hom] at h2
    exact h2

/-- The underlying morphism of curves of a pulled-back prestable-map morphism is
Grothendieck-projective when the original is: base-change the projective-bundle
presentation along the target projection. -/
theorem isGrothendieckProjective_pullbackMap_curve_hom {S V T : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F G : PrestableMap q n} (f : F ⟶ G) (g : T ⟶ S)
    [IsGrothendieckProjective f.curve.hom] :
    IsGrothendieckProjective (PrestableMap.pullbackMap g f).curve.hom := by
  obtain ⟨E, _hE1, _hE2, i, _hi1, hi2⟩ :=
    IsGrothendieckProjective.exists_isClosedImmersion (f := f.curve.hom)
  set πg : pullback G.curve.toBase g ⟶ G.curve.total :=
    pullback.fst G.curve.toBase g with hπgdef
  obtain ⟨hG, e, he⟩ := HodgeAtoms.projective_bundle_base_change πg E
    ((Scheme.Modules.pullback πg).obj E) (Iso.refl _)
  have hft : SheafOfModules.IsFiniteType ((Scheme.Modules.pullback πg).obj E) := inferInstance
  have hφ' : (PrestableMap.pullbackMap g f).curve.hom =
      pullback.map F.curve.toBase g G.curve.toBase g
        f.curve.hom (𝟙 T) (𝟙 S) (by simpa using f.curve.hom_comp_toBase.symm) (by simp) := by
    rw [PrestableMap.pullbackMap_curve]
    exact PointedPrestableFamily.pullbackMap_hom g f.curve
  set φ' : pullback F.curve.toBase g ⟶ pullback G.curve.toBase g :=
    pullback.map F.curve.toBase g G.curve.toBase g
      f.curve.hom (𝟙 T) (𝟙 S) (by simpa using f.curve.hom_comp_toBase.symm) (by simp) with hφ'def
  set ciso : pullback F.curve.toBase g ≅ pullback f.curve.hom πg :=
    { hom := pullback.lift (pullback.fst F.curve.toBase g) φ' (by
        simp [hπgdef, hφ'def])
      inv := pullback.lift (pullback.fst f.curve.hom πg)
        (pullback.snd f.curve.hom πg ≫ pullback.snd G.curve.toBase g) (by
        calc pullback.fst f.curve.hom πg ≫ F.curve.toBase
            = pullback.fst f.curve.hom πg ≫ (f.curve.hom ≫ G.curve.toBase) := by
              rw [f.curve.hom_comp_toBase]
          _ = (pullback.fst f.curve.hom πg ≫ f.curve.hom) ≫ G.curve.toBase :=
              (Category.assoc _ _ _).symm
          _ = (pullback.snd f.curve.hom πg ≫ πg) ≫ G.curve.toBase := by
              rw [pullback.condition]
          _ = pullback.snd f.curve.hom πg ≫ (πg ≫ G.curve.toBase) :=
              Category.assoc _ _ _
          _ = pullback.snd f.curve.hom πg ≫ (pullback.snd G.curve.toBase g ≫ g) := by
              rw [hπgdef, pullback.condition]
          _ = (pullback.snd f.curve.hom πg ≫ pullback.snd G.curve.toBase g) ≫ g :=
              (Category.assoc _ _ _).symm)
      hom_inv_id := by
        apply pullback.hom_ext <;> simp [hφ'def, hπgdef, pullback.condition] <;>
          try (apply pullback.hom_ext <;> simp [hφ'def, hπgdef, pullback.condition])
      inv_hom_id := by
        apply pullback.hom_ext <;> simp [hφ'def, hπgdef, pullback.condition] <;>
          try (apply pullback.hom_ext <;> simp [hφ'def, hπgdef, pullback.condition]) } with hcisodef
  set i' : pullback F.curve.toBase g ⟶ ((Scheme.Modules.pullback πg).obj E).projectiveBundle :=
    ciso.hom ≫ pullback.map f.curve.hom πg E.projectiveBundleπ πg i (𝟙 _) (𝟙 _)
      (by simp [hi2]) (by simp) ≫ e.inv with hi'def
  have heqFst : ∀ {u v : F.curve.total ⟶ G.curve.total} (h : u = v),
      eqToHom (congrArg (fun w => pullback πg w) h) ≫ pullback.fst πg v =
        pullback.fst πg u := by
    intro u v h
    cases h
    simp
  have heqSnd : ∀ {u v : F.curve.total ⟶ G.curve.total} (h : u = v),
      eqToHom (congrArg (fun w => pullback πg w) h) ≫ pullback.snd πg v =
        pullback.snd πg u := by
    intro u v h
    cases h
    simp
  have heqSnd_assoc : ∀ {u v : F.curve.total ⟶ G.curve.total} (h : u = v)
      {Z : Scheme.{u}} (k : F.curve.total ⟶ Z),
      eqToHom (congrArg (fun w => pullback πg w) h) ≫ pullback.snd πg v ≫ k =
        pullback.snd πg u ≫ k := by
    intro u v h Z k
    rw [← Category.assoc, heqSnd h]
  have hmapEq : pullback.map f.curve.hom πg E.projectiveBundleπ πg i (𝟙 _) (𝟙 _)
        (by simp [hi2]) (by simp) =
      (pullbackSymmetry f.curve.hom πg).hom ≫
        pullback.mapSnd πg E.projectiveBundleπ f.curve.hom i hi2 ≫
        (pullbackSymmetry E.projectiveBundleπ πg).inv := by
    apply pullback.hom_ext <;> simp [pullback.mapSnd_fst, pullback.mapSnd_snd, heqFst, heqSnd, ← hi2]
  have hmapEq2 : pullback.mapSnd πg E.projectiveBundleπ f.curve.hom i hi2 =
      eqToHom (congrArg (fun u => pullback πg u) hi2.symm) ≫
        pullback.mapSnd πg E.projectiveBundleπ (i ≫ E.projectiveBundleπ) i rfl := by
    apply pullback.hom_ext
    · simp [Category.assoc, pullback.mapSnd_fst, heqFst, ← hi2]
    · simp [Category.assoc, pullback.mapSnd_snd, heqSnd_assoc, ← hi2]
  haveI : IsClosedImmersion (pullback.mapSnd πg E.projectiveBundleπ f.curve.hom i hi2) := by
    rw [hmapEq2]
    infer_instance
  haveI : IsClosedImmersion (pullback.map f.curve.hom πg E.projectiveBundleπ πg i (𝟙 _) (𝟙 _)
      (by simp [hi2]) (by simp)) := by
    rw [hmapEq]
    infer_instance
  have hi'closed : IsClosedImmersion i' := by
    haveI : IsIso ciso.hom := ⟨ciso.inv, ciso.hom_inv_id, ciso.inv_hom_id⟩
    haveI : IsClosedImmersion ciso.hom := inferInstance
    haveI : IsClosedImmersion e.inv := inferInstance
    rw [hi'def]
    infer_instance
  have hfac : i' ≫ @Scheme.Modules.projectiveBundleπ _ _ hG =
      (PrestableMap.pullbackMap g f).curve.hom := by
    have hπG : e.inv ≫ @Scheme.Modules.projectiveBundleπ _ _ hG =
        pullback.snd E.projectiveBundleπ πg := by
      rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [hφ', hi'def, Category.assoc, Category.assoc, hπG,
      Stacks.CategoryTheory.Limits.pullback.map_snd, Category.comp_id]
    show pullback.lift (pullback.fst F.curve.toBase g) φ' _ ≫
      pullback.snd f.curve.hom πg = φ'
    exact pullback.lift_snd _ _ _
  exact ⟨⟨(Scheme.Modules.pullback πg).obj E, hG, hft, i', hi'closed, hfac⟩⟩

/-- Postcomposing a pullback-tower contraction composite with the canonical
pullback-tower isomorphism over a further base change. -/
theorem postcompFunctor_pullbackCompIso_map {S V T : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F0 cT : PrestableMap q n} (f : F0 ⟶ cT) (g : T ⟶ S)
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T)
    {hF : (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).obj ((((F0).pullback g).pullback s).postcomp (pullbackLeftPullbackSndIso q g s).hom (pullbackLeftPullbackSndIso_hom_snd q g s)) =
      (((F0).pullback g).pullback s)}
    {hT : (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).obj ((((cT).pullback g).pullback s).postcomp (pullbackLeftPullbackSndIso q g s).hom (pullbackLeftPullbackSndIso_hom_snd q g s)) =
      (((cT).pullback g).pullback s)} :
    (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).map (((F0).pullbackCompIso g s).hom ≫
        (PrestableMap.pullbackMap (s ≫ g) f ≫ (cT.pullbackCompIso g s).inv)) =
      eqToHom hF ≫ PrestableMap.pullbackMap s (PrestableMap.pullbackMap g f) ≫
        (eqToIso hT).inv := by
  have hdhom : ∀ {a b : PrestableMap (pullback.snd q (s ≫ g)) n} (φ : a ⟶ b),
      ((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).map φ).curve.hom = φ.curve.hom :=
    fun φ => congrArg (fun ψ => PointedPrestableFamily.Hom.hom ψ)
      (PrestableMap.postcompFunctor_map_curve _ _ φ)
  have heqToHom_curve : ∀ {W₁ W₂ : Scheme.{u}} {r : W₁ ⟶ W₂} {mm : ℕ}
      {X₁ X₂ : PrestableMap r mm} (h : X₁ = X₂),
      (eqToHom h).curve = eqToHom (congrArg PrestableMap.curve h) := by
    intro W₁ W₂ r mm X₁ X₂ h
    cases h
    rfl
  have heqToHom_hom : ∀ {S' : Scheme.{u}} {mm : ℕ}
      {P₁ P₂ : PointedPrestableFamily S' mm} (h : P₁ = P₂),
      (eqToHom h).hom = eqToHom (congrArg PointedPrestableFamily.total h) := by
    intro S' mm P₁ P₂ h
    cases h
    rfl
  have hnat := PointedPrestableFamily.pullbackCompIso_inv_naturality g s f.curve
  have hΨ : ((F0).curve.pullbackCompIso g s).hom ≫
        PointedPrestableFamily.pullbackMap (s ≫ g) f.curve ≫
        (cT.curve.pullbackCompIso g s).inv =
      PointedPrestableFamily.pullbackMap s (PointedPrestableFamily.pullbackMap g f.curve) := by
    rw [hnat, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  rw [hdhom _, PrestableMap.comp_curve, PrestableMap.comp_curve, PrestableMap.comp_curve,
    PrestableMap.comp_curve, PointedPrestableFamily.comp_hom, PointedPrestableFamily.comp_hom,
    PointedPrestableFamily.comp_hom, PointedPrestableFamily.comp_hom,
    PrestableMap.pullbackMap_curve, PrestableMap.pullbackMap_curve,
    PrestableMap.pullbackMap_curve, PrestableMap.pullbackCompIso_hom_curve,
    PrestableMap.pullbackCompIso_inv_curve,
    show (eqToIso hT).inv = eqToHom hT.symm from rfl,
    heqToHom_curve, heqToHom_curve, heqToHom_hom, heqToHom_hom]
  exact congrArg PointedPrestableFamily.Hom.hom hΨ

/-- Expansion of the pulled-back iteration composite in a further base change. -/
theorem postcompFunctor_pullbackCompIso_expansion {S V T : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {cT : PrestableMap q n} {K : Type u} [Field K] [IsAlgClosed K]
    (g : T ⟶ S) (s : Spec (.of K) ⟶ T) {m : ℕ}
    {X : Fin (m + 1) → PrestableMap (pullback.snd q (s ≫ g)) n}
    {p : ∀ j : Fin (m + 1), X 0 ⟶ X j} {e₀ : X 0 ≅ (F.reindex Fin.castSuccEmb).pullback (s ≫ g)}
    {e : X (Fin.last m) ≅ cT.pullback (s ≫ g)}
    {hF : (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).obj ((((F.reindex Fin.castSuccEmb).pullback g).pullback s).postcomp (pullbackLeftPullbackSndIso q g s).hom (pullbackLeftPullbackSndIso_hom_snd q g s)) =
      (((F.reindex Fin.castSuccEmb).pullback g).pullback s)}
    {hT : (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).obj ((((cT).pullback g).pullback s).postcomp (pullbackLeftPullbackSndIso q g s).hom (pullbackLeftPullbackSndIso_hom_snd q g s)) =
      (((cT).pullback g).pullback s)}
    {hR : (((F.reindex Fin.castSuccEmb).pullback g).pullback s) =
      (((F.pullback g).reindex Fin.castSuccEmb).pullback s)} :
    (((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).mapIso e₀ ≪≫ (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).mapIso
        ((F.reindex Fin.castSuccEmb).pullbackCompIso g s).symm ≪≫
        eqToIso hF ≪≫ eqToIso hR).inv ≫
      (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).map (p (Fin.last m)) ≫
      ((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).mapIso e ≪≫ (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).mapIso
        (cT.pullbackCompIso g s).symm ≪≫ eqToIso hT).hom) =
    (eqToIso hR).inv ≫ (eqToIso hF).inv ≫
      (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).map ((F.reindex Fin.castSuccEmb).pullbackCompIso g s).hom ≫
      (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).map e₀.inv ≫ (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).map (p (Fin.last m)) ≫
      (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).map e.hom ≫ (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).map (cT.pullbackCompIso g s).inv ≫
      (eqToIso hT).hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
    Iso.symm_inv, Iso.symm_hom, Category.assoc, Functor.map_comp]

/-- Cancellation of comparison isomorphisms around a morphism in the
prestable-map category over a twice-pulled-back base. -/
theorem eqToIso_cancel_pullbackMap {S V T : Scheme.{u}} {q : V ⟶ S} {n : ℕ} (g : T ⟶ S)
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T)
    {A X B A' Z : PrestableMap (pullback.snd (pullback.snd q g) s) n}
    (hR : X = B) (hF : A = X) (hT : A' = Z) (f : X ⟶ Z) :
    (eqToIso hR).inv ≫ ((eqToIso hF).inv ≫ ((eqToHom hF ≫ f ≫ (eqToIso hT).inv) ≫
      (eqToIso hT).hom)) = (eqToIso hR).inv ≫ f := by
  subst hR
  subst hF
  subst hT
  simp

/-- The composite equation for a transported iteration sequence in a further
base change, for a contraction map between the forgotten-last-mark map and a
target prestable map. -/
theorem stableMapFamilyContraction_pullback_composite {S V T : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {cT : PrestableMap q n}
    (c : (F.reindex Fin.castSuccEmb) ⟶ cT) (g : T ⟶ S)
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T) {m : ℕ}
    {X : Fin (m + 1) → PrestableMap (pullback.snd q (s ≫ g)) n}
    {p : ∀ j : Fin (m + 1), X 0 ⟶ X j}
    {e₀ : X 0 ≅ (F.reindex Fin.castSuccEmb).pullback (s ≫ g)}
    {e : X (Fin.last m) ≅ cT.pullback (s ≫ g)}
    (heq : e₀.inv ≫ p (Fin.last m) ≫ e.hom = PrestableMap.pullbackMap (s ≫ g) c)
    {hF : (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).obj ((((F.reindex Fin.castSuccEmb).pullback g).pullback s).postcomp (pullbackLeftPullbackSndIso q g s).hom (pullbackLeftPullbackSndIso_hom_snd q g s)) = (((F.reindex Fin.castSuccEmb).pullback g).pullback s)}
    {hT : (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).obj ((((cT).pullback g).pullback s).postcomp (pullbackLeftPullbackSndIso q g s).hom (pullbackLeftPullbackSndIso_hom_snd q g s)) = ((cT).pullback g).pullback s}
    {hR : (((F.reindex Fin.castSuccEmb).pullback g).pullback s) = (((F.pullback g).reindex Fin.castSuccEmb).pullback s)} :
    (((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).mapIso e₀ ≪≫ (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).mapIso
        ((F.reindex Fin.castSuccEmb).pullbackCompIso g s).symm ≪≫
        eqToIso hF ≪≫ eqToIso hR).inv ≫
      (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).map (p (Fin.last m)) ≫
      ((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).mapIso e ≪≫ (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv (pullbackLeftPullbackSndIso_inv_snd_snd q g s)).mapIso
        (cT.pullbackCompIso g s).symm ≪≫ eqToIso hT).hom) =
    PrestableMap.pullbackMap s (PrestableMap.pullbackMap g c) := by
  have step1R : e₀.inv ≫ (p (Fin.last m) ≫ (e.hom ≫
        (cT.pullbackCompIso g s).inv)) =
      PrestableMap.pullbackMap (s ≫ g) c ≫
        (cT.pullbackCompIso g s).inv := by
    rw [← Category.assoc (p (Fin.last m)) e.hom
      (cT.pullbackCompIso g s).inv,
      ← Category.assoc e₀.inv ((p (Fin.last m)) ≫ e.hom)
        (cT.pullbackCompIso g s).inv, heq]
  have Ψeq := congrArg (((F.reindex Fin.castSuccEmb).pullbackCompIso g s).hom ≫ ·) step1R
  have hΨΦ := postcompFunctor_pullbackCompIso_map (hF := hF) (hT := hT) c g s
  have hexp := postcompFunctor_pullbackCompIso_expansion (hF := hF) (hT := hT) (hR := hR)
    (e₀ := e₀) (e := e) (p := p) g s
  rw [hexp]
  simp only [← Functor.map_comp_assoc]
  rw [Ψeq, hΨΦ]
  have hRr : (eqToIso hR).inv = 𝟙 _ := by
    cases hR
    rfl
  have hc := eqToIso_cancel_pullbackMap g s hR hF hT
    (PrestableMap.pullbackMap s (PrestableMap.pullbackMap g c))
  rw [hc, hRr]
  exact Category.id_comp _

/-- Pulling a stable-map family contraction of the forgotten-last-mark map back along a
base change gives a stable-map family contraction of the forgotten-last-mark map of the
pulled-back original map, with target the pullback of the original target. -/
theorem stableMapFamilyContraction_pullback_reindex_castSuccEmb {S V T : Scheme.{u}}
    (q : V ⟶ S) (n : ℕ) [IsSeparated q] [IsGrothendieckProjective q]
    (F : PrestableMap q (n + 1)) (hF : PrestableMap.IsStableMap F)
    (hg : GenusZero F.curve.toBase)
    (hstableRange : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      3 ≤ n ∨ ¬ (Set.range (F.pullback s).map).Subsingleton)
    (c : StableMapFamilyContraction q n (F.reindex Fin.castSuccEmb)) (g : T ⟶ S) :
    ∃ (c' : StableMapFamilyContraction (pullback.snd q g) n
        ((F.pullback g).reindex Fin.castSuccEmb)) (e : c'.target ≅ c.target.pullback g),
      c'.c ≫ e.hom = PrestableMap.pullbackMap g c.c := by
  haveI : IsGrothendieckProjective c.c.curve.hom := c.c_projective
  refine ⟨⟨c.target.pullback g, PrestableMap.pullbackMap g c.c,
      isGrothendieckProjective_pullbackMap_curve_hom c.c g, c.stable.pullback g, ?_⟩,
    Iso.refl _, CategoryTheory.Category.comp_id _⟩
  · -- Iteration: transport along the canonical pullback-tower isomorphism.
    intro K _ _ s
    obtain ⟨m, X, d, p, e₀, e, hp0, hpcomp, heq, hstep, hstablelast⟩ := c.iteration K (s ≫ g)
    have hR : (((F.reindex Fin.castSuccEmb).pullback g).pullback s) =
        (((F.pullback g).reindex Fin.castSuccEmb).pullback s) := rfl
    have hαhom : (pullbackLeftPullbackSndIso q g s).hom ≫ pullback.snd q (s ≫ g) =
        pullback.snd (pullback.snd q g) s :=
      pullbackLeftPullbackSndIso_hom_snd q g s
    have hαinv : (pullbackLeftPullbackSndIso q g s).inv ≫
        pullback.snd (pullback.snd q g) s = pullback.snd q (s ≫ g) :=
      pullbackLeftPullbackSndIso_inv_snd_snd q g s
    have hinj : Function.Injective (pullbackLeftPullbackSndIso q g s).inv := by
      intro a b hab
      have h2 : ∀ x, (pullbackLeftPullbackSndIso q g s).hom ((pullbackLeftPullbackSndIso q g s).inv x) = x := fun x => by
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
        rfl
      exact (h2 a).symm.trans ((congrArg (⇑(pullbackLeftPullbackSndIso q g s).hom) hab).trans (h2 b))
    have hobj : ∀ (Z : PrestableMap (pullback.snd (pullback.snd q g) s) n),
        (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).obj (Z.postcomp (pullbackLeftPullbackSndIso q g s).hom hαhom) = Z := by
      intro Z
      show (Z.postcomp (pullbackLeftPullbackSndIso q g s).hom hαhom).postcomp (pullbackLeftPullbackSndIso q g s).inv hαinv = Z
      calc (Z.postcomp (pullbackLeftPullbackSndIso q g s).hom hαhom).postcomp (pullbackLeftPullbackSndIso q g s).inv hαinv
          = Z.postcomp ((pullbackLeftPullbackSndIso q g s).hom ≫ (pullbackLeftPullbackSndIso q g s).inv) (by simp only [Category.assoc, hαinv, hαhom]) :=
            PrestableMap.postcomp_postcomp Z (pullbackLeftPullbackSndIso q g s).hom hαhom (pullbackLeftPullbackSndIso q g s).inv hαinv
        _ = Z := by
            rw [PrestableMap.postcomp.congr_simp Z Z rfl _ _ (Iso.hom_inv_id (pullbackLeftPullbackSndIso q g s))]
            exact PrestableMap.postcomp_id Z
    have hdhom : ∀ {a b : PrestableMap (pullback.snd q (s ≫ g)) n} (f : a ⟶ b),
        ((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).map f).curve.hom = f.curve.hom :=
      fun f => congrArg (fun φ => PointedPrestableFamily.Hom.hom φ)
        (PrestableMap.postcompFunctor_map_curve (pullbackLeftPullbackSndIso q g s).inv hαinv f)
    refine ⟨m, fun j => (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).obj (X j), fun j => (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).map (d j), fun j => (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).map (p j),
      (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).mapIso e₀ ≪≫ (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).mapIso (PrestableMap.pullbackCompIso (F.reindex Fin.castSuccEmb) g s).symm ≪≫
        eqToIso (hobj (((F.reindex Fin.castSuccEmb).pullback g).pullback s)) ≪≫
        eqToIso hR,
      (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).mapIso e ≪≫ (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).mapIso (PrestableMap.pullbackCompIso c.target g s).symm ≪≫
        eqToIso (hobj ((c.target.pullback g).pullback s)),
      ?_, ?_, ?_, ?_, ?_⟩
    · show (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).map (p 0) = 𝟙 _
      simp [hp0]
    · intro j
      show (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).map (p j.succ) = (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).map (p j.castSucc) ≫ (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).map (d j)
      rw [hpcomp j]
      exact (PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).map_comp _ _
    · -- the composite equation
      exact stableMapFamilyContraction_pullback_composite
        (hF := hobj (((F.reindex Fin.castSuccEmb).pullback g).pullback s)) (hT := hobj (((c.target).pullback g).pullback s)) (hR := hR)
        c.c g s heq
    · -- step conditions
      intro j
      obtain ⟨hsurj, hsub, hpre, hiso⟩ := hstep j
      have hE : {Z | ∃ v : ((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).obj (X j.castSucc)).curve.dualGraph.Vertex,
              ((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).obj (X j.castSucc)).IsContractedVertex v ∧
              ((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).obj (X j.castSucc)).curve.dualGraph.logCanonicalDegree v ≤ 0 ∧
              Z = (((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).obj (X j.castSucc)).curve.total.singularLocus K).blowupToBase ''
                (((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).obj (X j.castSucc)).curve.total.dualGraphVertexEquiv
                  ((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).obj (X j.castSucc)).curve.markingPoint v : Set _)} =
          {Z | ∃ v : (X j.castSucc).curve.dualGraph.Vertex, (X j.castSucc).IsContractedVertex v ∧
              (X j.castSucc).curve.dualGraph.logCanonicalDegree v ≤ 0 ∧
              Z = ((X j.castSucc).curve.total.singularLocus K).blowupToBase ''
                ((X j.castSucc).curve.total.dualGraphVertexEquiv (X j.castSucc).curve.markingPoint v : Set _)} := by
        ext Z
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨v, hv1, hv2, hv3⟩
          exact ⟨v, (PrestableMap.isContractedVertex_postcomp_iff_of_injective (X j.castSucc) (pullbackLeftPullbackSndIso q g s).inv hinj
            hαinv).mp hv1, hv2, hv3⟩
        · rintro ⟨v, hv1, hv2, hv3⟩
          exact ⟨v, (PrestableMap.isContractedVertex_postcomp_iff_of_injective (X j.castSucc) (pullbackLeftPullbackSndIso q g s).inv hinj
            hαinv).mpr hv1, hv2, hv3⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · show Function.Surjective ((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).map (d j)).curve.hom
        rw [hdhom]
        exact hsurj
      · intro Z hz
        obtain ⟨v, hv1, hv2, hv3⟩ := hz
        show (((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).map (d j)).curve.hom '' Z).Subsingleton
        rw [hdhom]
        exact hsub Z ⟨v, (PrestableMap.isContractedVertex_postcomp_iff_of_injective (X j.castSucc) (pullbackLeftPullbackSndIso q g s).inv hinj
          hαinv).mp hv1, hv2, hv3⟩
      · show ((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).map (d j)).curve.hom ⁻¹' (((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).map (d j)).curve.hom '' _) = _
        rw [hdhom, hE]
        exact hpre
      · intro V hdisj
        show IsIso (((PrestableMap.postcompFunctor (pullbackLeftPullbackSndIso q g s).inv hαinv).map (d j)).curve.hom ∣_ V)
        rw [hdhom]
        refine hiso V ?_
        rw [hdhom (d j)] at hdisj
        dsimp only at hdisj
        rw [hE] at hdisj
        exact hdisj
    · -- terminal stability
      refine (PrestableMap.isStableFiber_iff _).mpr ?_
      intro v hv
      have hvX : (X (Fin.last m)).IsContractedVertex v :=
        (PrestableMap.isContractedVertex_postcomp_iff_of_injective (X (Fin.last m)) (pullbackLeftPullbackSndIso q g s).inv hinj hαinv).mp hv
      exact (PrestableMap.isStableFiber_iff _).mp hstablelast v hvX

/-- **Forgetting one marking of a stable genus-zero map family and stabilizing.** Let `F` be a
stable genus-zero `(n + 1)`-pointed prestable map to a projective target `q : V ⟶ S` over
an arbitrary scheme base. On every geometric fibre assume `n ≥ 3` or that the map has at
least two image points. Neither `S` nor `V` is required to be Noetherian.
There is a stable-map family contraction of the `n`-pointed map obtained by forgetting the
last mark. Its contracted curve has genus zero. Any other stable-map family contraction
of the same forgotten map has a unique isomorphism from this one commuting with the
contractions. For every base change the pulled-back contraction, up to isomorphism, is a
contraction of the base-changed forgotten map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization"]
theorem forgetOne_stabilization {S V : Scheme.{u}} (q : V ⟶ S) (n : ℕ)
    [IsSeparated q] [IsGrothendieckProjective q] (F : PrestableMap q (n + 1))
    (hF : PrestableMap.IsStableMap F) (hg : GenusZero F.curve.toBase)
    (hstableRange : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      3 ≤ n ∨ ¬ (Set.range (F.pullback s).map).Subsingleton) :
    let forgotten := F.reindex Fin.castSuccEmb
    ∃ c : StableMapFamilyContraction q n forgotten,
      GenusZero c.target.curve.toBase ∧
      (∀ c' : StableMapFamilyContraction q n forgotten,
        ∃! e : c.target ≅ c'.target, c.c ≫ e.hom = c'.c) ∧
      ∀ {T : Scheme.{u}} (g : T ⟶ S),
        ∃ (c' : StableMapFamilyContraction (pullback.snd q g) n
            ((F.pullback g).reindex Fin.castSuccEmb)) (e : c'.target ≅ c.target.pullback g),
          c'.c ≫ e.hom = PrestableMap.pullbackMap g c.c := by
  dsimp only
  have hexists : Nonempty (StableMapFamilyContraction q n (F.reindex Fin.castSuccEmb)) :=
    nonempty_stableMapFamilyContraction_reindex q n F hF hg hstableRange
  obtain ⟨c⟩ := hexists
  refine ⟨c, genusZero_target_of_stableMapFamilyContraction_reindex
    (isForgottenMarkFiberContraction_of_stableMapFamilyContraction q n F hF hg hstableRange c)
    hg, ?_, ?_⟩
  · intro c'
    exact existsUnique_iso_stableMapFamilyContraction_reindex q n F hF hg hstableRange c c'
  · intro T g
    exact stableMapFamilyContraction_pullback_reindex_castSuccEmb q n F hF hg hstableRange c g

end HodgeAtoms.Stack
