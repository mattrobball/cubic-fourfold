module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.cut_l
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow.pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.H1k
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.H2k
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.R.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.hW_int
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.instWNoeth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.instWProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.iso
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.pushforward

@[expose] public section


open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BidegProj

open HodgeAtoms.LineIncidence

open Classical

lemma hCutR (m n : ℕ) :
    haveI := (H2k m (n + 1)).property
    HodgeAtoms.Chow.ChowGroup.chernCap ℂ (H2k m (n + 1)).obj (n := ((m + n : ℕ) : ℤ))
        (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m (n + 1)))
          (((m + n : ℕ) : ℤ) + 1))) =
      ChowGroup.pushforward (ιR m n)
        (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m n)) ((m + n : ℕ) : ℤ))) := by
  classical
  haveI := (H2k m (n + 1)).property
  haveI := (H1k (n + 1) m).property
  let swap (r s : ℕ) : W r s ≅ W s r :=
    { hom := pullback.lift (pullback.snd (P r).hom (P s).hom) (pullback.fst (P r).hom (P s).hom)
        pullback.condition.symm
      inv := pullback.lift (pullback.snd (P s).hom (P r).hom) (pullback.fst (P s).hom (P r).hom)
        pullback.condition.symm
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  haveI hSwapOver (r s : ℕ) : (swap r s).hom.IsOver (Spec (CommRingCat.of ℂ)) := ⟨by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ (P s).hom = pullback.fst _ _ ≫ (P r).hom
    rw [← Category.assoc, pullback.lift_fst, pullback.condition]⟩
  have hSwapClosed (r s : ℕ) : IsClosedImmersion (swap r s).hom := by
    have : IsIso (swap r s).hom := ⟨(swap r s).inv, (swap r s).hom_inv_id, (swap r s).inv_hom_id⟩
    infer_instance
  have hSwapComm : (swap m n).hom ≫ ιL n m = ιR m n ≫ (swap m (n + 1)).hom := by
    apply pullback.hom_ext <;> simp [swap, ιL, ιR]
  have hSwapH : (InvertibleSheaf.pullback (swap m (n + 1)).hom).obj (H1k (n + 1) m) ≅ H2k m (n + 1) :=
    (InvertibleSheaf.pullbackComp (swap m (n + 1)).hom (pullback.fst _ _)).app _ ≪≫
      eqToIso (congrArg (fun φ => (InvertibleSheaf.pullback φ).obj (O1k (n + 1))) (pullback.lift_fst _ _ _))
  -- Apply `ChowGroup.pushforward (swap m (n + 1)).inv` to `hCutL n m`!
  have hL := hCutL n m
  have hDimComm : ((n + m : ℕ) : ℤ) = ((m + n : ℕ) : ℤ) := by omega
  have hL' : HodgeAtoms.Chow.ChowGroup.chernCap ℂ (H1k (n + 1) m).obj (n := ((m + n : ℕ) : ℤ))
      (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (n + 1) m)) (((m + n : ℕ) : ℤ) + 1))) =
      ChowGroup.pushforward (ιL n m)
        (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W n m)) ((m + n : ℕ) : ℤ))) := by
    have hgen : ∀ (k1 k2 : ℤ) (hk : k1 = k2),
        HodgeAtoms.Chow.ChowGroup.chernCap ℂ (H1k (n + 1) m).obj (n := k1)
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (n + 1) m)) (k1 + 1))) =
        ChowGroup.pushforward (ιL n m)
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W n m)) k1)) →
        HodgeAtoms.Chow.ChowGroup.chernCap ℂ (H1k (n + 1) m).obj (n := k2)
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (n + 1) m)) (k2 + 1))) =
        ChowGroup.pushforward (ιL n m)
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W n m)) k2)) := by
      rintro k _ rfl h; exact h
    exact hgen _ _ hDimComm hL
  have hPushFund : ∀ (r s : ℕ) (k : ℤ),
      ChowGroup.pushforward (swap r s).hom
        (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W r s)) k)) =
      cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W s r)) k) := by
    intro r s k
    rw [ChowGroup.pushforward_cycleClass]
    congr 1
    -- Pushing `[W r s]` along the isomorphism `(swap r s).hom` gives `[W s r]`!
    apply Subtype.ext; ext x
    have hx : x = (swap r s).hom ((swap r s).inv x) := by
      rw [← Scheme.Hom.comp_apply, (swap r s).inv_hom_id]; rfl
    conv_lhs => rw [hx]
    have hPushId : ∀ {Y : Scheme.{0}} [IsLocallyNoetherian Y] (c : cyclesOfDimension Y k) (y : Y),
        (cyclesPushforward (𝟙 Y) c : AlgebraicCycle Y ℤ) y = c.val y := by
      intro Y _ c y
      rw [coe_cyclesPushforward]
      exact AlgebraicCycle.map_height_apply_of_isClosedImmersion (𝟙 Y) c.val y
    rw [HodgeAtoms.Chow.closedSubschemeCycle, HodgeAtoms.Chow.closedSubschemeCycle,
      coe_cyclesPushforward, AlgebraicCycle.map_height_apply_of_isClosedImmersion, hPushId, hPushId]
    -- `swap` is a homeomorphism and induces stalk ring isos, preserving `pointsOfDimension`,
    -- `genericPoints`, and stalk length!
    have hdim_iff : (swap r s).inv x ∈ pointsOfDimension (W r s) k ↔ x ∈ pointsOfDimension (W s r) k := by
      conv_rhs => rw [hx]
      simp only [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height]
    have hgen_iff : (swap r s).inv x ∈ genericPoints (W r s) ↔ x ∈ genericPoints (W s r) := by
      rw [TauCeti.mem_genericPoints_iff, TauCeti.mem_genericPoints_iff]
      have he := (swap r s).schemeIsoToHomeo
      constructor
      · intro h y hy
        have h1 := h ((swap r s).inv y) (by
          have := hy.map (swap r s).inv.continuous
          exact this)
        have h2 := congrArg (swap r s).hom h1
        simpa [← Scheme.Hom.comp_apply, (swap r s).inv_hom_id] using h2
      · intro h y hy
        have h1 := h ((swap r s).hom y) (by
          have := hy.map (swap r s).hom.continuous
          simpa [← Scheme.Hom.comp_apply, (swap r s).inv_hom_id] using this)
        have h2 := congrArg (swap r s).inv h1
        simpa [← Scheme.Hom.comp_apply, (swap r s).hom_inv_id] using h2
    change (if (swap r s).inv x ∈ pointsOfDimension (W r s) k then
        (SchemeFundamentalCyclePreparation.genericComponentLengthCycle (W r s)) ((swap r s).inv x) else 0) =
      (if x ∈ pointsOfDimension (W s r) k then
        (SchemeFundamentalCyclePreparation.genericComponentLengthCycle (W s r)) x else 0)
    by_cases hxd : x ∈ pointsOfDimension (W s r) k
    · rw [ite_eq_left (hdim_iff.mpr hxd), ite_eq_left hxd]
      change (if h : (swap r s).inv x ∈ genericPoints (W r s) then
          ((Module.length ((W r s).presheaf.stalk ((swap r s).inv x))
            ((W r s).presheaf.stalk ((swap r s).inv x))).toNat : ℤ) else 0) =
        (if h : x ∈ genericPoints (W s r) then
          ((Module.length ((W s r).presheaf.stalk x) ((W s r).presheaf.stalk x)).toNat : ℤ) else 0)
      by_cases hg : x ∈ genericPoints (W s r)
      · rw [dite_eq_left (hgen_iff.mpr hg), dite_eq_left hg]
        have hx_gen : x = genericPoint (W s r) :=
          ((TauCeti.mem_genericPoints_iff.mp hg) (genericPoint (W s r)) (genericPoint_specializes x)).symm
        have hix_gen : (swap r s).inv x = genericPoint (W r s) :=
          ((TauCeti.mem_genericPoints_iff.mp (hgen_iff.mpr hg)) (genericPoint (W r s))
            (genericPoint_specializes _)).symm
        rw [hix_gen, hx_gen]
        let : Field ((W r s).presheaf.stalk (genericPoint (W r s))) :=
          inferInstanceAs (Field (W r s).functionField)
        let : Field ((W s r).presheaf.stalk (genericPoint (W s r))) :=
          inferInstanceAs (Field (W s r).functionField)
        rw [Module.length_eq_one_iff.mpr inferInstance, Module.length_eq_one_iff.mpr inferInstance]
      · rw [dite_eq_right (fun h => hg (hgen_iff.mp h)), dite_eq_right hg]
    · rw [ite_eq_right (fun h => hxd (hdim_iff.mp h)), ite_eq_right hxd]
  -- Apply `pushforward (swap m (n + 1)).hom` to both sides of the target, use the projection formula and `hL'`.
  have hInj : Function.Injective (ChowGroup.pushforward (swap m (n + 1)).hom (k := ((m + n : ℕ) : ℤ))) := by
    intro u v huv
    have h1 := congrArg (ChowGroup.pushforward (swap m (n + 1)).inv) huv
    have : IsIso (swap m (n + 1)).inv :=
      ⟨(swap m (n + 1)).hom, (swap m (n + 1)).inv_hom_id, (swap m (n + 1)).hom_inv_id⟩
    rw [pushforward_comp_apply, pushforward_comp_apply,
      pushforward_congr (swap m (n + 1)).hom_inv_id, ChowGroup.pushforward_id,
      AddMonoidHom.id_apply, AddMonoidHom.id_apply] at h1
    exact h1
  apply hInj
  rw [← Chow.ChowGroup.chernCap_iso ℂ ((Scheme.Modules.pullback (swap m (n + 1)).hom).obj (H1k (n + 1) m).obj)
      (H2k m (n + 1)).obj ((SheafOfModules.isInvertible (W m (n + 1))).ι.mapIso hSwapH),
    ← Chow.ChowGroup.chernCap_pushforward ℂ (swap m (n + 1)).hom (H1k (n + 1) m).obj,
    hPushFund m (n + 1) (((m + n : ℕ) : ℤ) + 1), hL',
    pushforward_comp_apply, pushforward_congr hSwapComm.symm, ← pushforward_comp_apply,
    hPushFund m n ((m + n : ℕ) : ℤ)]

lemma hCutL_pow (m n d : ℕ) :
    ∃ (f : W m n ⟶ W (m + d) n) (_ : IsClosedImmersion f) (_ : f.IsOver (Spec (CommRingCat.of ℂ))),
      Nonempty ((InvertibleSheaf.pullback f).obj (H1k (m + d) n) ≅ H1k m n) ∧
      Nonempty ((InvertibleSheaf.pullback f).obj (H2k (m + d) n) ≅ H2k m n) ∧
      (haveI := (H1k (m + d) n).property
      ChernOperators.chernCapPow ℂ (H1k (m + d) n).obj d ((m + n : ℕ) : ℤ)
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (m + d) n))
            (((m + n : ℕ) : ℤ) + d))) =
        ChowGroup.pushforward f
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m n)) ((m + n : ℕ) : ℤ)))) := by
  classical
  induction d with
  | zero =>
    refine ⟨𝟙 (W m n), inferInstance, ⟨Category.id_comp _⟩,
      ⟨(InvertibleSheaf.pullbackId (W m n)).app _⟩,
      ⟨(InvertibleSheaf.pullbackId (W m n)).app _⟩, ?_⟩
    rw [ChowGroup.pushforward_id, AddMonoidHom.id_apply]
    simp only [ChernOperators.chernCapPow_zero_apply]
    have hgen : ∀ (u v : ℤ) (huv : u = v),
        Eq.mp (congrArg (ChowGroup (W m n)) huv)
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m n)) u)) =
        cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m n)) v) := by
      rintro u _ rfl; rfl
    exact hgen _ _ (by simp)
  | succ d ih =>
    obtain ⟨f, hfC, hfO, ⟨e1⟩, ⟨e2⟩, hEq⟩ := ih
    have : IsClosedImmersion f := hfC
    have : f.IsOver (Spec (CommRingCat.of ℂ)) := hfO
    let f' : W m n ⟶ W (m + d + 1) n := f ≫ ιL (m + d) n
    have hf'C : IsClosedImmersion f' := inferInstance
    have hf'O : f'.IsOver (Spec (CommRingCat.of ℂ)) := inferInstance
    refine ⟨f', hf'C, hf'O,
      ⟨(InvertibleSheaf.pullbackComp f (ιL (m + d) n)).symm.app _ ≪≫
        (InvertibleSheaf.pullback f).mapIso (hιL_H1 (m + d) n) ≪≫ e1⟩,
      ⟨(InvertibleSheaf.pullbackComp f (ιL (m + d) n)).symm.app _ ≪≫
        (InvertibleSheaf.pullback f).mapIso (hιL_H2 (m + d) n) ≪≫ e2⟩, ?_⟩
    haveI := (H1k (m + d + 1) n).property
    haveI := (H1k (m + d) n).property
    -- Unfold `chernCapPow ... (d + 1)` -> `chernCapPow ... d (chernCap ... [W (m+d+1) n])`
    -- -> `chernCapPow ... d ((ιL)_* [W (m+d) n])` -> `(ιL)_* (chernCapPow ... d [W (m+d) n])`
    -- -> `(ιL)_* (f_* [W m n]) = (f ≫ ιL)_* [W m n]`!
    simp only [ChernOperators.chernCapPow_succ_apply]
    have hMpCycle :
        Eq.mp (congrArg (ChowGroup (W (m + d + 1) n)) (by push_cast; ring))
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (m + d + 1) n))
            (((m + n : ℕ) : ℤ) + ((d + 1 : ℕ) : ℤ)))) =
        cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (m + d + 1) n))
          ((((m + n : ℕ) : ℤ) + d) + 1)) := by
      have hgen : ∀ (a b : ℤ) (hab : a = b),
          Eq.mp (congrArg (ChowGroup (W (m + d + 1) n)) hab)
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (m + d + 1) n)) a)) =
          cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (m + d + 1) n)) b) := by
        rintro a _ rfl; rfl
      exact hgen _ _ (by push_cast; ring)
    erw [hMpCycle]
    have hCut := hCutL (m + d) n
    have hDimEq : (((m + d + n : ℕ) : ℤ) + 1) = (((m + n : ℕ) : ℤ) + d) + 1 := by push_cast; ring
    have hCut' : HodgeAtoms.Chow.ChowGroup.chernCap ℂ (H1k (m + d + 1) n).obj
        (n := ((m + n : ℕ) : ℤ) + d)
        (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (m + d + 1) n))
          ((((m + n : ℕ) : ℤ) + d) + 1))) =
        ChowGroup.pushforward (ιL (m + d) n)
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (m + d) n))
            (((m + n : ℕ) : ℤ) + d))) := by
      have hEq2 : ((m + d + n : ℕ) : ℤ) = ((m + n : ℕ) : ℤ) + d := by push_cast; ring
      have hgen : ∀ (k1 k2 : ℤ) (hk : k1 = k2),
          HodgeAtoms.Chow.ChowGroup.chernCap ℂ (H1k (m + d + 1) n).obj (n := k1)
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (m + d + 1) n)) (k1 + 1))) =
          ChowGroup.pushforward (ιL (m + d) n)
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (m + d) n)) k1)) →
          HodgeAtoms.Chow.ChowGroup.chernCap ℂ (H1k (m + d + 1) n).obj (n := k2)
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (m + d + 1) n)) (k2 + 1))) =
          ChowGroup.pushforward (ιL (m + d) n)
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W (m + d) n)) k2)) := by
        rintro k _ rfl h; exact h
      exact hgen _ _ hEq2 hCut
    erw [hCut', ChernOperators.chernCapPow_pushforward ℂ (ιL (m + d) n) (H1k (m + d + 1) n) (H1k (m + d) n) (hιL_H1 (m + d) n) d,
      hEq, pushforward_comp_apply]

lemma hCutR_pow (m n d : ℕ) :
    ∃ (f : W m n ⟶ W m (n + d)) (_ : IsClosedImmersion f) (_ : f.IsOver (Spec (CommRingCat.of ℂ))),
      Nonempty ((InvertibleSheaf.pullback f).obj (H1k m (n + d)) ≅ H1k m n) ∧
      Nonempty ((InvertibleSheaf.pullback f).obj (H2k m (n + d)) ≅ H2k m n) ∧
      (haveI := (H2k m (n + d)).property
      ChernOperators.chernCapPow ℂ (H2k m (n + d)).obj d ((m + n : ℕ) : ℤ)
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m (n + d)))
            (((m + n : ℕ) : ℤ) + d))) =
        ChowGroup.pushforward f
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m n)) ((m + n : ℕ) : ℤ)))) := by
  classical
  induction d with
  | zero =>
    refine ⟨𝟙 (W m n), inferInstance, ⟨Category.id_comp _⟩,
      ⟨(InvertibleSheaf.pullbackId (W m n)).app _⟩,
      ⟨(InvertibleSheaf.pullbackId (W m n)).app _⟩, ?_⟩
    rw [ChowGroup.pushforward_id, AddMonoidHom.id_apply]
    simp only [ChernOperators.chernCapPow_zero_apply]
    have hgen : ∀ (u v : ℤ) (huv : u = v),
        Eq.mp (congrArg (ChowGroup (W m n)) huv)
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m n)) u)) =
        cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m n)) v) := by
      rintro u _ rfl; rfl
    exact hgen _ _ (by simp)
  | succ d ih =>
    obtain ⟨f, hfC, hfO, ⟨e1⟩, ⟨e2⟩, hEq⟩ := ih
    have : IsClosedImmersion f := hfC
    have : f.IsOver (Spec (CommRingCat.of ℂ)) := hfO
    let f' : W m n ⟶ W m (n + d + 1) := f ≫ ιR m (n + d)
    have hf'C : IsClosedImmersion f' := inferInstance
    have hf'O : f'.IsOver (Spec (CommRingCat.of ℂ)) := inferInstance
    refine ⟨f', hf'C, hf'O,
      ⟨(InvertibleSheaf.pullbackComp f (ιR m (n + d))).symm.app _ ≪≫
        (InvertibleSheaf.pullback f).mapIso (hιR_H1 m (n + d)) ≪≫ e1⟩,
      ⟨(InvertibleSheaf.pullbackComp f (ιR m (n + d))).symm.app _ ≪≫
        (InvertibleSheaf.pullback f).mapIso (hιR_H2 m (n + d)) ≪≫ e2⟩, ?_⟩
    haveI := (H2k m (n + d + 1)).property
    haveI := (H2k m (n + d)).property
    simp only [ChernOperators.chernCapPow_succ_apply]
    have hMpCycle :
        Eq.mp (congrArg (ChowGroup (W m (n + d + 1))) (by push_cast; ring))
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m (n + d + 1)))
            (((m + n : ℕ) : ℤ) + ((d + 1 : ℕ) : ℤ)))) =
        cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m (n + d + 1)))
          ((((m + n : ℕ) : ℤ) + d) + 1)) := by
      have hgen : ∀ (u v : ℤ) (huv : u = v),
          Eq.mp (congrArg (ChowGroup (W m (n + d + 1))) huv)
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m (n + d + 1))) u)) =
          cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m (n + d + 1))) v) := by
        rintro u _ rfl; rfl
      exact hgen _ _ (by push_cast; ring)
    erw [hMpCycle]
    have hCut := hCutR m (n + d)
    have hCut' : HodgeAtoms.Chow.ChowGroup.chernCap ℂ (H2k m (n + d + 1)).obj
        (n := ((m + n : ℕ) : ℤ) + d)
        (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m (n + d + 1)))
          ((((m + n : ℕ) : ℤ) + d) + 1))) =
        ChowGroup.pushforward (ιR m (n + d))
          (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m (n + d)))
            (((m + n : ℕ) : ℤ) + d))) := by
      have hEq2 : ((m + (n + d) : ℕ) : ℤ) = ((m + n : ℕ) : ℤ) + d := by push_cast; ring
      have hgen : ∀ (k1 k2 : ℤ) (hk : k1 = k2),
          HodgeAtoms.Chow.ChowGroup.chernCap ℂ (H2k m (n + d + 1)).obj (n := k1)
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m (n + d + 1))) (k1 + 1))) =
          ChowGroup.pushforward (ιR m (n + d))
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m (n + d))) k1)) →
          HodgeAtoms.Chow.ChowGroup.chernCap ℂ (H2k m (n + d + 1)).obj (n := k2)
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m (n + d + 1))) (k2 + 1))) =
          ChowGroup.pushforward (ιR m (n + d))
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W m (n + d))) k2)) := by
        rintro k _ rfl h; exact h
      exact hgen _ _ hEq2 hCut
    erw [hCut', ChernOperators.chernCapPow_pushforward ℂ (ιR m (n + d)) (H2k m (n + d + 1)) (H2k m (n + d)) (hιR_H2 m (n + d)) d,
      hEq, pushforward_comp_apply]

end BidegProj
end
end HodgeAtoms
end
