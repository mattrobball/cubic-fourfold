module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import TauCeti.AlgebraicGeometry.Curves.Basic
import Mathlib.Logic.Equiv.PartialEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group_public.curveEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.BlowupCoefficientRings

/-- The dimension-weighted pushforward of the curve basis cycle of a height-one point is, as an
algebraic cycle, the image cycle of the composite of the chosen curve representative with the
morphism. -/
@[blueprint "proper_cycle_pairing_push_basis_eq_image_cycle"]
theorem properCyclePairing_pushBasis_eq_imageCycle
    {k : Type u} [Field k] {V W : Scheme.{u}} [CompactSpace V]
    (f : V ⟶ W) [IsProper f]
    (x : V) (hx : Order.height x = 1)
    (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] [IsNoetherian C]
    (i : C ⟶ V) [IsClosedImmersion i]
    (hgen : i.base (genericPoint C) = x) :
    AlgebraicCycle.map f (fun x : V => Order.height x) (fun y : W => Order.height y)
        (((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
          (Finsupp.single (⟨x, hx⟩ : {y : V // Order.height y = 1}) 1)).1) =
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle (i ≫ f)).1 := by
  classical
  -- Basis cycle is the single at x.
  have hbasis : ∀ y : V,
      (((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
        (Finsupp.single (⟨x, hx⟩ : {y : V // Order.height y = 1}) 1)).1) y =
      if y = x then (1 : ℤ) else 0 := by
    intro y
    simp only [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence, LinearEquiv.symm_symm]
    erw [LinearEquiv.ofBijective_apply, Finsupp.lsum_single]
    change (Function.locallyFinsuppWithin.single x (1 : ℤ)) y = _
    rw [Function.locallyFinsuppWithin.single_apply]
  -- Left coefficient is residue degree at x if y = f x and heights agree, else 0.
  have hleft : ∀ y : W,
      AlgebraicCycle.map f (fun x : V => Order.height x) (fun y : W => Order.height y)
        (((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
          (Finsupp.single (⟨x, hx⟩ : {y : V // Order.height y = 1}) 1)).1) y =
      if y = f.base x ∧ Order.height x = Order.height (f.base x) then (f.residueDegree x : ℤ) else 0 := by
    intro y
    rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
    rw [finsum_mem_def]
    have hcongr : ∀ v : V,
        (f.base ⁻¹' {y}).indicator (fun v =>
          (((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
            (Finsupp.single (⟨x, hx⟩ : {y' : V // Order.height y' = 1}) 1)).1) v *
          ((AlgebraicCycle.mapCoeff f (fun x : V => Order.height x) (fun y : W => Order.height y) v : ℤ))) v =
        (f.base ⁻¹' {y}).indicator (fun v =>
          if v = x then (AlgebraicCycle.mapCoeff f (fun x : V => Order.height x) (fun y : W => Order.height y) v : ℤ) else 0) v := by
      intro v
      by_cases hv : v = x
      · subst hv
        simp [hbasis]
      · simp [hbasis, hv]
    have hsum : (∑ᶠ v : V, (f.base ⁻¹' {y}).indicator (fun v =>
        (((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm
          (Finsupp.single (⟨x, hx⟩ : {y' : V // Order.height y' = 1}) 1)).1) v *
        ((AlgebraicCycle.mapCoeff f (fun x : V => Order.height x) (fun y : W => Order.height y) v : ℤ))) v) =
      (∑ᶠ v : V, (f.base ⁻¹' {y}).indicator (fun v =>
        if v = x then (AlgebraicCycle.mapCoeff f (fun x : V => Order.height x) (fun y : W => Order.height y) v : ℤ) else 0) v) := finsum_congr hcongr
    rw [hsum]
    have hsingle : (∑ᶠ v : V, (f.base ⁻¹' {y}).indicator (fun v =>
        if v = x then (AlgebraicCycle.mapCoeff f (fun x : V => Order.height x) (fun y : W => Order.height y) v : ℤ) else 0) v) =
      (if f.base x = y then (AlgebraicCycle.mapCoeff f (fun x : V => Order.height x) (fun y : W => Order.height y) x : ℤ) else 0) := by
      have hvan : ∀ v : V, v ≠ x →
          (f.base ⁻¹' {y}).indicator (fun v =>
          if v = x then (AlgebraicCycle.mapCoeff f (fun x : V => Order.height x) (fun y : W => Order.height y) v : ℤ) else 0) v = 0 := by
        intro v hv
        by_cases h : v = x
        · exact absurd h hv
        · simp [h]
      have hcalc := finsum_eq_single (fun v => (f.base ⁻¹' {y}).indicator (fun v =>
        if v = x then (AlgebraicCycle.mapCoeff f (fun x : V => Order.height x) (fun y : W => Order.height y) v : ℤ) else 0) v) x hvan
      rw [hcalc]
      by_cases h : f.base x = y
      · rw [if_pos h]
        have hmem : x ∈ f.base ⁻¹' {y} := by simpa using h
        simp [Set.indicator_of_mem hmem]
      · rw [if_neg h]
        have hnot : x ∉ f.base ⁻¹' {y} := by simpa using h
        simp [Set.indicator_of_notMem hnot]
    rw [hsingle]
    by_cases h : y = f.base x ∧ Order.height x = Order.height (f.base x)
    · have hfy := h.1
      have hh := h.2
      rw [if_pos h]
      have hfy' : f.base x = y := hfy.symm
      rw [if_pos hfy']
      simp [AlgebraicCycle.mapCoeff, hh]
    · rw [if_neg h]
      by_cases hfx : f.base x = y
      · have h2 : f.base x = y := hfx
        have h3 : ¬ Order.height x = Order.height (f.base x) := by
          intro hh
          exact h ⟨hfx.symm, hh⟩
        rw [if_pos hfx]
        simp [AlgebraicCycle.mapCoeff, h3]
      · rw [if_neg hfx]
  have hgen_spec : IsGenericPoint (genericPoint C) (Set.univ : Set C) := genericPoint_spec C
  have hgen_h : Order.height (genericPoint C) = 1 := by
    have h := TauCeti.height_eq_topologicalKrullDim_closure_singleton (genericPoint C)
    rw [(genericPoint_spec C).def, (Homeomorph.Set.univ C).isHomeomorph.topologicalKrullDim_eq,
      Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := k)] at h
    exact_mod_cast h
  have hfund_comp : ∀ t : C, closure {t} ∈ irreducibleComponents C → t = genericPoint C := by
    intro t ht
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at ht
    exact IsGenericPoint.eq (x := t) ht hgen_spec
  -- Fundamental cycle of the integral curve is the single at its generic point.
  have hfund : ∀ t : C,
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.fundamentalCycle C) t =
      if t = genericPoint C then (1 : ℤ) else 0 := by
    intro t
    simp only [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.fundamentalCycle]
    by_cases ht : t = genericPoint C
    · subst ht
      rw [if_pos rfl]
      simp [hgen_spec.def, irreducibleComponents_eq_singleton, hgen_h]
    · rw [if_neg ht]
      have hnc : ¬ closure {t} ∈ irreducibleComponents C := fun h => ht (hfund_comp t h)
      simp [hnc]
  -- Residue degree of the closed immersion at the generic point is 1.
  have hres_i : i.residueDegree (genericPoint C) = 1 :=
    Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks i (genericPoint C)
  have hcomp_pt : (i ≫ f).base (genericPoint C) = f.base x := by
    rw [Scheme.Hom.comp_apply, hgen]
  have hright : ∀ y : W,
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle (i ≫ f)).1 y =
      if y = f.base x ∧ Order.height x = Order.height (f.base x) then (f.residueDegree x : ℤ) else 0 := by
    intro y
    change AlgebraicCycle.map (i ≫ f) (fun t : C => Order.height t) (fun y : W => Order.height y)
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.fundamentalCycle C) y = _
    rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
    rw [finsum_mem_def]
    have hcongr : ∀ t : C,
        ((i ≫ f).base ⁻¹' {y}).indicator (fun t =>
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.fundamentalCycle C) t *
          ((AlgebraicCycle.mapCoeff (i ≫ f) (fun t : C => Order.height t) (fun y : W => Order.height y) t : ℤ))) t =
        ((i ≫ f).base ⁻¹' {y}).indicator (fun t =>
          if t = genericPoint C then (AlgebraicCycle.mapCoeff (i ≫ f) (fun t : C => Order.height t) (fun y : W => Order.height y) t : ℤ) else 0) t := by
      intro t
      by_cases ht : t = genericPoint C
      · subst ht
        simp [hfund]
      · simp [hfund, ht]
    have hsum : (∑ᶠ t : C, ((i ≫ f).base ⁻¹' {y}).indicator (fun t =>
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.fundamentalCycle C) t *
        ((AlgebraicCycle.mapCoeff (i ≫ f) (fun t : C => Order.height t) (fun y : W => Order.height y) t : ℤ))) t) =
      (∑ᶠ t : C, ((i ≫ f).base ⁻¹' {y}).indicator (fun t =>
        if t = genericPoint C then (AlgebraicCycle.mapCoeff (i ≫ f) (fun t : C => Order.height t) (fun y : W => Order.height y) t : ℤ) else 0) t) := finsum_congr hcongr
    rw [hsum]
    have hvan : ∀ t : C, t ≠ genericPoint C →
        ((i ≫ f).base ⁻¹' {y}).indicator (fun t =>
        if t = genericPoint C then (AlgebraicCycle.mapCoeff (i ≫ f) (fun t : C => Order.height t) (fun y : W => Order.height y) t : ℤ) else 0) t = 0 := by
      intro t ht
      by_cases h : t = genericPoint C
      · exact absurd h ht
      · simp [h]
    have hcalc := finsum_eq_single (fun t => ((i ≫ f).base ⁻¹' {y}).indicator (fun t =>
        if t = genericPoint C then (AlgebraicCycle.mapCoeff (i ≫ f) (fun t : C => Order.height t) (fun y : W => Order.height y) t : ℤ) else 0) t) (genericPoint C) hvan
    rw [hcalc]
    by_cases h : (i ≫ f).base (genericPoint C) = y
    · have hmem : genericPoint C ∈ (i ≫ f).base ⁻¹' {y} := by simpa using h
      simp only [Set.indicator_of_mem hmem, if_pos rfl]
      have hfy : f.base x = y := by rw [← hcomp_pt, h]
      have hres : (i ≫ f).residueDegree (genericPoint C) = f.residueDegree x := by
        rw [Scheme.Hom.residueDegree_comp, hgen, hres_i, mul_one]
      by_cases hh : y = f.base x ∧ Order.height x = Order.height (f.base x)
      · have h1 : y = f.base x := hh.1
        have h2 : Order.height x = Order.height (f.base x) := hh.2
        rw [if_pos hh]
        have heq : Order.height (genericPoint C) = Order.height ((i ≫ f).base (genericPoint C)) := by
          rw [hcomp_pt, hgen_h]
          exact hx.symm.trans h2
        simp [AlgebraicCycle.mapCoeff, heq, hres]
      · rw [if_neg hh]
        have h3 : ¬ Order.height x = Order.height (f.base x) := by
          intro hh2
          exact hh ⟨hfy.symm, hh2⟩
        have heq : ¬ Order.height (genericPoint C) = Order.height ((i ≫ f).base (genericPoint C)) := by
          rw [hcomp_pt, hgen_h]
          exact fun hcontra => h3 (hx.trans hcontra)
        have heq2 : ¬ Order.height (genericPoint C) = Order.height (f.base (i.base (genericPoint C))) := by
          rw [hgen, hgen_h]
          exact fun hcontra => h3 (hx.trans hcontra)
        simp [AlgebraicCycle.mapCoeff, heq2]
    · have hnot : genericPoint C ∉ (i ≫ f).base ⁻¹' {y} := by simpa using h
      rw [Set.indicator_of_notMem hnot]
      by_cases hh : y = f.base x ∧ Order.height x = Order.height (f.base x)
      · have h1 : y = f.base x := hh.1
        rw [← hcomp_pt] at h1
        exact absurd h1.symm h
      · rw [if_neg hh]
  ext y
  rw [hleft y, hright y]

end HodgeAtoms.BlowupCoefficientRings
