module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_stability
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_cohomology_stability
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_gysin.stage_comm_exact
public import HodgeAtoms.Nodes.def.iritani.ordinary_cohomology_ring_even_comm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

/-!
# Restriction of Borel cohomology to a finite stage

The degreewise comparison between Borel cohomology and the cohomology of a finite Borel
approximation, together with naturality and multiplicativity.
-/

public section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory

namespace HodgeAtoms

abbrev borelRingFamily (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] : ℕ → Type :=
  fun j => (borelCohomology (ModuleCat.of ℂ ℂ) Z j : Type)

abbrev borelStageFamily (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s : ℕ) : ℕ → Type :=
  fun j => ↥(TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
    (borelApproximation Z s) j)

noncomputable def borelStageComponentLe (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s j : ℕ) (h : s ≤ j) :
    borelRingFamily Z j →ₗ[ℂ] borelStageFamily Z s j :=
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
    (finiteModelInclusion Z s j h) j).hom

noncomputable def borelStageComponentLt (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s j : ℕ) (h : ¬ s ≤ j) :
    borelRingFamily Z j →ₗ[ℂ] borelStageFamily Z s j :=
  let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
  (LinearEquiv.ofBijective
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (finiteModelInclusion Z j s hj) j).hom
    (finiteBorelCohomologyStability Z j s j hj (by omega))).symm.toLinearMap

noncomputable def borelStageComponent (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s j : ℕ) :
    borelRingFamily Z j →ₗ[ℂ] borelStageFamily Z s j :=
  dite (s ≤ j) (borelStageComponentLe Z s j) (borelStageComponentLt Z s j)

noncomputable def borelStageRestriction (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s : ℕ) :
    BorelCohomologyRing Z ℂ →ₗ[ℂ] DirectSum ℕ (borelStageFamily Z s) :=
  DirectSum.toModule ℂ ℕ (DirectSum ℕ (borelStageFamily Z s)) fun j =>
    (DirectSum.lof ℂ ℕ (borelStageFamily Z s) j).comp (borelStageComponent Z s j)

theorem borelStageRestriction_of (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s j : ℕ)
    (a : borelCohomology (ModuleCat.of ℂ ℂ) Z j) :
    borelStageRestriction Z s
        (DirectSum.lof ℂ ℕ (borelRingFamily Z) j a) =
      DirectSum.lof ℂ ℕ (borelStageFamily Z s) j (borelStageComponent Z s j a) := by
  unfold borelStageRestriction
  rw [DirectSum.toModule_lof, LinearMap.comp_apply]

theorem singularCup_naturality_hom {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (α : ↥(TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) Y p))
    (β : ↥(TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) Y q)) :
    (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
        p q (p + q) rfl)
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) f p).hom α)
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) f q).hom β) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) f (p + q)).hom
        ((Y.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          p q (p + q) rfl) α β) := by
  exact TopCat.singularCup_naturality f ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
    (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl α β

theorem borelStageComponent_of_le {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] {s j : ℕ} (h : s ≤ j) :
    borelStageComponent Z s j =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion Z s j h) j).hom := by
  unfold borelStageComponent
  rw [dite_eq_left h]
  rfl

theorem borelStageComponent_of_lt {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] {s j : ℕ} (h : ¬ s ≤ j) :
    borelStageComponent Z s j =
      (LinearEquiv.ofBijective
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (finiteModelInclusion Z j s (Nat.le_of_lt (Nat.lt_of_not_ge h))) j).hom
        (finiteBorelCohomologyStability Z j s j (Nat.le_of_lt (Nat.lt_of_not_ge h))
          (by omega))).symm.toLinearMap := by
  unfold borelStageComponent
  rw [dite_eq_right h]
  rfl

theorem finiteModelInclusion_borelApproximationMap_comp
    {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']
    (f : C(Y, Y')) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) {s j : ℕ} (h : s ≤ j) :
    finiteModelInclusion Y s j h ≫ borelApproximationMap f hf j =
      borelApproximationMap f hf s ≫ finiteModelInclusion Y' s j h := by
  ext x
  exact (finiteModelInclusion_borelApproximationMap_comm f hf h x).symm

theorem borelStageRestriction_naturality
    {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']
    (f : C(Y, Y')) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) (s : ℕ) :
    (borelStageRestriction Y s).comp
        ((borelCohomologyRingPullback (R := ℂ) f hf).toLinearMap) =
      (ordinaryCohomologyPullback ℂ (borelApproximationMap f hf s).hom).toLinearMap.comp
        (borelStageRestriction Y' s) := by
  apply DirectSum.linearMap_ext ℂ
  intro j
  apply LinearMap.ext
  intro a
  change borelStageRestriction Y s
      (borelCohomologyRingPullback (R := ℂ) f hf
        (DirectSum.lof ℂ ℕ (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) Y' k : Type)) j a)) =
    ordinaryCohomologyPullback ℂ (borelApproximationMap f hf s).hom
      (borelStageRestriction Y' s
        (DirectSum.lof ℂ ℕ (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) Y' k : Type)) j a))
  rw [borelCohomologyRingPullback_apply_of (R := ℂ) f hf j a]
  rw [borelStageRestriction_of Y s j, borelStageRestriction_of Y' s j]
  rw [HodgeAtoms.Stack.ordinaryCohomologyPullback_lof]
  congr 1
  by_cases h : s ≤ j
  · rw [borelStageComponent_of_le h, borelStageComponent_of_le h]
    have hcomm := finiteModelInclusion_borelApproximationMap_comp f hf h
    exact (TopCat.singularCohomologyMap_comp_apply (finiteModelInclusion Y s j h)
        (borelApproximationMap f hf j) j a).symm.trans
      ((congrArg (fun φ =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) φ j).hom a) hcomm).trans
        (TopCat.singularCohomologyMap_comp_apply (borelApproximationMap f hf s)
          (finiteModelInclusion Y' s j h) j a))
  · rw [borelStageComponent_of_lt h, borelStageComponent_of_lt h]
    let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
    let eY := LinearEquiv.ofBijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion Y j s hj) j).hom
      (finiteBorelCohomologyStability Y j s j hj (by omega))
    let eY' := LinearEquiv.ofBijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion Y' j s hj) j).hom
      (finiteBorelCohomologyStability Y' j s j hj (by omega))
    apply eY.injective
    change eY (eY.symm ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelApproximationMap f hf j) j).hom a)) =
      eY ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelApproximationMap f hf s) j).hom (eY'.symm a))
    rw [eY.apply_symm_apply]
    have hcomm := finiteModelInclusion_borelApproximationMap_comp f hf hj
    have hRHS : eY ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelApproximationMap f hf s) j).hom (eY'.symm a)) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (borelApproximationMap f hf j) j).hom a := by
      change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Y j s hj) j).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (borelApproximationMap f hf s) j).hom (eY'.symm a)) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (borelApproximationMap f hf j) j).hom a
      refine (TopCat.singularCohomologyMap_comp_apply (finiteModelInclusion Y j s hj)
          (borelApproximationMap f hf s) j (eY'.symm a)).symm.trans ?_
      refine ((congrArg (fun φ => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
        (k := ℂ) (M := ModuleCat.of ℂ ℂ) φ j).hom (eY'.symm a)) hcomm)).trans ?_
      refine (TopCat.singularCohomologyMap_comp_apply (borelApproximationMap f hf j)
          (finiteModelInclusion Y' j s hj) j (eY'.symm a)).trans ?_
      exact congrArg (fun z => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
        (k := ℂ) (M := ModuleCat.of ℂ ℂ) (borelApproximationMap f hf j) j).hom z)
        (eY'.apply_symm_apply a)
    exact hRHS.symm

theorem borelStageComponent_borelCup (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s p q : ℕ) (x : borelCohomology (ModuleCat.of ℂ ℂ) Z p)
    (y : borelCohomology (ModuleCat.of ℂ ℂ) Z q) :
    borelStageComponent Z s (p + q) (borelCup ℂ Z p q x y) =
      ((borelApproximation Z s).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
        (borelStageComponent Z s p x) (borelStageComponent Z s q y) := by
  let H : ℕ → ℕ → Type := fun k n =>
    ↥(TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
      (borelApproximation Z k) n)
  let res : ∀ {a b : ℕ}, a ≤ b → ∀ n, H b n → H a n := fun {a b} hab n z =>
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (finiteModelInclusion Z a b hab) n).hom z
  have hres_comp : ∀ {a b c n : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (z : H c n),
      res hab n (res hbc n z) = res (hab.trans hbc) n z := by
    intro a b c n hab hbc z
    have hcomp := finiteModelInclusion_trans Z hab hbc
    have h1 := TopCat.singularCohomologyMap_comp_apply (finiteModelInclusion Z a b hab)
      (finiteModelInclusion Z b c hbc) n z
    have h2 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion Z a b hab ≫ finiteModelInclusion Z b c hbc) n).hom z =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z a c (hab.trans hbc)) n).hom z := by
      rw [hcomp]
    exact h1.symm.trans h2
  have hres_bij : ∀ {a b n : ℕ} (hab : a ≤ b) (hn : n ≤ 2 * a),
      Function.Bijective (res hab n) := by
    intro a b n hab hn
    exact finiteBorelCohomologyStability Z a b n hab hn
  let xp : H (p + q) p := (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z p (p + q)
    (Nat.le_add_right p q)).symm x
  let yp : H (p + q) q := (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z q (p + q)
    (Nat.le_add_left q p)).symm y
  have hxp : res (Nat.le_add_right p q : p ≤ p + q) p xp = x := by
    have h := borelStabilityEquiv_apply (R := ℂ) (M := ModuleCat.of ℂ ℂ) Z p (p + q)
      (Nat.le_add_right p q) xp
    change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z p (p + q)
        (Nat.le_add_right p q)) p).hom xp = x
    rw [← h]
    exact LinearEquiv.apply_symm_apply _ x
  have hyp : res (Nat.le_add_left q p : q ≤ p + q) q yp = y := by
    have h := borelStabilityEquiv_apply (R := ℂ) (M := ModuleCat.of ℂ ℂ) Z q (p + q)
      (Nat.le_add_left q p) yp
    change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z q (p + q)
        (Nat.le_add_left q p)) q).hom yp = y
    rw [← h]
    exact LinearEquiv.apply_symm_apply _ y
  rw [borelCup_apply]
  change borelStageComponent Z s (p + q)
      (((borelApproximation Z (p + q)).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl) xp yp) = _
  by_cases hsp : s ≤ p
  · have hsq_pq : s ≤ p + q := le_trans hsp (Nat.le_add_right p q)
    rw [borelStageComponent_of_le hsq_pq]
    refine (singularCup_naturality_hom (finiteModelInclusion Z s (p + q) hsq_pq)
      p q xp yp).symm.trans ?_
    have h1 : res hsq_pq p xp = res hsp p x := by
      rw [← hres_comp hsp (Nat.le_add_right p q) xp, hxp]
    by_cases hsq : s ≤ q
    · rw [borelStageComponent_of_le hsp, borelStageComponent_of_le hsq]
      have h2 : res hsq_pq q yp = res hsq q y := by
        rw [← hres_comp hsq (Nat.le_add_left q p) yp, hyp]
      change ((borelApproximation Z s).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
          (res hsq_pq p xp) (res hsq_pq q yp) =
        ((borelApproximation Z s).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
          (res hsp p x) (res hsq q y)
      rw [h1, h2]
    · rw [borelStageComponent_of_le hsp, borelStageComponent_of_lt hsq]
      let hjq : q ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge hsq)
      let eYq := LinearEquiv.ofBijective
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z q s hjq) q).hom
        (finiteBorelCohomologyStability Z q s q hjq (by omega))
      have h2 : res hsq_pq q yp = eYq.symm y := by
        apply eYq.injective
        change res hjq q (res hsq_pq q yp) = res hjq q (eYq.symm y)
        rw [hres_comp hjq hsq_pq yp,
          show hjq.trans hsq_pq = (Nat.le_add_left q p : q ≤ p + q) from
            Subsingleton.elim _ _, hyp]
        change y = (eYq) (eYq.symm y)
        exact (eYq.apply_symm_apply y).symm
      change ((borelApproximation Z s).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
          (res hsq_pq p xp) (res hsq_pq q yp) =
        ((borelApproximation Z s).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
          (res hsp p x) (eYq.symm y)
      rw [h1, h2]
  · by_cases hsq : s ≤ q
    · have hsq_pq : s ≤ p + q := le_trans hsq (Nat.le_add_left q p)
      rw [borelStageComponent_of_le hsq_pq]
      refine (singularCup_naturality_hom (finiteModelInclusion Z s (p + q) hsq_pq)
        p q xp yp).symm.trans ?_
      rw [borelStageComponent_of_lt hsp, borelStageComponent_of_le hsq]
      let hjp : p ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge hsp)
      let eYp := LinearEquiv.ofBijective
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z p s hjp) p).hom
        (finiteBorelCohomologyStability Z p s p hjp (by omega))
      have h1 : res hsq_pq p xp = eYp.symm x := by
        apply eYp.injective
        change res hjp p (res hsq_pq p xp) = res hjp p (eYp.symm x)
        rw [hres_comp hjp hsq_pq xp,
          show hjp.trans hsq_pq = (Nat.le_add_right p q : p ≤ p + q) from
            Subsingleton.elim _ _, hxp]
        change x = (eYp) (eYp.symm x)
        exact (eYp.apply_symm_apply x).symm
      have h2 : res hsq_pq q yp = res hsq q y := by
        rw [← hres_comp hsq (Nat.le_add_left q p) yp, hyp]
      change ((borelApproximation Z s).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
          (res hsq_pq p xp) (res hsq_pq q yp) =
        ((borelApproximation Z s).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
          (eYp.symm x) (res hsq q y)
      rw [h1, h2]
    · let hjp : p ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge hsp)
      let hjq : q ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge hsq)
      let eYp := LinearEquiv.ofBijective
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z p s hjp) p).hom
        (finiteBorelCohomologyStability Z p s p hjp (by omega))
      let eYq := LinearEquiv.ofBijective
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z q s hjq) q).hom
        (finiteBorelCohomologyStability Z q s q hjq (by omega))
      rw [borelStageComponent_of_lt hsp, borelStageComponent_of_lt hsq]
      by_cases hspq : s ≤ p + q
      · rw [borelStageComponent_of_le hspq]
        refine (singularCup_naturality_hom (finiteModelInclusion Z s (p + q) hspq)
          p q xp yp).symm.trans ?_
        have hx_eq : res hspq p xp = eYp.symm x := by
          apply eYp.injective
          change res hjp p (res hspq p xp) = res hjp p (eYp.symm x)
          rw [hres_comp hjp hspq xp,
            show hjp.trans hspq = (Nat.le_add_right p q : p ≤ p + q) from
              Subsingleton.elim _ _, hxp]
          change x = (eYp) (eYp.symm x)
          exact (eYp.apply_symm_apply x).symm
        have hy_eq : res hspq q yp = eYq.symm y := by
          apply eYq.injective
          change res hjq q (res hspq q yp) = res hjq q (eYq.symm y)
          rw [hres_comp hjq hspq yp,
            show hjq.trans hspq = (Nat.le_add_left q p : q ≤ p + q) from
              Subsingleton.elim _ _, hyp]
          change y = (eYq) (eYq.symm y)
          exact (eYq.apply_symm_apply y).symm
        change ((borelApproximation Z s).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
            (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
            (res hspq p xp) (res hspq q yp) =
          ((borelApproximation Z s).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
            (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
            (eYp.symm x) (eYq.symm y)
        rw [hx_eq, hy_eq]
      · let hpq_s : p + q ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge hspq)
        let eR := LinearEquiv.ofBijective
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z (p + q) s hpq_s) (p + q)).hom
          (finiteBorelCohomologyStability Z (p + q) s (p + q) hpq_s (by omega))
        rw [borelStageComponent_of_lt hspq]
        apply eR.injective
        refine (eR.apply_symm_apply _).trans ?_
        change ((borelApproximation Z (p + q)).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
            (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl) xp yp =
          res hpq_s (p + q)
            (((borelApproximation Z s).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
              (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl)
              (eYp.symm x) (eYq.symm y))
        have hnat := singularCup_naturality_hom (finiteModelInclusion Z (p + q) s hpq_s)
          p q (eYp.symm x) (eYq.symm y)
        have hx_eq : res hpq_s p (eYp.symm x) = xp := by
          let eP := LinearEquiv.ofBijective
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z p (p + q)
                (Nat.le_add_right p q)) p).hom
            (finiteBorelCohomologyStability Z p (p + q) p (Nat.le_add_right p q)
              (by omega))
          apply eP.injective
          change res (Nat.le_add_right p q) p (res hpq_s p (eYp.symm x)) =
            res (Nat.le_add_right p q) p xp
          rw [hres_comp (Nat.le_add_right p q) hpq_s (eYp.symm x),
            show (Nat.le_add_right p q).trans hpq_s = hjp from Subsingleton.elim _ _]
          have hR2 : res hjp p (eYp.symm x) = x := by
            change (eYp) (eYp.symm x) = x
            exact eYp.apply_symm_apply x
          rw [hR2, hxp]
        have hy_eq : res hpq_s q (eYq.symm y) = yp := by
          let eQ := LinearEquiv.ofBijective
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z q (p + q)
                (Nat.le_add_left q p)) q).hom
            (finiteBorelCohomologyStability Z q (p + q) q (Nat.le_add_left q p)
              (by omega))
          apply eQ.injective
          change res (Nat.le_add_left q p) q (res hpq_s q (eYq.symm y)) =
            res (Nat.le_add_left q p) q yp
          rw [hres_comp (Nat.le_add_left q p) hpq_s (eYq.symm y),
            show (Nat.le_add_left q p).trans hpq_s = hjq from Subsingleton.elim _ _]
          have hR2 : res hjq q (eYq.symm y) = y := by
            change (eYq) (eYq.symm y) = y
            exact eYq.apply_symm_apply y
          rw [hR2, hyp]
        rw [← hx_eq, ← hy_eq]
        exact hnat

theorem borelStageRestriction_mul (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s : ℕ) (a b : BorelCohomologyRing Z ℂ) :
    borelStageRestriction Z s (a * b) =
      borelStageRestriction Z s a * borelStageRestriction Z s b := by
  induction a using DirectSum.induction_on with
  | zero =>
    simp
  | add a₁ a₂ h₁ h₂ =>
    rw [add_mul, map_add, map_add, h₁, h₂, add_mul]
  | of p x =>
    induction b using DirectSum.induction_on with
    | zero =>
      simp
    | add b₁ b₂ h₁ h₂ =>
      rw [mul_add, map_add, map_add, h₁, h₂, mul_add]
    | of q y =>
      change borelStageRestriction Z s
          (DirectSum.of (borelRingFamily Z) p x * DirectSum.of (borelRingFamily Z) q y) =
        borelStageRestriction Z s (DirectSum.of (borelRingFamily Z) p x) *
          borelStageRestriction Z s (DirectSum.of (borelRingFamily Z) q y)
      rw [DirectSum.of_mul_of]
      rw [borelCohomologyGRing_mul]
      rw [← DirectSum.lof_eq_of ℂ ℕ (borelRingFamily Z) (p + q)
          (borelCup ℂ Z p q x y),
        ← DirectSum.lof_eq_of ℂ ℕ (borelRingFamily Z) p x,
        ← DirectSum.lof_eq_of ℂ ℕ (borelRingFamily Z) q y]
      rw [borelStageRestriction_of Z s (p + q) (borelCup ℂ Z p q x y),
        borelStageRestriction_of Z s p x, borelStageRestriction_of Z s q y]
      change DirectSum.of (borelStageFamily Z s) (p + q)
          (borelStageComponent Z s (p + q) (borelCup ℂ Z p q x y)) =
        DirectSum.of (borelStageFamily Z s) p (borelStageComponent Z s p x) *
          DirectSum.of (borelStageFamily Z s) q (borelStageComponent Z s q y)
      rw [borelStageComponent_borelCup]
      exact (ordinaryCohomologyRing_of_mul_of (borelApproximation Z s)
        (rfl : p + q = p + q)
        (borelStageComponent Z s p x) (borelStageComponent Z s q y)).symm

end HodgeAtoms
