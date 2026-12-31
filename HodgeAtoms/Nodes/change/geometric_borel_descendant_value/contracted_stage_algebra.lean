module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.def.iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring.degree_two_central

public noncomputable section

open CategoryTheory AlgebraicTopology.Singular MonoidalCategory
open scoped DirectSum

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-- The external cup product is the ordered product of the pullbacks of its entries. -/
theorem externalCupProduct_eq_list_prod (K : Type) [CommRing K] {X Z : TopCat.{0}} (n : ℕ)
    (f : Fin n → (Z ⟶ X)) (v : Fin n → OrdinaryCohomologyRing X K) :
    externalCupProduct K n f v =
      (List.ofFn fun i => ordinaryCohomologyPullback K (f i).hom (v i)).prod := by
  rw [externalCupProduct_eq_def]
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
  rfl

/-- A cohomology ring element supported in even degree commutes with every element. -/
theorem commute_of_supported_even {F : Type} [TopologicalSpace F] {q : ℕ} (hq : Even q)
    (c : OrdinaryCohomologyRing F ℂ)
    (hc : ∀ r, r ≠ q → c r = 0) (x : OrdinaryCohomologyRing F ℂ) :
    Commute c x := by
  have hc' : c = DirectSum.of (fun d : ℕ => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) d : Type)) q (c q) := by
    apply DirectSum.ext
    intro r
    by_cases h : r = q
    · subst h; simp
    · rw [hc r h, DirectSum.of_eq_of_ne (β := fun d : ℕ => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)) q r (c q) h]
  rw [hc']
  exact (ordinaryCohomologyRing_commute_of_even F hq (c q) x).symm

/-- Moving a factor that commutes with every earlier entry of a list to the front. -/
theorem list_prod_set_mul_eq_mul_set {R : Type} [Semiring R] (l : List R) (j : ℕ)
    (hj : j < l.length) (u y : R) (hcomm : ∀ a ∈ l, Commute u a) :
    (l.set j (u * y)).prod = u * (l.set j y).prod := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero =>
      simp only [List.set, List.prod_cons]
      rw [← mul_assoc]
    | succ j =>
      simp only [List.set, List.prod_cons]
      have hj' : j < l.length := by simpa using hj
      have hcomm' : ∀ b ∈ l, Commute u b := fun b hb => hcomm b (by simp [hb])
      rw [ih j hj' hcomm', ← mul_assoc, (hcomm a (by simp)).symm.eq, mul_assoc]

/-- The stage restriction as written in the descendant coefficient, with explicit maps. -/
noncomputable def atStageMap (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s : ℕ) :
    BorelCohomologyRing Z ℂ →ₗ[ℂ] DirectSum ℕ (borelStageFamily Z s) :=
  DirectSum.toModule ℂ ℕ (DirectSum ℕ (borelStageFamily Z s)) fun j =>
    (DirectSum.lof ℂ ℕ (borelStageFamily Z s) j).comp
      (if h : s ≤ j then
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (finiteModelInclusion Z s j h) j).hom
      else
        let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
        (LinearEquiv.ofBijective
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (finiteModelInclusion Z j s hj) j).hom
          (finiteBorelCohomologyStability Z j s j hj (by omega))).symm.toLinearMap)

/-- The stage restriction used in the descendant coefficient is `borelStageRestriction`. -/
theorem atStageMap_eq_borelStageRestriction (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s : ℕ) :
    atStageMap Z s = borelStageRestriction Z s := by
  apply DirectSum.linearMap_ext
  intro j
  apply LinearMap.ext
  intro a
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  unfold atStageMap
  rw [DirectSum.toModule_lof]
  rw [borelStageRestriction_of Z s j a]
  apply congrArg (fun x => DirectSum.lof ℂ ℕ (borelStageFamily Z s) j x)
  by_cases h : s ≤ j
  · rw [dite_eq_left h]
    exact congrArg (fun f => f a) (borelStageComponent_of_le h).symm
  · rw [dite_eq_right h]
    exact congrArg (fun f => f a) (borelStageComponent_of_lt h).symm

/-- The inline stage map in the descendant coefficient is `atStageMap`. -/
theorem atStage_eq_atStageMap (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s : ℕ) :
    (DirectSum.toModule ℂ ℕ (DirectSum ℕ (borelStageFamily Z s)) fun j =>
        (DirectSum.lof ℂ ℕ (borelStageFamily Z s) j).comp
          (if h : s ≤ j then
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion Z s j h).op).hom
          else
            let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
            (LinearEquiv.ofBijective
              ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
                (finiteModelInclusion Z j s hj).op).hom
              (finiteBorelCohomologyStability Z j s j hj (by omega))).symm.toLinearMap)) =
      atStageMap Z s := by
  rfl

/-- A Borel cohomology class supported in one degree has the same single-degree form. -/
theorem borelRing_supported_eq {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (a : BorelCohomologyRing Z ℂ) (q : ℕ)
    (ha : ∀ r, r ≠ q → a r = 0) :
    a = DirectSum.of (borelRingFamily Z) q (a q) := by
  apply DirectSum.ext
  intro r
  by_cases h : r = q
  · subst h; simp
  · rw [ha r h, DirectSum.of_eq_of_ne (β := borelRingFamily Z) q r (a q) h]

/-- The stage restriction preserves single-degree support. -/
theorem borelStageRestriction_supported {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s : ℕ) (a : BorelCohomologyRing Z ℂ) (q : ℕ)
    (ha : ∀ r, r ≠ q → a r = 0) :
    ∀ r, r ≠ q → borelStageRestriction Z s a r = 0 := by
  intro r hr
  rw [borelRing_supported_eq a q ha]
  rw [← DirectSum.lof_eq_of ℂ ℕ (borelRingFamily Z) q (a q)]
  rw [borelStageRestriction_of Z s q (a q)]
  change (DirectSum.of (borelStageFamily Z s) q (borelStageComponent Z s q (a q))) r = 0
  rw [DirectSum.of_eq_of_ne (β := borelStageFamily Z s) q r _ hr]

/-- Pullback preserves single-degree support. -/
theorem ordinaryCohomologyPullback_supported {X Z : TopCat.{0}} (f : X ⟶ Z)
    (x : OrdinaryCohomologyRing Z ℂ) (q : ℕ)
    (hx : ∀ r, r ≠ q → x r = 0) :
    ∀ r, r ≠ q → (ordinaryCohomologyPullback ℂ f.hom x) r = 0 := by
  intro r hr
  rw [HodgeAtoms.Stack.ordinaryCohomologyPullback_apply]
  rw [hx r hr]
  exact map_zero _

/-- A class supported in degree two commutes with every class in a Borel ring. -/
theorem borelCohomologyRing_commute_of_supported_two (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (c : BorelCohomologyRing Z ℂ)
    (hc : ∀ r, r ≠ 2 → c r = 0) (x : BorelCohomologyRing Z ℂ) : Commute c x :=
  borelCohomologyRing_degree_two_central Z ℂ c x hc

/-- Updating one entry of a `List.ofFn` is setting the corresponding list position. -/
theorem list_ofFn_update_eq_set {α : Type*} {n : ℕ} (L : Fin n → α) (i : Fin n) (v : α) :
    List.ofFn (Function.update L i v) = (List.ofFn L).set i.val v := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    rw [List.getElem_ofFn]
    rw [List.getElem_set]
    have hkn : k < n := by simpa using hk
    by_cases h : (⟨k, hkn⟩ : Fin n) = i
    · subst h
      simp [Function.update]
    · have hk' : k ≠ i.val := fun hh => h (Fin.ext hh)
      have hright : ¬ i.val = k := fun hh => hk' hh.symm
      simp [Function.update, h, hright, Fin.ext_iff]

/-- Setting a list position to its existing value leaves the product unchanged. -/
theorem list_prod_set_self {R : Type} [Monoid R] (l : List R) (j : ℕ) (hj : j < l.length) :
    (l.set j (l[j]'hj)).prod = l.prod := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.set, List.getElem_cons_succ, List.prod_cons]
      have hj' : j < l.length := by simpa using hj
      rw [ih j hj']

/-- Setting a list position to an equal value leaves the product unchanged. -/
theorem list_prod_set_of_eq {R : Type} [Monoid R] (l : List R) (j : ℕ) (hj : j < l.length)
    (y : R) (hy : y = l[j]'hj) : (l.set j y).prod = l.prod := by
  subst hy
  exact list_prod_set_self l j hj

/-- In a ring where `u` commutes with every entry, replacing two different entries of a list
by `u * x` at one and `y` at the other gives the same product as `x` at the first and `u * y`
at the second. -/
theorem list_prod_move_even_factor {R : Type} [Semiring R] {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (L : Fin n → R) (u : R) (hcomm : ∀ k, Commute u (L k)) :
    (List.ofFn fun k => if k = i then u * L i else if k = j then L j else L k).prod =
      (List.ofFn fun k => if k = i then L i else if k = j then u * L j else L k).prod := by
  have hleft_fun :
      (fun k => if k = i then u * L i else if k = j then L j else L k) =
        Function.update L i (u * L i) := by
    funext k
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [Function.update, hki]
      · simp [Function.update, hki, hkj]
  have hright_fun :
      (fun k => if k = i then L i else if k = j then u * L j else L k) =
        Function.update L j (u * L j) := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · by_cases hki : k = i
      · subst hki; simp [Function.update, hkj]
      · simp [Function.update, hkj, hki]
  rw [hleft_fun, hright_fun, list_ofFn_update_eq_set, list_ofFn_update_eq_set]
  let l := List.ofFn L
  have hli : i.val < l.length := by simp [l]
  have hlj : j.val < l.length := by simp [l]
  have hcomm_l : ∀ a ∈ l, Commute u a := by
    intro a ha
    rw [List.mem_ofFn] at ha
    obtain ⟨k, rfl⟩ := ha
    exact hcomm k
  rw [list_prod_set_mul_eq_mul_set l i.val hli u (L i) hcomm_l,
    list_prod_set_mul_eq_mul_set l j.val hlj u (L j) hcomm_l]
  have hgeti : L i = l[i.val]'hli := by simp [l]
  have hgetj : L j = l[j.val]'hlj := by simp [l]
  rw [list_prod_set_of_eq l i.val hli (L i) hgeti,
    list_prod_set_of_eq l j.val hlj (L j) hgetj]

/-- Pullback of a stage restriction along a map is supported in the same single degree. -/
theorem stagePullback_supported {X : Type} [TopologicalSpace X]
    {Z' : Type} [TopologicalSpace Z'] [MulAction ℂˣ Z'] [ContinuousSMul ℂˣ Z']
    (s : ℕ) (k : TopCat.of X ⟶ TopCat.of (borelApproximation Z' s))
    (a : BorelCohomologyRing Z' ℂ) (q : ℕ)
    (ha : ∀ r, r ≠ q → a r = 0) :
    ∀ r, r ≠ q → (ordinaryCohomologyPullback ℂ k.hom
      (borelStageRestriction Z' s a)) r = 0 :=
  ordinaryCohomologyPullback_supported k (borelStageRestriction Z' s a) q
    (borelStageRestriction_supported s a q ha)

/-- Sliding a degree-two pulled-back class between two marked insertions after restricting to
a finite Borel stage and pulling back along maps to the evaluation product. -/
theorem externalCupProduct_borelStage_slide
    {Y B : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    (f : C(Y, B)) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (n s : ℕ) (u : BorelCohomologyRing B ℂ) (hu : ∀ q, q ≠ 2 → u q = 0)
    (ins : Fin n → BorelCohomologyRing Y ℂ) (x y : BorelCohomologyRing Y ℂ)
    (i j : Fin n) (hij : i ≠ j)
    {P P' : TopCat.{0}} (k : P' ⟶ P)
    (pr : Fin n → (P ⟶ borelApproximation Y s))
    (hij_map : (k ≫ pr i) ≫ borelApproximationMap f hf s =
      (k ≫ pr j) ≫ borelApproximationMap f hf s) :
    ordinaryCohomologyPullback ℂ k.hom
      (externalCupProduct ℂ n pr
        (fun r => borelStageRestriction Y s
          ((Function.update (Function.update ins i
            (borelCohomologyRingPullback (R := ℂ) f hf u * x)) j y) r))) =
    ordinaryCohomologyPullback ℂ k.hom
      (externalCupProduct ℂ n pr
        (fun r => borelStageRestriction Y s
          ((Function.update (Function.update ins i x) j
            (borelCohomologyRingPullback (R := ℂ) f hf u * y)) r))) := by
  let γ : Fin n → BorelCohomologyRing Y ℂ :=
    Function.update (Function.update ins i (borelCohomologyRingPullback (R := ℂ) f hf u * x)) j y
  let γ' : Fin n → BorelCohomologyRing Y ℂ :=
    Function.update (Function.update ins i x) j (borelCohomologyRingPullback (R := ℂ) f hf u * y)
  let fs := borelApproximationMap f hf s
  let V : OrdinaryCohomologyRing (borelApproximation B s) ℂ :=
    borelStageRestriction B s u
  let U : OrdinaryCohomologyRing P' ℂ :=
    ordinaryCohomologyPullback ℂ ((k ≫ pr i) ≫ fs).hom V
  have hV_supp : ∀ q, q ≠ 2 → V q = 0 :=
    borelStageRestriction_supported s u 2 hu
  have hfsV_supp : ∀ q, q ≠ 2 → (ordinaryCohomologyPullback ℂ fs.hom V) q = 0 :=
    stagePullback_supported s fs u 2 hu
  have hU_supp : ∀ q, q ≠ 2 → U q = 0 :=
    ordinaryCohomologyPullback_supported ((k ≫ pr i) ≫ fs) V 2 hV_supp
  have hU_comm : ∀ z : OrdinaryCohomologyRing P' ℂ, Commute U z := fun z =>
    commute_of_supported_even (by decide : Even 2) U hU_supp z
  -- identify the pulled-back stage class with `V`
  have hnat :
      borelStageRestriction Y s (borelCohomologyRingPullback (R := ℂ) f hf u) =
        ordinaryCohomologyPullback ℂ fs.hom (borelStageRestriction B s u) := by
    have h := congrArg (fun L : BorelCohomologyRing B ℂ →ₗ[ℂ]
      OrdinaryCohomologyRing (borelApproximation Y s) ℂ => L u)
      (borelStageRestriction_naturality f hf s)
    exact h
  -- pullback of the marked-class factor at `i` and `j`
  have hclass_i :
      ordinaryCohomologyPullback ℂ ((k ≫ pr i) ≫ fs).hom V =
        ordinaryCohomologyPullback ℂ (k ≫ pr i).hom
          (borelStageRestriction Y s (borelCohomologyRingPullback (R := ℂ) f hf u)) := by
    rw [hnat]
    exact ordinaryCohomologyPullback_comp_stage (k ≫ pr i) fs V
  have hclass_j :
      ordinaryCohomologyPullback ℂ ((k ≫ pr j) ≫ fs).hom V =
        ordinaryCohomologyPullback ℂ (k ≫ pr j).hom
          (borelStageRestriction Y s (borelCohomologyRingPullback (R := ℂ) f hf u)) := by
    rw [hnat]
    exact ordinaryCohomologyPullback_comp_stage (k ≫ pr j) fs V

  -- rewrite via externalCupProduct as a list product on `P'`
  rw [← externalCupProduct_precomp ℂ k n pr _, ← externalCupProduct_precomp ℂ k n pr _]
  change (List.ofFn fun r =>
      ordinaryCohomologyPullback ℂ (k ≫ pr r).hom
        (borelStageRestriction Y s (γ r))).prod =
    (List.ofFn fun r =>
      ordinaryCohomologyPullback ℂ (k ≫ pr r).hom
        (borelStageRestriction Y s (γ' r))).prod

  let L : Fin n → OrdinaryCohomologyRing P' ℂ := fun r =>
    ordinaryCohomologyPullback ℂ (k ≫ pr r).hom
      (borelStageRestriction Y s
        (Function.update (Function.update ins i x) j y r))
  have hLi : L i = ordinaryCohomologyPullback ℂ (k ≫ pr i).hom
      (borelStageRestriction Y s x) := by
    dsimp only [L]
    have hupd : Function.update (Function.update ins i x) j y i = x := by
      rw [Function.update_of_ne hij, Function.update_self]
    rw [hupd]
  have hLj : L j = ordinaryCohomologyPullback ℂ (k ≫ pr j).hom
      (borelStageRestriction Y s y) := by
    dsimp only [L]
    have hupd : Function.update (Function.update ins i x) j y j = y := by
      rw [Function.update_self]
    rw [hupd]
  have hleft_apply : ∀ r,
      ordinaryCohomologyPullback ℂ (k ≫ pr r).hom
        (borelStageRestriction Y s (γ r)) =
      if r = i then U * L i else if r = j then L j else L r := by
    intro r
    by_cases hri : r = i
    · subst r
      simp only [γ, Function.update_of_ne hij, Function.update_self, ↓reduceIte]
      rw [borelStageRestriction_mul, map_mul]
      have hU_eq : ordinaryCohomologyPullback ℂ (k ≫ pr i).hom
          (borelStageRestriction Y s (borelCohomologyRingPullback (R := ℂ) f hf u)) = U := by
        rw [hnat, ← ordinaryCohomologyPullback_comp_stage (k ≫ pr i) fs V]
      rw [hU_eq, hLi]
    · by_cases hrj : r = j
      · subst r
        simp only [γ, Function.update_of_ne hri, Function.update_self, ↓reduceIte, hij.symm]
        exact hLj.symm
      · have hrj' : r ≠ j := hrj
        simp only [γ, Function.update_of_ne hrj', Function.update_of_ne hri, ↓reduceIte]
        rw [if_neg hri, if_neg hrj]
        simp only [L, Function.update_of_ne hrj', Function.update_of_ne hri]
  have hright_apply : ∀ r,
      ordinaryCohomologyPullback ℂ (k ≫ pr r).hom
        (borelStageRestriction Y s (γ' r)) =
      if r = i then L i else if r = j then U * L j else L r := by
    intro r
    by_cases hri : r = i
    · subst r
      simp only [γ', Function.update_of_ne hij, Function.update_self, ↓reduceIte]
      exact hLi.symm
    · by_cases hrj : r = j
      · subst r
        simp only [γ', Function.update_self, ↓reduceIte, hri]
        rw [borelStageRestriction_mul, map_mul]
        have hU_eq_j :
            ordinaryCohomologyPullback ℂ (k ≫ pr j).hom
              (borelStageRestriction Y s (borelCohomologyRingPullback (R := ℂ) f hf u)) = U := by
          rw [hnat, ← ordinaryCohomologyPullback_comp_stage (k ≫ pr j) fs V]
          have hmap : (k ≫ pr i) ≫ fs = (k ≫ pr j) ≫ fs := hij_map
          dsimp only [U]
          rw [hmap]
        rw [hU_eq_j, hLj]
      · have hrj' : r ≠ j := hrj
        simp only [γ', Function.update_of_ne hrj', Function.update_of_ne hri, ↓reduceIte]
        rw [if_neg hri, if_neg hrj]
        simp only [L, Function.update_of_ne hrj', Function.update_of_ne hri]
  rw [List.ofFn_inj.mpr (funext hleft_apply), List.ofFn_inj.mpr (funext hright_apply)]
  exact list_prod_move_even_factor i j hij L U (fun r => hU_comm (L r))

end HodgeAtoms
