module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.cohomology_koszul
import HodgeAtoms.Nodes.«def».singular_chern_character.api
import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class.api

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms

/-- Evaluating the ordinary bundle's weight-one Euler polynomial at a nonzero two-torus
character gives a central unit after homogeneous localization. -/
theorem seidelBundleEulerUnit_exists (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme) (α b : ℤ) (hχ : α ≠ 0 ∨ b ≠ 0) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    ∃ u : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ))ˣ,
      u.val.val =
        ∑ j ∈ Finset.range (V.rank (genericPoint F.scheme) + 1),
          embedOrdinaryToLocalized (ComplexPoint F.over)
            ((gradedBundleEquivariantEulerClass F {1} (fun _ => V)).coeff (j : ℤ)) *
              ((α : ℂ) • localizedLambda (ComplexPoint F.over) +
                (b : ℂ) • localizedZ (ComplexPoint F.over)) ^ j := by
  let Y : Type := ComplexPoint F.over
  letI : MulAction ℂˣ Y :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  letI : ContinuousSMul ℂˣ Y := trivialTorusAction_continuousSMul (ComplexPoint F.over)
  change ∃ u : (Subring.center (LocalizedBorelLoopCohomology Y ℂ))ˣ,
    u.val.val =
      ∑ j ∈ Finset.range (V.rank (genericPoint F.scheme) + 1),
        embedOrdinaryToLocalized Y
          ((gradedBundleEquivariantEulerClass F {1} (fun _ => V)).coeff (j : ℤ)) *
            ((α : ℂ) • localizedLambda Y + (b : ℂ) • localizedZ Y) ^ j
  have hcommCenter : ∀ x y : Subring.center (LocalizedBorelLoopCohomology Y ℂ), Commute x y :=
    fun x y => Subtype.ext ((Subring.mem_center_iff.mp y.2) x.1)
  -- Step 1: `χ = αλ + bz` as a central unit.
  let t : LocalizedBorelLoopCohomology Y ℂ :=
    (α : ℂ) • localizedLambda Y + (b : ℂ) • localizedZ Y
  let p : MvPolynomial Bool ℂ :=
    MvPolynomial.C (α : ℂ) * MvPolynomial.X true + MvPolynomial.C (b : ℂ) * MvPolynomial.X false
  have hp_hom : p.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X ℂ true).C_mul (α : ℂ)).add
      ((MvPolynomial.isHomogeneous_X ℂ false).C_mul (b : ℂ))
  have hp_ne : p ≠ 0 := by
    intro h0
    rcases hχ with hα | hb
    · have heval := congrArg (MvPolynomial.eval (fun bb : Bool => if bb then (1 : ℂ) else 0)) h0
      simp only [p, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, map_zero] at heval
      simp at heval
      exact hα (by exact_mod_cast heval)
    · have heval := congrArg (MvPolynomial.eval (fun bb : Bool => if bb then (0 : ℂ) else 1)) h0
      simp only [p, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, map_zero] at heval
      simp at heval
      exact hb (by exact_mod_cast heval)
  have hp_mem :
      p ∈ Submonoid.closure {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n} :=
    Submonoid.subset_closure ⟨hp_ne, 1, hp_hom⟩
  have hp_unit :
      IsUnit (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) :=
    IsLocalization.map_units (HomogeneousParameterLocalization ℂ) ⟨p, hp_mem⟩
  let toCenter :
      HomogeneousParameterLocalization ℂ →+* Subring.center (LocalizedBorelLoopCohomology Y ℂ) :=
    (algebraMap (HomogeneousParameterLocalization ℂ)
      (LocalizedBorelLoopCohomology Y ℂ)).codRestrict
      (Subring.center (LocalizedBorelLoopCohomology Y ℂ))
      (fun s => Subring.mem_center_iff.mpr fun x => (Algebra.commutes s x).symm)
  let tC : Subring.center (LocalizedBorelLoopCohomology Y ℂ) :=
    toCenter (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p)
  have htC_unit : IsUnit tC := hp_unit.map toCenter
  have htC_val : (tC : LocalizedBorelLoopCohomology Y ℂ) = t := by
    change algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology Y ℂ)
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) = _
    rw [← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology Y ℂ)]
    simp only [p, map_add, map_mul, ← localizedLambda_def, ← localizedZ_def,
      ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Y ℂ)]
    rw [← Algebra.smul_def, ← Algebra.smul_def]
  -- Step 2: the Chern classes of `V` and the coefficient formula.
  let r : ℕ := V.rank (genericPoint F.scheme)
  let V' : FiniteLocallyFreeSheaf.FixedRank F.over.left r :=
    ⟨V, isConstantRank_rank_genericPoint V⟩
  let c : ∀ i : ℕ, (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (2 * i) :=
    (algebraicBundleSingularChernCharacter F.over r V' ℂ).1
  let chN : ℕ → OrdinaryCohomologyRing Y ℂ :=
    fun i => DirectSum.of (fun n : ℕ => ((TopCat.of Y).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * i) (c i)
  have hch0 : chN 0 = 1 := by
    have heq := algebraicBundleSingularChernCharacter_eq F.over r V'
      (exists_topologicalVectorBundleOnPointsAtlas F.over r V').some ℂ
    have hc0 : c 0 = (singularChernCharacter (ComplexPoint F.over) (Fin r → ℂ)
        (topologicalVectorBundleOnPoints F.over r V'
          (exists_topologicalVectorBundleOnPointsAtlas F.over r V').some).Fiber ℂ).1 0 :=
      congrFun (congrArg Prod.fst heq) 0
    have hf := singularChernCharacter_fst_of_le (ComplexPoint F.over) (Fin r → ℂ)
      (topologicalVectorBundleOnPoints F.over r V'
        (exists_topologicalVectorBundleOnPointsAtlas F.over r V').some).Fiber ℂ
      (0 : Fin (Module.finrank ℂ (Fin r → ℂ) + 1))
    have hs : masterNormalChernClass (ComplexPoint F.over) (Fin r → ℂ)
        (topologicalVectorBundleOnPoints F.over r V'
          (exists_topologicalVectorBundleOnPointsAtlas F.over r V').some).Fiber ℂ 0 = 1 :=
      (masterNormalChernClass_spec (ComplexPoint F.over) (Fin r → ℂ)
        (topologicalVectorBundleOnPoints F.over r V'
          (exists_topologicalVectorBundleOnPointsAtlas F.over r V').some).Fiber ℂ).1
    simp only [Fin.val_zero, pow_zero, one_zsmul] at hf
    show DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * 0) (c 0) = 1
    rw [hc0]
    exact hf.trans hs
  have hcoeff_add : ∀ (x y : LaurentPolynomial (OrdinaryCohomologyRing Y ℂ)) (m : ℤ),
      (x + y).coeff m = x.coeff m + y.coeff m := fun x y m => rfl
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → LaurentPolynomial (OrdinaryCohomologyRing Y ℂ)) (m : ℤ),
      (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
    intro s f m
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hcoeff_add, ih]
  have hEuler : gradedBundleEquivariantEulerClass F {1} (fun _ => V)
      = ∑ i ∈ Finset.range (r + 1),
        LaurentPolynomial.C ((((1 : ℤ) : ℂ) ^ (r - i)) •
          (DirectSum.of (fun n : ℕ => ((TopCat.of Y).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * i) (c i) :
              OrdinaryCohomologyRing Y ℂ)) *
          LaurentPolynomial.T ((r - i : ℕ) : ℤ) :=
    gradedBundleEquivariantEulerClass_singleton_one F V
  have hcoeff : ∀ j : ℕ, j ≤ r →
      ((gradedBundleEquivariantEulerClass F {1} (fun _ => V)).coeff (j : ℤ)) = chN (r - j) := by
    intro j hj
    rw [hEuler, hcoeff_sum]
    rw [Finset.sum_eq_single (r - j)]
    · rw [LaurentPolynomial.coeff_C_mul_T]
      have hjeq : (((r - (r - j) : ℕ)) : ℤ) = (j : ℤ) := by
        rw [Nat.sub_sub_self hj]
      simp [hjeq]
      rfl
    · intro i hi hne
      rw [LaurentPolynomial.coeff_C_mul_T]
      apply if_neg
      have hi' : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      intro h
      apply hne
      have hri : r - i = j := by exact_mod_cast h
      omega
    · intro hcon
      exact absurd (Finset.mem_range.mpr (by omega)) hcon
  -- Step 3: even-degree classes are central after embedding.
  have hEvenCenter : ∀ (d : ℕ)
      (α : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)),
      embedOrdinaryToLocalized Y (DirectSum.of
        (fun n : ℕ => ((TopCat.of Y).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α) ∈
        Subring.center (LocalizedBorelLoopCohomology Y ℂ) := by
    intro d α
    set a : OrdinaryCohomologyRing Y ℂ := DirectSum.of
      (fun n : ℕ => ((TopCat.of Y).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α with ha_def
    have ha_comm : ∀ b : OrdinaryCohomologyRing Y ℂ, b * a = a * b := by
      intro b
      induction b using DirectSum.induction_on with
      | zero => simp
      | add b₁ b₂ hb₁ hb₂ => rw [add_mul, mul_add, hb₁, hb₂]
      | of q β =>
        have hk := singularCohomology_of_mul_of_koszul (TopCat.of Y) ℂ β α
        have hnotodd : ¬ Odd ((2 * d : ℕ) : ℤ) := by
          rw [Int.odd_natCast, Nat.not_odd_iff_even]
          exact even_two_mul d
        rw [ite_eq_right (fun h => hnotodd h.2), one_zsmul] at hk
        exact hk
    rw [Subring.mem_center_iff]
    intro y
    obtain ⟨w, rfl⟩ := (trivialActionLocalizedHom_bijective Y (fun _ _ => rfl)).2 y
    rw [embedOrdinaryToLocalized_spec.1 Y a]
    rw [← map_mul, ← map_mul]
    congr 1
    induction w using TensorProduct.inductionOn with
    | tmul s b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, ha_comm b]
    | add w₁ w₂ hw₁ hw₂ => rw [add_mul, mul_add, hw₁, hw₂]
  -- Step 4: positive-degree classes are nilpotent (vanishing above `2 dim F`).
  have hPosNilp : ∀ (d : ℕ), 0 < d →
      ∀ (α : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d),
      IsNilpotent (DirectSum.of (fun n : ℕ => ((TopCat.of Y).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) d α) := by
    intro d hd α
    refine ⟨2 * TopologicalSpace.dim F.over.left + 1, ?_⟩
    rw [DirectSum.ofPow]
    refine HodgeAtoms.QRR.cohomology_eq_zero F _ ?_ _ (DirectSum.of_mem_summand _ _)
    rw [smul_eq_mul]
    nlinarith [hd]
  -- Step 5: assemble the central element, split off the top term, conclude.
  have hch_center : ∀ k : Fin (r + 1),
      embedOrdinaryToLocalized Y (chN k.1) ∈
        Subring.center (LocalizedBorelLoopCohomology Y ℂ) :=
    fun k => hEvenCenter k.1 (c k.1)
  let chC : Fin (r + 1) → Subring.center (LocalizedBorelLoopCohomology Y ℂ) :=
    fun k => ⟨embedOrdinaryToLocalized Y (chN k.1), hch_center k⟩
  let S_center : Subring.center (LocalizedBorelLoopCohomology Y ℂ) :=
    ∑ k : Fin (r + 1), chC k * tC ^ (r - k.1)
  have hS_val : (S_center : LocalizedBorelLoopCohomology Y ℂ) =
      ∑ j ∈ Finset.range (r + 1),
        embedOrdinaryToLocalized Y
          ((gradedBundleEquivariantEulerClass F {1} (fun _ => V)).coeff (j : ℤ)) * t ^ j := by
    have hA : (S_center : LocalizedBorelLoopCohomology Y ℂ) =
        ∑ k : Fin (r + 1), embedOrdinaryToLocalized Y (chN k.1) * t ^ (r - k.1) := by
      let fC : Subring.center (LocalizedBorelLoopCohomology Y ℂ) →+*
          LocalizedBorelLoopCohomology Y ℂ :=
        (Subring.center (LocalizedBorelLoopCohomology Y ℂ)).subtype
      have hsum_f : ∀ (s : Finset (Fin (r + 1))),
          fC (∑ k ∈ s, chC k * tC ^ (r - k.1)) =
            ∑ k ∈ s, fC (chC k * tC ^ (r - k.1)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact fC.map_zero
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, fC.map_add, ih]
      change fC (∑ k : Fin (r + 1), chC k * tC ^ (r - k.1)) = _
      rw [hsum_f]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fC.map_mul, fC.map_pow]
      exact congrArg (embedOrdinaryToLocalized Y (chN k.1) * · ^ (r - k.1)) htC_val
    have hB : (∑ k : Fin (r + 1), embedOrdinaryToLocalized Y (chN k.1) * t ^ (r - k.1)) =
        ∑ i ∈ Finset.range (r + 1), embedOrdinaryToLocalized Y (chN i) * t ^ (r - i) := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [dif_pos (Finset.mem_range.mp hi)]
    have hC : (∑ j ∈ Finset.range (r + 1),
          embedOrdinaryToLocalized Y
            ((gradedBundleEquivariantEulerClass F {1} (fun _ => V)).coeff (j : ℤ)) * t ^ j) =
        ∑ i ∈ Finset.range (r + 1), embedOrdinaryToLocalized Y (chN i) * t ^ (r - i) := by
      have hrefl := Finset.sum_range_reflect
        (fun i => embedOrdinaryToLocalized Y (chN i) * t ^ (r - i)) (r + 1)
      rw [← hrefl]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      show embedOrdinaryToLocalized Y
            ((gradedBundleEquivariantEulerClass F {1} (fun _ => V)).coeff (j : ℤ)) * t ^ j =
          embedOrdinaryToLocalized Y (chN (r - j)) * t ^ (r - (r - j))
      rw [hcoeff j hjr, Nat.sub_sub_self hjr]
    rw [hA, hB, ← hC]
  have hchC0 : chC 0 = 1 := by
    apply Subtype.ext
    change embedOrdinaryToLocalized Y (chN 0) = 1
    rw [hch0, map_one]
  have hS_split : S_center = tC ^ r +
      ∑ k ∈ Finset.univ.erase (0 : Fin (r + 1)), chC k * tC ^ (r - k.1) := by
    have h := (Finset.add_sum_erase Finset.univ
      (fun k : Fin (r + 1) => chC k * tC ^ (r - k.1))
      (Finset.mem_univ (0 : Fin (r + 1)))).symm
    rw [hchC0, one_mul, Fin.val_zero, Nat.sub_zero] at h
    exact h
  have hTailNilp : IsNilpotent
      (∑ k ∈ Finset.univ.erase (0 : Fin (r + 1)), chC k * tC ^ (r - k.1)) := by
    have hterm : ∀ k ∈ Finset.univ.erase (0 : Fin (r + 1)),
        IsNilpotent (chC k * tC ^ (r - k.1)) := by
      intro k hk
      have hk0 : 0 < k.1 := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h))
      have hnilOrd : IsNilpotent (chN k.1) := hPosNilp (2 * k.1) (by omega) (c k.1)
      have hnilC : IsNilpotent (chC k) := by
        obtain ⟨n, hn⟩ := hnilOrd
        refine ⟨n, Subtype.ext ?_⟩
        change (embedOrdinaryToLocalized Y (chN k.1)) ^ n = 0
        rw [← map_pow, hn, map_zero]
      exact (hcommCenter (chC k) (tC ^ (r - k.1))).isNilpotent_mul_right hnilC
    have hsum : ∀ (s : Finset (Fin (r + 1))),
        (∀ k ∈ s, IsNilpotent (chC k * tC ^ (r - k.1))) →
        IsNilpotent (∑ k ∈ s, chC k * tC ^ (r - k.1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact IsNilpotent.zero
      | insert a s ha ih =>
        intro hsub
        rw [Finset.sum_insert ha]
        exact (hcommCenter _ _).isNilpotent_add
          (hsub a (Finset.mem_insert_self a s))
          (ih fun k hk => hsub k (Finset.mem_insert_of_mem hk))
    exact hsum _ hterm
  have hS_unit : IsUnit S_center := by
    rw [hS_split]
    exact hTailNilp.isUnit_add_left_of_commute (htC_unit.pow r) (hcommCenter _ _)
  obtain ⟨u, hu⟩ := hS_unit
  refine ⟨u, ?_⟩
  exact (congrArg Subtype.val hu).trans hS_val

/-- The Euler class of the actual bundle V tensored with the character (α,b), as a central
unit. The polynomial comes from gradedBundleEquivariantEulerClass, with no section-factor
formula in this construction. -/
@[blueprint "seidel_bundle_euler_unit"]
def seidelBundleEulerUnit (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme) (α b : ℤ) (hχ : α ≠ 0 ∨ b ≠ 0) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ))ˣ :=
  (seidelBundleEulerUnit_exists F V α b hχ).choose

/-- The chosen unit is the Euler polynomial evaluated at αλ+bz. -/
theorem seidelBundleEulerUnit_spec (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme) (α b : ℤ) (hχ : α ≠ 0 ∨ b ≠ 0) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    (seidelBundleEulerUnit F V α b hχ).val.val =
      ∑ j ∈ Finset.range (V.rank (genericPoint F.scheme) + 1),
        embedOrdinaryToLocalized (ComplexPoint F.over)
          ((gradedBundleEquivariantEulerClass F {1} (fun _ => V)).coeff (j : ℤ)) *
            ((α : ℂ) • localizedLambda (ComplexPoint F.over) +
              (b : ℂ) • localizedZ (ComplexPoint F.over)) ^ j := by
  exact (seidelBundleEulerUnit_exists F V α b hχ).choose_spec

end HodgeAtoms
