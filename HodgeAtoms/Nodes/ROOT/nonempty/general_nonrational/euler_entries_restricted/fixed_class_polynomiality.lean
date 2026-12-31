module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting
public import Mathlib.RingTheory.MvPowerSeries.Basic
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.Submodule.Order
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Topology.Order.Separable
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Separation.Sigma

@[expose] public section

namespace HodgeAtoms

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- An external cup product of homogeneous classes is concentrated in the sum of their degrees. -/
theorem externalCupProduct_component_eq_zero (k : Type) [CommRing k] {X Z : TopCat.{0}} (n : ℕ) (f : Fin n → (Z ⟶ X))
    (e : Fin n → ℕ)
    (a : ∀ i, ↥(X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (e i)))
    (r : ℕ) (hr : r ≠ ∑ i, e i) :
    DirectSum.component k ℕ
      (fun r => ↥(Z.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r)) r
      (externalCupProduct k n f (fun i => DirectSum.of _ (e i) (a i))) = 0 := by
  have hpull : ∀ i, (ordinaryCohomologyPullback k (f i).hom).toLinearMap
      (DirectSum.of _ (e i) (a i)) =
        DirectSum.of (fun r => ↥(Z.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r))
          (e i) ((TopCat.singularCohomologyMap (f i) (e i)).hom (a i)) := by
    intro i
    rw [ordinaryCohomologyPullback_toLinearMap]
    exact DirectSum.lmap_lof _ _ _
  simp only [externalCupProduct, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply]
  simp only [hpull]
  rw [DirectSum.list_prod_ofFn_of_eq_dProd]
  have hI : (List.finRange n).dProdIndex e = ∑ i, e i := by
    rw [List.dProdIndex_eq_map_sum, Fin.sum_univ_def]
  refine DirectSum.of_eq_of_ne _ _ _ ?_
  rw [hI]
  exact hr

/-- A primary correlator vanishes when no choice of homogeneous components has the degree
required by the virtual dimension `c + n - 3`, with `c = dim Y + c₁(T_Y) · β`. -/
theorem primaryCorrelator_eq_zero_of_degree (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    ∃ c : ℤ, ∀ (n : ℕ) (x : Fin n → ⨁ r : ℕ,
        ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)),
      (∀ e ∈ Fintype.piFinset (fun i => (x i).support),
        ((∑ i, e i : ℕ) : ℤ) ≠ 2 * (c + n - 3)) →
      primaryCorrelator Y n β x = 0 := by
  classical
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  let _ : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  refine ⟨(hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β, fun n x hx => ?_⟩
  have hom : ∀ (e : Fin n → ℕ)
      (a : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (e i))),
      ((∑ i, e i : ℕ) : ℤ) ≠
        2 * ((hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β + n - 3) →
      primaryCorrelator Y n β (fun i => DirectSum.of _ (e i) (a i)) = 0 := by
    intro e a he
    unfold primaryCorrelator
    dsimp only
    split
    · rfl
    · rename_i d hD
      have hne : 2 * d ≠ ∑ i, e i := by
        intro h
        apply he
        rw [hD, ← h]
        change ((2 * d : ℕ) : ℤ) = 2 * (d : ℤ)
        omega
      erw [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        externalCupProduct_component_eq_zero ℂ n _ e a (2 * d) hne, map_zero]
  have hx' : x = fun i => ∑ r ∈ (x i).support, DirectSum.of _ r (x i r) :=
    funext fun i => (DirectSum.sum_support_of (x i)).symm
  rw [hx', MultilinearMap.map_sum_finset]
  exact Finset.sum_eq_zero fun e he => hom e _ (hx e (by simpa using he))

/-- A primary correlator with at least four markings vanishes if any insertion is the unit. -/
theorem primaryCorrelator_eq_zero_of_unit (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (hn : 4 ≤ n)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (x : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (p : Fin n)
    (hp : x p = DirectSum.of _ 0
      (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Y.over)))) :
    primaryCorrelator Y n β x = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h3 : 3 ≤ k := by omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hzero⟩ :=
    HodgeAtoms.Stack.unitForgetting Y k β (Or.inr h3)
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 p
  have hσ0 : σ 0 = p := Equiv.swap_apply_left 0 p
  obtain ⟨-, -, hsym⟩ := marking_symmetry Y (k + 1) β σ
  have hS := hsym (fun i => x (σ i))
  have hxx : (fun i => x (σ (σ i))) = x := funext fun i => by simp [σ]
  simp only [hxx] at hS
  rw [hS]
  refine Finset.sum_eq_zero fun d hd => mul_eq_zero_of_right _ ?_
  have hd0 : d 0 = 0 := by
    have hmem := Fintype.mem_piFinset.1 hd 0
    simp only [hσ0, hp] at hmem
    by_contra hne
    exact (DFinsupp.mem_support_iff.1 hmem) (DirectSum.of_eq_of_ne _ _ _ hne)
  have hy0 : (DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (d 0) (x (σ 0) (d 0))) = 1 := by
    rw [hd0, hσ0, hp, DirectSum.of_eq_same, DirectSum.one_def]
    refine congrArg (DirectSum.of _ 0) ?_
    rw [TopCat.singularCohomologyZeroOne_def]
    rfl
  have hy : (fun i => DirectSum.of (fun r : ℕ =>
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (d i) (x (σ i) (d i))) =
      Fin.cases 1 (fun i : Fin k => DirectSum.of _ (d i.succ) (x (σ i.succ) (d i.succ))) := by
    funext i
    refine Fin.cases ?_ (fun j => rfl) i
    simpa using hy0
  rw [hy]
  exact hzero _

/- For fixed external insertions, the coefficient of a fixed numerical class in
   the restricted bulk correlator has finite support in its bulk multi-index. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_entries_restricted.fixed_class_polynomiality"]
theorem fixedClassPolynomiality
    (Y : SmoothProjectiveComplexVariety) (s m : ℕ) (hms : m ≤ s)
    (φ : Fin (s + 1) → ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Y.over))))
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (α β γ : ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (δ : effectiveNumericalCurveClasses Y.structureMap) :
    let I := Option {i : Fin (s + 1) // m < i.val}
    let p : MvPowerSeries I ℂ := fun ex =>
      restrictedProductCoefficient Y s m φ δ α β γ ex
    ∃ S : Finset (I →₀ ℕ), ∀ ex, ex ∉ S → p ex = 0 := by
  intro I p
  choose c hc using fun b => primaryCorrelator_eq_zero_of_degree Y b
  let F := (representedStableMapHomologyClasses_finite Y δ).toFinset
  let B : ℕ := F.sup fun b => (c b).toNat
  refine ⟨(Finsupp.finite_of_degree_le (σ := I) B).toFinset, fun ex hex => ?_⟩
  have hB : B < ex.degree := by
    simpa using hex
  have key : ∀ L : List (⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)),
      L.length = ex.degree →
      (∀ y ∈ L, y = DirectSum.of _ 0
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Y.over))) ∨
        ∃ i : Fin (s + 1), m < i.val ∧ y = φ i) →
      numericalPrimaryCorrelator Y (3 + L.length) δ (Fin.append ![α, β, γ] L.get) = 0 := by
    intro L hlen hL
    unfold numericalPrimaryCorrelator
    rw [_root_.sum_apply]
    refine Finset.sum_eq_zero fun b hb => ?_
    by_cases hu : (DirectSum.of _ 0
        (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Y.over))) :
        ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) ∈ L
    · obtain ⟨j, hj⟩ := List.get_of_mem hu
      refine primaryCorrelator_eq_zero_of_unit Y _
        (by have := List.length_pos_of_mem hu; omega) b _ (Fin.natAdd 3 j) ?_
      rw [Fin.append_right]
      exact hj
    · refine hc b _ _ fun e he => ?_
      have hle : ∀ j : Fin L.length, 4 ≤ e (Fin.natAdd 3 j) := by
        intro j
        have hmem := Fintype.mem_piFinset.1 he (Fin.natAdd 3 j)
        rw [Fin.append_right] at hmem
        rcases hL _ (L.get_mem j) with h | ⟨i, hi, h⟩
        · exact absurd (h ▸ L.get_mem j) hu
        · rw [h] at hmem
          obtain ⟨a, ha⟩ := hφ i
          rw [ha] at hmem
          have hei : e (Fin.natAdd 3 j) = deg i := by
            by_contra hne
            exact (DFinsupp.mem_support_iff.1 hmem) (DirectSum.of_eq_of_ne _ _ _ hne)
          obtain ⟨k, hk, hk'⟩ := hdeg i hi
          omega
      have hsum : 4 * L.length ≤ ∑ i, e i := by
        rw [Fin.sum_univ_add]
        have h4 : ∑ _j : Fin L.length, 4 ≤ ∑ j : Fin L.length, e (Fin.natAdd 3 j) :=
          Finset.sum_le_sum fun j _ => hle j
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h4
        omega
      have hcb : c b ≤ (B : ℤ) := by
        have h1 : (c b).toNat ≤ B := Finset.le_sup (f := fun b => (c b).toNat) hb
        have h2 := Int.self_le_toNat (c b)
        omega
      intro heq
      have hcast : ((3 + L.length : ℕ) : ℤ) = 3 + (L.length : ℤ) := by push_cast; rfl
      rw [hcast] at heq
      omega
  have hp : p ex = restrictedProductCoefficient Y s m φ δ α β γ ex := rfl
  rw [hp]
  unfold restrictedProductCoefficient
  refine div_eq_zero_iff.2 (Or.inl ?_)
  refine key _ ?_ ?_
  · have hvars : ∀ f : {i : Fin (s + 1) // m < i.val} → ℕ,
        (((Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)).map f).sum =
          ∑ i, f i := by
      intro f
      rw [← List.sum_toFinset f (Finset.sort_nodup _ _), Finset.sort_toFinset]
    rw [Finsupp.degree_eq_sum, Fintype.sum_option, List.length_append, List.length_replicate,
      List.length_flatMap]
    simp only [List.length_replicate]
    exact congrArg (ex none + ·) (hvars fun i => ex (some i))
  · intro y hy
    simp only [List.mem_append, List.mem_replicate, List.mem_flatMap] at hy
    rcases hy with ⟨_, rfl⟩ | ⟨i, _, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i.1, i.2, rfl⟩

end HodgeAtoms
