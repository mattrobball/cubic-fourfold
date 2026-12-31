module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
import all HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.linear.api
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward_linear
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCup_smul_one_gradedMonoid_mk
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCup_gradedMonoid_mk_smul_one

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory HodgeAtoms.Stack
open scoped BigOperators

namespace HodgeAtoms

local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- The virtual pushforward is homogeneous under scalar multiplication of the insertion. -/
theorem virtualBorelPushforward_smul
    (K : Type) [CommRing K] {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B]
    (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (p : X ⟶ TopCat.of B) (virtualClass : Homology K X v)
    (r : K) (α : DirectSum ℕ ((fun j =>
      (TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) X j : Type)) : ℕ → Type)) :
    virtualBorelPushforward K b v orientation p virtualClass (r • α) =
      r • virtualBorelPushforward K b v orientation p virtualClass α := by
  classical
  obtain ⟨L, hL⟩ := virtualBorelPushforward_linear K b v orientation p virtualClass
  rw [← hL (r • α), map_smul, hL α]

/-- The finite-stage descendant coefficient is linear in each insertion slot under scalar
multiplication of the class in that slot. -/
theorem finiteBorelDescendantCoefficient_slot_smul_scalar
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D)
    (represented : β → Prop)
    (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B : TopCat} {a b : ℕ} (stage : FiniteBorelDescendantStage classes n a b Y B)
    (gamma : Fin n → DirectSum ℕ (Hβ : Y)) (i : Fin n) (r : ℂ)
    (z : DirectSum ℕ (Hβ : Y)) (k : Fin n → ℕ) :
    finiteBorelDescendantCoefficient d classes numerical represented support stage
        (Function.update gamma i (r • z)) k =
      r • finiteBorelDescendantCoefficient d classes numerical represented support stage
        (Function.update gamma i z) k := by
  classical
  letI := stage.hausdorff
  letI := stage.charts
  letI := stage.compact
  letI := stage.integral
  letI := stage.noetherian
  letI := stage.projective
  letI := stage.finiteType
  unfold finiteBorelDescendantCoefficient
  dsimp only
  by_cases h : d = 0 ∧ n < 3
  · rw [if_pos h, if_pos h, smul_zero]
  · rw [if_neg h, if_neg h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    let Xmodel := TopCat.of (ComplexPoint stage.P)
    set Hfam : ℕ → Type := fun n =>
      (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) Xmodel n : Type)
    let R := DirectSum ℕ Hfam
    have hleft : ∀ (t : ℂ) (x : R), (t • (1 : R)) * x = t • x := by
      intro t x
      induction x using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy =>
        rw [mul_add, hx, hy, smul_add]
      | of j a =>
        have hone : (1 : R) = DirectSum.of Hfam 0 GradedMonoid.GOne.one := DirectSum.one_def Hfam
        rw [hone, ← DirectSum.of_smul, DirectSum.of_mul_of]
        have hcup := singularCup_smul_one_gradedMonoid_mk (X := Xmodel)
          (k := ℂ) t (n := j) a
        rw [← DirectSum.of_smul (M := fun n =>
          (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) Xmodel n : Type))
          (R := ℂ) j t a]
        exact DirectSum.of_eq_of_gradedMonoid_eq hcup
    have hright : ∀ (t : ℂ) (x : R), x * (t • (1 : R)) = t • x := by
      intro t x
      induction x using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy =>
        rw [add_mul, hx, hy, smul_add]
      | of j a =>
        have hone : (1 : R) = DirectSum.of Hfam 0 GradedMonoid.GOne.one := DirectSum.one_def Hfam
        rw [hone, ← DirectSum.of_smul, DirectSum.of_mul_of]
        have hcup := singularCup_gradedMonoid_mk_smul_one (X := Xmodel)
          (k := ℂ) t (n := j) a
        rw [← DirectSum.of_smul (M := fun n =>
          (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) Xmodel n : Type))
          (R := ℂ) j t a]
        exact DirectSum.of_eq_of_gradedMonoid_eq hcup
    have hsmul_mul : ∀ (t : ℂ) (x y : R), (t • x) * y = t • (x * y) := by
      intro t x y
      rw [← hleft t x, mul_assoc, hleft t (x * y)]
    have hmul_smul : ∀ (t : ℂ) (x y : R), x * (t • y) = t • (x * y) := by
      intro t x y
      rw [← hleft t y, ← mul_assoc, hright t x, ← hsmul_mul]
    have hset : ∀ (l : List R) (idx : ℕ) (hi : idx < l.length) (t : ℂ) (y : R),
        (l.set idx (t • y)).prod = t • (l.set idx y).prod := by
      intro l idx hi t y
      induction l generalizing idx with
      | nil => simp at hi
      | cons a l ih =>
        cases idx with
        | zero =>
          simp only [List.set, List.prod_cons]
          exact hsmul_mul t y l.prod
        | succ idx =>
          simp only [List.set, List.prod_cons]
          rw [ih idx (by simpa using hi), hmul_smul]
    set G : Fin n → DirectSum ℕ (Hβ : Y) → DirectSum ℕ (Hβ : TopCat.of (ComplexPoint stage.P)) :=
      fun j => DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : TopCat.of (ComplexPoint stage.P)))
        (fun t => (DirectSum.lof ℂ ℕ (Hβ : TopCat.of (ComplexPoint stage.P)) t).comp
          (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) t).map
            ((stage.pr j).op)).hom)) with hG
    rw [listOfFnUpdate G, listOfFnUpdate G]
    have hlin : G i (r • z) = r • G i z := by
      rw [congrFun hG i]
      exact map_smul _ r z
    rw [hlin]
    rw [hset (List.ofFn fun j => G j (gamma j)) i.val (by simpa using i.isLt) r (G i z)]
    split_ifs with ht
    · exact virtualBorelPushforward_smul ℂ _ _ _ _ _ r _
    · rw [smul_zero]

end HodgeAtoms

