module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

private abbrev Coh (X : TopCat.{0}) (n : ℕ) : Type :=
  X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n

/-- Graded commutativity in the form `b ⌣ a = a ⌣ b` for `a` of degree `p`, `b` of degree `q`
with `(-1)^(p*q) = 1`, transported to equal indices. -/
private lemma gradedRing_cup_comm_of_even (X : TopCat.{0}) {p q n : ℕ} (h : p + q = n)
    (a : Coh X p) (b : Coh X q) (hsign : (-1 : ℤ) ^ (p * q) = 1) :
    GradedMonoid.mk (A := fun n : ℕ => Coh X n) n
      (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom q p n (by omega) b a) =
    GradedMonoid.mk (A := fun n : ℕ => Coh X n) n
      (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom p q n h a b) := by
  have h1 := TopCat.singularCup_gradedComm_tensorUnit X ℂ (μ := (λ_ (ModuleCat.of ℂ ℂ)).hom)
    (by rw [braiding_tensorUnit_left]; simp only [Category.assoc]; rw [unitors_equal]; simp)
    (p := p) (q := q) (n := n) h a b
  rw [hsign, one_zsmul] at h1
  exact congrArg (GradedMonoid.mk (A := fun n : ℕ => Coh X n) n) h1

/-- Graded commutativity: in the graded singular cohomology ring of a space, a degree-2 class
commutes with every class. -/
private lemma gradedRing_degTwo_central (X : TopCat.{0})
    (w : DirectSum ℕ (fun n : ℕ => Coh X n))
    (hw : ∀ k : ℕ, k ≠ 2 → w k = 0) (z : DirectSum ℕ (fun n : ℕ => Coh X n)) :
    w * z = z * w := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | of j b =>
    obtain ⟨a, ha⟩ : ∃ a : Coh X 2, w = DirectSum.of (fun n : ℕ => Coh X n) 2 a := by
      refine ⟨w 2, ?_⟩
      ext k
      by_cases hk : k = 2
      · subst hk; simp
      · rw [hw k hk]
        symm
        exact DirectSum.of_eq_of_ne 2 k (w 2) hk
    rw [ha]
    have hmul2 : DirectSum.of (fun n : ℕ => Coh X n) 2 a *
          DirectSum.of (fun n : ℕ => Coh X n) j b =
        DirectSum.of (fun n : ℕ => Coh X n) (2 + j)
          (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 2 j (2 + j) rfl a b) := by
      rw [DirectSum.of_mul_of]
      congr 1
    have hmul : DirectSum.of (fun n : ℕ => Coh X n) j b *
          DirectSum.of (fun n : ℕ => Coh X n) 2 a =
        DirectSum.of (fun n : ℕ => Coh X n) (j + 2)
          (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom j 2 (j + 2) rfl b a) := by
      rw [DirectSum.of_mul_of]
      congr 1
    rw [hmul2, hmul]
    have hsign : (-1 : ℤ) ^ (2 * j) = 1 := by
      rw [pow_mul]; norm_num
    refine DirectSum.of_eq_of_gradedMonoid_eq ?_
    calc GradedMonoid.mk (A := fun n : ℕ => Coh X n) (2 + j)
          (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 2 j (2 + j) rfl a b)
        = GradedMonoid.mk (A := fun n : ℕ => Coh X n) (2 + j)
          (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom j 2 (2 + j) (by omega) b a) :=
          (gradedRing_cup_comm_of_even X (p := 2) (q := j) (n := 2 + j) rfl a b hsign).symm
      _ = GradedMonoid.mk (A := fun n : ℕ => Coh X n) (2 + j)
          (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom j 2 (2 + j) (Nat.add_comm j 2) b a) :=
          congrArg (GradedMonoid.mk (A := fun n : ℕ => Coh X n) (2 + j)) (by congr 1)
      _ = GradedMonoid.mk (A := fun n : ℕ => Coh X n) (j + 2)
          (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom j 2 (j + 2) rfl b a) :=
          singularCup_gradedMonoid_mk (k := ℂ) (X := X) (Nat.add_comm j 2) b a

/-- Equivariant parameters are central in torus-equivariant Borel cohomology. -/
@[blueprint "torus_borel_character_class_central"]
theorem torusBorelCharacterClass_central (ι Y : Type) [Finite ι] [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y] (χ : (ι → ℂˣ) →* ℂˣ)
    (hχ : Continuous χ) (x : torusBorelCohomology ι Y) :
    x * torusBorelCharacterClass ι Y χ hχ = torusBorelCharacterClass ι Y χ hχ * x := by
  apply Subtype.ext
  funext n
  change (x : ∀ n, OrdinaryCohomologyRing (torusBorelApproximation ι Y n) ℂ) n *
      (torusBorelCharacterClass ι Y χ hχ : ∀ n, OrdinaryCohomologyRing (torusBorelApproximation ι Y n) ℂ) n =
    (torusBorelCharacterClass ι Y χ hχ : ∀ n, OrdinaryCohomologyRing (torusBorelApproximation ι Y n) ℂ) n *
      (x : ∀ n, OrdinaryCohomologyRing (torusBorelApproximation ι Y n) ℂ) n
  exact (gradedRing_degTwo_central (torusBorelApproximation ι Y n)
    ((torusBorelCharacterClass ι Y χ hχ : ∀ n, OrdinaryCohomologyRing (torusBorelApproximation ι Y n) ℂ) n)
    (fun k hk => (torusBorelDegree_mem_iff ι Y).1
      (torusBorelCharacterClass_mem_degree ι Y χ hχ) n k (by omega))
    ((x : ∀ n, OrdinaryCohomologyRing (torusBorelApproximation ι Y n) ℂ) n)).symm

end HodgeAtoms
