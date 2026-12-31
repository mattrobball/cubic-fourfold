module

public import HodgeAtoms.Nodes.«def».singular_chern_character
public import TauCeti.RingTheory.PowerSeries.ChernCharacter
import all HodgeAtoms.Nodes.«def».singular_chern_character
import HodgeAtoms.Nodes.«def».singular_chern_character.newton_weighted_homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.cohomology_koszul
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Data.Int.Range
import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth

public section

open CategoryTheory
open scoped IsMulCommutative

namespace HodgeAtoms

variable (B : Type) [TopologicalSpace B]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (k : Type) [CommRing k] [Algebra ℚ k]

/-- For `i ≤ r`, the class `c_i(E)` is the `i`-th class of `masterNormalChernClass` in the graded
cohomology ring. -/
theorem singularChernCharacter_fst_of_le (i : Fin (Module.finrank ℂ F + 1)) :
    DirectSum.of (fun n : ℕ => ((TopCat.of B).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) n : Type)) (2 * i.1) ((singularChernCharacter B F E k).1 i.1) =
      masterNormalChernClass B F E k i := by
  obtain ⟨α, hγ⟩ := (masterNormalChernClass_spec B F E k).2.1 i
  have h1 : (singularChernCharacter B F E k).1 i.1 =
      (masterNormalChernClass B F E k i) (2 * i.1) := dite_eq_left i.2
  rw [h1, hγ, DirectSum.of_eq_same]

/-- `c_i(E) = 0` for `i > r`. -/
theorem singularChernCharacter_fst_of_lt (i : ℕ) (hi : Module.finrank ℂ F < i) :
    (singularChernCharacter B F E k).1 i = 0 :=
  dite_eq_right (by omega)

/-- In the graded cohomology ring, `ch_l(E)` is the value of the Chern character polynomial at the
Chern classes: there is a `k`-algebra homomorphism `φ` from polynomials in `r` variables to
`H^*(B; k)` with `φ (X_i) = c_{i+1}(E)` and `φ P_{l,r} = ch_l(E)` for all `l`. -/
theorem singularChernCharacter_snd :
    ∃ φ : MvPolynomial (Fin (Module.finrank ℂ F)) k →ₐ[k] OrdinaryCohomologyRing B k,
      (∀ i : Fin (Module.finrank ℂ F), φ (MvPolynomial.X i) =
        DirectSum.of (fun n : ℕ => ((TopCat.of B).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) n : Type)) (2 * (i.1 + 1))
          ((singularChernCharacter B F E k).1 (i.1 + 1))) ∧
      ∀ l : ℕ, DirectSum.of (fun n : ℕ => ((TopCat.of B).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) n : Type)) (2 * l) ((singularChernCharacter B F E k).2 l) =
        φ ((TauCeti.chernCharacterPolynomial (Module.finrank ℂ F) l).map (algebraMap ℚ k)) := by
  let r := Module.finrank ℂ F
  let H : ℕ → Type := fun n =>
    (TopCat.of B).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n
  let cTot : Fin r → OrdinaryCohomologyRing B k := fun i =>
    DirectSum.of H (2 * (i.1 + 1)) ((singularChernCharacter B F E k).1 (i.1 + 1))
  have hcomm : IsMulCommutative (Algebra.adjoin k (Set.range cTot)) :=
    Algebra.isMulCommutative_adjoin k <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      refine (singularCohomology_of_mul_of_koszul (TopCat.of B) k _ _).trans ?_
      rw [ite_eq_right (by simp), one_smul]
  let A := Algebra.adjoin k (Set.range cTot)
  let g : Fin r → A := fun i => ⟨cTot i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let 𝒜 : ℕ → Submodule k A := fun m =>
    (LinearMap.range (DirectSum.lof k ℕ H (2 * m))).comap A.val.toLinearMap
  have hone : (1 : A) ∈ 𝒜 0 := ⟨(GradedMonoid.GOne.one : H 0), (rfl :
    DirectSum.of H 0 GradedMonoid.GOne.one = (1 : OrdinaryCohomologyRing B k))⟩
  have hmul : ∀ {m n : ℕ} {a b : A}, a ∈ 𝒜 m → b ∈ 𝒜 n → a * b ∈ 𝒜 (m + n) := by
    rintro m n a b ⟨x, hx⟩ ⟨y, hy⟩
    have hxy : DirectSum.of H (2 * m) x * DirectSum.of H (2 * n) y = (a * b : A).1 :=
      congrArg₂ (· * ·) hx hy
    have hdeg : ∀ (N : ℕ), 2 * m + 2 * n = N → ∀ z : H (2 * m + 2 * n),
        ∃ z' : H N, DirectSum.of H N z' = DirectSum.of H (2 * m + 2 * n) z := by
      rintro _ rfl z
      exact ⟨z, rfl⟩
    rw [DirectSum.of_mul_of] at hxy
    obtain ⟨z, hz⟩ := hdeg (2 * (m + n)) (by ring) (GradedMonoid.GMul.mul x y)
    exact ⟨z, hz.trans hxy⟩
  let _ : SetLike.GradedMonoid 𝒜 :=
    { one_mem := hone
      mul_mem := fun _ _ _ _ ha hb => hmul ha hb }
  refine ⟨A.val.comp (MvPolynomial.aeval g), fun i => ?_, fun l => ?_⟩
  · change ((MvPolynomial.aeval g (MvPolynomial.X i) : A) : OrdinaryCohomologyRing B k) = _
    rw [MvPolynomial.aeval_X]
  · have hP : ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ k)).IsWeightedHomogeneous
        (fun j : Fin r => (j : ℕ) + 1) l := by
      rw [TauCeti.chernCharacterPolynomial_eq_C_mul_newtonMvPolynomial, map_mul,
        MvPolynomial.map_C, TauCeti.map_newtonMvPolynomial]
      exact (newtonMvPolynomial_isWeightedHomogeneous k r l).C_mul _
    obtain ⟨x, hx⟩ := hP.aeval_mem (𝒜 := 𝒜) (g := g) fun i =>
      show cTot i ∈ LinearMap.range (DirectSum.lof k ℕ H (2 * (i.1 + 1))) from ⟨_, rfl⟩
    have hx' : DirectSum.of H (2 * l) x = (MvPolynomial.aeval g
        ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ k)) : A).1 := hx
    have h2 : (singularChernCharacter B F E k).2 l = (MvPolynomial.aeval g
        ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ k)) : A).1 (2 * l) := rfl
    change _ = (MvPolynomial.aeval g
        ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ k)) : A).1
    rw [h2, ← hx', DirectSum.of_eq_same]

end HodgeAtoms
