module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_projlin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_blowup

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pr[" n "]" => (Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) S) : Over S)

/-- Two morphisms from an integral complex scheme to a separated one agree if they agree at the
complex points of a nonempty open subset. -/
theorem masterTwoWeight_hom_ext {Y P : Over S} [IsIntegral Y.left]
    [LocallyOfFiniteType Y.hom] [IsSeparated P.hom] [LocallyOfFiniteType P.hom] (f g : Y ⟶ P)
    (O : Y.left.Opens) (hO : (O : Set Y.left).Nonempty)
    (h : ∀ z : ComplexPoint Y, z.underlying ∈ O → Point.map f z = Point.map g z) : f = g := by
  obtain ⟨N, hN⟩ := masterTwoWeight_exists_glued_hom (P := P) (fun _ : Bool => Y) (fun _ => 𝟙 Y)
    (fun y => ⟨true, y, rfl⟩) (fun b => if b then f else g) O hO (by
      intro i k v w hvw hv
      have h1 : v = w := (Category.comp_id v).symm.trans (hvw.trans (Category.comp_id w))
      subst h1
      have h2 : v.underlying ∈ O := by
        have h3 : Point.map (𝟙 Y) v = v := Category.comp_id v
        rwa [h3] at hv
      cases i <;> cases k
      · rfl
      · exact (h v h2).symm
      · exact h v h2
      · rfl)
  have h1 := (hN true).symm.trans (hN false)
  exact h1

/-- Two nonzero vectors which are not proportional have a nonzero two by two minor. -/
theorem masterTwoWeight_exists_minor {d : ℕ} {v w : CoordinateSpace d} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : vectorToComplexPoint w hw ≠ vectorToComplexPoint v hv) :
    ∃ p q : Fin (d + 1), v p * w q ≠ v q * w p := by
  by_contra hn
  push Not at hn
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra hc
    exact hv (funext fun i => by simpa using not_exists.mp hc i)
  refine h (masterTwoWeight_vectorToComplexPoint_eq_of_smul hv hw (w p / v p) fun i => ?_)
  rw [div_mul_eq_mul_div, eq_div_iff hp]
  linear_combination hn p i

/-- A nonzero linear form which mixes only coordinates of one weight is the first coordinate of a
linear automorphism of projective space which mixes only coordinates of equal weight. -/
theorem masterTwoWeight_exists_row {d : ℕ} (b : Fin (d + 1) → ℤ) (a : Fin (d + 1) → ℂ)
    (k : Fin (d + 1)) (hk : a k ≠ 0) (c : ℤ) (hc : ∀ j, a j ≠ 0 → b j = c) :
    ∃ (N : Fin (d + 1) → Fin (d + 1) → ℂ) (b' : Fin (d + 1) → ℤ) (lin : Pr[d] ⟶ Pr[d])
      (hN : ∀ v : CoordinateSpace d, v ≠ 0 → (fun i => ∑ j, N i j * v j) ≠ 0),
      (∀ (v : CoordinateSpace d) (hv : v ≠ 0), Point.map lin (vectorToComplexPoint v hv) =
        vectorToComplexPoint (fun i => ∑ j, N i j * v j) (hN v hv)) ∧
      (∀ j, N 0 j = a j) ∧ (∀ i j, N i j ≠ 0 → b j = b' i) ∧ ∀ i, ∃ j, b' i = b j := by
  classical
  let σ := Equiv.swap (0 : Fin (d + 1)) k
  let N : Fin (d + 1) → Fin (d + 1) → ℂ := fun i j =>
    if i = 0 then a j else if j = σ i then 1 else 0
  have hN0 : ∀ v : Fin (d + 1) → ℂ, ∑ j, N 0 j * v j = ∑ j, a j * v j := fun v => by simp [N]
  have hN1 : ∀ (v : Fin (d + 1) → ℂ) i, i ≠ 0 → ∑ j, N i j * v j = v (σ i) := fun v i hi => by
    simp [N, hi]
  let L : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ) := Matrix.toLin' (Matrix.of N)
  have hL : ∀ v i, L v i = ∑ j, N i j * v j := fun v i => by
    simp [L, Matrix.mulVec, dotProduct]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : ∀ j, j ≠ k → v j = 0 := by
      intro j hj
      have hi : σ j ≠ 0 := fun h => hj (by
        have := congrArg σ h
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this)
      have h2 := congrFun hv (σ j)
      rwa [hL, hN1 v _ hi, Equiv.swap_apply_self] at h2
    have h2 := congrFun hv 0
    rw [hL, hN0, Finset.sum_eq_single k (fun j _ hj => by rw [h1 j hj, mul_zero])
      (fun h => absurd (Finset.mem_univ k) h)] at h2
    funext j
    by_cases hj : j = k
    · rw [hj]
      exact (mul_eq_zero.mp h2).resolve_left hk
    · exact h1 j hj
  have hbij : Function.Bijective (fun v : Fin (d + 1) → ℂ => fun i => ∑ j, N i j * v j) := by
    have h1 : (fun v : Fin (d + 1) → ℂ => fun i => ∑ j, N i j * v j) = L :=
      funext fun v => funext fun i => (hL v i).symm
    rw [h1]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨lin, hNne, hlin⟩ := masterTwoWeight_projLin_exists N hbij
  refine ⟨N, fun i => if i = 0 then c else b (σ i), lin, hNne, hlin, fun j => by simp [N],
    fun i j hij => ?_, fun i => ?_⟩
  · by_cases hi : i = 0
    · subst hi
      have h1 : a j ≠ 0 := by simpa [N] using hij
      simpa using hc j h1
    · have h1 : j = σ i := by
        by_contra hne
        exact hij (by simp [N, hi, hne])
      simp [hi, h1]
  · by_cases hi : i = 0
    · exact ⟨k, by simp [hi, hc k hk]⟩
    · exact ⟨σ i, by simp [hi]⟩

/-- An equivariant map to projective space with weights `-1`, `0` and `1` which separates two
points, the first of which has only coordinates of weight zero, can be changed by a linear
automorphism so that the first coordinate separates them. -/
theorem masterTwoWeight_separate {Y : Over S} [MulAction ℂˣ (ComplexPoint Y)] {d : ℕ}
    (emb : Y ⟶ Pr[d]) (u : ComplexPoint Y → CoordinateSpace d) (hu : ∀ z, u z ≠ 0)
    (hemb : ∀ z, Point.map emb z = vectorToComplexPoint (u z) (hu z))
    (b : Fin (d + 1) → ℤ) (hb : ∀ i, -1 ≤ b i ∧ b i ≤ 1)
    (hequiv : ∀ (t : ℂˣ) (z : ComplexPoint Y), ∃ a : ℂˣ, ∀ i,
      u (t • z) i = (a : ℂ) * ((t ^ b i : ℂˣ) : ℂ) * u z i)
    (x y w : ComplexPoint Y) (hxy : ∀ i, b i ≠ 0 → u x i = 0 ∧ u y i = 0)
    (hw : Point.map emb w ≠ Point.map emb x) :
    ∃ (emb' : Y ⟶ Pr[d]) (b' : Fin (d + 1) → ℤ) (u' : ComplexPoint Y → CoordinateSpace d)
      (hu' : ∀ z, u' z ≠ 0),
      (∀ z, Point.map emb' z = vectorToComplexPoint (u' z) (hu' z)) ∧
      (∀ (t : ℂˣ) z, ∃ a : ℂˣ, ∀ i,
        u' (t • z) i = (a : ℂ) * ((t ^ b' i : ℂˣ) : ℂ) * u' z i) ∧
      (∀ i, -1 ≤ b' i ∧ b' i ≤ 1) ∧ (∀ i, b' i ≠ 0 → u' x i = 0 ∧ u' y i = 0) ∧
      u' w 0 ≠ 0 ∧ u' x 0 = 0 := by
  classical
  obtain ⟨a, k, c, hk, hc, haw, hax⟩ : ∃ (a : Fin (d + 1) → ℂ) (k : Fin (d + 1)) (c : ℤ),
      a k ≠ 0 ∧ (∀ j, a j ≠ 0 → b j = c) ∧ ∑ j, a j * u w j ≠ 0 ∧ ∑ j, a j * u x j = 0 := by
    by_cases hcase : ∃ k, b k ≠ 0 ∧ u w k ≠ 0
    · obtain ⟨k, hbk, hwk⟩ := hcase
      refine ⟨Pi.single k 1, k, b k, by simp, fun j hj => ?_, ?_, ?_⟩
      · by_contra hne
        exact hj (Pi.single_eq_of_ne (fun h => hne (congrArg b h)) _)
      · simpa [Pi.single_apply] using hwk
      · simpa [Pi.single_apply] using (hxy k hbk).1
    · push Not at hcase
      rw [hemb, hemb] at hw
      obtain ⟨p, q, hpq⟩ := masterTwoWeight_exists_minor (hu x) (hu w) hw
      have hp : b p = 0 := by
        by_contra h
        exact hpq (by rw [(hxy p h).1, hcase p h, zero_mul, mul_zero])
      have hq : b q = 0 := by
        by_contra h
        exact hpq (by rw [(hxy q h).1, hcase q h, zero_mul, mul_zero])
      let a : Fin (d + 1) → ℂ := Pi.single q (u x p) - Pi.single p (u x q)
      have ha : ∀ v : Fin (d + 1) → ℂ, ∑ j, a j * v j = u x p * v q - u x q * v p := by
        intro v
        simp [a, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
      have hne : ∑ j, a j * u w j ≠ 0 := by
        rw [ha]
        exact sub_ne_zero.mpr hpq
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      refine ⟨a, k, 0, left_ne_zero_of_mul hk, fun j hj => ?_, hne, by rw [ha]; ring⟩
      by_contra h
      apply hj
      have h1 : j ≠ q := fun h' => h (h' ▸ hq)
      have h2 : j ≠ p := fun h' => h (h' ▸ hp)
      simp [a, h1, h2]
  obtain ⟨N, b', lin, hN, hlin, hN0, hcompat, hb'⟩ := masterTwoWeight_exists_row b a k hk c hc
  obtain ⟨hmap, heq⟩ := masterTwoWeight_transfer emb lin N hN hlin u hu hemb b b' hcompat hequiv
  refine ⟨emb ≫ lin, b', fun z i => ∑ j, N i j * u z j, fun z => hN _ (hu z), hmap, heq,
    fun i => ?_, fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hb' i
    rw [hj]
    exact hb j
  · have h1 : ∀ j, N i j ≠ 0 → u x j = 0 ∧ u y j = 0 := fun j hj =>
      hxy j (by rw [hcompat i j hj]; exact hi)
    constructor <;> refine Finset.sum_eq_zero fun j _ => ?_
    · by_cases hj : N i j = 0
      · rw [hj, zero_mul]
      · rw [(h1 j hj).1, mul_zero]
    · by_cases hj : N i j = 0
      · rw [hj, zero_mul]
      · rw [(h1 j hj).2, mul_zero]
  · simpa only [hN0] using haw
  · simpa only [hN0] using hax

end HodgeAtoms
