module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.words
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.supercommutative_ring
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_word_series
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Algebra.Rat
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import TauCeti.Data.ZMod.Two
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import Mathlib.LinearAlgebra.Span.Basic

public section

namespace HodgeAtoms.FormalRuling
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

variable {I A B : Type*} [Fintype I] [LinearOrder I] [Ring A] [Ring B]
  {one : I} {deg : I → ℕ} {C : List (ℕ ×ₗ I) → A}

/-- Transport the coefficient identities along a ring homomorphism, assuming
the images of the three families are central in the target. -/
theorem WordRelations.map {g D : I → I → A} (h : WordRelations one deg g D C)
    (f : A →+* B) (hc : ∀ w b, f (C w) * b = b * f (C w))
    (hg : ∀ i j b, f (g i j) * b = b * f (g i j))
    (hd : ∀ i j b, f (D i j) * b = b * f (D i j)) :
    WordRelations one deg (fun i j => f (g i j)) (fun i j => f (D i j)) (fun w => f (C w)) := by
  refine ⟨h.deg_one, hc, hg, hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hn
    exact h.parity_D i j (fun he => hn (he ▸ map_zero f))
  · intro i j
    rw [h.symm_D i j, map_zsmul]
  · intro i j
    simpa only [map_sum, map_mul, apply_ite f, map_one, map_zero] using congrArg f (h.dual i j)
  · intro l x y r
    rw [h.symm l x y r, map_zsmul]
  · intro w hw
    rw [h.even w hw, map_zero]
  · intro w
    rw [h.string w, map_add, map_neg, map_sum]
    congr 1
    · simp only [apply_ite f, map_zero]
    · match w with
      | [] => exact map_zero f
      | [_] => exact map_zero f
      | [x,y] => simp only [apply_ite f, map_zero]
      | _ :: _ :: _ :: _ => exact map_zero f
  · intro w
    rw [h.dilaton w, map_zsmul]
  · intro m w k a x y
    rw [h.trr w k a x y]
    simp only [map_neg, map_sum, map_zsmul, map_mul]

/-- An even homogeneous element commutes with arbitrary sums of homogeneous elements. -/
theorem even_weight_central [SupercommutativeRing A] {n : ℤ} {x : A}
    (hx : x ∈ SupercommutativeRing.grading (A := A) (n, 0)) (y : A) :
    x * y = y * x := by
  let _ := SupercommutativeRing.graded (A := A)
  induction y using DirectSum.Decomposition.inductionOn (SupercommutativeRing.grading (A := A)) with
  | zero => rw [zero_mul, mul_zero]
  | homogeneous a => simpa using SupercommutativeRing.supercomm hx a.property
  | add y z hy hz => rw [mul_add, add_mul, hy, hz]

/-- The word identities with their grading, duality and convergence hypotheses. -/
structure TopologicalWordData {J R : Type*} [Fintype J] [LinearOrder J] [Ring R] [Algebra ℂ R]
    [SupercommutativeRing R] [TopologicalSpace R]
    (unitIndex : J) (degree : J → ℕ) (dim : ℕ) (g : J → J → ℂ)
    (dual : (J → ℂ) ≃ₗ[ℂ] (J → ℂ)) (coeff : List (ℕ ×ₗ J) → R) : Prop where
  rel : WordRelations unitIndex degree (fun i j => algebraMap ℂ R (g i j))
    (fun i j => algebraMap ℂ R (dual (Pi.single i 1) j)) coeff
  dual_degree : ∀ i j, dual (Pi.single i 1) j ≠ 0 → degree i + degree j = 2 * dim
  dual_symm : ∀ i j, dual (Pi.single i 1) j =
    (-1 : ℂ) ^ ((degree i : ZMod 2).val * (degree j : ZMod 2).val) * dual (Pi.single j 1) i
  weight : ∀ w, coeff w ∈ SupercommutativeRing.grading (A := R)
    (6 - 2 * (dim : ℤ) - (w.map fun j =>
      2 - (degree (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)).sum, 0)
  small : ∀ w, w.length < 3 → IsTopologicallyNilpotent (coeff w)
  tail : ∀ w, ∀ U ∈ nhds (0 : R), {j | coeff (w ++ [j]) ∉ U}.Finite

/-- A continuous graded extension preserves the word data, including centrality
in the whole target ring. -/
theorem TopologicalWordData.map [Algebra ℂ A] [Algebra ℂ B]
    [SupercommutativeRing A] [SupercommutativeRing B] [TopologicalSpace A] [TopologicalSpace B]
    {dim : ℕ} {g : I → I → ℂ} {dual : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)}
    (h : TopologicalWordData one deg dim g dual C) (f : A →A[ℂ] B)
    (hf : ∀ w r, r ∈ SupercommutativeRing.grading (A := A) w →
      f r ∈ SupercommutativeRing.grading (A := B) w) :
    TopologicalWordData one deg dim g dual (fun w => f (C w)) := by
  refine ⟨?_, h.dual_degree, h.dual_symm, fun w => hf _ _ (h.weight w),
    fun w hw => IsTopologicallyNilpotent.map f.continuous (h.small w hw), ?_⟩
  · have hs (c : ℂ) : f.toAlgHom.toRingHom (algebraMap ℂ A c) = algebraMap ℂ B c :=
      AlgHomClass.commutes f c
    have hc (c : ℂ) (b : B) : f.toAlgHom.toRingHom (algebraMap ℂ A c) * b =
        b * f.toAlgHom.toRingHom (algebraMap ℂ A c) := by rw [hs, Algebra.commutes]
    have he := h.rel.map f.toAlgHom.toRingHom
      (fun w => even_weight_central (hf _ _ (h.weight w)))
      (fun i j => hc (g i j)) (fun i j => hc (dual (Pi.single i 1) j))
    simp only [hs] at he
    exact he
  · intro w U hU
    have hU' : U ∈ nhds (f 0) := by rw [map_zero]; exact hU
    exact h.tail w (f ⁻¹' U) (f.continuous.continuousAt hU')

end HodgeAtoms.FormalRuling

namespace HodgeAtoms.FormalRuling
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open QRR

variable {A B : Type*} [Ring A] [Ring B]

/-- Forget the integer weights and push the parity subgroups along a ring
homomorphism. This works even when the two images overlap. -/
theorem superParity_image [SupercommutativeRing A] (f : A →+* B) :
    IsSuperParity (fun a => (⨆ n : ℤ, SupercommutativeRing.grading (A := A) (n,a) :
      AddSubgroup A).map f.toAddMonoidHom) := by
  let G := SupercommutativeRing.grading (A := A)
  let _ : GradedRing G := SupercommutativeRing.graded
  let P (a : ZMod 2) := ⨆ n : ℤ, G (n,a)
  have hmul (a b : ZMod 2) (x y : A) (hx : x ∈ P a) (hy : y ∈ P b) : x * y ∈ P (a+b) := by
    refine AddSubgroup.iSup_induction (fun n => G (n,a)) (C := fun u => u * y ∈ P (a+b))
      hx (fun i u hu => ?_) (by simp) (fun u v h₁ h₂ => by rw [add_mul]; exact add_mem h₁ h₂)
    refine AddSubgroup.iSup_induction (fun n => G (n,b)) (C := fun v => u * v ∈ P (a+b))
      hy (fun j v hv => ?_) (by simp) (fun v w h₁ h₂ => by rw [mul_add]; exact add_mem h₁ h₂)
    exact AddSubgroup.mem_iSup_of_mem (S := fun n => G (n,a+b)) (i+j)
      (SetLike.GradedMul.mul_mem hu hv)
  have hc (a b : ℤ) (x y : A) (hx : x ∈ P a) (hy : y ∈ P b) :
      x * y = (if Odd a ∧ Odd b then (-1 : ℤ) else 1) • (y * x) := by
    let s := if Odd a ∧ Odd b then (-1 : ℤ) else 1
    refine AddSubgroup.iSup_induction (fun n => G (n,a)) (C := fun u => u * y = s • (y * u))
      hx (fun i u hu => ?_) (by simp) (fun u v h₁ h₂ => by rw [add_mul, mul_add, smul_add, h₁, h₂])
    refine AddSubgroup.iSup_induction (fun n => G (n,b)) (C := fun v => u * v = s • (v * u))
      hy (fun j v hv => ?_) (by simp) (fun v w h₁ h₂ => by rw [mul_add, add_mul, smul_add, h₁, h₂])
    have he := SupercommutativeRing.supercomm hu hv
    simp only [ZMod.intCast_eq_one_iff_odd] at he
    rw [he]
    dsimp only [s]
    split <;> simp
  refine ⟨?_, ?_, ?_⟩
  · exact AddSubgroup.mem_map.mpr ⟨1, AddSubgroup.mem_iSup_of_mem
      (S := fun n => G (n,0)) 0 (SetLike.GradedOne.one_mem (A := G)), map_one f⟩
  · rintro a b _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact AddSubgroup.mem_map.mpr ⟨x*y, hmul a b x y hx hy, map_mul f x y⟩
  · rintro a b _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    apply (superCommute_iff _ _ _ _).mpr
    have he := congrArg f (hc a b x y hx hy)
    simp only [map_mul, map_zsmul] at he
    exact he

/-- Any sufficiently long product of a finite family of homogeneous
nilpotents vanishes, without a commutativity assumption on the ring. -/
theorem long_product_zero {J : Type*} {P : ZMod 2 → AddSubgroup B} (hP : IsSuperParity P)
    (e : J → ℤ) (v : J → B) (hv : ∀ j, v j ∈ P (e j)) (hn : ∀ j, IsNilpotent (v j))
    (s : Finset J) : ∃ K : ℕ, ∀ l : List J, (∀ j ∈ l, j ∈ s) → K ≤ l.length →
      (l.map v).prod = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_⟩
    rintro (_ | ⟨j,l⟩) h hl
    · simp at hl
    · exact False.elim (Finset.notMem_empty j (h j (by simp)))
  | @insert a s _ ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨N,hN⟩ := hn a
    have hp (n : ℕ) : v a ^ n ∈ P (((n : ℤ) * e a : ℤ) : ZMod 2) := by
      induction n with
      | zero => simpa using hP.one_mem
      | succ n ih =>
        rw [pow_succ, Nat.cast_succ, add_mul, one_mul, Int.cast_add]
        exact hP.mul_mem _ _ _ _ ih (hv a)
    have splitWord (l : List J) (h : ∀ i ∈ l, i ∈ insert a s) :
        ∃ (m : List J) (n : ℕ) (z : ℤ), (∀ j ∈ m, j ∈ s) ∧ m.length + n = l.length ∧
          (l.map v).prod = z • (v a ^ n * (m.map v).prod) := by
      induction l with
      | nil => exact ⟨[], 0, 1, by simp, rfl, by simp⟩
      | cons j l ih =>
        obtain ⟨m,n,z,hm,hlen,hs⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
        rw [List.map_cons, List.prod_cons, hs, mul_smul_comm, ← mul_assoc]
        rcases Finset.mem_insert.mp (h j (by simp)) with hj | hj
        · subst j
          exact ⟨m, n+1, z, hm, by simp only [List.length_cons]; omega, by rw [pow_succ']⟩
        · have he := (superCommute_iff _ _ _ _).mp
            (hP.comm (e j) ((n : ℤ) * e a) _ _ (hv j) (hp n))
          refine ⟨j::m, n, z * (if Odd (e j) ∧ Odd ((n : ℤ) * e a) then (-1 : ℤ) else 1),
            ?_, by simp only [List.length_cons]; omega, ?_⟩
          · simpa using And.intro hj hm
          · rw [he, smul_mul_assoc, mul_assoc, List.map_cons, List.prod_cons, mul_smul]
    refine ⟨K + N, fun l hl hlen => ?_⟩
    obtain ⟨m, n, z, hm, hs, he⟩ := splitWord l hl
    rw [he]
    by_cases h : K ≤ m.length
    · rw [hK m hm h, mul_zero, smul_zero]
    · rw [pow_eq_zero_of_le (by omega : N ≤ n) hN, zero_mul, smul_zero]

/-- Reduction modulo an open two-sided ideal turns a small, decaying family
of homogeneous coordinates into a finite point. -/
theorem finitePoint_reduction [SupercommutativeRing A] [TopologicalSpace A]
    {I : Type*} [LinearOrder I] (deg : I → ℕ) (t : ℕ ×ₗ I → A)
    (ht : ∀ j, ∃ n : ℤ, t j ∈ SupercommutativeRing.grading (A := A) (n, letterDeg deg j))
    (hs : ∀ j, IsTopologicallyNilpotent (t j))
    (hf : ∀ U ∈ nhds (0 : A), {j | t j ∉ U}.Finite)
    (J : Ideal A) [J.IsTwoSided] (ho : IsOpen (J : Set A)) :
    ∃ (P : ZMod 2 → AddSubgroup (A ⧸ J)) (s : Finset (ℕ ×ₗ I)) (K : ℕ),
      IsSuperParity P ∧ FinitePoint P deg s K (fun j => Ideal.Quotient.mk J (t j)) := by
  classical
  let f := Ideal.Quotient.mk J
  let P (a : ZMod 2) := (⨆ n : ℤ, SupercommutativeRing.grading (A := A) (n,a) :
    AddSubgroup A).map f.toAddMonoidHom
  have hP : IsSuperParity P := superParity_image f
  have hJ := ho.mem_nhds (show (0 : A) ∈ (J : Set A) from J.zero_mem)
  let s := (hf _ hJ).toFinset
  have hm (j) : f (t j) ∈ P (letterDeg deg j) := by
    obtain ⟨n,hn⟩ := ht j
    exact AddSubgroup.mem_map.mpr ⟨t j, AddSubgroup.mem_iSup_of_mem
      (S := fun n => SupercommutativeRing.grading (A := A) (n, letterDeg deg j)) n hn, rfl⟩
  have hn (j) : IsNilpotent (f (t j)) := by
    have htend := hs j
    unfold IsTopologicallyNilpotent at htend
    obtain ⟨n,h⟩ := (htend.eventually (p := fun x => x ∈ J) hJ).exists
    exact ⟨n, by rw [← map_pow]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr h⟩
  obtain ⟨K,hK⟩ := long_product_zero hP (letterDeg deg) (fun j => f (t j)) hm hn s
  have hz (j) (hj : j ∉ s) : f (t j) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    by_contra he
    exact hj ((hf _ hJ).mem_toFinset.mpr he)
  refine ⟨P, s, K, hP, hz, hm, fun l hl => ?_⟩
  by_cases h : ∀ j ∈ l, j ∈ s
  · exact hK l h hl
  push Not at h
  obtain ⟨j,hj,hjs⟩ := h
  exact List.prod_eq_zero (List.mem_map.mpr ⟨j,hj,hz j hjs⟩)

end HodgeAtoms.FormalRuling

namespace HodgeAtoms.FormalRuling

variable {A X : Type*} [Ring A] [LinearOrder X]

/-- A decaying family of topologically nilpotent coordinates gives only finitely
many nonzero ordered monomials modulo each open two-sided ideal. -/
theorem finite_monomials_mod [TopologicalSpace A] (t : X → A)
    (hs : ∀ j, IsTopologicallyNilpotent (t j))
    (hf : ∀ U ∈ nhds (0 : A), {j | t j ∉ U}.Finite)
    (J : Ideal A) [J.IsTwoSided] (ho : IsOpen (J : Set A)) :
    {m : X →₀ ℕ | ((m.support.sort (· ≤ ·)).map fun j => t j ^ m j).prod ∉ J}.Finite := by
  classical
  have hJ := ho.mem_nhds (show (0 : A) ∈ (J : Set A) from J.zero_mem)
  let s := (hf _ hJ).toFinset
  have hn (j : X) : ∃ n : ℕ, t j ^ n ∈ J := by
    have ht := hs j
    unfold IsTopologicallyNilpotent at ht
    exact (ht.eventually (p := fun x => x ∈ J) hJ).exists
  choose N hN using hn
  let b : X →₀ ℕ := ∑ j ∈ s, Finsupp.single j (N j)
  refine (Set.finite_Iic b).subset ?_
  intro m hm
  apply Finsupp.le_def.mpr
  intro i
  by_cases hi : m i = 0
  · rw [hi]; exact Nat.zero_le _
  let f := Ideal.Quotient.mk J
  have hnz : f (t i) ^ m i ≠ 0 := by
    intro hz
    apply hm
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_list_prod]
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i,
      (Finset.mem_sort _).mpr (Finsupp.mem_support_iff.mpr hi), rfl⟩,
      (map_pow f (t i) (m i)).trans hz⟩
  have hmem : i ∈ s := by
    apply (hf _ hJ).mem_toFinset.mpr
    intro he
    exact hnz (by rw [show f (t i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr he,
      zero_pow hi])
  have hbound : N i ≤ b i := by
    apply Finsupp.single_le_iff.mp
    exact Finset.single_le_sum (f := fun j => Finsupp.single j (N j))
      (fun _ _ => bot_le) hmem
  have hzero : f (t i) ^ N i = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hN i)
  exact (lt_of_not_ge fun h => hnz (pow_eq_zero_of_le h hzero)).le.trans hbound

/-- A family tending to zero along the cofinite filter sums in any complete
additive subgroup containing it, provided open ideals form a basis. -/
theorem hasSum_in_complete_subgroup [UniformSpace A] [IsUniformAddGroup A]
    (hb : ∀ U ∈ nhds (0 : A), ∃ J : Ideal A, J.IsTwoSided ∧
      IsOpen (J : Set A) ∧ (J : Set A) ⊆ U)
    (G : AddSubgroup A) (hg : IsComplete (G : Set A)) {D : Type*}
    (f : D → A) (hm : ∀ d, f d ∈ G)
    (hf : ∀ J : Ideal A, J.IsTwoSided → IsOpen (J : Set A) → {d | f d ∉ J}.Finite) :
    ∃ x ∈ G, HasSum f x := by
  classical
  refine cauchySeq_tendsto_of_isComplete hg (u := fun s : Finset D => ∑ i ∈ s, f i)
    (fun _ => G.sum_mem fun i _ => hm i) ?_
  apply cauchySeq_finset_iff_sum_vanishing.mpr
  intro U hU
  obtain ⟨J, hJ, ho, hsub⟩ := hb U hU
  let s := hf J hJ ho
  refine ⟨s.toFinset, fun u hu => hsub (J.sum_mem fun i hi => ?_)⟩
  by_contra h
  exact Finset.disjoint_left.mp hu hi (s.mem_toFinset.mpr h)

/-- Summation of the ordered monomial terms of a formal series, including
any derivative, when the terms lie in a single complete homogeneous piece. -/
theorem hasSum_monomials [UniformSpace A] [IsUniformAddGroup A]
    (hb : ∀ U ∈ nhds (0 : A), ∃ J : Ideal A, J.IsTwoSided ∧
      IsOpen (J : Set A) ∧ (J : Set A) ⊆ U)
    (G : AddSubgroup A) (hg : IsComplete (G : Set A)) (t : X → A)
    (hs : ∀ j, IsTopologicallyNilpotent (t j))
    (hf : ∀ U ∈ nhds (0 : A), {j | t j ∉ U}.Finite)
    (F : (X →₀ ℕ) → A)
    (hm : ∀ m, F m * ((m.support.sort (· ≤ ·)).map fun j => t j ^ m j).prod ∈ G) :
    ∃ x ∈ G, HasSum (fun m => F m * ((m.support.sort (· ≤ ·)).map fun j => t j ^ m j).prod) x := by
  refine hasSum_in_complete_subgroup hb G hg _ hm ?_
  intro J hJ ho
  exact (finite_monomials_mod t hs hf J ho).subset fun m h he => h (J.mul_mem_left (F m) he)

end HodgeAtoms.FormalRuling

namespace HodgeAtoms.FormalRuling
open QRR

universe u

/-- Lift a finite identity in a possibly noncommutative algebra from scalar
coordinates on the right-hand factors. The two sums may have different indices. -/
theorem sum_mul_of_coordinates {K A : Type*} {X Y : Type u} [Field K] [Ring A] [Algebra K A]
    (s : Finset X) (t : Finset Y) (a x : X → A) (b y : Y → A)
    (h : ∀ f : A →ₗ[K] K, ∑ i ∈ s, a i * algebraMap K A (f (x i)) =
      ∑ j ∈ t, b j * algebraMap K A (f (y j))) :
    ∑ i ∈ s, a i * x i = ∑ j ∈ t, b j * y j := by
  classical
  let B := Module.Free.chooseBasis K A
  let u := (s.biUnion fun i => (B.repr (x i)).support) ∪
    (t.biUnion fun j => (B.repr (y j)).support)
  have expand {D : Type u} (r : Finset D) (p v : D → A)
      (hv : ∀ i ∈ r, (B.repr (v i)).support ⊆ u) :
      ∑ i ∈ r, p i * v i =
        ∑ k ∈ u, (∑ i ∈ r, p i * algebraMap K A (B.coord k (v i))) * B k := by
    simp only [Finset.sum_mul, mul_assoc, ← Algebra.smul_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_sum]
    have he := B.linearCombination_repr (v i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (hv i hi) _
      (by intros; simp)] at he
    simp only [Module.Basis.coord_apply]
    rw [he]
  rw [expand s a x (fun i hi _ hk => Finset.mem_union.mpr
    (Or.inl (Finset.mem_biUnion.mpr ⟨i, hi, hk⟩))),
    expand t b y (fun j hj _ hk => Finset.mem_union.mpr
    (Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, hk⟩)))]
  exact Finset.sum_congr rfl fun k _ => congrArg (· * B k) (h (B.coord k))

/-- Group the normalized sum over words by multiplicity, allowing arbitrary
algebra-valued graded-symmetric coefficients on the right of each product. -/
theorem wordSum_algebra_coefficients {Λ S : Type*} [Fintype Λ] [LinearOrder Λ]
    [Ring S] [Algebra ℂ S] [Module ℚ S]
    {P : ZMod 2 → AddSubgroup S} (hP : IsSuperParity P) (dg : Λ → ℤ) (τ : Λ → S)
    (hτ : ∀ l, τ l ∈ P (dg l)) (C : List Λ → S)
    (hperm : ∀ (n : ℕ) (w : Fin n → Λ) (σ : Equiv.Perm (Fin n)),
      C (List.ofFn (w ∘ σ)) = bulkKoszulSign (dg ∘ w) σ • C (List.ofFn w))
    (m : ℕ) :
    ((m.factorial : ℂ)⁻¹) • wordSum dg m (fun w => C (List.ofFn w)) τ =
      ∑ μ ∈ (Finset.univ : Finset (Fin m → Λ)).image (fun w => ∑ i : Fin m, Finsupp.single (w i) 1),
        ((μ.support.sort (· ≤ ·)).map fun j => τ j ^ μ j).prod *
          descendantBulkCoefficient (fun j => decide (Odd (dg j))) μ C := by
  rw [wordSum_def, Finset.smul_sum]
  simp only [← smul_mul_assoc]
  refine sum_mul_of_coordinates (K := ℂ) _ _
    (fun w => ((m.factorial : ℂ)⁻¹) • wordProd (dg ∘ w) (τ ∘ w))
    (fun w => C (List.ofFn w))
    (fun μ : Λ →₀ ℕ => ((μ.support.sort (· ≤ ·)).map fun j => τ j ^ μ j).prod)
    (fun μ => descendantBulkCoefficient (fun j => decide (Odd (dg j))) μ C) ?_
  intro f
  let L := f.toAddMonoidHom.toRatLinearMap
  have he (n : ℕ) (w : Fin n → Λ) (σ : Equiv.Perm (Fin n)) :
      L (C (List.ofFn (w ∘ σ))) = (bulkKoszulSign (dg ∘ w) σ : ℂ) * L (C (List.ofFn w)) := by
    rw [hperm, map_zsmul, zsmul_eq_mul]
  have hu := wordSum_eq_sum_finsupp_descendantBulkCoefficient hP dg τ hτ (fun w => L (C w)) he m
  rw [wordSum_def, Finset.smul_sum] at hu
  simp only [← smul_mul_assoc] at hu
  refine hu.trans (Finset.sum_congr rfl fun μ _ => ?_)
  rw [← descendantBulkCoefficient_map L (fun j => decide (Odd (dg j))) μ C]
  rfl

/-- The finite word evaluation with any prescribed suffix is the corresponding
truncated sum of bulk monomials on the finite alphabet. -/
theorem wordEval_bulk {I S : Type*} [LinearOrder I] [Ring S] [Algebra ℂ S] [Module ℚ S]
    {P : ZMod 2 → AddSubgroup S} (hP : IsSuperParity P) (deg : I → ℕ)
    (C : List (ℕ ×ₗ I) → S)
    (hsym : ∀ l x y r, C (l ++ x :: y :: r) =
      (if Odd (letterDeg deg x) ∧ Odd (letterDeg deg y) then (-1 : ℤ) else 1) •
        C (l ++ y :: x :: r))
    (s : Finset (ℕ ×ₗ I)) (K : ℕ) (t : ℕ ×ₗ I → S) (ht : ∀ j, t j ∈ P (letterDeg deg j))
    (u : List (ℕ ×ₗ I)) :
    wordEval deg C s K t u =
      ∑ m ∈ Finset.range (K + 1),
        ∑ μ ∈ (Finset.univ : Finset (Fin m → ↥s)).image
            (fun w => ∑ i : Fin m, Finsupp.single (w i) 1),
          ((μ.support.sort (· ≤ ·)).map fun j => t j.val ^ μ j).prod *
            descendantBulkCoefficient (fun j : ↥s => decide (Odd (letterDeg deg j.val))) μ
              (fun w => C (w.map Subtype.val ++ u)) := by
  rw [wordEval_def, wordSeries_def]
  refine Finset.sum_congr rfl fun m _ => ?_
  let dg := fun j : ↥s => letterDeg deg j.val
  let D := fun w : List ↥s => C (w.map Subtype.val ++ u)
  have hp (n : ℕ) (w : Fin n → ↥s) (σ : Equiv.Perm (Fin n)) :
      D (List.ofFn (w ∘ σ)) = bulkKoszulSign (dg ∘ w) σ • D (List.ofFn w) := by
    simp only [D, List.map_ofFn]
    exact C_ofFn_perm (letterDeg deg) C hsym u (fun i => (w i).val) σ
  have he := wordSum_algebra_coefficients hP dg (fun j => t j.val) (fun j => ht j.val) D hp m
  simp only [D, List.map_ofFn] at he
  refine he.trans ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext μ
  simp only [Finset.mem_image]

end HodgeAtoms.FormalRuling

namespace HodgeAtoms.FormalRuling
open Filter

/-- Equality in a separated ring can be tested in the quotients by any basis
of open two-sided ideals, in particular by homogeneous ideals. -/
theorem eq_of_open_quotients {A : Type*} [Ring A] [TopologicalSpace A] [T1Space A]
    (P : Ideal A → Prop)
    (hb : ∀ U ∈ nhds (0 : A), ∃ J : Ideal A, J.IsTwoSided ∧ P J ∧
      IsOpen (J : Set A) ∧ (J : Set A) ⊆ U)
    (x y : A) (h : ∀ (J : Ideal A) [J.IsTwoSided], P J → IsOpen (J : Set A) →
      Ideal.Quotient.mk J x = Ideal.Quotient.mk J y) : x = y := by
  by_contra hn
  have ho : IsOpen ({x - y}ᶜ : Set A) := isClosed_singleton.isOpen_compl
  obtain ⟨J,hJ,hp,hopen,hsub⟩ := hb _ (ho.mem_nhds (show (0 : A) ≠ x - y from
    Ne.symm (sub_ne_zero.mpr hn)))
  exact (hsub (Ideal.Quotient.eq.mp (h J hp hopen))) rfl

/-- In a quotient by an open ideal a convergent sum agrees with any finite
partial sum containing the support of the reduced family. -/
theorem hasSum_mod_open {A D : Type*} [Ring A] [TopologicalSpace A] [ContinuousSub A]
    {f : D → A} {x : A} (hx : HasSum f x)
    (J : Ideal A) [J.IsTwoSided] (ho : IsOpen (J : Set A))
    (s : Finset D) (hs : ∀ i, i ∉ s → f i ∈ J) :
    Ideal.Quotient.mk J x = ∑ i ∈ s, Ideal.Quotient.mk J (f i) := by
  classical
  have ht : Tendsto (fun t : Finset D => ∑ i ∈ t, f i) atTop (nhds x) := hx
  have hU := ho.mem_nhds (show x - x ∈ (J : Set A) by rw [sub_self]; exact J.zero_mem)
  obtain ⟨t, hst, he⟩ := ((eventually_ge_atTop s).and
    ((ht.sub_const x).eventually (p := fun a => a ∈ J) hU)).exists
  have eq : Ideal.Quotient.mk J (∑ i ∈ t, f i) = Ideal.Quotient.mk J x :=
    Ideal.Quotient.eq.mpr he
  rw [← eq, map_sum]
  exact (Finset.sum_subset hst fun i _ hi => Ideal.Quotient.eq_zero_iff_mem.mpr (hs i hi)).symm

end HodgeAtoms.FormalRuling

namespace HodgeAtoms.FormalRuling
open QRR
open scoped Classical

/-- The left derivative in the ruling convention appends its letter just
before the fixed suffix. This also covers the second derivative by taking
a one-letter suffix. -/
theorem bulk_derivative_suffix {X A : Type*} [LinearOrder X] [Ring A] [Module ℚ A]
    (d : X → ℤ) (C : List X → A)
    (hsym : ∀ l x y r, C (l ++ x :: y :: r) =
      (if Odd (d x) ∧ Odd (d y) then (-1 : ℤ) else 1) • C (l ++ y :: x :: r))
    (u : List X) (j : X) (m : X →₀ ℕ) :
    let odd := fun x => decide (Odd (d x))
    let next := m + Finsupp.single j 1
    let s := fun x => (d x : ZMod 2)
    (if ∀ x, s x = 1 → next x ≤ 1 then
      (-1 : A) ^ ((s j).val * m.sum (fun x e => if x < j then (s x).val * e else 0)) *
        (m j + 1 : ℕ) * descendantBulkCoefficient odd next (fun w => C (w ++ u))
    else 0) = descendantBulkCoefficient odd m (fun w => C (w ++ j :: u)) := by
  intro odd next s
  let e := fun x => if odd x then (1 : ℤ) else 0
  have ho (x) : Odd (e x) ↔ s x = 1 := by
    simp only [e, odd, decide_eq_true_eq, s, ZMod.intCast_eq_one_iff_odd]
    by_cases hx : Odd (d x) <;> simp [hx]
  have hp (x) : (s x).val = if s x = 1 then 1 else 0 := by
    rcases ZMod.eq_zero_or_eq_one (s x) with h | h
    · simp [h]
    · rw [ite_eq_left h]
      exact (ZMod.val_eq_one (by decide : 1 < 2) _).mpr h
  have hs (l : List X) (x y : X) (r : List X) :
      C (l ++ x :: y :: r ++ u) =
        ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          C (l ++ y :: x :: r ++ u) := by
    simp only [List.append_assoc, List.cons_append, odd, decide_eq_true_eq]
    rw [hsym l x y (r ++ u)]
    split <;> simp
  have hh := fourierLeft_descendantBulkCoefficient_snoc odd (fun w => C (w ++ u)) hs j m
  simp only [List.append_assoc, List.singleton_append, Int.cast_smul_eq_zsmul] at hh
  rw [← hh]
  change _ = fourierLeftBulkCoefficient e j m •
    descendantBulkCoefficient odd next (fun w => C (w ++ u))
  by_cases hv : ∀ x, s x = 1 → next x ≤ 1
  · have hn : ¬ ∃ x, Odd (e x) ∧ 1 < m x + Finsupp.single j 1 x := by
      rintro ⟨x, hx, hl⟩
      exact (hv x ((ho x).mp hx)).not_gt hl
    have hex : (if Odd (e j) then
        m.sum (fun i n => if i < j ∧ Odd (e i) then n else 0) else 0) =
        (s j).val * m.sum (fun x n => if x < j then (s x).val * n else 0) := by
      simp only [ho, hp]
      split
      · rw [one_mul]
        refine Finsupp.sum_congr fun i _ => ?_
        by_cases hlt : i < j <;> by_cases heq : s i = 1 <;> simp [hlt, heq]
      · rw [zero_mul]
    rw [ite_eq_left hv, fourierLeftBulkCoefficient_of_not_repeated e j m hn, hex, zsmul_eq_mul]
    push_cast <;> rfl
  · rw [ite_eq_right hv]
    push Not at hv
    obtain ⟨x, hx, hl⟩ := hv
    rw [fourierLeftBulkCoefficient_eq_zero_of_repeated_odd e j m ⟨x, (ho x).mpr hx, hl⟩, zero_smul]

end HodgeAtoms.FormalRuling

namespace HodgeAtoms.FormalRuling
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

/-- Bulk extraction preserves the total weight of each multiplicity vector,
also in the presence of a fixed suffix of derivative letters. -/
theorem bulk_suffix_weight {X A : Type*} [LinearOrder X] [Ring A] [Algebra ℂ A]
    [Module ℚ A] [SupercommutativeRing A]
    (hc : ∀ c : ℂ, algebraMap ℂ A c ∈ SupercommutativeRing.grading (A := A) (0, 0))
    (odd : X → Bool) (wt : X → ℤ) (z : ℤ) (C : List X → A)
    (hC : ∀ w, C w ∈ SupercommutativeRing.grading (A := A) (z - (w.map wt).sum, 0))
    (u : List X) (m : X →₀ ℕ) :
    descendantBulkCoefficient odd m (fun w => C (w ++ u)) ∈
      SupercommutativeRing.grading (A := A)
        (z - (m.sum (fun i n => (n : ℤ) * wt i) + (u.map wt).sum), 0) := by
  classical
  let G := SupercommutativeRing.grading (A := A)
  let _ : GradedRing G := SupercommutativeRing.graded
  have hq (a : ℤ × ZMod 2) (r : ℚ) (x : A) (hx : x ∈ G a) : r • x ∈ G a := by
    have he := map_rat_smul (LinearMap.toSpanSingleton ℂ A x) r (1 : ℂ)
    simp only [LinearMap.toSpanSingleton_apply, one_smul] at he
    rw [← he, Algebra.smul_def]
    have hz : algebraMap ℂ A (r • (1 : ℂ)) ∈ G 0 := hc _
    simpa only [zero_add] using SetLike.GradedMul.mul_mem hz hx
  by_cases hr : ∃ j ∈ m.support, odd j = true ∧ 1 < m j
  · rw [descendantBulkCoefficient_of_repeated _ _ _ hr]
    exact zero_mem _
  rw [descendantBulkCoefficient_eq_sum_words _ _ _ hr]
  refine hq _ _ _ (AddSubgroup.sum_mem _ fun w hw => hq _ _ _ ?_)
  have hm := (Multiset.coe_eq_coe.mpr (List.mem_permutations.mp
    (List.mem_toFinset.mp hw))).trans (Multiset.coe_toList _)
  have ht := hC (w ++ u)
  rw [List.map_append, List.sum_append, sum_map_of_toMultiset_eq_int w m wt hm] at ht
  exact ht

/-- A bulk monomial vanishes if it repeats an odd coordinate or has odd total
parity, provided the word values vanish in odd degree. -/
theorem bulk_invalid_or_odd {X A : Type*} [LinearOrder X] [AddCommGroup A] [Module ℚ A]
    (d : X → ℤ) (C : List X → A) (hC : ∀ w, Odd (w.map d).sum → C w = 0)
    (m : X →₀ ℕ)
    (h : (¬ ∀ j, (d j : ZMod 2) = 1 → m j ≤ 1) ∨
      Odd (m.sum fun j e => (d j : ZMod 2).val * e)) :
    descendantBulkCoefficient (fun j => decide (Odd (d j))) m C = 0 := by
  classical
  rcases h with h | h
  · push Not at h
    obtain ⟨j,hj,hj'⟩ := h
    exact descendantBulkCoefficient_of_repeated _ _ _
      ⟨j, Finsupp.mem_support_iff.mpr (by omega), decide_eq_true (ZMod.intCast_eq_one_iff_odd.mp hj), hj'⟩
  by_contra hn
  obtain ⟨w,hw,hnw⟩ := exists_evaluate_ne_zero_of_descendantBulkCoefficient_ne_zero _ _ _ hn
  have hm := (Multiset.coe_eq_coe.mpr (List.mem_permutations.mp
    (List.mem_toFinset.mp hw))).trans (Multiset.coe_toList _)
  apply hnw
  apply hC
  rw [sum_map_of_toMultiset_eq_int w m d hm, ← ZMod.intCast_eq_one_iff_odd]
  rw [← ZMod.natCast_eq_one_iff_odd] at h
  simp only [Finsupp.sum, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val] at h
  simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end HodgeAtoms.FormalRuling
