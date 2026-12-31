module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.supercommutative_ring
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import TauCeti.RingTheory.NovikovSeries.HomogeneousComponents
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.Algebra.DirectSum.Internal

public section

namespace HodgeAtoms.FormalRuling
open TauCeti TauCeti.NovikovSeries
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

variable {R H : Type*} [CommRing R] [AddCommMonoid H] {E : H →+ ℝ}
  (S : Subalgebra R (NovikovSeries R H E))

/-- The internal projection on a graded subalgebra is the ambient series projection. -/
theorem novikov_decompose_val (f : H → ℤ × ZMod 2)
    (G : ℤ × ZMod 2 → AddSubgroup S) [DirectSum.Decomposition G]
    (hG : ∀ w (x : S), x ∈ G w ↔ x.val ∈ gradeBy R E f w)
    (w : ℤ × ZMod 2) (x : S) :
    (DirectSum.decompose G x w : S).val = gradeProj R E f w x.val := by
  induction x using DirectSum.Decomposition.inductionOn G with
  | zero => simp
  | @homogeneous i y =>
    have hy := (hG i y.val).mp y.property
    by_cases hi : i = w
    · subst i
      rw [DirectSum.decompose_of_mem_same G y.property, gradeProj_eq_self_of_mem_gradeBy hy]
    · rw [DirectSum.decompose_of_mem_ne G y.property hi, gradeProj_eq_zero_of_mem_gradeBy hi hy]
      rfl
  | add x y hx hy =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
      Subalgebra.coe_add, Subalgebra.coe_add, map_add, hx, hy]

/-- For nonnegative energy the period filtration restricts to open homogeneous ideals. -/
theorem novikov_period_basis (hE : ∀ d, 0 ≤ E d) (f : H → ℤ × ZMod 2)
    (G : ℤ × ZMod 2 → AddSubgroup S) [GradedRing G]
    (hG : ∀ w (x : S), x ∈ G w ↔ x.val ∈ gradeBy R E f w) :
    ∀ U ∈ nhds (0 : S), ∃ J : Ideal S, J.IsTwoSided ∧ J.IsHomogeneous G ∧
      IsOpen (J : Set S) ∧ (J : Set S) ⊆ U := by
  intro U hU
  have hb := (hasBasis_nhds_zero (R := R) (N := E)).comap (Subtype.val : S → _)
  rw [show nhds (0 : S) = Filter.comap (Subtype.val : S → _)
    (nhds (0 : TauCeti.NovikovSeries R H E)) from nhds_subtype_eq_comap] at hU
  obtain ⟨C, _, hC⟩ := hb.mem_iff.mp hU
  let J : Ideal S :=
    { (periodFiltration R E C).comap S.val.toAddMonoidHom with
      smul_mem' := by
        intro x y hy
        have hx : x.val ∈ periodFiltration R E 0 :=
          mem_periodFiltration.mpr fun d hd => False.elim ((hE d).not_gt hd)
        change y.val ∈ periodFiltration R E C at hy
        change x.val * y.val ∈ periodFiltration R E C
        simpa only [zero_add] using mul_mem_periodFiltration hx hy }
  refine ⟨J, inferInstance, ?_, (isOpen_periodFiltration (R := R) (N := E) C).preimage
    (continuous_subtypeVal (p := fun x => x ∈ S)), hC⟩
  intro w x hx
  change (DirectSum.decompose G x w : S).val ∈ periodFiltration R E C
  rw [novikov_decompose_val S f G hG]
  exact gradeProj_mem_periodFiltration f w hx

/-- A finite-weight Novikov algebra has the even grading, complete weight spaces
and a basis of open homogeneous two-sided ideals. -/
theorem novikov_admissible (g : H →+ ℤ) (hE : ∀ d, 0 ≤ E d)
    (hS : ∀ x : NovikovSeries R H E, x ∈ S ↔ (g '' x.support).Finite) :
    ∃ s : SupercommutativeRing S,
      (∀ w (x : S), x ∈ s.grading w ↔ ∀ d, x.val.coeff d ≠ 0 → (g d, (0 : ZMod 2)) = w) ∧
      (letI := s.graded
       ∀ U ∈ nhds (0 : S), ∃ J : Ideal S, J.IsTwoSided ∧ J.IsHomogeneous s.grading ∧
         IsOpen (J : Set S) ∧ (J : Set S) ⊆ U) ∧
      (∀ w, IsComplete (s.grading w : Set S)) ∧
      (∀ c : R, algebraMap R S c ∈ s.grading (0, 0)) ∧
      (∀ w x, x ∈ s.grading (w, 1) → x * x = 0) := by
  let f : H →+ ℤ × ZMod 2 := g.prod 0
  let G : ℤ × ZMod 2 → AddSubgroup S := fun w =>
    (gradeBy R E f w).toAddSubgroup.comap S.val.toAddMonoidHom
  have hG : ∀ w (x : S), x ∈ G w ↔ x.val ∈ gradeBy R E f w := fun _ _ => Iff.rfl
  have hm : ∀ w (x : S), x ∈ G w ↔ ∀ d, x.val.coeff d ≠ 0 → (g d, (0 : ZMod 2)) = w := by
    intro w x
    rw [hG, mem_gradeBy_iff]
    exact ⟨fun h d hd => h (mem_support.mpr hd), fun h _ hd => h _ (mem_support.mp hd)⟩
  have hs : ⨆ w, gradeBy R E f w = S.toSubmodule := by
    ext x
    rw [mem_iSup_gradeBy_iff_finite]
    change _ ↔ x ∈ S
    rw [hS]
    constructor
    · intro h
      exact (h.image Prod.fst).subset fun _ ⟨d, hd, he⟩ => ⟨f d, ⟨d, hd, rfl⟩, he⟩
    · intro h
      exact (h.image (fun z => (z, (0 : ZMod 2)))).subset
        fun _ ⟨d, hd, he⟩ => ⟨g d, ⟨d, hd, rfl⟩, he⟩
  have hi : DirectSum.IsInternal G :=
    DirectSum.isInternal_submodule_comap_subtype (iSupIndep_gradeBy f) hs
  let _ : DirectSum.Decomposition G := hi.chooseDecomposition
  let gr : GradedRing G :=
    { one_mem := by
        change (1 : NovikovSeries R H E) ∈ gradeBy R E f 0
        exact SetLike.GradedOne.one_mem
      mul_mem := by
        intro i j x y hx hy
        change x.val * y.val ∈ gradeBy R E f (i + j)
        exact SetLike.GradedMul.mul_mem ((hG i x).mp hx) ((hG j y).mp hy) }
  have oddZero (i : ℤ × ZMod 2) (x : S) (hx : x ∈ G i) (hi : i.2 = 1) : x = 0 := by
    apply Subtype.ext
    apply NovikovSeries.ext
    intro d
    change x.val.coeff d = (0 : NovikovSeries R H E).coeff d
    rw [coeff_zero]
    by_contra hd
    exact zero_ne_one ((congrArg Prod.snd ((hm i x).mp hx d hd)).trans hi)
  let s : SupercommutativeRing S :=
    { grading := G
      graded := gr
      supercomm := by
        intro i j x y hx hy
        split
        · next h => rw [oddZero i x hx h.1, zero_mul, mul_zero, neg_zero]
        · exact mul_comm x y }
  refine ⟨s, hm, novikov_period_basis S hE f G hG, ?_, ?_, ?_⟩
  · intro w
    have him : (Subtype.val : S → _) '' (G w : Set S) =
        (gradeBy R E f w : Set (NovikovSeries R H E)) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact (hG w x).mp hx
      · intro x hx
        have hxS : x ∈ S := by
          change x ∈ S.toSubmodule
          rw [← hs]
          exact Submodule.mem_iSup_of_mem w hx
        exact ⟨⟨x, hxS⟩, (hG w _).mpr hx, rfl⟩
    change IsComplete (G w : Set S)
    apply isUniformEmbedding_subtypeVal.isUniformInducing.isComplete_iff.mp
    rw [him]
    exact (isClosed_gradeBy f w).isComplete
  · intro c
    change algebraMap R (NovikovSeries R H E) c ∈ gradeBy R E f (0, 0)
    rw [algebraMap_self_apply]
    simpa only [map_zero, Prod.mk_zero_zero] using single_mem_gradeBy (N := E) f 0 c
  · intro w x hx
    rw [oddZero (w, 1) x hx rfl, zero_mul]

/-- Vanishing of the constant coefficient gives topological nilpotence when
every nonzero exponent has positive energy. -/
theorem novikov_nilpotent_of_coeff_zero (hE : ∀ d, d ≠ 0 → 0 < E d)
    (x : S) (hx : x.val.coeff 0 = 0) : IsTopologicallyNilpotent x := by
  have hz (d : H) (hd : E d ≤ 0) : x.val.coeff d = 0 := by
    by_cases h : d = 0
    · exact h ▸ hx
    · exact False.elim ((hE d h).not_ge hd)
  let y : nonnegSubring R E := ⟨x.val, mem_nonnegSubring.mpr fun d hd => hz d hd.le⟩
  have hy : y ∈ posIdeal R E := mem_posIdeal.mpr hz
  unfold IsTopologicallyNilpotent
  apply tendsto_subtype_rng.mpr
  simpa only [IsTopologicallyNilpotent, Subalgebra.coe_pow, Subalgebra.coe_zero] using
    (show IsTopologicallyNilpotent x.val from isTopologicallyNilpotent_of_mem_posIdeal hy)

end HodgeAtoms.FormalRuling
