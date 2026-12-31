module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity.index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_boundary_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.omitted_face_multiplicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.profile_of_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.omitted_faces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.primitive_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.unit_relation
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# The facets of a circuit with a unit relation

The generators `(n i, w i)` of a circuit of a π-nonsingular cobordism satisfy, after projection, a
relation with coefficients `1` and `-1` and positive height. The lower and upper facets, their
projections, and the sum of the generators on one side are read off from this relation.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

/-- The vertical vectors in terms of generators whose projections satisfy a relation of nonzero
height. -/
theorem vertical_eq_sum_of_relation {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {g : ι → E × ℝ} {r : ι → ℝ} (hr : ∑ i, r i • (g i).1 = 0)
    (hh : ∑ i, r i * (g i).2 ≠ 0) (z : ℝ) :
    ((0 : E), z) = ∑ i, (z / (∑ i, r i * (g i).2) * r i) • g i := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    simp only [Prod.smul_fst, mul_smul]
    rw [← Finset.smul_sum, hr, smul_zero]
  · rw [Prod.snd_sum]
    simp only [Prod.smul_snd, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, div_mul_cancel₀ _ hh]

/-- A cone spanned by the only generator with a given property is spanned by the sum of the
generators with this property. -/
theorem hull_image_eq_of_unique {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    [Fintype ι] (i : N →+ V) (n : ι → N) (p : ι → Prop) [DecidablePred p] (j₀ : ι)
    (hp : ∀ j, p j ↔ j = j₀) :
    PointedCone.hull ℝ ((fun j => i (n j)) '' {j | p j}) =
      PointedCone.hull ℝ {i (∑ j, if p j then n j else 0)} := by
  classical
  have h1 : {j | p j} = {j₀} := Set.ext hp
  have h2 : ∑ j, (if p j then n j else 0) = n j₀ := by simp [hp]
  rw [h1, h2, Set.image_singleton]

variable {K : ConeComplex.{u}} {B : K.Cobordism} {c₀ : K.Cell}
  {σ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)} {ι : Type*} [Fintype ι]
  {n : ι → K.rays c₀ → ℤ} {w r : ι → ℝ} {z : ℝ}

/-- The maximal boundary cones of a circuit in a vertical direction omit one generator whose
coefficient has the opposite sign, before and after projection. -/
theorem ConeComplex.Cobordism.maximal_boundary_iff (hσ : σ ∈ (B.fan c₀).cones)
    (hg : LinearIndependent ℝ fun i => (K.cellLattice c₀ (n i), w i))
    (hσg : σ = PointedCone.hull ℝ (Set.range fun i => (K.cellLattice c₀ (n i), w i)))
    (hr : ∑ i, r i • K.cellLattice c₀ (n i) = 0) (hh : 0 < ∑ i, r i * w i)
    {S : Set ι} (hS : ∀ j, z * r j < 0 ↔ j ∈ S) (hSr : ∀ j ∈ S, ∀ j' ∈ S, r j = r j') :
    (∀ γ, Maximal (fun δ => δ ∈ fanBoundaryCones
        (Fan.ofCone (B.fan c₀).lattice ((B.fan c₀).isToricCone hσ)) (0, z)) γ ↔
      ∃ i ∈ S, γ = PointedCone.hull ℝ
        ((fun i => (K.cellLattice c₀ (n i), w i)) '' {j | j ≠ i})) ∧
    (∀ γ, Maximal (fun δ => δ ∈ (fun γ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ) =>
        γ.map (LinearMap.fst ℝ (K.rays c₀ → ℝ) ℝ)) '' fanBoundaryCones
        (Fan.ofCone (B.fan c₀).lattice ((B.fan c₀).isToricCone hσ)) (0, z)) γ ↔
      ∃ i ∈ S, γ = (PointedCone.hull ℝ
        ((fun i => (K.cellLattice c₀ (n i), w i)) '' {j | j ≠ i})).map
          (LinearMap.fst ℝ (K.rays c₀ → ℝ) ℝ)) := by
  have hu := vertical_eq_sum_of_relation (g := fun i => (K.cellLattice c₀ (n i), w i)) hr hh.ne' z
  have hQ : ∀ κ, κ ∈ fanBoundaryCones
      (Fan.ofCone (B.fan c₀).lattice ((B.fan c₀).isToricCone hσ)) (0, z) ↔
      κ.IsFaceOf σ ∧ ∃ j ∈ S, (K.cellLattice c₀ (n j), w j) ∉ κ := by
    intro κ
    rw [mem_fanBoundaryCones_ofCone_iff (B.fan c₀).lattice ((B.fan c₀).isToricCone hσ) hg hσg hu]
    refine and_congr_right fun _ => exists_congr fun j => and_congr_left fun _ => ?_
    rw [← hS j, div_mul_eq_mul_div, div_neg_iff]
    exact ⟨fun h => h.elim (fun h => absurd h.2 hh.not_gt) fun h => h.1, fun h => Or.inr ⟨h, hh⟩⟩
  refine ⟨fun γ => maximal_omit_iff hg hσg hQ, fun γ => ?_⟩
  refine maximal_map_omit_iff (ρ := r) hg hσg hQ _ (fun a ha => ?_) hSr
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hh
  exact exists_eq_mul_of_relation (i := K.cellLattice c₀) (n := n) (β := fun _ => 1) hg
    (fun _ => one_pos) (fun _ => (one_smul ℝ _).symm) hr hr0 ha

/-- The relations among the projected generators are the multiples of the given one. -/
theorem ConeComplex.relation_iff
    (hg : LinearIndependent ℝ fun i => (K.cellLattice c₀ (n i), w i))
    (hr : ∑ i, r i • K.cellLattice c₀ (n i) = 0) (hh : 0 < ∑ i, r i * w i) (a : ι → ℝ) :
    ∑ i, a i • K.cellLattice c₀ (n i) = 0 ↔ ∃ t : ℝ, ∀ i, a i = t * r i := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hh
  constructor
  · intro ha
    exact exists_eq_mul_of_relation (i := K.cellLattice c₀) (n := n) (β := fun _ => 1) hg
      (fun _ => one_pos) (fun _ => (one_smul ℝ _).symm) hr hr0 ha
  · rintro ⟨t, ht⟩
    simp only [ht, mul_smul]
    rw [← Finset.smul_sum, hr, smul_zero]

/-- The projected generators other than one with nonzero coefficient are independent. -/
theorem ConeComplex.linearIndependent_omit
    (hg : LinearIndependent ℝ fun i => (K.cellLattice c₀ (n i), w i))
    (hr : ∑ i, r i • K.cellLattice c₀ (n i) = 0) {j : ι} (hj : r j ≠ 0) :
    LinearIndependent ℝ fun k : {k // k ≠ j} => K.cellLattice c₀ (n k) :=
  linearIndependent_omit_of_relation (i := K.cellLattice c₀) (n := n) (β := fun _ => 1) hg
    (fun _ => one_pos) (fun _ => (one_smul ℝ _).symm) hr hj

/-- The projection of the facet omitting a generator with nonzero coefficient is regular. -/
theorem ConeComplex.Cobordism.isRegularCone_map_omit (hB : B.IsPiNonsingular)
    (hσ : σ ∈ (B.fan c₀).cones)
    (hg : LinearIndependent ℝ fun i => (K.cellLattice c₀ (n i), w i))
    (hσg : σ = PointedCone.hull ℝ (Set.range fun i => (K.cellLattice c₀ (n i), w i)))
    (hr : ∑ i, r i • K.cellLattice c₀ (n i) = 0) {j : ι} (hj : r j ≠ 0) :
    IsRegularCone (K.cellLattice c₀) ((PointedCone.hull ℝ
      ((fun i => (K.cellLattice c₀ (n i), w i)) '' {k | k ≠ j})).map
        (LinearMap.fst ℝ (K.rays c₀ → ℝ) ℝ)) := by
  have h1 := not_isPiDependent_omit_of_relation (i := K.cellLattice c₀) (n := n)
    (β := fun _ => 1) hg (fun _ => one_pos) (fun _ => (one_smul ℝ _).symm) hr hj
  have h2 := (B.fan c₀).mem_of_isFaceOf hσ (PointedCone.isFaceOf_hull_image hg hσg {k | k ≠ j})
  exact (ConeComplex.isPiNonsingularCone_iff.1
    (ConeComplex.Cobordism.isPiNonsingular_iff.1 hB c₀ _ h2 h1)).2

/-- The sum of the generators on one side is primitive. -/
theorem ConeComplex.Cobordism.isPrimitive_side_sum (hB : B.IsPiNonsingular)
    (hσ : σ ∈ (B.fan c₀).cones) (hn : ∀ i, TauCeti.IsPrimitive (n i))
    (hg : LinearIndependent ℝ fun i => (K.cellLattice c₀ (n i), w i))
    (hσg : σ = PointedCone.hull ℝ (Set.range fun i => (K.cellLattice c₀ (n i), w i)))
    (hr : ∑ i, r i • K.cellLattice c₀ (n i) = 0) {j : ι} (hj : r j ≠ 0)
    (p : ι → Prop) [DecidablePred p] (hpj : ¬ p j) (hp : ∃ i, p i) :
    TauCeti.IsPrimitive (∑ i, if p i then n i else 0) := by
  classical
  have hreg := ConeComplex.Cobordism.isRegularCone_map_omit hB hσ hg hσg hr hj
  have hS : (PointedCone.hull ℝ
      ((fun i => (K.cellLattice c₀ (n i), w i)) '' {k | k ≠ j})).map
        (LinearMap.fst ℝ (K.rays c₀ → ℝ) ℝ) =
      PointedCone.hull ℝ (Set.range fun k : {k // k ≠ j} => K.cellLattice c₀ (n k)) := by
    rw [map_hull_image, Set.image_eq_range]
    rfl
  obtain ⟨i₁, hi₁⟩ := hp
  have h := isPrimitive_sum_of_isRegularCone (n := fun k : {k // k ≠ j} => n k)
    (linkMult_isIntegralLattice_cellLattice c₀) hreg (fun k => hn k)
    (ConeComplex.linearIndependent_omit hg hr hj) hS
    (A := Finset.univ.filter fun k => p k.1)
    ⟨⟨i₁, fun h => hpj (h ▸ hi₁)⟩, by simpa using hi₁⟩
  rw [Finset.sum_filter] at h
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun k => if p k then n k else 0) j, ite_eq_right hpj,
    zero_add]
  exact h

/-- The primitive generators of a projected cone on one side are the given vectors. -/
theorem ConeComplex.sum_primitiveGenerator_side
    (hn : ∀ i, TauCeti.IsPrimitive (n i))
    (hg : LinearIndependent ℝ fun i => (K.cellLattice c₀ (n i), w i))
    (hr : ∑ i, r i • K.cellLattice c₀ (n i) = 0) {j : ι} (hj : r j ≠ 0)
    (p : ι → Prop) [DecidablePred p] (hpj : ¬ p j) {τ : PointedCone ℝ (K.rays c₀ → ℝ)}
    (hi : IsIntegralLattice (K.cellLattice c₀)) (hτ : IsToricCone (K.cellLattice c₀) τ)
    (hτp : τ = PointedCone.hull ℝ ((fun i => K.cellLattice c₀ (n i)) '' {i | p i})) :
    ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) hτ.fg, primitiveGenerator hi hτ ρ =
      ∑ i, if p i then n i else 0 := by
  classical
  have h1 := (ConeComplex.linearIndependent_omit hg hr hj).comp
    (fun i : {i // p i} => (⟨i.1, fun h => hpj (h ▸ i.2)⟩ : {k // k ≠ j}))
    (fun a b hab => Subtype.ext (congrArg (fun k => k.1) hab))
  rw [sum_primitiveGenerator_eq_of_hull (n := fun i : {i // p i} => n i) hi hτ (fun i => hn i) h1
    (by rw [hτp, Set.image_eq_range]; rfl), ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) n).symm

/-- The two sides of the relation have the same sum. -/
theorem ConeComplex.side_sum_eq (p : ι → Prop) [DecidablePred p]
    (hr : ∑ i, (if p i then (1 : ℝ) else -1) • K.cellLattice c₀ (n i) = 0) :
    ∑ i, (if p i then n i else 0) = ∑ i, if ¬ p i then n i else 0 := by
  have hinj : Function.Injective (K.cellLattice c₀) :=
    (linkMult_isIntegralLattice_cellLattice c₀).injective
  refine hinj (sub_eq_zero.1 ?_)
  rw [← map_sub, ← Finset.sum_sub_distrib, map_sum, ← hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i
  · simp [h]
  · simp [h]

/-- The sum of the generators on one side is positive in every coordinate when the circuit has a
point with this property. -/
theorem ConeComplex.Cobordism.side_sum_pos (hσ : σ ∈ (B.fan c₀).cones)
    (hσg : σ = PointedCone.hull ℝ (Set.range fun i => (K.cellLattice c₀ (n i), w i)))
    (p : ι → Prop) [DecidablePred p]
    (hr : ∑ i, (if p i then (1 : ℝ) else -1) • K.cellLattice c₀ (n i) = 0)
    (hmin : ∃ y ∈ σ, ∀ j, 0 < y.1 j) (j : K.rays c₀) :
    0 < K.cellLattice c₀ (∑ i, if p i then n i else 0) j := by
  have h0 : ∀ i, 0 ≤ K.cellLattice c₀ (n i) j := fun i =>
    gen_nonneg_aux B c₀ _ hσ (K.cellLattice c₀ (n i), w i)
      (hσg ▸ Submodule.subset_span ⟨i, rfl⟩) j
  have h1 : 0 < ∑ i, K.cellLattice c₀ (n i) j := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => h0 i) fun h => ?_
    have h2 : ∀ i, K.cellLattice c₀ (n i) j = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 i).1 h.symm i (Finset.mem_univ i)
    obtain ⟨y, hy, hpos⟩ := hmin
    rw [hσg] at hy
    refine (hpos j).not_ge ?_
    clear hpos
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact (h2 i).le
    | zero => exact le_rfl
    | add x y _ _ hx hy => exact add_nonpos hx hy
    | smul a x _ hx => exact mul_nonpos_of_nonneg_of_nonpos a.2 hx
  have h3 : ∑ i, (if p i then (1 : ℝ) else -1) * K.cellLattice c₀ (n i) j = 0 := by
    have h := congrFun hr j
    rw [Finset.sum_apply] at h
    exact h
  have h4 : K.cellLattice c₀ (∑ i, if p i then n i else 0) j =
      (∑ i, (if p i then (1 : ℝ) else -1) * K.cellLattice c₀ (n i) j +
        ∑ i, K.cellLattice c₀ (n i) j) / 2 := by
    rw [map_sum, Finset.sum_apply, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : p i
    · simp [h]
    · simp [h]
  rw [h4, h3, zero_add]
  exact half_pos h1

/-- The sum of the generators on one side lies in their cone. -/
theorem ConeComplex.side_sum_mem (p : ι → Prop) [DecidablePred p] :
    K.cellLattice c₀ (∑ i, if p i then n i else 0) ∈
      PointedCone.hull ℝ ((fun i => K.cellLattice c₀ (n i)) '' {i | p i}) := by
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h : p i
  · rw [ite_eq_left h]
    exact Submodule.subset_span ⟨i, h, rfl⟩
  · rw [ite_eq_right h, map_zero]
    exact Submodule.zero_mem _

end HodgeAtoms
