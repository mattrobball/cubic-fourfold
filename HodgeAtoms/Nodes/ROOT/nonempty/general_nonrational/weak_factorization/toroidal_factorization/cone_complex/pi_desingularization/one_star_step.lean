module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity.index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.toricRay_map_fst_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.minimal_singular_face_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_preserves_cobordism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center_centers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_pi_profile_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.circuit_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.codefinite.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.natAbs_det
import Mathlib.LinearAlgebra.Determinant
import TauCeti.Geometry.Toric.Algebraic.Ray.Generation
import TauCeti.Geometry.Toric.Algebraic.Ray.Face
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Group.Subgroup.Finsupp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.pi_multiplicity_eq_one_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_pi_circuit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_order.api
/-!
# One rational star subdivision step of a cobordism

`ConeComplex.Cobordism.IsOneStarStep` is one star subdivision at a rational vector in the relative
interior of a cone that is not a boundary cone. Such a step exists at every rational vector in the
relative interior of a π-dependent or π-singular cone that is not a boundary cone; it keeps the
π-nonsingular cones, the boundaries and projectivity (Abramovich, Matsuki, Rashid,
arXiv:math/9803126v2, §5).
-/

public section

namespace HodgeAtoms

universe u

open TauCeti.Toric Filter Topology
open scoped TensorProduct

/-- One rational star subdivision step between two simplicial cobordisms over `K`: the fans of
`C` are the rational star subdivision of the fans of `B` at the vector `v` in the relative
interior of the cone `δ`, in the minimal supporting cell `c₀`, with `δ` in neither the lower
nor the upper boundary. -/
def ConeComplex.Cobordism.IsOneStarStep {K : ConeComplex.{u}} (B C : K.Cobordism) : Prop :=
  ∃ (c₀ : K.Cell) (δ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)) (v : (K.rays c₀ → ℝ) × ℝ),
    B.IsRationalStarSubdivisionAt (fun c => C.fan c) c₀ δ v ∧
    δ ∈ (B.fan c₀).cones ∧
    v ∈ δ ∧
    (∀ τ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ), τ.IsFaceOf δ → τ ≠ δ → v ∉ τ) ∧
    v ≠ 0 ∧
    δ ∉ fanBoundaryCones (B.fan c₀) (0, -1) ∧
    δ ∉ fanBoundaryCones (B.fan c₀) (0, 1)

/-- The projection of a face of a π-independent cone is a face of the projection. -/
private theorem profileDecreaseBlock_isFaceOf_map_fst {E : Type*} [AddCommGroup E]
    [Module ℝ E] {γ η : PointedCone ℝ (E × ℝ)} (hγ : γ.IsFaceOf η)
    (hγind : ¬ IsPiDependent γ) (hηind : ¬ IsPiDependent η) :
    (γ.map (LinearMap.fst ℝ E ℝ)).IsFaceOf (η.map (LinearMap.fst ℝ E ℝ)) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := PointedCone.mem_map.1 hy
    exact PointedCone.mem_map.2 ⟨z, hγ.le hz, rfl⟩
  · intro x y a hx hy ha hxy
    obtain ⟨p, hp, rfl⟩ := PointedCone.mem_map.1 hx
    obtain ⟨q, hq, rfl⟩ := PointedCone.mem_map.1 hy
    obtain ⟨r, hr, hfr⟩ := PointedCone.mem_map.1 hxy
    have hinj : Set.InjOn Prod.fst (η : Set (E × ℝ)) := by
      simpa only [isPiDependent_iff, not_not] using hηind
    have hfr' : r.1 = a • p.1 + q.1 := hfr
    have heq : a • p + q = r := by
      refine hinj (add_mem (η.smul_mem ha.le hp) hq) (hγ.le hr) ?_
      simp [Prod.fst_add, Prod.smul_fst, hfr']
    have hpγ : p ∈ γ := hγ.mem_of_smul_add_mem hp hq ha (heq.symm ▸ hr)
    exact PointedCone.mem_map.2 ⟨p, hpγ, rfl⟩

/-- A boundary cone of a cobordism fan is π-independent. -/
theorem ConeComplex.Cobordism.not_isPiDependent_of_mem_fanBoundaryCones {K : ConeComplex.{u}}
    {B : K.Cobordism} {c : K.Cell} {σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} {u : (K.rays c → ℝ) × ℝ}
    (hu1 : u.1 = 0) (hu2 : u.2 ≠ 0)
    (hσ : σ ∈ fanBoundaryCones (B.fan c) u) : ¬ IsPiDependent σ := by
  classical
  obtain ⟨hσmem, p, hpσ, hprel, hev⟩ := mem_fanBoundaryCones.1 hσ
  have hσsimp : σ.IsSimplicial := B.isSimplicial c σ hσmem
  have hsal : (σ : ConvexCone ℝ ((K.rays c → ℝ) × ℝ)).Salient :=
    ((B.fan c).isToricCone hσmem).salient
  haveI : Finite (ToricRay σ) := ToricRay.finite_of_fg ((B.fan c).isToricCone hσmem).fg
  haveI : Fintype (ToricRay σ) := Fintype.ofFinite _
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  have hlin : LinearIndependent ℝ gen :=
    linearIndependent_rayGen_of_isSimplicial hσsimp hsal hgen
  have hσeq : σ = PointedCone.hull ℝ (Set.range gen) :=
    hull_range_rayGen_of_isSimplicial hσsimp hsal hgen
  intro hdep
  obtain ⟨α, -, hαnn, hαeq⟩ :=
    (_root_.PointedCone.mem_hull_image_iff_sum (v := gen)
      (A := Set.univ)).1 (by rwa [Set.image_univ, ← hσeq])
  have hαpos : ∀ i, 0 < α i := by
    intro i
    rcases (hαnn i).eq_or_lt with h0 | hpos
    · exfalso
      have hpface : p ∈ faceOfRays σ {j | j ≠ i} := by
        refine (mem_faceOfRays_iff_sum _ _ hsal hgen).2 ⟨α, ?_, hαnn, hαeq⟩
        intro j hj
        simp only [Set.mem_setOf_eq, not_not] at hj
        rw [hj]
        exact h0.symm
      have hne : faceOfRays σ {j | j ≠ i} ≠ σ := by
        intro heq
        have hmem : gen i ∈ faceOfRays σ {j | j ≠ i} :=
          heq.symm ▸ i.val.isFaceOf.le ((hgen i).1)
        exact absurd ((rayGen_mem_faceOfRays_iff hσsimp hsal _ i hgen).1 hmem) (by simp)
      exact hprel _ (faceOfRays_isFaceOf hσsimp hsal _) hne hpface
    · exact hpos
  obtain ⟨t, htne, -, htrel⟩ := exists_relation_of_isPiDependent_hull hlin
    (w := gen) (y := gen) (α := fun _ => 1) (fun _ => one_pos)
    (fun _ => by simp) (S := Set.univ) (by rwa [Set.image_univ, ← hσeq])
  set s : ℝ := ∑ i, t i * (gen i).2 with hsdef
  have hd : (∑ i, t i • gen i) = ((0 : (K.rays c → ℝ)), s) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst]
      exact htrel
    · simp only [Prod.snd_sum, Prod.smul_snd, hsdef, smul_eq_mul]
  have hs0 : s ≠ 0 := by
    intro hs
    apply htne
    have hsum0 : ∑ i, t i • gen i = 0 := by
      rw [hd, hs]
      exact Prod.ext rfl rfl
    exact funext (Fintype.linearIndependent_iff.1 hlin t hsum0)
  set cc : ℝ := s / u.2 with hcdef
  have hcc : cc ≠ 0 := div_ne_zero hs0 hu2
  have hcc2 : (0 : ℝ) < cc ^ 2 := by positivity
  have hA : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i, 0 < α i + η * (cc * t i) := by
    have h1 : ∀ i, ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < α i + η * (cc * t i) := by
      intro i
      have hlim : Tendsto (fun η : ℝ => α i + η * (cc * t i)) (𝓝 0) (𝓝 (α i)) := by
        have hcont : Continuous (fun η : ℝ => α i + η * (cc * t i)) := by fun_prop
        simpa using hcont.tendsto (0 : ℝ)
      exact (hlim.eventually (Ioi_mem_nhds (hαpos i))).filter_mono nhdsWithin_le_nhds
    exact eventually_all.2 h1
  have hB : ∀ᶠ η : ℝ in 𝓝[>] 0, p + (η * cc ^ 2) • u ∉ (B.fan c).support := by
    have htend : Tendsto (fun η : ℝ => η * cc ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hcont : Continuous (fun η : ℝ => η * cc ^ 2) := by fun_prop
        have h := hcont.tendsto (0 : ℝ)
        simp only [zero_mul] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with η hη
        exact mul_pos hη hcc2
    exact htend.eventually hev
  obtain ⟨η, hηA, hηB⟩ := (hA.and hB).exists
  have hpt : p + (η * cc ^ 2) • u ∈ σ := by
    have hsum : p + (η * cc ^ 2) • u =
        ∑ i, (α i + η * (cc * t i)) • gen i := by
      have hdir : (η * cc ^ 2) • u = η • (cc • ∑ i, t i • gen i) := by
        rw [hd]
        refine Prod.ext ?_ ?_
        · simp [hu1]
        · simp only [Prod.smul_snd, smul_eq_mul]
          rw [hcdef]
          field_simp
      rw [hdir, ← hαeq, smul_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [add_smul, smul_smul]
      congr 1
      congr 1
      ring
    rw [hsum]
    exact sum_mem fun i _ => σ.smul_mem (le_of_lt (hηA i)) (i.val.isFaceOf.le ((hgen i).1))
  exact hηB ((B.fan c).mem_support.2 ⟨σ, hσmem, hpt⟩)

/-- A rational star subdivision fan exists at a nonzero rational interior point of a cone
of a simplicial fan. -/
private theorem profileDecreaseBlock_exists_fan_star {N V : Type*} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : TauCeti.Toric.Fan i}
    (hΦsimp : ∀ δ ∈ Φ.cones, δ.IsSimplicial) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    {v : V} (hvσ : v ∈ σ) (hvrel : ∀ τ : PointedCone ℝ V, τ.IsFaceOf σ → τ ≠ σ → v ∉ τ)
    (hvne : v ≠ 0) (hvr : ∃ n : N, ∃ k : ℕ, k ≠ 0 ∧ i n = (k : ℝ) • v) :
    ∃ Φ' : TauCeti.Toric.Fan i, IsFanRationalStarSubdivision Φ Φ' σ v := by
  classical
  obtain ⟨n₀, k₀, hk₀, hn₀⟩ := hvr
  have hk₀pos : (0 : ℝ) < k₀ := by exact_mod_cast Nat.pos_of_ne_zero hk₀
  have hcone_eq : PointedCone.hull ℝ {v} = PointedCone.hull ℝ {i n₀} := by
    rw [hn₀]
    ext x
    simp only [PointedCone.mem_hull_singleton]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t / (k₀ : ℝ), div_nonneg ht (Nat.cast_nonneg _),
        by rw [smul_smul, div_mul_cancel₀ _ (ne_of_gt hk₀pos)]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t * (k₀ : ℝ), mul_nonneg ht (Nat.cast_nonneg _), mul_smul t (k₀ : ℝ) v⟩
  have hvγ : ∀ {τ γ : PointedCone ℝ V}, τ ∈ Φ.cones → σ ≤ τ → γ.IsFaceOf τ →
      ¬σ ≤ γ → v ∉ γ := by
    intro τ γ hτ hστ hγ hσγ hvγmem
    have hσface : σ.IsFaceOf τ := Φ.isFaceOf_of_le hτ hσ hστ
    have hproper : σ ⊓ γ ≠ σ := fun heq => hσγ (heq ▸ inf_le_right)
    exact hvrel (σ ⊓ γ) (PointedCone.IsFaceOf.inf_of_le hγ hσface.le) hproper
      ⟨hvσ, hvγmem⟩
  have hsup : ∀ γ : PointedCone ℝ V, γ ⊔ PointedCone.hull ℝ {v} =
      PointedCone.hull ℝ ((γ : Set V) ∪ {v}) := by
    intro γ
    apply le_antisymm
    · refine sup_le ?_ ?_
      · exact Set.subset_union_left.trans PointedCone.subset_hull
      · exact pointedHull_le_of_subset
          (Set.singleton_subset_iff.2 (PointedCone.subset_hull (Set.mem_union_right _ rfl)))
    · have hv1 : v ∈ γ ⊔ PointedCone.hull ℝ {v} :=
        (SetLike.le_def.1 (le_sup_right (a := γ) (b := PointedCone.hull ℝ {v})))
          (PointedCone.subset_hull (Set.mem_singleton v))
      exact pointedHull_le_of_subset
        (Set.union_subset
          (SetLike.le_def.1 (le_sup_left (a := γ) (b := PointedCone.hull ℝ {v})))
          (Set.singleton_subset_iff.2 hv1))
  have hdecomp : ∀ {γ : PointedCone ℝ V} {x : V},
      x ∈ γ ⊔ PointedCone.hull ℝ {v} →
      ∃ x₀ ∈ γ, ∃ t : ℝ, 0 ≤ t ∧ x = x₀ + t • v := by
    intro γ x hx
    rw [hsup γ] at hx
    obtain ⟨c, hcsupp, hcnn, hcsum⟩ := PointedCone.mem_hull_set.1 hx
    refine ⟨∑ m ∈ c.support.filter (· ∈ γ), c m • m, ?_,
      ∑ m ∈ c.support.filter (· ∉ γ), c m, ?_, ?_⟩
    · exact sum_mem fun m hm => γ.smul_mem (hcnn m) (Finset.mem_filter.1 hm).2
    · exact Finset.sum_nonneg fun m _ => hcnn m
    · rw [← hcsum]
      show c.sum (fun m r => r • m) =
        (∑ m ∈ c.support.filter (· ∈ γ), c m • m) +
          (∑ m ∈ c.support.filter (· ∉ γ), c m) • v
      rw [show c.sum (fun m r => r • m) = ∑ m ∈ c.support, c m • m from rfl,
        Finset.sum_smul, ← Finset.sum_filter_add_sum_filter_not c.support (fun m : V => m ∈ γ)]
      refine congrArg₂ _ rfl ?_
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm2 := hcsupp (Finset.mem_coe.2 (Finset.mem_filter.1 hm).1)
      have hmv : m = v := by
        rcases hm2 with h | h
        · exact absurd h (Finset.mem_filter.1 hm).2
        · exact Set.mem_singleton_iff.1 h
      rw [hmv]
  have hvspan : ∀ {τ γ : PointedCone ℝ V}, τ ∈ Φ.cones → σ ≤ τ → γ.IsFaceOf τ →
      ¬σ ≤ γ → v ∉ Submodule.span ℝ (γ : Set V) := by
    intro τ γ hτ hστ hγ hσγ hvspan
    have hσface : σ.IsFaceOf τ := Φ.isFaceOf_of_le hτ hσ hστ
    obtain ⟨s, hsfin, hsli, hshull⟩ := hΦsimp σ hσ
    haveI : Fintype s := hsfin.fintype
    have hli : LinearIndependent ℝ ((↑) : s → V) :=
      (linearIndepOn_id_range_iff Subtype.coe_injective).1 (by
        rw [Subtype.range_coe]
        exact hsli)
    have hvσ0 : v ∈ σ := hvσ
    rw [← hshull] at hvσ
    obtain ⟨c, -, hcnn, hcsum⟩ :=
      (_root_.PointedCone.mem_hull_image_iff_sum (v := ((↑) : s → V))
        (A := Set.univ)).1 (by rwa [Set.image_univ, Subtype.range_coe])
    have hcpos : ∀ j, 0 < c j := by
      intro j
      rcases (hcnn j).eq_or_lt with h0 | hpos
      · exfalso
        have hface : (PointedCone.hull ℝ (((↑) : s → V) '' {x : s | x ≠ j})).IsFaceOf σ := by
          rw [← hshull]
          refine PointedCone.isFaceOf_hull_image hli ?_ _
          exact congrArg (PointedCone.hull ℝ) Subtype.range_coe.symm
        have hproper : PointedCone.hull ℝ (((↑) : s → V) '' {x : s | x ≠ j}) ≠ σ := by
          intro heq
          have hmem : ((j : s) : V) ∈
              PointedCone.hull ℝ (((↑) : s → V) '' {x : s | x ≠ j}) := by
            rw [heq]
            exact hshull ▸ PointedCone.subset_hull j.2
          obtain ⟨d, hd0, hdnn, hdsum⟩ :=
            (_root_.PointedCone.mem_hull_image_iff_sum).1 hmem
          have hsingle : ∑ i, ((Pi.single j (1 : ℝ) : s → ℝ)) i • ((i : s) : V) = ((j : s) : V) := by
            simp [Pi.single_apply]
          have hdeq : ∀ i, d i = (Pi.single j (1 : ℝ) : s → ℝ) i := by
            have h0 := (Fintype.linearIndependent_iff.1 hli) (d - (Pi.single j (1 : ℝ) : s → ℝ)) (by
              simp [sub_smul, Finset.sum_sub_distrib, hdsum, hsingle])
            intro i
            exact sub_eq_zero.1 (by simpa [Pi.sub_apply] using h0 i)
          have hdj : d j = 0 := hd0 j (by simp)
          rw [hdeq j] at hdj
          simp at hdj
        have hvmem : v ∈ PointedCone.hull ℝ (((↑) : s → V) '' {x : s | x ≠ j}) :=
          (_root_.PointedCone.mem_hull_image_iff_sum).2 ⟨c, fun x hx => by
            simp only [Set.mem_setOf_eq, not_not] at hx
            rw [hx]
            exact h0.symm, hcnn, hcsum⟩
        exact hvrel _ hface hproper hvmem
      · exact hpos
    have hvspan' : v ∈ Submodule.span ℝ ((σ ⊓ γ : PointedCone ℝ V) : Set V) :=
      span_inf_span_le_of_isFaceOf (hΦsimp τ hτ) hσface hγ
        ⟨Submodule.subset_span hvσ0, hvspan⟩
    have hfaceeq : σ ⊓ γ =
        PointedCone.hull ℝ (((↑) : s → V) '' {x : s | ((x : s) : V) ∈ σ ⊓ γ}) := by
      apply le_antisymm
      · intro y hy
        have hyσ : y ∈ σ := hy.1
        rw [← hshull] at hyσ
        obtain ⟨d, hd0, hdnn, hdsum⟩ :=
          (_root_.PointedCone.mem_hull_image_iff_sum (v := ((↑) : s → V))
            (A := Set.univ)).1 (by rwa [Set.image_univ, Subtype.range_coe])
        refine (_root_.PointedCone.mem_hull_image_iff_sum).2 ⟨d, ?_, hdnn, hdsum⟩
        intro x hx
        by_contra hdx
        have hdxpos : 0 < d x := lt_of_le_of_ne (hdnn x) (Ne.symm hdx)
        have hsplit : y = d x • ((x : s) : V) +
            ∑ j ∈ Finset.univ.erase x, d j • ((j : s) : V) := by
          rw [← hdsum]
          exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)).symm
        have hrest : (∑ j ∈ Finset.univ.erase x, d j • ((j : s) : V)) ∈ σ :=
          sum_mem fun j _ => σ.smul_mem (hdnn j)
            (hshull ▸ PointedCone.subset_hull j.2)
        have hxmem : ((x : s) : V) ∈ σ ⊓ γ :=
          (PointedCone.IsFaceOf.inf_of_le hγ hσface.le).mem_of_smul_add_mem
            (hshull ▸ PointedCone.subset_hull x.2) hrest hdxpos (hsplit ▸ hy)
        exact hx hxmem
      · exact pointedHull_le_of_subset (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := hy
          exact hx)
    rw [hfaceeq] at hvspan'
    have hvspan'' : v ∈ Submodule.span ℝ
        (((↑) : s → V) '' {x : s | ((x : s) : V) ∈ σ ⊓ γ}) := by
      refine Submodule.span_le.2 (fun y hy => ?_) hvspan'
      obtain ⟨c, hcsupp, hcnn, hcsum⟩ := PointedCone.mem_hull_set.1 hy
      rw [← hcsum]
      show (∑ m ∈ c.support, c m • m) ∈
        Submodule.span ℝ (((↑) : s → V) '' {x : s | ((x : s) : V) ∈ σ ⊓ γ})
      exact sum_mem fun m hm => Submodule.smul_mem _ _
        (Submodule.subset_span (hcsupp (Finset.mem_coe.2 hm)))
    obtain ⟨l', hl'supp, hl'⟩ :=
      (Finsupp.mem_span_image_iff_linearCombination ℝ).1 hvspan''
    have hcomboσ : Finsupp.linearCombination ℝ ((↑) : s → V)
        (Finsupp.equivFunOnFinite.symm (fun j => (c j : ℝ))) = v := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _
        (fun j => by simp), ← hcsum]
      exact Finset.sum_congr rfl fun j _ => by rfl
    have hfin_eq : Finsupp.equivFunOnFinite.symm (fun j => (c j : ℝ)) = l' := by
      have hinj := LinearMap.ker_eq_bot.1 (linearIndependent_iff_ker.1 hli)
      exact hinj (hcomboσ.trans hl'.symm)
    obtain ⟨j, hjS⟩ : ∃ j : s, ((j : s) : V) ∉ σ ⊓ γ := by
      by_contra hcon
      push_neg at hcon
      refine hσγ ?_
      have hle : PointedCone.hull ℝ s ≤ σ ⊓ γ :=
        pointedHull_le_of_subset (fun y hy => hcon ⟨y, hy⟩)
      exact le_trans (hshull ▸ hle) inf_le_right
    have h1 : (c j : ℝ) = 0 := by
      have h2 := congrFun (congrArg DFunLike.coe hfin_eq) j
      change (c j : ℝ) = l' j at h2
      rw [h2]
      exact Finsupp.notMem_support_iff.1 (fun hjmem => hjS (hl'supp hjmem))
    have hne : ((c j : ℝ) ≠ 0) := by exact_mod_cast (hcpos j).ne'
    exact hne h1
  have hfacejoin : ∀ {τ₁ γ₁ γ₂ : PointedCone ℝ V}, τ₁ ∈ Φ.cones → σ ≤ τ₁ →
      γ₁.IsFaceOf τ₁ → ¬σ ≤ γ₁ → γ₂.IsFaceOf γ₁ →
      (γ₂ ⊔ PointedCone.hull ℝ {v}).IsFaceOf (γ₁ ⊔ PointedCone.hull ℝ {v}) := by
    intro τ₁ γ₁ γ₂ hτ₁ hστ₁ hγ₁ hσγ₁ hγ₂
    refine ⟨sup_le (le_trans hγ₂.le le_sup_left) le_sup_right, ?_⟩
    intro x y a hx hy ha hxy
    obtain ⟨x₀, hx₀, s, hs, hxeq⟩ := hdecomp hx
    obtain ⟨y₀, hy₀, t, ht, hyeq⟩ := hdecomp hy
    obtain ⟨w, hw, u, hu, hweq⟩ := hdecomp hxy
    have e1 : a • x + y = (a • x₀ + y₀) + (a * s + t) • v := by
      rw [hxeq, hyeq]
      module
    have e2 : (a • x₀ + y₀) - w = (u - (a * s + t)) • v := by
      have heq : (a • x₀ + y₀) + (a * s + t) • v = w + u • v := e1.symm.trans hweq
      calc (a • x₀ + y₀) - w = ((a • x₀ + y₀) + (a * s + t) • v) - w - (a * s + t) • v := by
            module
        _ = (u - (a * s + t)) • v := by rw [heq]; module
    have hcoeff : u - (a * s + t) = 0 := by
      by_contra hne
      have hmem : v ∈ Submodule.span ℝ (γ₁ : Set V) := by
        have h1 : (a • x₀ + y₀) - w ∈ Submodule.span ℝ (γ₁ : Set V) :=
          Submodule.sub_mem _ (Submodule.subset_span (add_mem (γ₁.smul_mem ha.le hx₀) hy₀))
            (Submodule.subset_span (hγ₂.le hw))
        rw [e2] at h1
        have h2 := Submodule.smul_mem _ ((u - (a * s + t))⁻¹) h1
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
      exact hvspan hτ₁ hστ₁ hγ₁ hσγ₁ hmem
    have hw_eq : a • x₀ + y₀ = w := by
      have : (a • x₀ + y₀) - w = 0 := by rw [e2, hcoeff]; simp
      exact sub_eq_zero.1 this
    have hx₀γ₂ : x₀ ∈ γ₂ := hγ₂.mem_of_smul_add_mem hx₀ hy₀ ha (hw_eq ▸ hw)
    rw [hxeq]
    exact add_mem
      ((SetLike.le_def.1 (le_sup_left (a := γ₂) (b := PointedCone.hull ℝ {v})))
        hx₀γ₂)
      ((SetLike.le_def.1 (le_sup_right (a := γ₂) (b := PointedCone.hull ℝ {v})))
        ((PointedCone.hull ℝ {v}).smul_mem hs (PointedCone.subset_hull rfl)))
  have hγfacejoin : ∀ {τ γ : PointedCone ℝ V}, τ ∈ Φ.cones → σ ≤ τ →
      γ.IsFaceOf τ → ¬σ ≤ γ → γ.IsFaceOf (γ ⊔ PointedCone.hull ℝ {v}) := by
    intro τ γ hτ hστ hγ hσγ
    refine ⟨le_sup_left, ?_⟩
    intro x y a hx hy ha hxy
    obtain ⟨x₀, hx₀, s, hs, hxeq⟩ := hdecomp hx
    obtain ⟨y₀, hy₀, t, ht, hyeq⟩ := hdecomp hy
    have h1 : a • x₀ + y₀ ∈ γ := add_mem (γ.smul_mem ha.le hx₀) hy₀
    have heq : a • x + y = (a • x₀ + y₀) + (a * s + t) • v := by
      rw [hxeq, hyeq]
      module
    have hst : a * s + t = 0 := by
      by_contra hne
      have hmem : v ∈ Submodule.span ℝ (γ : Set V) := by
        have h2 : (a * s + t) • v ∈ Submodule.span ℝ (γ : Set V) := by
          have h := Submodule.sub_mem (p := Submodule.span ℝ (γ : Set V))
            (Submodule.subset_span hxy) (Submodule.subset_span h1)
          rwa [heq, add_sub_cancel_left] at h
        have h3 := Submodule.smul_mem _ ((a * s + t)⁻¹) h2
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3
      exact hvspan hτ hστ hγ hσγ hmem
    have hs0 : s = 0 := by
      have h1 : a * s = 0 :=
        (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le hs) ht).1 hst |>.1
      exact (smul_eq_zero.1 h1).resolve_left ha.ne'
    rw [hxeq, hs0]
    simpa using hx₀
  have hhulltoric : IsToricCone i (PointedCone.hull ℝ {v}) := by
    rw [hcone_eq]
    exact isToricCone_hull_singleton i n₀
  have hDform : ∀ {τ γ D : PointedCone ℝ V}, τ ∈ Φ.cones → σ ≤ τ →
      γ.IsFaceOf τ → ¬σ ≤ γ → D.IsFaceOf (γ ⊔ PointedCone.hull ℝ {v}) →
      (D ⊓ γ).IsFaceOf γ ∧ (D = D ⊓ γ ∨ D = (D ⊓ γ) ⊔ PointedCone.hull ℝ {v}) := by
    intro τ γ D hτ hστ hγ hσγ hD
    have hγface : γ.IsFaceOf (γ ⊔ PointedCone.hull ℝ {v}) := by
      refine ⟨le_sup_left, ?_⟩
      intro x y a hx hy ha hxy
      obtain ⟨x₀, hx₀, s, hs, hxeq⟩ := hdecomp hx
      obtain ⟨y₀, hy₀, t, ht, hyeq⟩ := hdecomp hy
      have h1 : a • x₀ + y₀ ∈ γ := add_mem (γ.smul_mem ha.le hx₀) hy₀
      have heq : a • x + y = (a • x₀ + y₀) + (a * s + t) • v := by
        rw [hxeq, hyeq]
        module
      have hst : a * s + t = 0 := by
        by_contra hne
        have hmem : v ∈ Submodule.span ℝ (γ : Set V) := by
          have h2 : (a * s + t) • v ∈ Submodule.span ℝ (γ : Set V) := by
            have h := Submodule.sub_mem (p := Submodule.span ℝ (γ : Set V))
              (Submodule.subset_span hxy) (Submodule.subset_span h1)
            rwa [heq, add_sub_cancel_left] at h
          have h3 := Submodule.smul_mem _ ((a * s + t)⁻¹) h2
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3
        exact hvspan hτ hστ hγ hσγ hmem
      have hs0 : s = 0 := by
        have h1 : a * s = 0 :=
          (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le hs) ht).1 hst |>.1
        exact (smul_eq_zero.1 h1).resolve_left ha.ne'
      rw [hxeq, hs0]
      simpa using hx₀
    have hDγ : (D ⊓ γ).IsFaceOf γ :=
      inf_comm γ D ▸ PointedCone.IsFaceOf.inf_of_le hD hγface.le
    have hx₀D : ∀ {x₀ : V} {t : ℝ}, x₀ ∈ γ → t • v ∈ γ ⊔ PointedCone.hull ℝ {v} →
        x₀ + t • v ∈ D → x₀ ∈ D := by
      intro x₀ t hx₀ ht hxD
      refine hD.mem_of_smul_add_mem
        ((SetLike.le_def.1 (le_sup_left (a := γ) (b := PointedCone.hull ℝ {v}))) hx₀)
        ht one_pos ?_
      rwa [one_smul]
    refine ⟨hDγ, ?_⟩
    by_cases hvD : v ∈ D
    · right
      apply le_antisymm
      · intro x hx
        obtain ⟨x₀, hx₀, t, ht, hxeq⟩ := hdecomp (hD.le hx)
        have hx₀D' : x₀ ∈ D := hx₀D hx₀
          ((SetLike.le_def.1 (le_sup_right (a := γ) (b := PointedCone.hull ℝ {v})))
            (PointedCone.mem_hull_singleton.2 ⟨t, ht, rfl⟩)) (hxeq ▸ hx)
        rw [hxeq]
        exact add_mem
          ((SetLike.le_def.1 (le_sup_left (a := D ⊓ γ)
            (b := PointedCone.hull ℝ {v}))) ⟨hx₀D', hx₀⟩)
          ((SetLike.le_def.1 (le_sup_right (a := D ⊓ γ)
            (b := PointedCone.hull ℝ {v}))) (PointedCone.mem_hull_singleton.2 ⟨t, ht, rfl⟩))
      · exact sup_le inf_le_left (fun y hy => by
          obtain ⟨t, ht, rfl⟩ := PointedCone.mem_hull_singleton.1 hy
          exact D.smul_mem ht hvD)
    · left
      apply le_antisymm
      · intro x hx
        obtain ⟨x₀, hx₀, t, ht, hxeq⟩ := hdecomp (hD.le hx)
        have hx₀D' : x₀ ∈ D := hx₀D hx₀
          ((SetLike.le_def.1 (le_sup_right (a := γ) (b := PointedCone.hull ℝ {v})))
            (PointedCone.mem_hull_singleton.2 ⟨t, ht, rfl⟩)) (hxeq ▸ hx)
        have ht0 : t = 0 := by
          by_contra htne
          have htv : t • v ∈ D := by
            refine hD.mem_of_smul_add_mem
              ((SetLike.le_def.1 (le_sup_right (a := γ) (b := PointedCone.hull ℝ {v})))
                (PointedCone.mem_hull_singleton.2 ⟨t, ht, rfl⟩))
              ((SetLike.le_def.1 (le_sup_left (a := γ) (b := PointedCone.hull ℝ {v}))) hx₀)
              one_pos ?_
            rw [one_smul, add_comm, ← hxeq]
            exact hx
          exact hvD (by
            have h2 := D.smul_mem (inv_nonneg.2 ht) htv
            rwa [smul_smul, inv_mul_cancel₀ htne, one_smul] at h2)
        rw [hxeq, ht0]
        simpa using (⟨hx₀D', hx₀⟩ : x₀ ∈ D ⊓ γ)
      · exact inf_le_left
  set S' : Set (PointedCone ℝ V) := {C | C ∈ Φ.cones ∧ ¬σ ≤ C} ∪
    {C | ∃ τ ∈ Φ.cones, σ ≤ τ ∧ ∃ γ, γ.IsFaceOf τ ∧ ¬σ ≤ γ ∧
      C = γ ⊔ PointedCone.hull ℝ {v}} with hS'def
  have hfin : S'.Finite := by
    refine (Φ.finite_cones.union (Φ.finite_cones.image
      (fun γ => γ ⊔ PointedCone.hull ℝ {v}))).subset ?_
    intro C hC
    rw [hS'def] at hC
    rcases hC with ⟨hCΦ, -⟩ | ⟨τ, hτ, -, γ, hγ, -, rfl⟩
    · exact Set.mem_union_left _ hCΦ
    · exact Set.mem_union_right _
        (Set.mem_image_of_mem _ (Φ.mem_of_isFaceOf hτ hγ))
  have htor : ∀ ⦃C : PointedCone ℝ V⦄, C ∈ S' → IsToricCone i C := by
    intro C hC
    rw [hS'def] at hC
    rcases hC with ⟨hCΦ, -⟩ | ⟨τ, hτ, hστ, γ, hγ, -, rfl⟩
    · exact Φ.isToricCone hCΦ
    · refine ⟨(Φ.isToricCone (Φ.mem_of_isFaceOf hτ hγ)).rational.sup
        hhulltoric.rational, ?_⟩
      have hle : γ ⊔ PointedCone.hull ℝ {v} ≤ τ :=
        sup_le hγ.le (le_trans (pointedHull_le_of_subset
          (Set.singleton_subset_iff.2 hvσ)) hστ)
      intro x hx hx0 hnx
      exact (Φ.isToricCone hτ).salient x (hle hx) hx0 (hle hnx)
  have hinf : ∀ ⦃C₁ C₂ : PointedCone ℝ V⦄, C₁ ∈ S' → C₂ ∈ S' →
      (C₁ ⊓ C₂).IsFaceOf C₁ := by
    intro C₁ C₂ hC₁ hC₂
    rw [hS'def] at hC₁ hC₂
    have htvτ : ∀ {τ : PointedCone ℝ V}, σ ≤ τ → ∀ {t : ℝ}, 0 ≤ t → t • v ∈ τ := by
      intro τ hστ t ht
      exact le_trans (pointedHull_le_of_subset
        (Set.singleton_subset_iff.2 hvσ)) hστ
        (PointedCone.mem_hull_singleton.2 ⟨t, ht, rfl⟩)
    rcases hC₁ with ⟨hC₁Φ, hC₁σ⟩ | ⟨τ₁, hτ₁, hστ₁, γ₁, hγ₁, hσγ₁, rfl⟩
    · rcases hC₂ with ⟨hC₂Φ, -⟩ | ⟨τ₂, hτ₂, hστ₂, γ₂, hγ₂, hσγ₂, rfl⟩
      · exact Φ.inf_isFaceOf_left hC₁Φ hC₂Φ
      · have hvC₁ : v ∉ C₁ := by
          intro hv1
          have hface : (σ ⊓ C₁).IsFaceOf σ := Φ.inf_isFaceOf_left hσ hC₁Φ
          have heq : σ ⊓ C₁ = σ := by
            by_contra hne
            exact hvrel (σ ⊓ C₁) hface hne ⟨hvσ, hv1⟩
          exact hC₁σ (heq ▸ inf_le_right)
        have hform : C₁ ⊓ (γ₂ ⊔ PointedCone.hull ℝ {v}) = γ₂ ⊓ C₁ := by
          apply le_antisymm
          · intro x hx
            obtain ⟨x₀, hx₀, t, ht, hxeq⟩ := hdecomp hx.2
            have hxτ : x ∈ τ₂ ⊓ C₁ := ⟨hxeq ▸ add_mem (hγ₂.le hx₀) (htvτ hστ₂ ht), hx.1⟩
            have hx₀τ : x₀ ∈ τ₂ ⊓ C₁ :=
              (Φ.inf_isFaceOf_left hτ₂ hC₁Φ).mem_of_smul_add_mem (hγ₂.le hx₀)
                (htvτ hστ₂ ht) one_pos (by rw [one_smul, ← hxeq]; exact hxτ)
            have ht0 : t = 0 := by
              by_contra htne
              have htv : t • v ∈ C₁ := by
                have hmem := (Φ.inf_isFaceOf_left hτ₂ hC₁Φ).mem_of_smul_add_mem
                  (htvτ hστ₂ ht) (hγ₂.le hx₀) one_pos ?_
                · exact hmem.2
                · rw [one_smul, add_comm, ← hxeq]
                  exact hxτ
              exact hvC₁ (by
                have h2 := C₁.smul_mem (inv_nonneg.2 ht) htv
                rwa [smul_smul, inv_mul_cancel₀ htne, one_smul] at h2)
            rw [hxeq, ht0]
            simpa using (⟨hx₀, hx₀τ.2⟩ : x₀ ∈ γ₂ ⊓ C₁)
          · exact le_inf inf_le_right (inf_le_left.trans le_sup_left)
        rw [hform, inf_comm γ₂ C₁]
        exact Φ.inf_isFaceOf_left hC₁Φ (Φ.mem_of_isFaceOf hτ₂ hγ₂)
    · rcases hC₂ with ⟨hC₂Φ, -⟩ | ⟨τ₂, hτ₂, hστ₂, γ₂, hγ₂, hσγ₂, rfl⟩
      · by_cases hvC₂ : v ∈ C₂
        · have hform : (γ₁ ⊔ PointedCone.hull ℝ {v}) ⊓ C₂ =
              (γ₁ ⊓ C₂) ⊔ PointedCone.hull ℝ {v} := by
            apply le_antisymm
            · intro x hx
              obtain ⟨x₀, hx₀, t, ht, hxeq⟩ := hdecomp hx.1
              have hxt₁ : x ∈ τ₁ := hxeq ▸ add_mem (hγ₁.le hx₀) (htvτ hστ₁ ht)
              have hx₀τ : x₀ ∈ τ₁ ⊓ C₂ :=
                (Φ.inf_isFaceOf_left hτ₁ hC₂Φ).mem_of_smul_add_mem (hγ₁.le hx₀)
                  (htvτ hστ₁ ht) one_pos (by rw [one_smul, ← hxeq]; exact ⟨hxt₁, hx.2⟩)
              rw [hxeq]
              exact add_mem
                ((SetLike.le_def.1 (le_sup_left (a := γ₁ ⊓ C₂)
                  (b := PointedCone.hull ℝ {v}))) ⟨hx₀, hx₀τ.2⟩)
                ((SetLike.le_def.1 (le_sup_right (a := γ₁ ⊓ C₂)
                  (b := PointedCone.hull ℝ {v})))
                  (PointedCone.mem_hull_singleton.2 ⟨t, ht, rfl⟩))
            · exact sup_le (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
                (le_inf le_sup_right (pointedHull_le_of_subset
                  (Set.singleton_subset_iff.2 hvC₂)))
          rw [hform]
          exact hfacejoin hτ₁ hστ₁ hγ₁ hσγ₁
            (Φ.inf_isFaceOf_left (Φ.mem_of_isFaceOf hτ₁ hγ₁) hC₂Φ)
        · have hform : (γ₁ ⊔ PointedCone.hull ℝ {v}) ⊓ C₂ = γ₁ ⊓ C₂ := by
            apply le_antisymm
            · intro x hx
              obtain ⟨x₀, hx₀, t, ht, hxeq⟩ := hdecomp hx.1
              have hxt₁ : x ∈ τ₁ := hxeq ▸ add_mem (hγ₁.le hx₀) (htvτ hστ₁ ht)
              have hx₀τ : x₀ ∈ τ₁ ⊓ C₂ :=
                (Φ.inf_isFaceOf_left hτ₁ hC₂Φ).mem_of_smul_add_mem (hγ₁.le hx₀)
                  (htvτ hστ₁ ht) one_pos (by rw [one_smul, ← hxeq]; exact ⟨hxt₁, hx.2⟩)
              have ht0 : t = 0 := by
                by_contra htne
                have htv : t • v ∈ C₂ := by
                  have hmem := (Φ.inf_isFaceOf_left hτ₁ hC₂Φ).mem_of_smul_add_mem
                    (htvτ hστ₁ ht) (hγ₁.le hx₀) one_pos ?_
                  · exact hmem.2
                  · rw [one_smul, add_comm, ← hxeq]
                    exact ⟨hxt₁, hx.2⟩
                exact hvC₂ (by
                  have h2 := C₂.smul_mem (inv_nonneg.2 ht) htv
                  rwa [smul_smul, inv_mul_cancel₀ htne, one_smul] at h2)
              rw [hxeq, ht0]
              simpa using (⟨hx₀, hx₀τ.2⟩ : x₀ ∈ γ₁ ⊓ C₂)
            · exact le_inf (inf_le_left.trans le_sup_left) inf_le_right
          rw [hform]
          exact isFaceOf_trans (Φ.inf_isFaceOf_left (Φ.mem_of_isFaceOf hτ₁ hγ₁) hC₂Φ)
            (hγfacejoin hτ₁ hστ₁ hγ₁ hσγ₁)
      · have hform : (γ₁ ⊔ PointedCone.hull ℝ {v}) ⊓ (γ₂ ⊔ PointedCone.hull ℝ {v}) =
            (γ₁ ⊓ γ₂) ⊔ PointedCone.hull ℝ {v} := by
          apply le_antisymm
          · intro x hx
            obtain ⟨x₁, hx₁, t₁, ht₁, hx1eq⟩ := hdecomp hx.1
            obtain ⟨x₂, hx₂, t₂, ht₂, hx2eq⟩ := hdecomp hx.2
            have hxt₁ : x ∈ τ₁ := hx1eq ▸ add_mem (hγ₁.le hx₁) (htvτ hστ₁ ht₁)
            have hxt₂ : x ∈ τ₂ := hx2eq ▸ add_mem (hγ₂.le hx₂) (htvτ hστ₂ ht₂)
            have hx₁τ : x₁ ∈ τ₁ ⊓ τ₂ :=
              (Φ.inf_isFaceOf_left hτ₁ hτ₂).mem_of_smul_add_mem (hγ₁.le hx₁)
                (htvτ hστ₁ ht₁) one_pos (by rw [one_smul, ← hx1eq]; exact ⟨hxt₁, hxt₂⟩)
            have hx₂τ : x₂ ∈ τ₁ ⊓ τ₂ :=
              inf_comm τ₂ τ₁ ▸ (Φ.inf_isFaceOf_left hτ₂ hτ₁).mem_of_smul_add_mem (hγ₂.le hx₂)
                (htvτ hστ₂ ht₂) one_pos (by rw [one_smul, ← hx2eq]; exact ⟨hxt₂, hxt₁⟩)
            have hxx : x₁ = x₂ + (t₂ - t₁) • v := by
              have h : x₁ + t₁ • v = x₂ + t₂ • v := hx1eq.symm.trans hx2eq
              calc x₁ = (x₁ + t₁ • v) - t₁ • v := by module
                _ = x₂ + (t₂ - t₁) • v := by rw [h]; module
            rcases le_total t₁ t₂ with hle | hle
            · have hs : (0 : ℝ) ≤ t₂ - t₁ := sub_nonneg.2 hle
              have hx₂γ₁ : x₂ ∈ γ₁ := hγ₁.mem_of_smul_add_mem hx₂τ.1
                (htvτ hστ₁ hs) one_pos (by rw [one_smul, ← hxx]; exact hx₁)
              have hs0 : t₂ - t₁ = 0 := by
                by_contra hne
                have hmem : (t₂ - t₁) • v ∈ γ₁ := by
                  refine hγ₁.mem_of_smul_add_mem (htvτ hστ₁ hs) hx₂τ.1 one_pos ?_
                  rw [one_smul, add_comm, ← hxx]
                  exact hx₁
                have h2 := γ₁.smul_mem (inv_nonneg.2 hs) hmem
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
                exact hvspan hτ₁ hστ₁ hγ₁ hσγ₁ (Submodule.subset_span h2)
              have ht_eq : t₁ = t₂ := by linarith
              rw [hx2eq, ← ht_eq]
              exact add_mem
                ((SetLike.le_def.1 (le_sup_left (a := γ₁ ⊓ γ₂)
                  (b := PointedCone.hull ℝ {v}))) ⟨hx₂γ₁, hx₂⟩)
                ((SetLike.le_def.1 (le_sup_right (a := γ₁ ⊓ γ₂)
                  (b := PointedCone.hull ℝ {v})))
                  (PointedCone.mem_hull_singleton.2 ⟨t₁, ht₁, rfl⟩))
            · have hs : (0 : ℝ) ≤ t₁ - t₂ := sub_nonneg.2 hle
              have hxx' : x₂ = x₁ + (t₁ - t₂) • v := by
                have h : x₂ + t₂ • v = x₁ + t₁ • v := hx2eq.symm.trans hx1eq
                calc x₂ = (x₂ + t₂ • v) - t₂ • v := by module
                  _ = x₁ + (t₁ - t₂) • v := by rw [h]; module
              have hx₁γ₂ : x₁ ∈ γ₂ := hγ₂.mem_of_smul_add_mem hx₁τ.2
                (htvτ hστ₂ hs) one_pos (by rw [one_smul, ← hxx']; exact hx₂)
              have hs0 : t₁ - t₂ = 0 := by
                by_contra hne
                have hmem : (t₁ - t₂) • v ∈ γ₂ := by
                  refine hγ₂.mem_of_smul_add_mem (htvτ hστ₂ hs) hx₁τ.2 one_pos ?_
                  rw [one_smul, add_comm, ← hxx']
                  exact hx₂
                have h2 := γ₂.smul_mem (inv_nonneg.2 hs) hmem
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
                exact hvspan hτ₂ hστ₂ hγ₂ hσγ₂ (Submodule.subset_span h2)
              have ht_eq : t₂ = t₁ := by linarith
              rw [hx1eq, ← ht_eq]
              exact add_mem
                ((SetLike.le_def.1 (le_sup_left (a := γ₁ ⊓ γ₂)
                  (b := PointedCone.hull ℝ {v}))) ⟨hx₁, hx₁γ₂⟩)
                ((SetLike.le_def.1 (le_sup_right (a := γ₁ ⊓ γ₂)
                  (b := PointedCone.hull ℝ {v})))
                  (PointedCone.mem_hull_singleton.2 ⟨t₂, ht₂, rfl⟩))
          · exact sup_le (le_inf (inf_le_left.trans le_sup_left)
              (inf_le_right.trans le_sup_left)) (le_inf le_sup_right le_sup_right)
        rw [hform]
        exact hfacejoin hτ₁ hστ₁ hγ₁ hσγ₁
          (Φ.inf_isFaceOf_left (Φ.mem_of_isFaceOf hτ₁ hγ₁) (Φ.mem_of_isFaceOf hτ₂ hγ₂))
  set Φ' := TauCeti.Toric.Fan.ofCones Φ.lattice S' hfin htor hinf with hΦ'def
  refine ⟨Φ', ?_⟩
  rw [isFanRationalStarSubdivision_iff]
  refine ⟨hσ, hvσ, hvrel, ⟨n₀, k₀, hk₀, hn₀⟩, fun hv0 => absurd hv0 hvne, fun _ => ?_⟩
  ext C
  rw [hΦ'def, TauCeti.Toric.Fan.mem_ofCones_cones]
  constructor
  · rintro ⟨σ₀, hσ₀, hCface⟩
    rw [hS'def] at hσ₀
    rcases hσ₀ with ⟨hσ₀Φ, hσ₀σ⟩ | ⟨τ, hτ, hστ, γ, hγ, hσγ, rfl⟩
    · exact Or.inl ⟨Φ.mem_of_isFaceOf hσ₀Φ hCface,
        fun hle => hσ₀σ (le_trans hle hCface.le)⟩
    · obtain ⟨hCγ, hCeq⟩ := hDform hτ hστ hγ hσγ hCface
      rcases hCeq with hCeq | hCeq
      · rw [hCeq]
        exact Or.inl ⟨Φ.mem_of_isFaceOf (Φ.mem_of_isFaceOf hτ hγ) hCγ,
          fun hle => hσγ (le_trans hle inf_le_right)⟩
      · rw [hCeq]
        exact Or.inr ⟨τ, hτ, hστ, C ⊓ γ, isFaceOf_trans hCγ hγ,
          fun hle => hσγ (le_trans hle inf_le_right), rfl⟩
  · rintro (⟨hCΦ, hσγ⟩ | ⟨τ, hτ, hστ, γ, hγ, hσγ, rfl⟩)
    · exact ⟨C, by rw [hS'def]; exact Or.inl ⟨hCΦ, hσγ⟩,
        PointedCone.IsFaceOf.refl C⟩
    · exact ⟨γ ⊔ PointedCone.hull ℝ {v},
        by rw [hS'def]; exact Or.inr ⟨τ, hτ, hστ, γ, hγ, hσγ, rfl⟩,
        PointedCone.IsFaceOf.refl _⟩

/-- The family of star-subdivided fans over a cobordism at a cone in its minimal supporting
cell exists. -/
private theorem profileDecreaseBlock_exists_star_family {K : ConeComplex.{u}} {B : K.Cobordism}
    {c₀ : K.Cell} {δ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    (hδ : δ ∈ (B.fan c₀).cones) {v : (K.rays c₀ → ℝ) × ℝ} (hvδ : v ∈ δ)
    (hvrel : ∀ τ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ), τ.IsFaceOf δ → τ ≠ δ → v ∉ τ)
    (hvne : v ≠ 0)
    (hvr : ∃ n : (K.rays c₀ → ℤ) × ℤ, ∃ k : ℕ, k ≠ 0 ∧ K.heightLattice c₀ n = (k : ℝ) • v)
    (hmin : ∀ r : K.rays c₀, ∃ w ∈ δ, 0 < w.1 r) :
    ∃ B' : ∀ c : K.Cell, TauCeti.Toric.Fan (K.heightLattice c),
      B.IsRationalStarSubdivisionAt B' c₀ δ v := by
  classical
  have hrays_subset : ∀ a b : K.Cell, K.faceLE a b → K.rays a ⊆ K.rays b :=
    fun a b hab => (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.1 _ _ hab
  have hrestrict_ext : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c)
      (w : (K.rays c₀ → ℝ) × ℝ),
      ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
        (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) w) = w := by
    intro c h w
    refine Prod.ext (funext fun r => ?_) rfl
    simp only [LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.funLeft_apply,
      Function.ExtendByZero.linearMap_apply]
    rw [Function.Injective.extend_apply (Set.inclusion_injective h)]
  have hext_restrict_of_supp : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c)
      (z : (K.rays c → ℝ) × ℝ), (∀ r : K.rays c, r.1 ∉ K.rays c₀ → z.1 r = 0) →
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
        (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) z) = z := by
    intro c h z hzH
    refine Prod.ext (funext fun r => ?_) rfl
    by_cases hr : r.1 ∈ K.rays c₀
    · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : K.rays c₀, Set.inclusion h r₀ = r :=
        ⟨⟨r.1, hr⟩, Subtype.ext rfl⟩
      rw [← hr₀]
      simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
        Function.ExtendByZero.linearMap_apply]
      rw [Function.Injective.extend_apply (Set.inclusion_injective h)]
      simp only [LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.funLeft_apply]
    · have hnot : ¬ ∃ r₀ : K.rays c₀, Set.inclusion h r₀ = r := by
        rintro ⟨r₀, hr₀⟩
        apply hr
        have hval : r₀.1 = r.1 := congrArg Subtype.val hr₀
        rw [← hval]
        exact r₀.2
      have h0 : (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id)
          (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) z)).1 r = 0 := by
        simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
          Function.ExtendByZero.linearMap_apply]
        simp [hnot]
      rw [h0, hzH r hr]
  have hsupp_of_le_ext : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c)
      {τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)},
      τ ≤ δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) →
      ∀ y ∈ τ, ∀ r : K.rays c, r.1 ∉ K.rays c₀ → y.1 r = 0 := by
    intro c h τ hτle y hy r hr
    obtain ⟨w, hw, rfl⟩ := hτle hy
    have hnot : ¬ ∃ r₀ : K.rays c₀, Set.inclusion h r₀ = r := by
      rintro ⟨r₀, hr₀⟩
      exact hr (congrArg Subtype.val hr₀ ▸ r₀.2)
    show (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
      LinearMap.id) w).1 r = 0
    simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
      Function.ExtendByZero.linearMap_apply]
    simp [hnot]
  have hext_mem : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c →
      δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) ∈ (B.fan c).cones := by
    intro c h hface
    have hδmem : δ ∈ (B.fan c₀).cones := hδ
    rw [B.face_compat c c₀ h hface] at hδmem
    obtain ⟨σ, ⟨hσfan, hσsupp⟩, hσeq⟩ := hδmem
    have hσext : σ = δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) := by
      apply le_antisymm
      · intro y hy
        have hyδ : ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) y ∈
            δ := by
          rw [← hσeq]
          exact ⟨y, hy, rfl⟩
        have hyext : y = ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id) y) :=
          (hext_restrict_of_supp c h y (hσsupp y hy)).symm
        rw [hyext]
        exact ⟨_, hyδ, rfl⟩
      · intro y hy
        obtain ⟨w, hw, rfl⟩ := hy
        rw [← hσeq] at hw
        obtain ⟨z, hz, hz2⟩ := hw
        rw [← hz2]
        exact (hext_restrict_of_supp c h z (hσsupp z hz)).symm ▸ hz
    rw [← hσext]
    exact hσfan
  have hext_rel : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c →
      ∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
        τ.IsFaceOf (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id)) →
        τ ≠ δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) →
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) v ∉ τ := by
    intro c h hface τ hτface hτne hvτ
    have hmapδ : (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id)).map
        ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = δ := by
      apply le_antisymm
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := hy
        obtain ⟨w, hw, rfl⟩ := hz
        have hmem : ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
            (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id) w) ∈ δ := by
          rw [hrestrict_ext]
          exact hw
        exact hmem
      · intro y hy
        exact ⟨_, ⟨y, hy, rfl⟩, hrestrict_ext c h y⟩
    have hτ₀face : (τ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id)).IsFaceOf δ := by
      refine ⟨?_, ?_⟩
      · rw [← hmapδ]
        intro y hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact ⟨z, hτface.le hz, rfl⟩
      · intro x y a hx hy ha hxy
        obtain ⟨z, hz, hzeq⟩ := hxy
        have hzeq' : z = ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) (a • x + y) := by
          have hzle : z ∈ δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
              (Set.inclusion h)).prodMap LinearMap.id) := hτface.le hz
          obtain ⟨w, hw, hzw⟩ := hzle
          have hzeq2 : ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
              (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id) w) = a • x + y := by
            rw [← hzw] at hzeq
            exact hzeq
          rw [hrestrict_ext] at hzeq2
          exact hzw.symm.trans (congrArg _ hzeq2)
        have hxτ : ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) x ∈ τ := by
          refine hτface.mem_of_smul_add_mem ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha ?_
          show a • ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id) x +
              ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id) y ∈ τ
          rw [← map_smul, ← map_add, ← hzeq']
          exact hz
        exact ⟨_, hxτ, hrestrict_ext c h x⟩
    have hτ₀ne : τ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) ≠ δ := by
      intro heq
      apply hτne
      apply le_antisymm
      · intro y hy
        have hyext : y = ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id) y) :=
          (hext_restrict_of_supp c h y (hsupp_of_le_ext c h hτface.le y hy)).symm
        rw [hyext]
        exact ⟨_, heq ▸ ⟨y, hy, rfl⟩, rfl⟩
      · intro y hy
        obtain ⟨w, hw, rfl⟩ := hy
        rw [← heq] at hw
        obtain ⟨z, hz, hz2⟩ := hw
        rw [← hz2]
        exact (hext_restrict_of_supp c h z (hsupp_of_le_ext c h hτface.le z hz)).symm ▸ hz
    exact hvrel _ hτ₀face hτ₀ne ⟨_, hvτ, hrestrict_ext c h v⟩
  have hext_rat : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c),
      ∃ n : (K.rays c → ℤ) × ℤ, ∃ k : ℕ, k ≠ 0 ∧ K.heightLattice c n =
        (k : ℝ) • ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) v := by
    intro c h
    obtain ⟨n₀, k₀, hk₀, hn₀⟩ := hvr
    refine ⟨(Function.ExtendByZero.linearMap ℤ ℤ (Set.inclusion h) n₀.1, n₀.2),
      k₀, hk₀, ?_⟩
    have h1 : (K.cellLattice c) (Function.ExtendByZero.linearMap ℤ ℤ (Set.inclusion h) n₀.1) =
        (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)) ((K.cellLattice c₀) n₀.1) := by
      funext r
      by_cases hr : r.1 ∈ K.rays c₀
      · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : K.rays c₀, Set.inclusion h r₀ = r :=
          ⟨⟨r.1, hr⟩, Subtype.ext rfl⟩
        rw [← hr₀]
        simp only [ConeComplex.cellLattice, AddMonoidHom.compLeft_apply,
          Function.comp_apply, Function.ExtendByZero.linearMap_apply]
        rw [Function.Injective.extend_apply (Set.inclusion_injective h),
          Function.Injective.extend_apply (Set.inclusion_injective h)]
        rfl
      · have hnot : ¬ ∃ r₀ : K.rays c₀, Set.inclusion h r₀ = r := by
          rintro ⟨r₀, hr₀⟩
          exact hr (congrArg Subtype.val hr₀ ▸ r₀.2)
        simp only [Function.ExtendByZero.linearMap_apply]
        simp [hnot]
    have h2 : (K.heightLattice c)
          (Function.ExtendByZero.linearMap ℤ ℤ (Set.inclusion h) n₀.1, n₀.2) =
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) ((K.heightLattice c₀) n₀) := Prod.ext h1 rfl
    rw [h2, hn₀]
    exact map_smul _ _ _
  have hex : ∀ c : K.Cell, ∃ Φ' : TauCeti.Toric.Fan (K.heightLattice c),
      (∀ h : K.rays c₀ ⊆ K.rays c, K.faceLE c₀ c →
        IsFanRationalStarSubdivision (B.fan c) Φ'
          (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id))
          (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) v)) ∧
      (¬K.faceLE c₀ c → Φ' = B.fan c) := by
    intro c
    by_cases hface : K.faceLE c₀ c
    · obtain ⟨Φ', hΦ'⟩ := profileDecreaseBlock_exists_fan_star (Φ := B.fan c)
        (fun δ' hδ' => B.isSimplicial c δ' hδ')
        (hext_mem c (hrays_subset c₀ c hface) hface)
        ⟨v, hvδ, rfl⟩
        (hext_rel c (hrays_subset c₀ c hface) hface)
        (fun h0 => hvne (by
          have h0' := congrArg
            ((LinearMap.funLeft ℝ ℝ (Set.inclusion (hrays_subset c₀ c hface))).prodMap
              LinearMap.id) h0
          have h0'' : ((LinearMap.funLeft ℝ ℝ
                (Set.inclusion (hrays_subset c₀ c hface))).prodMap LinearMap.id)
              (((Function.ExtendByZero.linearMap ℝ ℝ
                (Set.inclusion (hrays_subset c₀ c hface))).prodMap LinearMap.id) v) = 0 :=
            h0'
          rwa [hrestrict_ext] at h0''))
        (hext_rat c (hrays_subset c₀ c hface))
      exact ⟨Φ', fun h hf => hΦ', fun h => absurd hface h⟩
    · exact ⟨B.fan c, fun h hf => absurd hf hface, fun _ => rfl⟩
  choose B' hB' using hex
  refine ⟨B', ?_⟩
  rw [ConeComplex.Cobordism.isRationalStarSubdivisionAt_iff]
  exact ⟨hmin, fun c h hf => (hB' c).1 h hf, fun c hc => (hB' c).2 hc⟩

/-- One star step at a dependent cone, or at an independent cone of π-multiplicity > 1,
at a centre v in the relative interior of a fan cone δ (nonzero, rational, with δ in neither
boundary direction and every ray of the cell meeting δ positively), preserves the boundary
cones, the π-independent π-nonsingular cones and projectivity. -/
@[blueprint "cobordism_one_star_step_exists"]
theorem ConeComplex.Cobordism.exists_isOneStarStep {K : ConeComplex.{u}} {B : K.Cobordism}
    {c₀ : K.Cell} {δ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)} {v : (K.rays c₀ → ℝ) × ℝ}
    (hδ : δ ∈ (B.fan c₀).cones) (hvδ : v ∈ δ)
    (hvrel : ∀ τ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ), τ.IsFaceOf δ → τ ≠ δ → v ∉ τ)
    (hvne : v ≠ 0)
    (hvr : ∃ n : (K.rays c₀ → ℤ) × ℤ, ∃ k : ℕ, k ≠ 0 ∧ K.heightLattice c₀ n = (k : ℝ) • v)
    (hmin : ∀ r : K.rays c₀, ∃ w ∈ δ, 0 < w.1 r)
    (hδbad : IsPiDependent δ ∨ 1 < piMultiplicity (K.cellLattice c₀) δ)
    (hδbnd : δ ∉ fanBoundaryCones (B.fan c₀) (0, -1) ∧
      δ ∉ fanBoundaryCones (B.fan c₀) (0, 1)) :
    ∃ C : K.Cobordism, B.IsOneStarStep C ∧
      (∀ c, fanBoundaryCones (C.fan c) (0, -1) = fanBoundaryCones (B.fan c) (0, -1) ∧
        fanBoundaryCones (C.fan c) (0, 1) = fanBoundaryCones (B.fan c) (0, 1)) ∧
      (∀ (c : K.Cell) (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        σ ∈ (B.fan c).cones → K.IsPiNonsingularCone c σ → σ ∈ (C.fan c).cones) ∧
      (B.IsProjective → C.IsProjective) ∧
      (∃ B' : ∀ c : K.Cell, TauCeti.Toric.Fan (K.heightLattice c),
        B.IsRationalStarSubdivisionAt B' c₀ δ v ∧ ∀ c, C.fan c = B' c) := by
  classical
  obtain ⟨B', hB'At⟩ := profileDecreaseBlock_exists_star_family hδ hvδ hvrel hvne hvr hmin
  obtain ⟨⟨C, hCfans⟩, -, -, hret, hunch, hbnd, hproj⟩ :=
    ConeComplex.Cobordism.star_preserves_cobordism hB'At hδ hvδ hvrel hvne
  have hrays_subset : ∀ a b : K.Cell, K.faceLE a b → K.rays a ⊆ K.rays b :=
    fun a b hab => (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.1 _ _ hab
  refine ⟨C, ⟨c₀, δ, v, (funext hCfans).symm ▸ hB'At, hδ, hvδ, hvrel, hvne, hδbnd.1, hδbnd.2⟩, ?_,
    ?_, ?_, ⟨B', hB'At, hCfans⟩⟩
  · intro c
    rw [hCfans c]
    exact hbnd hδbnd c
  · intro c σ hσmem hσnonsing
    by_cases hface : K.faceLE c₀ c
    · have hsub := hrays_subset c₀ c hface
      rw [hCfans c]
      refine hret c hsub hface σ hσmem ?_
      have hinjZ : Function.Injective
          (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hsub)) := by
        intro x y hxy
        funext r
        have hxy' := congrFun hxy (Set.inclusion hsub r)
        simp only [Function.ExtendByZero.linearMap_apply] at hxy'
        rwa [Function.Injective.extend_apply (Set.inclusion_injective hsub),
          Function.Injective.extend_apply (Set.inclusion_injective hsub)] at hxy'
      have hrestrict_ext : ∀ w : (K.rays c₀ → ℝ) × ℝ,
          ((LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)).prodMap LinearMap.id)
            (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hsub)).prodMap
              LinearMap.id) w) = w := by
        intro w
        refine Prod.ext (funext fun r => ?_) rfl
        simp only [LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.funLeft_apply,
          Function.ExtendByZero.linearMap_apply]
        rw [Function.Injective.extend_apply (Set.inclusion_injective hsub)]
      intro hle
      by_cases hdepδ : IsPiDependent δ
      · rw [isPiDependent_iff] at hdepδ
        obtain ⟨p₀, hp₀, q₀, hq₀, hfst, hne⟩ :
            ∃ p₀ ∈ δ, ∃ q₀ ∈ δ, Prod.fst p₀ = Prod.fst q₀ ∧ p₀ ≠ q₀ := by
          by_contra hcon
          push_neg at hcon
          exact hdepδ hcon
        have hinjσ : Set.InjOn Prod.fst (σ : Set ((K.rays c → ℝ) × ℝ)) := by
          simpa only [isPiDependent_iff, not_not] using (ConeComplex.isPiNonsingularCone_iff.1 hσnonsing).1
        have heq : ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hsub)).prodMap
              LinearMap.id) p₀ =
            ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hsub)).prodMap
              LinearMap.id) q₀ :=
          hinjσ (hle ⟨p₀, hp₀, rfl⟩) (hle ⟨q₀, hq₀, rfl⟩) (by
            show (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hsub)).prodMap
                LinearMap.id) p₀).1 =
              (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hsub)).prodMap
                LinearMap.id) q₀).1
            exact congrArg (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hsub)) hfst)
        exact hne (by
          have h2 := congrArg
            ((LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)).prodMap LinearMap.id) heq
          rwa [hrestrict_ext, hrestrict_ext] at h2)
      · have hδind : ¬ IsPiDependent δ := hdepδ
        have hmult : 1 < piMultiplicity (K.cellLattice c₀) δ := by
          rcases hδbad with hdep | hm
          · exact absurd hdep hδind
          · exact hm
        have hextind : ¬ IsPiDependent (δ.map
            ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hsub)).prodMap
              LinearMap.id)) :=
          (isPiDependent_map_iff hinjZ δ).not.2 hδind
        have hextmem : δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
              (Set.inclusion hsub)).prodMap LinearMap.id) ∈ (B.fan c).cones :=
          (isFanRationalStarSubdivision_iff.1
            ((ConeComplex.Cobordism.isRationalStarSubdivisionAt_iff.1 hB'At).2.1
              c hsub hface)).1
        have hface' : (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
              (Set.inclusion hsub)).prodMap LinearMap.id)).IsFaceOf σ :=
          (B.fan c).isFaceOf_of_le hσmem hextmem hle
        have hregface : ((δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                (Set.inclusion hsub)).prodMap LinearMap.id)).map
              (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).IsFaceOf
            (σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) :=
          profileDecreaseBlock_isFaceOf_map_fst hface' hextind (ConeComplex.isPiNonsingularCone_iff.1 hσnonsing).1
        have hreg : IsRegularCone (K.cellLattice c)
            ((δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hsub)).prodMap
              LinearMap.id)).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) :=
          (ConeComplex.isPiNonsingularCone_iff.1 hσnonsing).2.of_isFaceOf hregface
        have hJP : ∀ n : K.rays c₀ → ℤ,
            (LinearMap.funLeft ℤ ℤ (Set.inclusion hsub)).toAddMonoidHom
              ((Function.ExtendByZero.linearMap ℤ ℤ (Set.inclusion hsub)) n) = n := by
          intro n
          funext r
          show ((LinearMap.funLeft ℤ ℤ (Set.inclusion hsub))
            ((Function.ExtendByZero.linearMap ℤ ℤ (Set.inclusion hsub)) n)) r = n r
          simp only [LinearMap.funLeft_apply, Function.ExtendByZero.linearMap_apply]
          rw [Function.Injective.extend_apply (Set.inclusion_injective hsub)]
        have hcomm : ∀ n : K.rays c₀ → ℤ, (K.cellLattice c)
            ((Function.ExtendByZero.linearMap ℤ ℤ (Set.inclusion hsub)) n) =
            (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hsub))
              ((K.cellLattice c₀) n) := by
          intro n
          funext r
          by_cases hr : r.1 ∈ K.rays c₀
          · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : K.rays c₀, Set.inclusion hsub r₀ = r :=
              ⟨⟨r.1, hr⟩, Subtype.ext rfl⟩
            rw [← hr₀]
            simp only [ConeComplex.cellLattice, AddMonoidHom.compLeft_apply,
              Function.comp_apply, Function.ExtendByZero.linearMap_apply]
            rw [Function.Injective.extend_apply (Set.inclusion_injective hsub),
              Function.Injective.extend_apply (Set.inclusion_injective hsub)]
            rfl
          · have hnot : ¬ ∃ r₀ : K.rays c₀, Set.inclusion hsub r₀ = r := by
              rintro ⟨r₀, hr₀⟩
              exact hr (congrArg Subtype.val hr₀ ▸ r₀.2)
            simp only [ConeComplex.cellLattice, AddMonoidHom.compLeft_apply,
              Function.comp_apply, Function.ExtendByZero.linearMap_apply]
            simp [hnot]
        have hsat : ∀ (n' : K.rays c → ℤ) (x : K.rays c₀ → ℝ),
            (K.cellLattice c) n' =
              (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hsub)) x →
            ∃ n : K.rays c₀ → ℤ,
              (Function.ExtendByZero.linearMap ℤ ℤ (Set.inclusion hsub)) n = n' := by
          intro n' x hn'
          refine ⟨(LinearMap.funLeft ℤ ℤ (Set.inclusion hsub)) n', ?_⟩
          funext r
          by_cases hr : r.1 ∈ K.rays c₀
          · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : K.rays c₀, Set.inclusion hsub r₀ = r :=
              ⟨⟨r.1, hr⟩, Subtype.ext rfl⟩
            rw [← hr₀]
            simp only [LinearMap.funLeft_apply, Function.ExtendByZero.linearMap_apply]
            rw [Function.Injective.extend_apply (Set.inclusion_injective hsub)]
            rfl
          · have hnot : ¬ ∃ r₀ : K.rays c₀, Set.inclusion hsub r₀ = r := by
              rintro ⟨r₀, hr₀⟩
              exact hr (congrArg Subtype.val hr₀ ▸ r₀.2)
            have h1 : (n' r : ℝ) = 0 := by
              have h2 := congrFun hn' r
              simp only [ConeComplex.cellLattice, AddMonoidHom.compLeft_apply,
                Function.comp_apply, Function.ExtendByZero.linearMap_apply] at h2
              simpa [hnot] using h2
            have h2 : n' r = 0 := by exact_mod_cast h1
            rw [h2]
            simp only [Function.ExtendByZero.linearMap_apply]
            simp [hnot]
        have hmult1 : piMultiplicity (K.cellLattice c) (δ.map
            ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hsub)).prodMap
              LinearMap.id)) = 1 :=
          (ConeComplex.Cobordism.piMultiplicity_eq_one_iff B c hextmem hextind).2
            (ConeComplex.isPiNonsingularCone_iff.2 ⟨hextind, hreg⟩)
        rw [piMultiplicity_map (J := (Function.ExtendByZero.linearMap ℤ ℤ
            (Set.inclusion hsub)).toAddMonoidHom)
          (P := (LinearMap.funLeft ℤ ℤ (Set.inclusion hsub)).toAddMonoidHom)
          hinjZ hJP hcomm hsat δ] at hmult1
        rw [hmult1] at hmult
        exact lt_irrefl 1 hmult
    · rw [hCfans c, hunch c hface]
      exact hσmem
  · intro hprojB
    obtain ⟨C', hC'fans, hC'proj⟩ := hproj hprojB
    have hfans_eq : ∀ c, C.fan c = C'.fan c :=
      fun c => (hCfans c).trans (hC'fans c).symm
    obtain ⟨ψ, hcompat, hmem⟩ := ConeComplex.Cobordism.isProjective_iff.mp hC'proj
    refine ConeComplex.Cobordism.isProjective_iff.mpr ⟨ψ, ?_, ?_⟩
    · intro c d h hf v hv hsupp
      rw [hfans_eq c] at hv
      exact hcompat c d h hf v hv hsupp
    · intro c σ hσ
      rw [hfans_eq c] at hσ
      obtain ⟨m, hm1, hm2⟩ := hmem c σ hσ
      refine ⟨m, hm1, fun v hv => ?_⟩
      rw [hfans_eq c] at hv
      exact hm2 v hv

end HodgeAtoms
