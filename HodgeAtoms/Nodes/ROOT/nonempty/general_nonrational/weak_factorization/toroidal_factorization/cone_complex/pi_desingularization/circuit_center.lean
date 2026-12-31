module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.codefinite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.codefinite_public.IsCodefinite
public import Mathlib.Analysis.Convex.Intrinsic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center_centers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.natAbs_det
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.toricRay_map_fst_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.pi_multiplicity_eq_one_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_pi_circuit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.api
import Mathlib.GroupTheory.FiniteAbelian.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.codefinite.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center_centers.api
import TauCeti.Geometry.Toric.Algebraic.Ray.Face
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import TauCeti.Analysis.Convex.Intrinsic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api

/-!
# Circuit centers

Let `σ = ⟨ρ₁, …, ρₖ⟩` be a circuit of a simplicial cobordism, `vᵢ` the primitive projected
generators, and `Σ rᵢ vᵢ = 0` the relation normalised so that `Σ rᵢ wᵢ > 0` and `max |rᵢ| = 1`;
then `|rᵢ| = 1` exactly when the face omitting `ρᵢ` has `π`-multiplicity `hσ`.
Put `Ctr₋(σ) = Σ_{rᵢ<0} vᵢ` and `Ctr₊(σ) = Σ_{rᵢ>0} vᵢ`, with rays `l₋` and `l₊`.
Then (1) `Ctr₋(σ)` and `Ctr₊(σ)` lie in the relative interior of `π(σ)`, so `Mid(σ, l±)`
lies in the relative interior of `σ`; (2) in `σ' = Mid(σ, l₋)·σ` (and likewise for `l₊`),
every codimension-one face `ζ` of `σ` with `π-mult(ζ) = hσ` (unchanged by the subdivision)
is codefinite with respect to the unique maximal cone of `σ'` containing `ζ` (maximal, and
unique, among the cones of the subdivision contained in `σ`).
(Abramovich, Matsuki, Rashid, Definition 5.6, Lemmas 5.7 and 5.8.)
-/

public section

namespace HodgeAtoms

open TauCeti.Toric Topology

universe u

/-- A ray of a pointed cone contains a nonzero point. -/
theorem exists_mem_toricRay_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} (i : ToricRay σ) :
    ∃ x : V, x ∈ i.toPointedCone ∧ x ≠ 0 := by
  by_contra h
  push_neg at h
  have hbot : i.toPointedCone = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    rw [h y hy]
    exact Submodule.zero_mem _
  have hfin := ToricRay.finrank_span i
  rw [show ((i : Set V)) = ((⊥ : PointedCone ℝ V) : Set V) from
    congrArg (fun C : PointedCone ℝ V => (C : Set V)) hbot] at hfin
  have h0 : Submodule.span ℝ ((⊥ : PointedCone ℝ V) : Set V) = ⊥ := by
    apply le_antisymm _ bot_le
    rw [Submodule.span_le]
    intro y hy
    have hy0 : y = 0 := (Submodule.mem_bot (R := ℝ)).1 hy
    rw [hy0]
    exact Submodule.zero_mem _
  rw [h0, finrank_bot] at hfin
  exact one_ne_zero hfin.symm

/-- The cone spanned by the rays indexed by `S`: the hull of the union of their ray cones.
No choice is involved; any family of nonzero points on the rays generates the same cone. -/
noncomputable def faceOfRays {V : Type*} [AddCommGroup V] [Module ℝ V]
    (σ : PointedCone ℝ V) (S : Set (ToricRay σ)) : PointedCone ℝ V :=
  PointedCone.hull ℝ (⋃ i ∈ S, (i.toPointedCone : Set V))

/-- Coefficients in a linearly independent family over a fintype are unique. -/
theorem coeff_eq_of_sum_eq_of_linearIndependent {ι V : Type*} [AddCommGroup V]
    [Module ℝ V] [Fintype ι] {g : ι → V} (hg : LinearIndependent ℝ g)
    {a b : ι → ℝ} (h : ∑ j, a j • g j = ∑ j, b j • g j) : a = b := by
  by_contra hne
  have h2 : ∑ j, (a j - b j) • g j = 0 := by
    calc ∑ j, (a j - b j) • g j
        = (∑ j, a j • g j) - (∑ j, b j • g j) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun j _ => sub_smul _ _ _)
      _ = 0 := by rw [h]; simp
  have h3 := (Fintype.linearIndependent_iff.1 hg) (fun j => a j - b j) h2
  exact hne (funext fun j => sub_eq_zero.1 (h3 j))

/-- Every element of the span of a finite family is a combination of the family. -/
theorem exists_coeffs_of_mem_span_range {R ι V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Fintype ι] (g : ι → V) {y : V} (hy : y ∈ Submodule.span R (Set.range g)) :
    ∃ a : ι → R, ∑ j, a j • g j = y := by
  rw [← Set.image_univ] at hy
  obtain ⟨l, -, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 hy
  refine ⟨fun j => l j, ?_⟩
  rw [← hl, Finsupp.linearCombination_apply]
  show (∑ j, l j • g j) = ∑ j ∈ l.support, l j • g j
  exact (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
    have h1 : l j = 0 := Finsupp.notMem_support_iff.1 hj
    rw [h1, zero_smul])).symm

/-- The hull of a set contained in a cone is contained in the cone. -/
theorem pointedHull_le_of_subset {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : Set V} {C : PointedCone ℝ V} (hs : s ⊆ C) :
    PointedCone.hull ℝ s ≤ C :=
  Submodule.span_le.2 hs

/-- The face spanned by a subset of rays is contained in the face spanned by any larger
subset of rays. -/
theorem faceOfRays_mono {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} {T S : Set (ToricRay σ)} (hTS : T ⊆ S) :
    faceOfRays σ T ≤ faceOfRays σ S := by
  refine pointedHull_le_of_subset ?_
  intro x hx
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
  exact PointedCone.subset_hull (Set.mem_iUnion₂.mpr ⟨i, hTS hi, hxi⟩)

/-- A point of a finitely generated cone expressed with all coefficients positive lies in
the intrinsic interior of the cone. -/
theorem mem_intrinsicInterior_hull_of_pos {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (x : ι → V) (c : ι → ℝ) (hc : ∀ j, 0 < c j) :
    (∑ j, c j • x j) ∈ intrinsicInterior ℝ
      ((PointedCone.hull ℝ (Set.range x) : PointedCone ℝ V) : Set V) := by
  classical
  set C := PointedCone.hull ℝ (Set.range x) with hCdef
  set y := ∑ j, c j • x j with hydef
  have hyC : y ∈ C := by
    rw [hCdef, ← Set.image_univ]
    refine (PointedCone.mem_hull_image_iff_sum).2
      ⟨c, fun j hj => (hj (Set.mem_univ j)).elim, fun j => (hc j).le, rfl⟩
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ _ hyC, ?_⟩
  -- A linear section of the coefficient map `ι → ℝ` onto the span.
  set W := Submodule.span ℝ (Set.range x) with hWdef
  have hyW : y ∈ W := PointedCone.hull_le_span ℝ _ hyC
  set x' : ι → W := fun j => ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩ with hx'def
  set T : (ι → ℝ) →ₗ[ℝ] W := (Finsupp.linearCombination ℝ x').comp
    (Finsupp.linearEquivFunOnFinite ℝ ℝ ι).symm.toLinearMap with hTdef
  have hT_apply : ∀ t : ι → ℝ, ((T t : W) : V) = ∑ j, t j • x j := by
    intro t
    have h1 : (T t : V) = ∑ j, t j • ((x' j : W) : V) := by
      simp [hTdef, Finsupp.linearCombination_apply, Finsupp.sum_fintype, map_sum]
    simpa [hx'def] using h1
  have hT_surj : LinearMap.range T = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    obtain ⟨a, ha⟩ := exists_coeffs_of_mem_span_range x w.2
    exact ⟨a, Subtype.ext (by rw [hT_apply]; exact ha)⟩
  obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective T hT_surj
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl W
  set proj : V →ₗ[ℝ] W := LinearMap.linearProjOfIsCompl q W.subtype
    (Submodule.subtype_injective W) (by rwa [Submodule.range_subtype]) with hprojdef
  have hproj_apply : ∀ (z : V) (hz : z ∈ W), proj z = ⟨z, hz⟩ := by
    intro z hz
    exact LinearMap.linearProjOfIsCompl_apply_left (q := q) (i := W.subtype)
      (hi := Submodule.subtype_injective W)
      (h := by rwa [Submodule.range_subtype]) ⟨z, hz⟩
  set Φ : ι → V → ℝ := fun j z => (S (proj (z - y))) j with hΦdef
  have hΦcont : ∀ j, Continuous (Φ j) := by
    intro j
    have h1 : Continuous (proj : V → W) := LinearMap.continuous_of_finiteDimensional proj
    have h2 : Continuous (S : W → ι → ℝ) := LinearMap.continuous_of_finiteDimensional S
    have h3 : Continuous fun z : V => z - y := continuous_id.sub continuous_const
    exact (continuous_apply j).comp (h2.comp (h1.comp h3))
  have hΦy : ∀ j, Φ j y = 0 := by
    intro j
    simp [hΦdef]
  have hev : ∀ᶠ z in 𝓝 y, ∀ j, Φ j z ∈ Set.Ioo (-c j) (c j) := by
    rw [Filter.eventually_all]
    intro j
    exact ((hΦcont j).tendsto y).eventually
      (Ioo_mem_nhds (by rw [hΦy j]; linarith [hc j]) (by rw [hΦy j]; exact hc j))
  filter_upwards [hev] with z hz hzA
  have hzW : z ∈ W := by
    have hle : affineSpan ℝ (C : Set V) ≤ W.toAffineSubspace :=
      affineSpan_le.2 (fun u hu => PointedCone.hull_le_span ℝ _ hu)
    exact hle hzA
  set t : ι → ℝ := S (proj (z - y)) with htdef
  have hsum : ∑ j, (c j + t j) • x j = z := by
    have h1 : ∑ j, (c j + t j) • x j =
        (∑ j, c j • x j) + (∑ j, t j • x j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => add_smul (c j) (t j) (x j))
    have h2 : ∑ j, t j • x j = z - y := by
      have hTS : T (S (proj (z - y))) = proj (z - y) := by
        have h3 := LinearMap.congr_fun hS (proj (z - y))
        simpa using h3
      calc ∑ j, t j • x j = ((T t : W) : V) := (hT_apply t).symm
        _ = ((proj (z - y) : W) : V) := by rw [htdef, hTS]
        _ = z - y := by rw [hproj_apply _ (sub_mem hzW hyW)]
    rw [h1, h2, ← hydef]
    abel
  rw [hCdef, ← Set.image_univ]
  refine (PointedCone.mem_hull_image_iff_sum).2 ⟨fun j => c j + t j, ?_, ?_, hsum⟩
  · intro j hj
    exact (hj (Set.mem_univ j)).elim
  · intro j
    have hzj := hz j
    have htj : t j = Φ j z := rfl
    rw [Set.mem_Ioo] at hzj
    show (0 : ℝ) ≤ c j + t j
    rw [htj]
    linarith [hzj.1]

/-- The intersection of two subfamily hulls of a linearly independent family is the hull of
the intersection subfamily. -/
theorem hull_image_inf_of_linearIndependent {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] {v : ι → V} (hv : LinearIndependent ℝ v) (A B : Set ι) :
    PointedCone.hull ℝ (v '' A) ⊓ PointedCone.hull ℝ (v '' B) =
      PointedCone.hull ℝ (v '' (A ∩ B)) := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨c, hcA, hc0, hcx⟩ := (PointedCone.mem_hull_image_iff_sum).1 hx.1
    obtain ⟨d, hdB, hd0, hdx⟩ := (PointedCone.mem_hull_image_iff_sum).1 hx.2
    have hcd : c = d :=
      coeff_eq_of_sum_eq_of_linearIndependent hv (by rw [hcx, hdx])
    refine (PointedCone.mem_hull_image_iff_sum).2 ⟨c, ?_, hc0, hcx⟩
    intro j hj
    by_cases hjA : j ∈ A
    · have hjB : j ∉ B := fun hjB => hj ⟨hjA, hjB⟩
      have : c j = d j := congrFun hcd j
      rw [this]; exact hdB j hjB
    · exact hcA j hjA
  · refine le_inf ?_ ?_
    · exact pointedHull_le_of_subset ((Set.image_mono Set.inter_subset_left).trans
        PointedCone.subset_hull)
    · exact pointedHull_le_of_subset ((Set.image_mono Set.inter_subset_right).trans
        PointedCone.subset_hull)

/-- Finitely many rationals have a common denominator: some positive natural `K` clears all
of them to integers. -/
theorem exists_nat_mul_rat_mem_intCast {ι : Type*} [Fintype ι] (a : ι → ℚ) :
    ∃ K : ℕ, K ≠ 0 ∧ ∀ j, ∃ z : ℤ, (K : ℚ) * a j = (z : ℚ) := by
  refine ⟨∏ j, (a j).den, ?_, fun j => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 (fun j _ => (a j).den_pos.ne')
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun k => (a k).den) (Finset.mem_univ j)
  refine ⟨m * (a j).num, ?_⟩
  rw [hm]
  push_cast
  nth_rewrite 2 [← Rat.num_div_den (a j)]
  field_simp [(a j).den_pos.ne']

/-- Small positive perturbation: if `0 < b j` for all `j`, then for some small `s > 0` also
`0 < b j + s * (b j - a j)` for all `j`. -/
theorem exists_pos_forall_pos_add_mul_sub {ι : Type*} [Fintype ι] {b a : ι → ℝ}
    (hb : ∀ j, 0 < b j) :
    ∃ s : ℝ, 0 < s ∧ ∀ j, 0 < b j + s * (b j - a j) := by
  have hev : ∀ᶠ s : ℝ in 𝓝 0, ∀ j, 0 < b j + s * (b j - a j) := by
    rw [Filter.eventually_all]
    intro j
    have hcont : Continuous fun s : ℝ => b j + s * (b j - a j) := by fun_prop
    have h2 := (hcont.tendsto 0).eventually
      (Ioi_mem_nhds (show (0:ℝ) < b j + 0 * (b j - a j) by simpa using hb j))
    simpa using h2
  obtain ⟨s, hs, hspos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  exact ⟨s, hspos, hs⟩

/-- Salience passes to a ray of a salient cone. -/
theorem salient_toricRay_toPointedCone {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} (hsal : (σ : ConvexCone ℝ V).Salient) (i : ToricRay σ) :
    (i.toPointedCone : ConvexCone ℝ V).Salient :=
  fun x hx hx0 hnx => hsal x (i.val.isFaceOf.le hx) hx0 (i.val.isFaceOf.le hnx)

/-- A salient ray is the hull of any nonzero point of it. -/
theorem toricRay_toPointedCone_eq_hull_rayGen {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} (hsal : (σ : ConvexCone ℝ V).Salient) (i : ToricRay σ)
    {gen : ToricRay σ → V} (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    i.toPointedCone = PointedCone.hull ℝ {gen i} :=
  i.eq_hull_singleton (salient_toricRay_toPointedCone hsal i) (hgen i).1 (hgen i).2

/-- The face spanned by a set of rays of a salient cone is the hull of the image of any
family of nonzero points on those rays. -/
theorem faceOfRays_eq_hull_image {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} (hsal : (σ : ConvexCone ℝ V).Salient)
    {gen : ToricRay σ → V} (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0)
    (S : Set (ToricRay σ)) :
    faceOfRays σ S = PointedCone.hull ℝ (gen '' S) := by
  apply le_antisymm
  · refine pointedHull_le_of_subset ?_
    intro x hx
    obtain ⟨i, hiS, hxi⟩ := Set.mem_iUnion₂.mp hx
    have hEq := toricRay_toPointedCone_eq_hull_rayGen hsal i hgen
    rw [hEq] at hxi
    have hmem : gen i ∈ PointedCone.hull ℝ (gen '' S) :=
      PointedCone.subset_hull ⟨i, hiS, rfl⟩
    have hle : PointedCone.hull ℝ {gen i} ≤ PointedCone.hull ℝ (gen '' S) :=
      pointedHull_le_of_subset (Set.singleton_subset_iff.mpr hmem)
    exact hle hxi
  · refine pointedHull_le_of_subset ?_
    rintro x ⟨i, hiS, rfl⟩
    refine PointedCone.subset_hull ?_
    exact Set.mem_iUnion₂.mpr ⟨i, hiS, (hgen i).1⟩

/-- Any family of nonzero points on the rays of a simplicial cone is linearly independent. -/
theorem linearIndependent_rayGen_of_isSimplicial {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} (hσ : σ.IsSimplicial) (hsal : (σ : ConvexCone ℝ V).Salient)
    {gen : ToricRay σ → V} (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    LinearIndependent ℝ gen := by
  obtain ⟨s, -, hs, hσs⟩ := hσ
  have hs' : LinearIndependent ℝ ((↑) : s → V) := hs.linearIndependent
  have hcone : σ = PointedCone.hull ℝ (Set.range ((↑) : s → V)) := by
    rw [Subtype.range_coe, hσs]
  let e := toricRayEquivOfLinearIndependent ((↑) : s → V) hs' hcone
  have hex : ∀ i : ToricRay σ, ∃ a : ℝ, 0 < a ∧ gen i = a • ((e i : s) : V) := by
    intro i
    have hmem : ((e i : s) : V) ∈ i.toPointedCone :=
      (apply_mem_iff_toricRayEquivOfLinearIndependent _ hs' hcone i (e i)).2 rfl
    have hEq := i.eq_hull_singleton (salient_toricRay_toPointedCone hsal i) hmem (hs'.ne_zero (e i))
    have h' : gen i ∈ PointedCone.hull ℝ {((e i : s) : V)} := hEq ▸ (hgen i).1
    obtain ⟨a, ha0, ha⟩ := PointedCone.mem_hull_singleton.1 h'
    refine ⟨a, ha0.lt_of_ne' ?_, ha.symm⟩
    intro ha0'
    exact (hgen i).2 (by rw [ha.symm, ha0', zero_smul])
  choose a ha_pos ha using hex
  have hli : LinearIndependent ℝ (fun i => ((e i : s) : V)) :=
    hs'.comp _ e.injective
  have h2 := hli.units_smul (fun i => Units.mk0 (a i) (ha_pos i).ne')
  have hfun : gen = fun i => (a i) • ((e i : s) : V) :=
    funext fun i => ha i
  rw [hfun]
  exact h2

/-- A simplicial cone is the hull of any family of nonzero points on its rays. -/
theorem hull_range_rayGen_of_isSimplicial {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} (hσ : σ.IsSimplicial) (hsal : (σ : ConvexCone ℝ V).Salient)
    {gen : ToricRay σ → V} (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    σ = PointedCone.hull ℝ (Set.range gen) := by
  obtain ⟨s, -, hs, hσs⟩ := hσ
  have hs' : LinearIndependent ℝ ((↑) : s → V) := hs.linearIndependent
  have hcone : σ = PointedCone.hull ℝ (Set.range ((↑) : s → V)) := by
    rw [Subtype.range_coe, hσs]
  let e := toricRayEquivOfLinearIndependent ((↑) : s → V) hs' hcone
  have hex : ∀ i : ToricRay σ, ∃ a : ℝ, 0 < a ∧ gen i = a • ((e i : s) : V) := by
    intro i
    have hmem : ((e i : s) : V) ∈ i.toPointedCone :=
      (apply_mem_iff_toricRayEquivOfLinearIndependent _ hs' hcone i (e i)).2 rfl
    have hEq := i.eq_hull_singleton (salient_toricRay_toPointedCone hsal i) hmem (hs'.ne_zero (e i))
    have h' : gen i ∈ PointedCone.hull ℝ {((e i : s) : V)} := hEq ▸ (hgen i).1
    obtain ⟨a, ha0, ha⟩ := PointedCone.mem_hull_singleton.1 h'
    refine ⟨a, ha0.lt_of_ne' ?_, ha.symm⟩
    intro ha0'
    exact (hgen i).2 (by rw [ha.symm, ha0', zero_smul])
  choose a ha_pos ha using hex
  apply le_antisymm
  · nth_rewrite 1 [hcone]
    refine pointedHull_le_of_subset ?_
    rintro _ ⟨i0, rfl⟩
    set i : ToricRay σ := e.symm i0 with hidef
    have he : ((e i : s) : V) = ((i0 : s) : V) := by
      rw [hidef, Equiv.apply_symm_apply]
    have hai := ha i
    rw [he] at hai
    have h3 : ((i0 : s) : V) = (a i)⁻¹ • gen i := by
      rw [hai, smul_smul, inv_mul_cancel₀ (ha_pos i).ne', one_smul]
    rw [h3]
    rw [SetLike.mem_coe]
    exact (PointedCone.hull ℝ (Set.range gen)).smul_mem (inv_nonneg.2 (ha_pos i).le) (PointedCone.subset_hull ⟨i, rfl⟩)
  · refine pointedHull_le_of_subset ?_
    rintro _ ⟨i, rfl⟩
    exact i.val.isFaceOf.le ((hgen i).1)

/-- Membership in a face spanned by rays of a salient cone, by coefficients in any
family of nonzero points on the rays. -/
theorem mem_faceOfRays_iff_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} [Fintype (ToricRay σ)] (S : Set (ToricRay σ)) (x : V)
    (hsal : (σ : ConvexCone ℝ V).Salient)
    {gen : ToricRay σ → V} (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    x ∈ faceOfRays σ S ↔ ∃ c : ToricRay σ → ℝ, (∀ j ∉ S, c j = 0) ∧ (∀ j, 0 ≤ c j) ∧
      ∑ j, c j • gen j = x := by
  rw [faceOfRays_eq_hull_image hsal hgen S]
  exact PointedCone.mem_hull_image_iff_sum

theorem rayGen_mem_faceOfRays {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} {S : Set (ToricRay σ)} {j : ToricRay σ} (hj : j ∈ S)
    {gen : ToricRay σ → V} (hgen : ∀ k, gen k ∈ k.toPointedCone ∧ gen k ≠ 0) :
    gen j ∈ faceOfRays σ S := by
  refine PointedCone.subset_hull ?_
  exact Set.mem_iUnion₂.mpr ⟨j, hj, (hgen j).1⟩

theorem rayGen_mem_faceOfRays_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} (hσ : σ.IsSimplicial) (hsal : (σ : ConvexCone ℝ V).Salient)
    (S : Set (ToricRay σ)) (j : ToricRay σ)
    {gen : ToricRay σ → V} (hgen : ∀ k, gen k ∈ k.toPointedCone ∧ gen k ≠ 0) :
    gen j ∈ faceOfRays σ S ↔ j ∈ S := by
  rw [faceOfRays_eq_hull_image hsal hgen S]
  exact PointedCone.apply_mem_hull_image_iff
    (linearIndependent_rayGen_of_isSimplicial hσ hsal hgen)

theorem faceOfRays_isFaceOf {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} (hσ : σ.IsSimplicial) (hsal : (σ : ConvexCone ℝ V).Salient)
    (S : Set (ToricRay σ)) : (faceOfRays σ S).IsFaceOf σ := by
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  rw [faceOfRays_eq_hull_image hsal hgen S]
  exact PointedCone.isFaceOf_hull_image (linearIndependent_rayGen_of_isSimplicial hσ hsal hgen)
    (hull_range_rayGen_of_isSimplicial hσ hsal hgen) S

theorem faceOfRays_univ {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} (hσ : σ.IsSimplicial) (hsal : (σ : ConvexCone ℝ V).Salient) :
    faceOfRays σ Set.univ = σ := by
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  rw [faceOfRays_eq_hull_image hsal hgen, Set.image_univ]
  exact (hull_range_rayGen_of_isSimplicial hσ hsal hgen).symm

theorem toricRay_le_faceOfRays_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} (hσ : σ.IsSimplicial) (hsal : (σ : ConvexCone ℝ V).Salient)
    (S : Set (ToricRay σ)) (i : ToricRay σ) :
    i.toPointedCone ≤ faceOfRays σ S ↔ i ∈ S := by
  choose gen hgen using fun k : ToricRay σ => exists_mem_toricRay_ne_zero k
  rw [toricRay_toPointedCone_eq_hull_rayGen hsal i hgen]
  constructor
  · intro h
    exact (rayGen_mem_faceOfRays_iff hσ hsal S i hgen).1
      (h (PointedCone.subset_hull rfl))
  · intro hi
    refine pointedHull_le_of_subset ?_
    rw [Set.singleton_subset_iff]
    exact rayGen_mem_faceOfRays hi hgen

/-- A relation among the projected generators of a hull of an independent family makes
the hull `π`-dependent. -/
theorem isPiDependent_hull_of_relation {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] {w : ι → E × ℝ} (hw : LinearIndependent ℝ w) {y : ι → E × ℝ}
    {α : ι → ℝ} (hα : ∀ o, 0 < α o) (hy : ∀ o, y o = α o • w o)
    {t : ι → ℝ} (ht : t ≠ 0) (hrel : ∑ o, t o • (y o).1 = 0)
    {S : Set ι} (hsupp : ∀ o ∉ S, t o = 0) :
    IsPiDependent (PointedCone.hull ℝ (w '' S)) := by
  set u : ι → ℝ := fun o => t o * α o with hudef
  have hu0 : u ≠ 0 := by
    intro hu
    apply ht
    funext o
    have h1 : t o * α o = 0 := by
      have h2 := congrFun hu o
      simpa [hudef] using h2
    simpa using (mul_eq_zero.1 h1).resolve_right (hα o).ne'
  set z := ∑ o, u o • w o with hzdef
  have hw1 : ∀ o, (w o).1 = (α o)⁻¹ • (y o).1 := by
    intro o
    have h : (y o).1 = α o • (w o).1 := congrArg Prod.fst (hy o)
    rw [h, smul_smul, inv_mul_cancel₀ (hα o).ne', one_smul]
  have hz1 : z.1 = 0 := by
    calc z.1 = ∑ o, u o • (w o).1 := by simp [hzdef, Prod.fst_sum]
      _ = ∑ o, t o • (y o).1 := by
          refine Finset.sum_congr rfl (fun o _ => ?_)
          rw [hw1 o, smul_smul, hudef]
          congr 1
          rw [mul_assoc, mul_inv_cancel₀ (hα o).ne', mul_one]
      _ = 0 := hrel
  have hz0 : z ≠ 0 := by
    intro hz
    apply hu0
    funext o
    have h3 : (∑ o, u o • w o) = 0 := hz
    have h4 := (Fintype.linearIndependent_iff.1 hw) u h3 o
    simpa using h4
  have hz2 : z.2 ≠ 0 := by
    intro h2
    exact hz0 (Prod.ext hz1 h2)
  have hmem : z ∈ Submodule.span ℝ
      ((PointedCone.hull ℝ (w '' S) : PointedCone ℝ (E × ℝ)) : Set (E × ℝ)) := by
    refine Submodule.sum_mem _ (fun o _ => ?_)
    by_cases ho : o ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (PointedCone.subset_hull ⟨o, ho, rfl⟩))
    · have : u o = 0 := by simp [hudef, hsupp o ho]
      rw [this, zero_smul]
      exact Submodule.zero_mem _
  have h01 : ((0, 1) : E × ℝ) ∈ Submodule.span ℝ
      ((PointedCone.hull ℝ (w '' S) : PointedCone ℝ (E × ℝ)) : Set (E × ℝ)) := by
    have h := Submodule.smul_mem _ (z.2)⁻¹ hmem
    have heq : (z.2)⁻¹ • z = ((0, 1) : E × ℝ) := by
      refine Prod.ext ?_ ?_
      · simp [hz1]
      · simp [hz2]
    rwa [heq] at h
  exact isPiDependent_iff_mem_span.2 h01

/-- A `π`-dependent hull of an independent family carries a relation among the projected
generators supported on the hull. -/
theorem exists_relation_of_isPiDependent_hull {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] {w : ι → E × ℝ} (hw : LinearIndependent ℝ w) {y : ι → E × ℝ}
    {α : ι → ℝ} (hα : ∀ o, 0 < α o) (hy : ∀ o, y o = α o • w o)
    {S : Set ι} (hdep : IsPiDependent (PointedCone.hull ℝ (w '' S))) :
    ∃ t : ι → ℝ, t ≠ 0 ∧ (∀ o ∉ S, t o = 0) ∧ ∑ o, t o • (y o).1 = 0 := by
  rw [isPiDependent_iff] at hdep
  simp only [Set.InjOn, not_forall] at hdep
  obtain ⟨p, hp, q, hq, hfst, hne⟩ := hdep
  obtain ⟨a, haS, -, haeq⟩ := (PointedCone.mem_hull_image_iff_sum).1 hp
  obtain ⟨b, hbS, -, hbeq⟩ := (PointedCone.mem_hull_image_iff_sum).1 hq
  refine ⟨fun o => (a o - b o) / α o, ?_, ?_, ?_⟩
  · intro ht0
    apply hne
    have hab : a = b := by
      funext o
      have h1 := congrFun ht0 o
      simp only [Pi.zero_apply] at h1
      exact sub_eq_zero.1 ((div_eq_zero_iff.1 h1).resolve_right (hα o).ne')
    rw [← haeq, ← hbeq, hab]
  · intro o ho
    simp [haS o ho, hbS o ho]
  · have hw1 : ∀ o, (y o).1 = α o • (w o).1 := fun o => congrArg Prod.fst (hy o)
    calc ∑ o, ((a o - b o) / α o) • (y o).1
        = ∑ o, (a o - b o) • (w o).1 := by
          refine Finset.sum_congr rfl (fun o _ => ?_)
          rw [hw1 o, smul_smul, div_mul_cancel₀ _ (hα o).ne']
      _ = (∑ o, a o • w o).1 - (∑ o, b o • w o).1 := by
          simp only [Prod.fst_sum, Prod.smul_fst]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun o _ => sub_smul (a o) (b o) ((w o).1))
      _ = 0 := by rw [haeq, hbeq]; exact sub_eq_zero.2 hfst

/-- A rational point in the real span of a rationally independent family lies in its
rational span: separate by a rational coordinate functional if not. -/
private theorem mem_span_rat_of_mem_span_real_finite {ι n : Type*} [Fintype ι] [Fintype n]
    {x : ι → n → ℚ} (hx : LinearIndependent ℚ x) {y : n → ℚ}
    (hy : (fun c => ((y c : ℚ) : ℝ)) ∈
      Submodule.span ℝ (Set.range fun j c => (((x j) c : ℚ) : ℝ))) :
    y ∈ Submodule.span ℚ (Set.range x) := by
  classical
  by_contra hynot
  have hs : LinearIndepOn ℚ id (Set.range x) := hx.linearIndepOn_id
  set B := Module.Basis.extend hs with hBdef
  obtain ⟨b, hbnot, hbrepr⟩ : ∃ b : (hs.extend (Set.subset_univ _)), (b : n → ℚ) ∉ Set.range x ∧
      B.repr y b ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hynot
    rw [← B.linearCombination_repr y, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ (fun b _ => ?_)
    by_cases hb : (b : n → ℚ) ∈ Set.range x
    · show ((B.repr y) b) • B b ∈ Submodule.span ℚ (Set.range x)
      rw [Module.Basis.extend_apply_self]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hb)
    · show ((B.repr y) b) • B b ∈ Submodule.span ℚ (Set.range x)
      rw [hcon b hb, zero_smul]
      exact Submodule.zero_mem _
  set φ : (n → ℚ) →ₗ[ℚ] ℚ := B.coord b with hφdef
  have hφx : ∀ j, φ (x j) = 0 := by
    intro j
    set a : (hs.extend (Set.subset_univ _)) :=
      ⟨x j, Module.Basis.subset_extend hs ⟨j, rfl⟩⟩ with hadef
    have hBa : B a = x j := Module.Basis.extend_apply_self hs a
    have hne : a ≠ b := by
      intro hab
      apply hbnot
      have h2 : (b : n → ℚ) = x j := congrArg Subtype.val hab.symm
      rw [h2]
      exact ⟨j, rfl⟩
    rw [hφdef, Module.Basis.coord_apply, ← hBa, Module.Basis.repr_self,
      Finsupp.single_apply, if_neg hne]
  have hφy : φ y ≠ 0 := by
    rw [hφdef, Module.Basis.coord_apply]
    exact hbrepr
  set Φ : (n → ℝ) →ₗ[ℝ] ℝ :=
    ∑ c, ((φ (fun j => if c = j then (1 : ℚ) else 0) : ℚ) : ℝ) •
      (LinearMap.proj c) with hΦdef
  have hΦcast : ∀ y' : n → ℚ, Φ (fun c => ((y' c : ℚ) : ℝ)) = ((φ y' : ℚ) : ℝ) := by
    intro y'
    have h1 : ∀ z : n → ℝ, Φ z =
        ∑ c, ((φ (fun j => if c = j then (1 : ℚ) else 0) : ℚ) : ℝ) * z c := by
      intro z
      simp only [hΦdef, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul]
    rw [h1]
    have h2 := LinearMap.pi_apply_eq_sum_univ φ y'
    calc ∑ c, ((φ (fun j => if c = j then (1 : ℚ) else 0) : ℚ) : ℝ) * ((y' c : ℚ) : ℝ)
        = (((∑ c, y' c • φ (fun j => if c = j then (1 : ℚ) else 0) : ℚ)) : ℝ) := by
          push_cast
          exact Finset.sum_congr rfl (fun c _ => by simp [smul_eq_mul, mul_comm])
      _ = ((φ y' : ℚ) : ℝ) := by congr 1; exact h2.symm
  have hΦ0 : Φ (fun c => ((y c : ℚ) : ℝ)) = 0 := by
    refine Submodule.span_induction (p := fun z _ => Φ z = 0) ?_ ?_ ?_ ?_ hy
    · intro z hz
      obtain ⟨j, rfl⟩ := hz
      show Φ (fun c => (((x j) c : ℚ) : ℝ)) = 0
      rw [hΦcast (x j), hφx j]
      simp
    · simp
    · intro z₁ z₂ _ _ ih1 ih2
      rw [map_add, ih1, ih2, add_zero]
    · intro a z _ ih
      rw [map_smul, ih, smul_zero]
  exact (Rat.cast_ne_zero.2 hφy) ((hΦcast y).symm.trans hΦ0)

/-- A rational point in the real span of a rationally independent family lies in its
rational span: reduce to finitely many generators and finitely many coordinates. -/
theorem mem_span_rat_of_mem_span_real {ι n : Type*} {x : ι → n → ℚ}
    (hx : LinearIndependent ℚ x) {y : n → ℚ}
    (hy : (fun c => ((y c : ℚ) : ℝ)) ∈
      Submodule.span ℝ (Set.range fun j c => (((x j) c : ℚ) : ℝ))) :
    y ∈ Submodule.span ℚ (Set.range x) := by
  classical
  have hyimg : (fun c => ((y c : ℚ) : ℝ)) ∈
      Submodule.span ℝ ((fun j c => (((x j) c : ℚ) : ℝ)) '' Set.univ) := by
    rw [Set.image_univ]
    exact hy
  obtain ⟨l, -, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 hyimg
  set T := l.support with hTdef
  have hyT : (fun c => ((y c : ℚ) : ℝ)) ∈
      Submodule.span ℝ ((fun j c => (((x j) c : ℚ) : ℝ)) '' ↑T) := by
    rw [← hl, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ (fun j hj => ?_)
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨j, Finset.mem_coe.2 hj, rfl⟩
  set W : Submodule ℚ (n → ℚ) :=
    Submodule.span ℚ (insert y (x '' ↑T)) with hWdef
  have hWfin : (insert y (x '' ↑T) : Set (n → ℚ)).Finite :=
    Set.Finite.insert _ ((Finset.finite_toSet T).image x)
  haveI : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ hWfin
  set φ : n → Module.Dual ℚ W :=
    fun c => (LinearMap.proj c).comp W.subtype with hφdef
  have hPtop : Submodule.span ℚ (Set.range φ) = ⊤ := by
    by_contra hPne
    have hne : (Submodule.span ℚ (Set.range φ)).dualCoannihilator ≠ ⊥ := by
      intro hbot
      apply hPne
      have h1 := Subspace.dualCoannihilator_dualAnnihilator_eq (K := ℚ) (V := W)
        (W := Submodule.span ℚ (Set.range φ))
      rw [hbot, Submodule.dualAnnihilator_bot] at h1
      exact h1.symm
    obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).1 hne
    apply hv_ne
    have hv0 : ∀ c, (v : n → ℚ) c = 0 := by
      intro c
      have hvc := (Submodule.mem_dualCoannihilator v).1 hv_mem (φ c)
        (Submodule.subset_span ⟨c, rfl⟩)
      exact hvc
    apply Subtype.ext
    funext c
    exact hv0 c
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := ℚ) (M := Module.Dual ℚ W)
  have hψ : ∀ ψ : Module.Dual ℚ W, ∃ l : n →₀ ℚ,
      Finsupp.linearCombination ℚ φ l = ψ := by
    intro ψ
    have hmem : ψ ∈ Submodule.span ℚ (φ '' Set.univ) := by
      rw [Set.image_univ, hPtop]
      exact Submodule.mem_top
    obtain ⟨l, -, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).1 hmem
    exact ⟨l, hl⟩
  choose lc hlc using hψ
  set S : Finset n := t.biUnion (fun ψ => (lc ψ).support) with hSdef
  have hspanS : Submodule.span ℚ (φ '' ↑S) = ⊤ := by
    apply eq_top_iff.2
    rw [← ht, Submodule.span_le]
    intro ψ hψt
    rw [← hlc ψ, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ (fun c hc => ?_)
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨c, Finset.mem_coe.2 (Finset.mem_biUnion.2
      ⟨ψ, Finset.mem_coe.1 hψt, hc⟩), rfl⟩
  have hsep : ∀ v : n → ℚ, v ∈ W → (∀ c ∈ S, v c = 0) → v = 0 := by
    intro v hv hvS
    have hall : ∀ ψ : Module.Dual ℚ W, ψ ⟨v, hv⟩ = 0 := by
      intro ψ
      have hψmem : ψ ∈ Submodule.span ℚ (φ '' ↑S) := by
        rw [hspanS]
        exact Submodule.mem_top
      refine Submodule.span_induction (p := fun ψ _ => ψ ⟨v, hv⟩ = 0) ?_ ?_ ?_ ?_ hψmem
      · intro ψ hψ
        obtain ⟨c, hcS, rfl⟩ := hψ
        exact hvS c (Finset.mem_coe.1 hcS)
      · simp
      · intro ψ₁ ψ₂ _ _ ih1 ih2
        rw [LinearMap.add_apply, ih1, ih2, add_zero]
      · intro a ψ _ ih
        rw [LinearMap.smul_apply, ih, smul_zero]
    have h0 : (⟨v, hv⟩ : W) = 0 := by
      set bW := Module.finBasis ℚ W with hbWdef
      have hrepr : bW.repr ⟨v, hv⟩ = 0 := by
        ext k
        show (bW.repr ⟨v, hv⟩) k = 0
        rw [← Module.Basis.coord_apply]
        exact hall (bW.coord k)
      have h2 := congrArg bW.repr.symm hrepr
      simpa using h2
    have hv_eq : v = ((⟨v, hv⟩ : W) : n → ℚ) := rfl
    rw [hv_eq, h0]
    rfl
  set x' : ↥T → ↥S → ℚ := fun j c => x j.1 c.1 with hx'def
  set y' : ↥S → ℚ := fun c => y c.1 with hy'def
  have hxW : ∀ j : ↥T, x j.1 ∈ W := by
    intro j
    exact Submodule.subset_span (Set.mem_insert_of_mem _
      ⟨j.1, Finset.mem_coe.2 j.2, rfl⟩)
  have hx' : LinearIndependent ℚ x' := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have hvW : (∑ i ∈ s, g i • x i.1) ∈ W :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hxW i))
    have hv0 : (∑ i ∈ s, g i • x i.1) = 0 := by
      apply hsep _ hvW
      intro c hcS
      have h := congrFun hg ⟨c, hcS⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      exact h
    exact (linearIndependent_iff'.1 (hx.comp Subtype.val Subtype.coe_injective)) s g hv0 j hj
  have hy' : (fun c => ((y' c : ℚ) : ℝ)) ∈
      Submodule.span ℝ (Set.range fun j c => (((x' j) c : ℚ) : ℝ)) := by
    set Rmap : (n → ℝ) →ₗ[ℝ] (↥S → ℝ) :=
      LinearMap.pi (fun c : ↥S => LinearMap.proj (R := ℝ) c.1) with hRdef
    have hmem : Rmap (fun c => ((y c : ℚ) : ℝ)) ∈
        Submodule.map Rmap
          (Submodule.span ℝ ((fun j c => (((x j) c : ℚ) : ℝ)) '' ↑T)) :=
      ⟨_, hyT, rfl⟩
    have hle : Submodule.map Rmap
        (Submodule.span ℝ ((fun j c => (((x j) c : ℚ) : ℝ)) '' ↑T)) ≤
        Submodule.span ℝ (Set.range fun j c => (((x' j) c : ℚ) : ℝ)) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨j, hjT, rfl⟩, rfl⟩
      refine Submodule.subset_span ?_
      exact ⟨⟨j, Finset.mem_coe.1 hjT⟩, rfl⟩
    have hmapy : Rmap (fun c => ((y c : ℚ) : ℝ)) =
        (fun c => ((y' c : ℚ) : ℝ)) := rfl
    rw [← hmapy]
    exact hle hmem
  have hy'mem : y' ∈ Submodule.span ℚ (Set.range x') :=
    mem_span_rat_of_mem_span_real_finite hx' hy'
  have hy'img : y' ∈ Submodule.span ℚ (x' '' Set.univ) := by
    rw [Set.image_univ]
    exact hy'mem
  obtain ⟨l', -, hl'⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).1 hy'img
  have hcombo : Finsupp.linearCombination ℚ x
      (Finsupp.mapDomain Subtype.val l') = y := by
    have hdW : y - Finsupp.linearCombination ℚ x
        (Finsupp.mapDomain Subtype.val l') ∈ W := by
      refine Submodule.sub_mem _ (Submodule.subset_span ?_) ?_
      · exact Set.mem_insert y _
      · rw [Finsupp.linearCombination_mapDomain]
        have hsub : (x ∘ (Subtype.val : ↥T → ι)) '' Set.univ ⊆ W := by
          rintro _ ⟨i, -, rfl⟩
          exact hxW i
        refine Submodule.span_le.2 hsub ?_
        exact (Finsupp.mem_span_image_iff_linearCombination ℚ).2
          ⟨l', (Finsupp.mem_supported' ℚ _).2
            (fun c hc => (hc (Set.mem_univ c)).elim), rfl⟩
    have hd0 : y - Finsupp.linearCombination ℚ x
        (Finsupp.mapDomain Subtype.val l') = 0 := by
      apply hsep _ hdW
      intro c hcS
      have hcc : (Finsupp.linearCombination ℚ x
          (Finsupp.mapDomain Subtype.val l')) c =
          (Finsupp.linearCombination ℚ x' l') ⟨c, hcS⟩ := by
        rw [Finsupp.linearCombination_mapDomain]
        simp only [hx'def, Finsupp.linearCombination_apply, Function.comp_apply,
          Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      show y c - (Finsupp.linearCombination ℚ x
        (Finsupp.mapDomain Subtype.val l')) c = 0
      rw [hcc, hl']
      exact sub_self _
    exact (eq_of_sub_eq_zero hd0).symm
  rw [← hcombo, ← Set.image_univ]
  exact (Finsupp.mem_span_image_iff_linearCombination ℚ).2
    ⟨Finsupp.mapDomain Subtype.val l', (Finsupp.mem_supported' ℚ _).2
      (fun c hc => (hc (Set.mem_univ c)).elim), rfl⟩

/-- A finite sum over a subtype, with terms vanishing outside a subset, restricts to the
sum over the subset subtype. -/
theorem sum_subtype_subset {α β : Type*} [DecidableEq α] [Fintype α] [AddCommMonoid β]
    (S T : Set α) [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] (hST : S ⊆ T)
    (f : {x // x ∈ T} → β)
    (hf : ∀ k, k.1 ∉ S → f k = 0) :
    ∑ k : {x // x ∈ T}, f k = ∑ k : {x // x ∈ S}, f ⟨k.1, hST k.2⟩ := by
  classical
  calc ∑ k : {x // x ∈ T}, f k
      = ∑ k ∈ Finset.univ.filter (fun k : {x // x ∈ T} => k.1 ∈ S), f k :=
        (Finset.sum_filter_of_ne (fun k _ hk => by
          by_contra hkn
          exact hk (hf k hkn))).symm
    _ = ∑ k : {x // x ∈ S}, f ⟨k.1, hST k.2⟩ := by
        apply Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.1 hk).2⟩ : {x // x ∈ S}))
        · intro k _
          exact Finset.mem_univ _
        · intro k₁ _ k₂ _ h
          exact Subtype.ext (congrArg (fun x : {x // x ∈ S} => x.1) h)
        · intro k _
          exact ⟨⟨k.1, hST k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
        · intro k _
          rfl

/-- Coordinates of a point of a hull of a family, vanishing outside the generating set. -/
theorem exists_coords_of_mem_hull_image {ι V : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℝ V] {fam : ι → V} (S : Set ι) {x : V}
    (hx : x ∈ PointedCone.hull ℝ (fam '' S)) :
    ∃ ξ : ι → ℝ, (∀ i ∉ S, ξ i = 0) ∧ (∀ i, 0 ≤ ξ i) ∧ ∑ i, ξ i • fam i = x :=
  PointedCone.mem_hull_image_iff_sum.1 hx

/-- Coordinates of a point of a hull are unique for an independent family. -/
theorem coords_eq_of_linearIndependent {ι V : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℝ V] {fam : ι → V} (hfam : LinearIndependent ℝ fam) {ξ η : ι → ℝ}
    (h : ∑ i, ξ i • fam i = ∑ i, η i • fam i) : ξ = η :=
  coeff_eq_of_sum_eq_of_linearIndependent hfam h

/-- Coordinates of a point of a sub-hull vanish outside the subfamily, for an independent
family. -/
theorem coord_eq_zero_of_mem_hull_image {ι V : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℝ V] {fam : ι → V} (hfam : LinearIndependent ℝ fam) (S : Set ι) {x : V}
    (hx : x ∈ PointedCone.hull ℝ (fam '' S)) {ξ : ι → ℝ}
    (hξ : ∑ i, ξ i • fam i = x) (i : ι) (hi : i ∉ S) : ξ i = 0 := by
  obtain ⟨ξ', hξ'0, -, hξ'⟩ := exists_coords_of_mem_hull_image S hx
  have huniq : ξ = ξ' := coords_eq_of_linearIndependent hfam (hξ.trans hξ'.symm)
  rw [huniq]
  exact hξ'0 i hi

/-- A combination whose coordinates vanish outside a subfamily lies in the sub-hull. -/
theorem mem_hull_image_of_coords_eq_zero {ι V : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℝ V] {fam : ι → V} (S : Set ι) {ξ : ι → ℝ} (hξ0 : ∀ i, 0 ≤ ξ i)
    (hξ : ∀ i ∉ S, ξ i = 0) :
    (∑ i, ξ i • fam i) ∈ PointedCone.hull ℝ (fam '' S) :=
  PointedCone.mem_hull_image_iff_sum.2 ⟨ξ, hξ, hξ0, rfl⟩

/-- Transitivity of the face relation. -/
theorem isFaceOf_trans {V : Type*} [AddCommGroup V] [Module ℝ V]
    {γ τ σ : PointedCone ℝ V} (h1 : γ.IsFaceOf τ) (h2 : τ.IsFaceOf σ) :
    γ.IsFaceOf σ := by
  refine ⟨h1.le.trans h2.le, ?_⟩
  intro x y a hx hy ha h
  have hxτ : x ∈ τ := h2.mem_of_smul_add_mem hx hy ha (h1.le h)
  have hyτ : y ∈ τ := h2.mem_of_smul_add_smul_mem_right hx hy ha one_pos
    (by simpa using h1.le h)
  exact h1.mem_of_smul_add_mem hxτ hyτ ha h

/-- The hull of a union is the supremum of the hulls. -/
theorem hull_sup_hull {V : Type*} [AddCommGroup V] [Module ℝ V] (s t : Set V) :
    PointedCone.hull ℝ s ⊔ PointedCone.hull ℝ t = PointedCone.hull ℝ (s ∪ t) := by
  apply le_antisymm
  · apply sup_le
    · exact pointedHull_le_of_subset (Set.subset_union_left.trans PointedCone.subset_hull)
    · exact pointedHull_le_of_subset (Set.subset_union_right.trans PointedCone.subset_hull)
  · exact pointedHull_le_of_subset (Set.union_subset_iff.mpr
      ⟨fun y hy => (SetLike.le_def.1 (le_sup_left :
          PointedCone.hull ℝ s ≤ PointedCone.hull ℝ s ⊔ PointedCone.hull ℝ t))
        (PointedCone.subset_hull hy),
        fun y hy => (SetLike.le_def.1 (le_sup_right :
          PointedCone.hull ℝ t ≤ PointedCone.hull ℝ s ⊔ PointedCone.hull ℝ t))
        (PointedCone.subset_hull hy)⟩)

theorem hull_face_classification {V : Type*} [AddCommGroup V] [Module ℝ V] (p : V) {ι : Type*} (fam : Option ι → V)
      (hfam_indep : LinearIndependent ℝ fam) (hfam_none : fam none = p)
      (κ : PointedCone ℝ V) (ζ : PointedCone ℝ V)
      (hκeq : κ = PointedCone.hull ℝ (Set.range fam))
      (hζeq : ζ = PointedCone.hull ℝ (fam '' Set.range some))
      (F : PointedCone ℝ V) (hF : F.IsFaceOf κ) :
        (F ⊓ ζ).IsFaceOf ζ ∧ (F = F ⊓ ζ ∨ F = (F ⊓ ζ) ⊔ PointedCone.hull ℝ {p}) := by
  have hζface : ζ.IsFaceOf κ :=
    Eq.mpr (congrArg (fun X => X.IsFaceOf κ) hζeq) (by
      rw [hκeq]
      exact PointedCone.isFaceOf_hull_image hfam_indep rfl _)
  have hFζ : (F ⊓ ζ).IsFaceOf ζ := by
    rw [inf_comm]
    exact PointedCone.IsFaceOf.inf_of_le hF hζface.le
  refine ⟨hFζ, ?_⟩
  have hFeq : F = PointedCone.hull ℝ (fam '' {k | fam k ∈ F}) :=
    PointedCone.Face.eq_hull_image ⟨F, hF⟩ hκeq
  have hFζeq : F ⊓ ζ = PointedCone.hull ℝ (fam '' ({k | fam k ∈ F} ∩ Set.range some)) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨hxF, hxζ⟩ := hx
      have hxκ : x ∈ PointedCone.hull ℝ (fam '' Set.univ) := by
        rw [Set.image_univ]
        exact (le_of_eq hκeq) (hF.le hxF)
      obtain ⟨ξ, -, hξ0, hξ⟩ :=
        PointedCone.mem_hull_image_iff_linearCombination.1 hxκ
      refine PointedCone.mem_hull_image_iff_linearCombination.2 ⟨ξ, ?_, hξ0, hξ⟩
      rw [Finsupp.mem_supported']
      intro k hk
      by_cases hkF : fam k ∈ F
      · have hkR : k ∉ Set.range some := fun hkR => hk ⟨hkF, hkR⟩
        obtain ⟨θ, hθsupp, -, hθ⟩ :=
          PointedCone.mem_hull_image_iff_linearCombination.1 ((le_of_eq hζeq) hxζ)
        have hEq : ξ = θ :=
          hfam_indep.finsuppLinearCombination_injective (by rw [hξ, hθ])
        rw [hEq]
        exact (Finsupp.mem_supported' ℝ θ).1 hθsupp k hkR
      · obtain ⟨η, hηsupp, -, hη⟩ :=
          PointedCone.mem_hull_image_iff_linearCombination.1 ((le_of_eq hFeq) hxF)
        have hEq : ξ = η :=
          hfam_indep.finsuppLinearCombination_injective (by rw [hξ, hη])
        rw [hEq]
        exact (Finsupp.mem_supported' ℝ η).1 hηsupp k hkF
    · apply le_inf
      · exact (pointedHull_le_of_subset
          ((Set.image_mono Set.inter_subset_left).trans
            PointedCone.subset_hull)).trans (le_of_eq hFeq.symm)
      · exact (pointedHull_le_of_subset
          ((Set.image_mono Set.inter_subset_right).trans
            PointedCone.subset_hull)).trans (le_of_eq hζeq.symm)
  by_cases hnone : fam none ∈ F
  · right
    have hSF : {k | fam k ∈ F} = ({k | fam k ∈ F} ∩ Set.range some) ∪ {none} := by
      ext k
      cases k with
      | none => simp [hnone]
      | some ρ => simp
    calc F = PointedCone.hull ℝ (fam '' {k | fam k ∈ F}) := hFeq
      _ = PointedCone.hull ℝ (fam '' (({k | fam k ∈ F} ∩ Set.range some) ∪ {none})) :=
          congrArg (fun S => PointedCone.hull ℝ (fam '' S)) hSF
      _ = (F ⊓ ζ) ⊔ PointedCone.hull ℝ {p} := by
          have e1 : PointedCone.hull ℝ (fam '' (({k | fam k ∈ F} ∩ Set.range some) ∪ {none})) =
              PointedCone.hull ℝ (fam '' ({k | fam k ∈ F} ∩ Set.range some)) ⊔
                PointedCone.hull ℝ {p} := by
            rw [Set.image_union, ← hull_sup_hull, Set.image_singleton, hfam_none]
          exact e1.trans (congrArg (fun X => X ⊔ PointedCone.hull ℝ {p}) hFζeq.symm)
  · left
    have hSF : {k | fam k ∈ F} = {k | fam k ∈ F} ∩ Set.range some := by
      ext k
      cases k with
      | none => simp [hnone]
      | some ρ => simp
    calc F = PointedCone.hull ℝ (fam '' {k | fam k ∈ F}) := hFeq
      _ = PointedCone.hull ℝ (fam '' ({k | fam k ∈ F} ∩ Set.range some)) :=
          congrArg (fun S => PointedCone.hull ℝ (fam '' S)) hSF
      _ = F ⊓ ζ := hFζeq.symm

section CircuitContext

variable {K : ConeComplex.{u}} (B : K.Cobordism) (c : K.Cell)
  (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
  [Fintype (ToricRay σ)] [DecidableEq (ToricRay σ)]
  (hσ_mem : σ ∈ (B.fan c).cones) (hσ_simp : σ.IsSimplicial)
  (hσ_circuit : B.IsCircuit c σ) (hσ_dep : IsPiDependent σ)
  (v : ToricRay σ → (K.rays c → ℤ)) (w : ToricRay σ → ℝ) (r : ToricRay σ → ℝ)
  (hv_mem : ∀ i : ToricRay σ, ((K.cellLattice c) (v i), w i) ∈ i.toPointedCone)
  (hv_prim : ∀ i : ToricRay σ, TauCeti.IsPrimitive (v i))
  (hr_sum : ∑ i : ToricRay σ, r i • (K.cellLattice c) (v i) = 0)
  (hr_ne : ∃ i : ToricRay σ, r i ≠ 0)
  (hr_pos : 0 < ∑ i : ToricRay σ, r i * w i)
  (hr_max : ∀ i : ToricRay σ, |r i| ≤ 1)
  (hr_max_one : ∃ i : ToricRay σ, |r i| = 1)
  (hr_unique : ∀ (v' : ToricRay σ → (K.rays c → ℤ)) (w' : ToricRay σ → ℝ)
    (r' : ToricRay σ → ℝ),
    (∀ i : ToricRay σ, ((K.cellLattice c) (v' i), w' i) ∈ i.toPointedCone) →
    (∀ i : ToricRay σ, TauCeti.IsPrimitive (v' i)) →
    (∑ i : ToricRay σ, r' i • (K.cellLattice c) (v' i) = 0) →
    (∃ i : ToricRay σ, r' i ≠ 0) →
    (0 < ∑ i : ToricRay σ, r' i * w' i) →
    ∃ l : ℝ, 0 < l ∧ ∀ i : ToricRay σ, r' i = l * r i)

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_salient : (σ : ConvexCone ℝ ((K.rays c → ℝ) × ℝ)).Salient :=
  ((B.fan c).isToricCone hσ_mem).salient

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_isIntegralLattice_cellLattice : IsIntegralLattice (K.cellLattice c) := by
  classical
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  refine isIntegralLattice_of_basis (Pi.basisFun ℤ (K.rays c)) (Pi.basisFun ℝ (K.rays c)) ?_
  intro r'
  funext r
  rw [Pi.basisFun_apply, Pi.basisFun_apply]
  obtain rfl | h := eq_or_ne r r'
  · simp
  · simp [h]

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_cellLattice_injective : Function.Injective (K.cellLattice c) :=
  (circuit_isIntegralLattice_cellLattice B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique).injective

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_v_ne_zero (i : ToricRay σ) : v i ≠ 0 :=
  TauCeti.IsPrimitive.ne_zero (hv_prim i)

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_x_ne_zero (i : ToricRay σ) : (K.cellLattice c) (v i) ≠ 0 :=
  (map_eq_zero_iff _ (circuit_cellLattice_injective B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique)).not.2
    (circuit_v_ne_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique i)

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_rayGen_smul {gen : ToricRay σ → ((K.rays c → ℝ) × ℝ)}
    (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    ∃ α : ToricRay σ → ℝ, (∀ j, 0 < α j) ∧
      ∀ j, ((K.cellLattice c) (v j), w j) = α j • gen j := by
  have hex : ∀ j, ∃ a : ℝ, 0 < a ∧ ((K.cellLattice c) (v j), w j) = a • gen j := by
    intro j
    have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
    have hEq := toricRay_toPointedCone_eq_hull_rayGen hsal j hgen
    have h' : ((K.cellLattice c) (v j), w j) ∈ PointedCone.hull ℝ {gen j} :=
      hEq ▸ hv_mem j
    obtain ⟨a, ha0, ha⟩ := PointedCone.mem_hull_singleton.1 h'
    refine ⟨a, ha0.lt_of_ne' ?_, ha.symm⟩
    intro ha0'
    have hy0 : ((K.cellLattice c) (v j), w j) = 0 := by
      rw [← ha, ha0', zero_smul]
    exact circuit_x_ne_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique j (congrArg Prod.fst hy0)
  choose α hαpos hα using hex
  exact ⟨α, hαpos, hα⟩

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_relation_support_or_zero (t : ToricRay σ → ℝ)
    (ht : ∑ i, t i • (K.cellLattice c) (v i) = 0) :
    t = 0 ∨ ∀ i, t i ≠ 0 := by
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  by_cases ht0 : t = 0
  · exact Or.inl ht0
  right
  obtain ⟨α, hαpos, hα⟩ := circuit_rayGen_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hgen
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  set S : Set (ToricRay σ) := {j | t j ≠ 0} with hSdef
  have hdep : IsPiDependent (faceOfRays σ S) := by
    rw [faceOfRays_eq_hull_image hsal hgen S]
    exact isPiDependent_hull_of_relation (w := gen)
      (y := fun j => ((K.cellLattice c) (v j), w j)) (α := α) (t := t) (S := S)
      (linearIndependent_rayGen_of_isSimplicial hσ_simp hsal hgen)
      hαpos (fun j => hα j) ht0 ht (fun j hj => not_not.mp hj)
  have hFσ : (faceOfRays σ S).IsFaceOf σ := faceOfRays_isFaceOf hσ_simp hsal S
  have hFmem : faceOfRays σ S ∈ (B.fan c).cones := (B.fan c).mem_of_isFaceOf hσ_mem hFσ
  have hmin : Minimal (fun τ => τ ∈ (B.fan c).cones ∧ IsPiDependent τ) σ :=
    ConeComplex.Cobordism.isCircuit_iff.1 hσ_circuit
  have hle : σ ≤ faceOfRays σ S := hmin.2 ⟨hFmem, hdep⟩ hFσ.le
  intro j
  by_contra hcon
  have hjS : j ∉ S := fun hmem => hmem hcon
  have hmem1 : gen j ∈ faceOfRays σ S := hle (j.val.isFaceOf.le ((hgen j).1))
  exact hjS ((rayGen_mem_faceOfRays_iff hσ_simp hsal S j hgen).1 hmem1)

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_r_ne_zero (i : ToricRay σ) : r i ≠ 0 := by
  rcases circuit_relation_support_or_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique r hr_sum with h | h
  · obtain ⟨i0, hi0⟩ := hr_ne
    exact absurd (congrFun h i0) (by simpa using hi0)
  · exact h i

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_relation_eq_smul (t : ToricRay σ → ℝ)
    (ht : ∑ i, t i • (K.cellLattice c) (v i) = 0) :
    ∃ μ : ℝ, ∀ i, t i = μ * r i := by
  have hrne := hr_ne
  obtain ⟨i0, hi0⟩ := hrne
  refine ⟨t i0 / r i0, fun j => ?_⟩
  have hsrel : ∑ i, (t i - (t i0 / r i0) * r i) • (K.cellLattice c) (v i) = 0 := by
    calc ∑ i, (t i - (t i0 / r i0) * r i) • (K.cellLattice c) (v i)
        = ∑ i, (t i • (K.cellLattice c) (v i) -
            (t i0 / r i0) • (r i • (K.cellLattice c) (v i))) := by
          exact Finset.sum_congr rfl (fun i _ => by rw [sub_smul, mul_smul])
      _ = (∑ i, t i • (K.cellLattice c) (v i)) -
            (t i0 / r i0) • (∑ i, r i • (K.cellLattice c) (v i)) := by
          rw [Finset.sum_sub_distrib, Finset.smul_sum]
      _ = 0 := by rw [ht, hr_sum]; simp
  rcases circuit_relation_support_or_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
      (fun i => t i - (t i0 / r i0) * r i) hsrel with h0 | h0
  · have h1 := congrFun h0 j
    simp only [Pi.zero_apply] at h1
    exact sub_eq_zero.1 h1
  · exfalso
    exact h0 i0 (by rw [div_mul_cancel₀ _ hi0, sub_self])

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_exists_pos_neg :
    (∃ i, 0 < r i) ∧ (∃ i, r i < 0) := by
  have hxnn : ∀ i ρ, 0 ≤ ((K.cellLattice c) (v i)) ρ := by
    intro i ρ
    have hmem : ((K.cellLattice c) (v i), w i) ∈ σ := i.val.isFaceOf.le (hv_mem i)
    have hsupp : ((K.cellLattice c) (v i), w i) ∈ (B.fan c).support :=
      (B.fan c).mem_support.2 ⟨σ, hσ_mem, hmem⟩
    have himg := B.image_support c
    have hpos : (K.cellLattice c) (v i) ∈
        (PointedCone.positive ℝ (K.rays c → ℝ) : Set (K.rays c → ℝ)) := by
      rw [← himg]
      exact ⟨_, hsupp, rfl⟩
    exact hpos ρ
  have hrne := hr_ne
  obtain ⟨i0, -⟩ := hrne
  have hxpos : ∃ ρ, 0 < ((K.cellLattice c) (v i0)) ρ := by
    by_contra hcon
    push_neg at hcon
    apply circuit_x_ne_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique i0
    funext ρ
    exact le_antisymm (hcon ρ) (hxnn i0 ρ)
  obtain ⟨ρ, hρ⟩ := hxpos
  have hcoord : ∑ i, r i * (((K.cellLattice c) (v i)) ρ) = 0 := by
    have h1 := congrFun hr_sum ρ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    exact h1
  constructor
  · by_contra hcon
    push_neg at hcon
    have hterm : ∀ i ∈ Finset.univ, r i * (((K.cellLattice c) (v i)) ρ) ≤ 0 :=
      fun i _ => mul_nonpos_of_nonpos_of_nonneg (hcon i) (hxnn i ρ)
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 hcoord i0 (Finset.mem_univ i0)
    exact (mul_ne_zero (circuit_r_ne_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique i0) hρ.ne') hz
  · by_contra hcon
    push_neg at hcon
    have hterm : ∀ i ∈ Finset.univ, 0 ≤ r i * (((K.cellLattice c) (v i)) ρ) :=
      fun i _ => mul_nonneg (hcon i) (hxnn i ρ)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hcoord i0 (Finset.mem_univ i0)
    exact (mul_ne_zero (circuit_r_ne_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique i0) hρ.ne') hz

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_isPiDependent_faceOfRays_iff (S : Set (ToricRay σ)) :
    IsPiDependent (faceOfRays σ S) ↔ S = Set.univ := by
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  obtain ⟨α, hαpos, hα⟩ := circuit_rayGen_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hgen
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  constructor
  · intro hdep
    have hdep' : IsPiDependent (PointedCone.hull ℝ (gen '' S)) :=
      faceOfRays_eq_hull_image hsal hgen S ▸ hdep
    obtain ⟨t, ht0, htsupp, htrel⟩ := exists_relation_of_isPiDependent_hull
      (w := gen) (y := fun j => ((K.cellLattice c) (v j), w j)) (α := α) (S := S)
      (linearIndependent_rayGen_of_isSimplicial hσ_simp hsal hgen) hαpos (fun j => hα j) hdep'
    rcases circuit_relation_support_or_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
        hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique t htrel with h | h
    · exact absurd h ht0
    · refine Set.eq_univ_of_forall (fun i => ?_)
      by_contra hi
      exact h i (htsupp i hi)
  · intro hS
    rw [hS, faceOfRays_univ hσ_simp hsal]
    exact hσ_dep

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_faceOfRays_maximal (i : ToricRay σ) :
    Maximal (fun γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) => γ.IsFaceOf σ ∧ γ ≠ σ)
      (faceOfRays σ {j | j ≠ i}) := by
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  refine ⟨⟨faceOfRays_isFaceOf hσ_simp hsal _, ?_⟩, ?_⟩
  · intro heq
    have hmem1 : gen i ∈ faceOfRays σ {j | j ≠ i} :=
      (congrArg (fun C : PointedCone ℝ ((K.rays c → ℝ) × ℝ) => gen i ∈ C) heq.symm) ▸
        i.val.isFaceOf.le ((hgen i).1)
    have h2 := (rayGen_mem_faceOfRays_iff hσ_simp hsal {j | j ≠ i} i hgen).1 hmem1
    exact h2 rfl
  · intro γ hγ hle
    have hγeq : γ = faceOfRays σ {j | gen j ∈ γ} := by
      rw [faceOfRays_eq_hull_image hsal hgen]
      exact PointedCone.Face.eq_hull_image ⟨γ, hγ.1⟩
        (hull_range_rayGen_of_isSimplicial hσ_simp hsal hgen)
    have hSeq : {j | gen j ∈ γ} = {j | j ≠ i} := by
      ext j
      constructor
      · intro hj
        by_contra hji
        have hji2 : j = i := not_not.mp hji
        apply hγ.2
        rw [hγeq, show {j | gen j ∈ γ} = Set.univ from
          Set.eq_univ_of_forall (fun k => by
            by_cases hk : k = i
            · subst hk
              rw [← hji2]
              exact hj
            · exact hle (rayGen_mem_faceOfRays hk hgen)),
          faceOfRays_univ hσ_simp hsal]
      · intro hj
        exact hle (rayGen_mem_faceOfRays hj hgen)
    have hγeq2 : γ = faceOfRays σ {j | j ≠ i} := hγeq.trans (by rw [hSeq])
    rw [hγeq2]

include B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_pi_map_eq_hull :
    ((σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :
        PointedCone ℝ (K.rays c → ℝ)) : Set (K.rays c → ℝ)) =
      ((PointedCone.hull ℝ (Set.range fun j => (K.cellLattice c) (v j)) :
        PointedCone ℝ (K.rays c → ℝ)) : Set (K.rays c → ℝ)) := by
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  obtain ⟨α, hαpos, hα⟩ := circuit_rayGen_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hgen
  have hfst_g : ∀ j, (gen j).1 = (α j)⁻¹ • (K.cellLattice c) (v j) := by
    intro j
    have h : ((K.cellLattice c) (v j), w j).1 = α j • (gen j).1 :=
      congrArg Prod.fst (hα j)
    calc (gen j).1 = (α j)⁻¹ • (α j • (gen j).1) := by
          rw [smul_smul, inv_mul_cancel₀ (hαpos j).ne', one_smul]
      _ = (α j)⁻¹ • (K.cellLattice c) (v j) := by rw [← h]
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := (PointedCone.mem_map).1 hz
    rw [← faceOfRays_univ hσ_simp hsal] at hy
    obtain ⟨a, -, ha0, haeq⟩ := (mem_faceOfRays_iff_sum Set.univ y hsal hgen).1 hy
    rw [← Set.image_univ]
    refine (PointedCone.mem_hull_image_iff_sum).2
      ⟨fun j => a j / α j, fun j hj => (hj (Set.mem_univ j)).elim,
        fun j => div_nonneg (ha0 j) (hαpos j).le, ?_⟩
    calc ∑ j, (a j / α j) • (K.cellLattice c) (v j)
        = ∑ j, a j • (gen j).1 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hfst_g j, smul_smul, ← div_eq_mul_inv]
      _ = (∑ j, a j • gen j).1 := by simp [Prod.fst_sum]
      _ = y.1 := by rw [haeq]
  · intro hz
    rw [← Set.image_univ] at hz
    obtain ⟨a, -, ha0, haeq⟩ := (PointedCone.mem_hull_image_iff_sum).1 hz
    refine (PointedCone.mem_map).2 ⟨∑ j, (a j * α j) • gen j, ?_, ?_⟩
    · exact (congrArg (fun C : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
          (∑ j, (a j * α j) • gen j) ∈ C) (faceOfRays_univ hσ_simp hsal)) ▸
        (mem_faceOfRays_iff_sum Set.univ _ hsal hgen).2
          ⟨fun j => a j * α j, fun j hj => (hj (Set.mem_univ j)).elim,
            fun j => mul_nonneg (ha0 j) (hαpos j).le, rfl⟩
    · calc (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) (∑ j, (a j * α j) • gen j)
          = ∑ j, a j • (K.cellLattice c) (v j) := by
            simp only [map_sum, LinearMap.fst_apply, Prod.smul_fst]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hfst_g j, smul_smul, mul_assoc,
              mul_inv_cancel₀ (hαpos j).ne', mul_one]
        _ = z := haeq


include B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_centers_eq_sum :
    ∃ cc1 cc2 : ToricRay σ → ℝ, (∀ j, 0 < cc1 j) ∧ (∀ j, 0 < cc2 j) ∧
      (∑ j, cc1 j • (K.cellLattice c) (v j) =
        (K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).1) ∧
      (∑ j, cc2 j • (K.cellLattice c) (v j) =
        (K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).2) := by
  have hrj0 : ∀ j, r j ≠ 0 := fun j => circuit_r_ne_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique j
  have hcent1 : (K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).1 =
      ∑ j, (if r j < 0 then (1 : ℝ) else 0) • (K.cellLattice c) (v j) := by
    have h1 : (ConeComplex.Cobordism.circuitCenters c σ v r).1 =
        ∑ j, if r j < 0 then v j else 0 := by
      simpa using congrArg Prod.fst (ConeComplex.Cobordism.circuitCenters_def c σ v r)
    rw [h1, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : r j < 0 <;> simp [hj]
  have hcent2 : (K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).2 =
      ∑ j, (if 0 < r j then (1 : ℝ) else 0) • (K.cellLattice c) (v j) := by
    have h1 : (ConeComplex.Cobordism.circuitCenters c σ v r).2 =
        ∑ j, if 0 < r j then v j else 0 := by
      simpa using congrArg Prod.snd (ConeComplex.Cobordism.circuitCenters_def c σ v r)
    rw [h1, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : 0 < r j <;> simp [hj]
  have hcc1 : ∀ j, 0 < (if r j < 0 then (1 : ℝ) else 0) + (1 / 2) * r j := by
    intro j
    have hle := hr_max j
    by_cases hj : r j < 0
    · simp only [hj, if_true]
      have := (abs_le.1 hle).1
      linarith
    · simp only [hj, if_false, zero_add]
      have hpos : 0 < r j := lt_of_le_of_ne' (le_of_not_gt hj) (hrj0 j)
      linarith
  have hcc2 : ∀ j, 0 < (if 0 < r j then (1 : ℝ) else 0) - (1 / 2) * r j := by
    intro j
    have hle := hr_max j
    by_cases hj : 0 < r j
    · simp only [hj, if_true]
      have := (abs_le.1 hle).2
      linarith
    · simp only [hj, if_false, zero_sub]
      have hneg : r j < 0 := lt_of_le_of_ne (le_of_not_gt hj) (hrj0 j)
      linarith
  have hsum1 : ∑ j, ((if r j < 0 then (1 : ℝ) else 0) + (1 / 2) * r j) •
        (K.cellLattice c) (v j) =
      (K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).1 := by
    calc ∑ j, ((if r j < 0 then (1 : ℝ) else 0) + (1 / 2) * r j) •
          (K.cellLattice c) (v j)
        = ∑ j, ((if r j < 0 then (1 : ℝ) else 0) • (K.cellLattice c) (v j) +
            ((1 : ℝ) / 2) • (r j • (K.cellLattice c) (v j))) :=
          Finset.sum_congr rfl (fun j _ => by split_ifs <;> module)
      _ = (∑ j, (if r j < 0 then (1 : ℝ) else 0) • (K.cellLattice c) (v j)) +
            ((1 : ℝ) / 2) • (∑ j, r j • (K.cellLattice c) (v j)) := by
          rw [Finset.sum_add_distrib, Finset.smul_sum]
      _ = (K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).1 := by
          rw [← hcent1, hr_sum, smul_zero, add_zero]
  have hsum2 : ∑ j, ((if 0 < r j then (1 : ℝ) else 0) - (1 / 2) * r j) •
        (K.cellLattice c) (v j) =
      (K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).2 := by
    calc ∑ j, ((if 0 < r j then (1 : ℝ) else 0) - (1 / 2) * r j) •
          (K.cellLattice c) (v j)
        = ∑ j, ((if 0 < r j then (1 : ℝ) else 0) • (K.cellLattice c) (v j) -
            ((1 : ℝ) / 2) • (r j • (K.cellLattice c) (v j))) :=
          Finset.sum_congr rfl (fun j _ => by split_ifs <;> module)
      _ = (∑ j, (if 0 < r j then (1 : ℝ) else 0) • (K.cellLattice c) (v j)) -
            ((1 : ℝ) / 2) • (∑ j, r j • (K.cellLattice c) (v j)) := by
          rw [Finset.sum_sub_distrib, Finset.smul_sum]
      _ = (K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).2 := by
          rw [← hcent2, hr_sum, smul_zero, sub_zero]
  exact ⟨fun j => (if r j < 0 then (1 : ℝ) else 0) + (1 / 2) * r j,
    fun j => (if 0 < r j then (1 : ℝ) else 0) - (1 / 2) * r j, hcc1, hcc2, hsum1, hsum2⟩

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_centers_mem_intrinsicInterior :
    (((K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).1 ∈
        intrinsicInterior ℝ
          ((σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :
            PointedCone ℝ (K.rays c → ℝ)) : Set (K.rays c → ℝ)))
      ∧ ((K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).2 ∈
        intrinsicInterior ℝ
          ((σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :
            PointedCone ℝ (K.rays c → ℝ)) : Set (K.rays c → ℝ)))) := by
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  classical
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  haveI : Fintype (K.rays c) := Fintype.ofFinite _
  have hset := circuit_pi_map_eq_hull B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  obtain ⟨cc1, cc2, hcc1, hcc2, hs1, hs2⟩ := circuit_centers_eq_sum B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  constructor
  · rw [← hs1, hset]
    exact mem_intrinsicInterior_hull_of_pos _ _ hcc1
  · rw [← hs2, hset]
    exact mem_intrinsicInterior_hull_of_pos _ _ hcc2

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_fiber_parametrization (n : K.rays c → ℝ) (cc : ToricRay σ → ℝ)
    (hcc : ∀ j, 0 < cc j) (hcn : ∑ j, cc j • (K.cellLattice c) (v j) = n)
    (y : (K.rays c → ℝ) × ℝ) (hyσ : y ∈ σ) (hy1 : y.1 = n) :
    (∃ μ : ℝ, (∀ j, 0 < r j → -cc j / r j ≤ μ) ∧
      (∀ j, r j < 0 → μ ≤ -cc j / r j) ∧
      y = ∑ j, (cc j + μ * r j) • ((K.cellLattice c) (v j), w j)) ∧
    (∀ μ : ℝ, (∀ j, 0 < r j → -cc j / r j ≤ μ) →
      (∀ j, r j < 0 → μ ≤ -cc j / r j) →
      (∑ j, (cc j + μ * r j) • ((K.cellLattice c) (v j), w j)) ∈ σ ∧
      (∑ j, (cc j + μ * r j) • ((K.cellLattice c) (v j), w j)).1 = n) := by
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  obtain ⟨α, hαpos, hα⟩ := circuit_rayGen_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hgen
  rw [← faceOfRays_univ hσ_simp hsal] at hyσ
  obtain ⟨a, -, ha0, haeq⟩ := (mem_faceOfRays_iff_sum Set.univ y hsal hgen).1 hyσ
  set ã : ToricRay σ → ℝ := fun j => a j / α j with hãdef
  have hãnn : ∀ j, 0 ≤ ã j := fun j => div_nonneg (ha0 j) (hαpos j).le
  have hy_eq : y = ∑ j, ã j • ((K.cellLattice c) (v j), w j) := by
    rw [← haeq]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hα j, smul_smul, div_mul_cancel₀ _ (hαpos j).ne']
  have hrel0 : ∑ j, (ã j - cc j) • (K.cellLattice c) (v j) = 0 := by
    calc ∑ j, (ã j - cc j) • (K.cellLattice c) (v j)
        = (∑ j, ã j • (K.cellLattice c) (v j)) -
            (∑ j, cc j • (K.cellLattice c) (v j)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun j _ => sub_smul _ _ _)
      _ = 0 := by
          have h1a : (∑ j, ã j • ((K.cellLattice c) (v j), w j)).1 =
              ∑ j, ã j • (K.cellLattice c) (v j) := by simp [Prod.fst_sum]
          have h1 : (∑ j, ã j • (K.cellLattice c) (v j)) = n := by
            rw [← h1a, ← hy_eq]; exact hy1
          rw [h1, hcn, sub_self]
  obtain ⟨μ, hμ⟩ := circuit_relation_eq_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep
    v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
    (fun j => ã j - cc j) hrel0
  refine ⟨⟨μ, ?_, ?_, ?_⟩, ?_⟩
  · intro j hrpos
    have h2 : 0 ≤ ã j := hãnn j
    have h3 : ã j - cc j = μ * r j := hμ j
    have h4 : -cc j ≤ μ * r j := by linarith
    exact (div_le_iff₀ hrpos).2 h4
  · intro j hrneg
    have h2 : 0 ≤ ã j := hãnn j
    have h3 : ã j - cc j = μ * r j := hμ j
    have h4 : -cc j ≤ μ * r j := by linarith
    exact (le_div_iff_of_neg hrneg).2 h4
  · rw [hy_eq]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h3 : ã j - cc j = μ * r j := hμ j
    rw [show cc j + μ * r j = ã j by linarith]
  · intro μ hμlo hμhi
    have hrj0 : ∀ j, r j ≠ 0 := fun j => circuit_r_ne_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique j
    have hbnn : ∀ j, 0 ≤ cc j + μ * r j := by
      intro j
      rcases lt_or_gt_of_ne (hrj0 j) with hneg | hpos
      · have h1 : μ ≤ -cc j / r j := hμhi j hneg
        have h2 := mul_le_mul_of_nonpos_right h1 hneg.le
        rw [neg_div, neg_mul, div_mul_cancel₀ _ (hrj0 j)] at h2
        linarith
      · have h1 : -cc j / r j ≤ μ := hμlo j hpos
        have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
        rw [neg_div, neg_mul, div_mul_cancel₀ _ (hrj0 j)] at h2
        linarith
    constructor
    · set p : (K.rays c → ℝ) × ℝ :=
        ∑ j, (cc j + μ * r j) • ((K.cellLattice c) (v j), w j) with hpdef
      rw [← faceOfRays_univ hσ_simp hsal]
      refine (mem_faceOfRays_iff_sum Set.univ p hsal hgen).2
        ⟨fun j => (cc j + μ * r j) * α j, fun j hj => (hj (Set.mem_univ j)).elim,
          fun j => mul_nonneg (hbnn j) (hαpos j).le, ?_⟩
      rw [hpdef]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hα j, smul_smul]
    · have h1 : (∑ j, (cc j + μ * r j) • ((K.cellLattice c) (v j), w j)).1 =
          ∑ j, (cc j + μ * r j) • (K.cellLattice c) (v j) := by simp [Prod.fst_sum]
      rw [h1]
      calc ∑ j, (cc j + μ * r j) • (K.cellLattice c) (v j)
          = ∑ j, (cc j • (K.cellLattice c) (v j) +
              μ • (r j • (K.cellLattice c) (v j))) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [add_smul, mul_smul]
        _ = n := by
            rw [Finset.sum_add_distrib, ← Finset.smul_sum, hcn, hr_sum]
            simp

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_endpoint_rational (b : ToricRay σ → ℝ)
    (hb : ∀ j, ∃ q : ℚ, (q : ℝ) = b j) :
    ∃ KK : ℕ, KK ≠ 0 ∧ ∃ nhat : (K.rays c → ℤ) × ℤ,
      (K.heightLattice c) nhat =
        (KK : ℝ) • (∑ j, b j • ((K.cellLattice c) (v j), w j)) := by
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  obtain ⟨α, hαpos, hα⟩ := circuit_rayGen_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hgen
  have hhi : IsIntegralLattice (K.heightLattice c) :=
    IsIntegralLattice.prod (circuit_isIntegralLattice_cellLattice B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique)
      isIntegralLattice_castAddHom
  set lat : ToricRay σ → (K.rays c → ℤ) × ℤ := fun j =>
    primitiveGenerator hhi ((B.fan c).isToricCone hσ_mem) j with hlatdef
  have hexμ : ∀ j, ∃ μ : ℝ, 0 < μ ∧
      (K.heightLattice c) (lat j) = μ • ((K.cellLattice c) (v j), w j) ∧
      ∃ q : ℚ, (q : ℝ) = μ := by
    intro j
    have hlat0 : lat j ≠ 0 := primitiveGenerator_ne_zero _ _ _
    have hIne : (K.heightLattice c) (lat j) ≠ 0 :=
      (map_eq_zero_iff _ hhi.injective).not.2 hlat0
    have hmem : (K.heightLattice c) (lat j) ∈ PointedCone.hull ℝ {gen j} := by
      rw [← toricRay_toPointedCone_eq_hull_rayGen hsal j hgen]
      exact primitiveGenerator_mem _ _ _
    obtain ⟨s, hs0, hs⟩ := PointedCone.mem_hull_singleton.1 hmem
    have hspos : 0 < s := hs0.lt_of_ne' (fun h => hIne (by rw [← hs, h, zero_smul]))
    have heq : (K.heightLattice c) (lat j) =
        (s / α j) • ((K.cellLattice c) (v j), w j) := by
      calc (K.heightLattice c) (lat j) = s • gen j := hs.symm
        _ = (s / α j) • ((K.cellLattice c) (v j), w j) := by
            rw [hα j, smul_smul, div_mul_cancel₀ _ (hαpos j).ne']
    refine ⟨s / α j, div_pos hspos (hαpos j), heq, ?_⟩
    obtain ⟨ρ0, hρ0⟩ : ∃ ρ, (v j) ρ ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact circuit_v_ne_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique j (by
        funext ρ
        simpa using hcon ρ)
    have hcoord : (((lat j).1 ρ0 : ℤ) : ℝ) =
        (s / α j) * (((v j) ρ0 : ℤ) : ℝ) := by
      have h1 := congrArg Prod.fst heq
      have h2 := congrFun h1 ρ0
      simpa using h2
    refine ⟨((lat j).1 ρ0 : ℚ) / ((v j) ρ0 : ℚ), ?_⟩
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast,
      div_eq_iff (Int.cast_ne_zero.2 hρ0)]
    exact hcoord
  choose μ' hμ'pos hμ'eq hμ'rat using hexμ
  choose qμ hqμ using hμ'rat
  choose qb hqb using hb
  set qa : ToricRay σ → ℚ := fun j => qb j / qμ j with hqadef
  obtain ⟨KK, hKK0, hKK⟩ := exists_nat_mul_rat_mem_intCast qa
  choose z hz using hKK
  refine ⟨KK, hKK0, ∑ j, z j • lat j, ?_⟩
  calc (K.heightLattice c) (∑ j, z j • lat j)
      = ∑ j, ((z j : ℤ) : ℝ) • ((K.heightLattice c) (lat j)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun j _ => by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul (R := ℝ)])
    _ = ∑ j, (KK : ℝ) • (b j • ((K.cellLattice c) (v j), w j)) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hzcast : ((z j : ℤ) : ℝ) = (KK : ℝ) * (b j / μ' j) := by
          have h1 : (KK : ℚ) * qa j = ((z j : ℤ) : ℚ) := hz j
          calc ((z j : ℤ) : ℝ) = (((z j : ℤ) : ℚ) : ℝ) := by simp
            _ = (((KK : ℚ) * qa j : ℚ) : ℝ) := by rw [← h1]
            _ = (KK : ℝ) * (b j / μ' j) := by
                simp [hqadef, hqb j, hqμ j]
        rw [hμ'eq j, smul_smul, smul_smul, hzcast]
        congr 1
        rw [mul_assoc, div_mul_cancel₀ _ (hμ'pos j).ne']
    _ = (KK : ℝ) • (∑ j, b j • ((K.cellLattice c) (v j), w j)) := by
        rw [← Finset.smul_sum]

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_exists_midpoint (n : K.rays c → ℝ) (cc : ToricRay σ → ℝ)
    (hcc : ∀ j, 0 < cc j) (hcn : ∑ j, cc j • (K.cellLattice c) (v j) = n)
    (hrat_r : ∀ j, ∃ q : ℚ, r j = (q : ℝ)) (hrat_cc : ∀ j, ∃ q : ℚ, cc j = (q : ℝ))
    (hn_lat : ∃ u : K.rays c → ℤ, (K.cellLattice c) u = n) :
    ∃ p : (K.rays c → ℝ) × ℝ, ∃ b : ToricRay σ → ℝ,
      (∀ j, 0 < b j) ∧ p = ∑ j, b j • ((K.cellLattice c) (v j), w j) ∧
      p ∈ midray σ n ∧ p.1 = n ∧
      (∃ nhat : (K.rays c → ℤ) × ℤ, ∃ k : ℕ, k ≠ 0 ∧ (K.heightLattice c) nhat = (k : ℝ) • p) := by
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  obtain ⟨α, hαpos, hα⟩ := circuit_rayGen_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hgen
  have hrj0 : ∀ j, r j ≠ 0 := fun j => circuit_r_ne_zero B c σ hσ_mem hσ_simp hσ_circuit
    hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique j
  obtain ⟨hpos_ex, hneg_ex⟩ := circuit_exists_pos_neg B c σ hσ_mem hσ_simp hσ_circuit
    hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  -- The admissible interval for the parameter along the relation.
  set Sp : Finset (ToricRay σ) := Finset.univ.filter (fun j => 0 < r j) with hSpdef
  set Sn : Finset (ToricRay σ) := Finset.univ.filter (fun j => r j < 0) with hSndef
  have hSp : Sp.Nonempty := by
    obtain ⟨j0, hj0⟩ := hpos_ex
    exact ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_univ j0, hj0⟩⟩
  have hSn : Sn.Nonempty := by
    obtain ⟨j0, hj0⟩ := hneg_ex
    exact ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_univ j0, hj0⟩⟩
  set tL : ℝ := (Sp.image fun j => -cc j / r j).max'
    (Finset.Nonempty.image hSp (fun j => -cc j / r j)) with htLdef
  set tR : ℝ := (Sn.image fun j => -cc j / r j).min'
    (Finset.Nonempty.image hSn (fun j => -cc j / r j)) with htRdef
  have htL_mem : ∃ j ∈ Sp, tL = -cc j / r j := by
    have h1 := Finset.max'_mem (Sp.image fun j => -cc j / r j) (Finset.Nonempty.image hSp (fun j => -cc j / r j))
    obtain ⟨j, hj, hj2⟩ := Finset.mem_image.1 h1
    exact ⟨j, hj, hj2.symm⟩
  have htR_mem : ∃ j ∈ Sn, tR = -cc j / r j := by
    have h1 := Finset.min'_mem (Sn.image fun j => -cc j / r j) (Finset.Nonempty.image hSn (fun j => -cc j / r j))
    obtain ⟨j, hj, hj2⟩ := Finset.mem_image.1 h1
    exact ⟨j, hj, hj2.symm⟩
  have htL_le : ∀ j ∈ Sp, -cc j / r j ≤ tL := fun j hj =>
    Finset.le_max' (Sp.image (fun j => -cc j / r j)) (-cc j / r j) (Finset.mem_image.2 ⟨j, hj, rfl⟩ : (-cc j / r j) ∈ Sp.image (fun j => -cc j / r j))
  have htR_ge : ∀ j ∈ Sn, tR ≤ -cc j / r j := fun j hj =>
    Finset.min'_le (Sn.image (fun j => -cc j / r j)) (-cc j / r j) (Finset.mem_image.2 ⟨j, hj, rfl⟩ : (-cc j / r j) ∈ Sn.image (fun j => -cc j / r j))
  have htL0 : tL < 0 := by
    obtain ⟨j, hj, hj2⟩ := htL_mem
    have hrpos : 0 < r j := (Finset.mem_filter.1 hj).2
    rw [hj2]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 (hcc j)) hrpos
  have htR0 : 0 < tR := by
    obtain ⟨j, hj, hj2⟩ := htR_mem
    have hrneg : r j < 0 := (Finset.mem_filter.1 hj).2
    rw [hj2]
    exact div_pos_of_neg_of_neg (neg_lt_zero.2 (hcc j)) hrneg
  have htLR : tL < tR := lt_of_le_of_lt htL0.le htR0
  have hcoeff_nonneg : ∀ t ∈ Set.Icc tL tR, ∀ j, 0 ≤ cc j + t * r j := by
    intro t ht j
    obtain ⟨ht1, ht2⟩ := ht
    rcases lt_or_gt_of_ne (hrj0 j) with hneg | hpos
    · -- r j < 0 : t ≤ tR ≤ -cc j / r j
      have h1 : t ≤ -cc j / r j :=
        le_trans ht2 (htR_ge j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hneg⟩))
      have h2 := mul_le_mul_of_nonpos_right h1 hneg.le
      rw [neg_div, neg_mul, div_mul_cancel₀ _ (hrj0 j)] at h2
      linarith
    · have h1 : -cc j / r j ≤ t :=
        le_trans (htL_le j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hpos⟩)) ht1
      have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [neg_div, neg_mul, div_mul_cancel₀ _ (hrj0 j)] at h2
      linarith
  -- Endpoint points.
  set bL : ToricRay σ → ℝ := fun j => cc j + tL * r j with hbLdef
  set bR : ToricRay σ → ℝ := fun j => cc j + tR * r j with hbRdef
  set pL : (K.rays c → ℝ) × ℝ :=
    ∑ j, bL j • ((K.cellLattice c) (v j), w j) with hpLdef
  set pR : (K.rays c → ℝ) × ℝ :=
    ∑ j, bR j • ((K.cellLattice c) (v j), w j) with hpRdef
  have hbLnn : ∀ j, 0 ≤ bL j := fun j =>
    hcoeff_nonneg tL ⟨le_rfl, htLR.le⟩ j
  have hbRnn : ∀ j, 0 ≤ bR j := fun j =>
    hcoeff_nonneg tR ⟨htLR.le, le_rfl⟩ j
  have hfst_eq : ∀ b : ToricRay σ → ℝ, (∀ j, b j = cc j + tL * r j) →
      (∑ j, b j • ((K.cellLattice c) (v j), w j)).1 = n := by
    intro b hb
    have h1 : (∑ j, b j • ((K.cellLattice c) (v j), w j)).1 =
        ∑ j, b j • (K.cellLattice c) (v j) := by simp [Prod.fst_sum]
    rw [h1]
    calc ∑ j, b j • (K.cellLattice c) (v j)
        = ∑ j, (cc j • (K.cellLattice c) (v j) +
            tL • (r j • (K.cellLattice c) (v j))) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hb j, add_smul, mul_smul]
      _ = n := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, hcn, hr_sum]
          simp
  have hpL1 : pL.1 = n := hfst_eq bL (fun j => rfl)
  have hpR1 : pR.1 = n := by
    have h1 : (∑ j, bR j • ((K.cellLattice c) (v j), w j)).1 =
        ∑ j, bR j • (K.cellLattice c) (v j) := by simp [Prod.fst_sum]
    rw [hpRdef, h1]
    calc ∑ j, bR j • (K.cellLattice c) (v j)
        = ∑ j, (cc j • (K.cellLattice c) (v j) +
            tR • (r j • (K.cellLattice c) (v j))) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [add_smul, mul_smul]
      _ = n := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, hcn, hr_sum]
          simp
  have hpLσ : pL ∈ σ := by
    rw [← faceOfRays_univ hσ_simp hsal]
    refine (mem_faceOfRays_iff_sum Set.univ pL hsal hgen).2
      ⟨fun j => bL j * α j, fun j hj => (hj (Set.mem_univ j)).elim,
        fun j => mul_nonneg (hbLnn j) (hαpos j).le, ?_⟩
    rw [hpLdef]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hα j, smul_smul]
  have hpRσ : pR ∈ σ := by
    rw [← faceOfRays_univ hσ_simp hsal]
    refine (mem_faceOfRays_iff_sum Set.univ pR hsal hgen).2
      ⟨fun j => bR j * α j, fun j hj => (hj (Set.mem_univ j)).elim,
        fun j => mul_nonneg (hbRnn j) (hαpos j).le, ?_⟩
    rw [hpRdef]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hα j, smul_smul]
  -- Height comparison along the fiber.
  have hfiber : ∀ y ∈ σ, y.1 = n →
      ∃ μ : ℝ, tL ≤ μ ∧ μ ≤ tR ∧
        y = ∑ j, (cc j + μ * r j) • ((K.cellLattice c) (v j), w j) := by
    intro y hyσ hy1
    obtain ⟨⟨μ, hμlo, hμhi, hy_eq⟩, -⟩ :=
      circuit_fiber_parametrization B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique n cc hcc hcn y hyσ hy1
    refine ⟨μ, ?_, ?_, hy_eq⟩
    · apply Finset.max'_le
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact hμlo j (Finset.mem_filter.1 hj).2
    · apply Finset.le_min'
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact hμhi j (Finset.mem_filter.1 hj).2
  have hminmax : ∀ y ∈ σ, y.1 = n → pL.2 ≤ y.2 ∧ y.2 ≤ pR.2 := by
    intro y hyσ hy1
    obtain ⟨μ, hμ1, hμ2, hy_eq⟩ := hfiber y hyσ hy1
    have hheight_eq : ∀ b : ToricRay σ → ℝ,
        (∑ j, b j • ((K.cellLattice c) (v j), w j)).2 = ∑ j, b j * w j := by
      intro b
      simp [Prod.snd_sum]
    have hS : (0:ℝ) < ∑ j, r j * w j := hr_pos
    have hdiff : ∀ t : ℝ, (∑ j, (cc j + t * r j) * w j) =
        (∑ j, cc j * w j) + t * (∑ j, r j * w j) := by
      intro t
      rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    have eL : pL.2 = (∑ j, cc j * w j) + tL * (∑ j, r j * w j) := by
      rw [hpLdef, hheight_eq]; exact hdiff tL
    have eR : pR.2 = (∑ j, cc j * w j) + tR * (∑ j, r j * w j) := by
      rw [hpRdef, hheight_eq]; exact hdiff tR
    have ey : y.2 = (∑ j, cc j * w j) + μ * (∑ j, r j * w j) := by
      rw [hy_eq, hheight_eq]; exact hdiff μ
    constructor
    · rw [eL, ey]
      have : 0 ≤ (μ - tL) * (∑ j, r j * w j) :=
        mul_nonneg (sub_nonneg.2 hμ1) hS.le
      linarith
    · rw [ey, eR]
      have : 0 ≤ (tR - μ) * (∑ j, r j * w j) :=
        mul_nonneg (sub_nonneg.2 hμ2) hS.le
      linarith
  -- The midpoint.
  set tm : ℝ := (tL + tR) / 2 with htmdef
  set bM : ToricRay σ → ℝ := fun j => cc j + tm * r j with hbMdef
  have hbMpos : ∀ j, 0 < bM j := by
    intro j
    have h1 : bM j = (bL j + bR j) / 2 := by
      simp only [hbMdef, hbLdef, hbRdef, htmdef]
      ring
    have h2 : 0 ≤ bL j := hbLnn j
    have h3 : 0 ≤ bR j := hbRnn j
    by_contra hcon
    have h4 : bM j ≤ 0 := le_of_not_gt hcon
    rw [h1] at h4
    have h5 : bL j + bR j = 0 := by linarith
    have h6 := (add_eq_zero_iff_of_nonneg h2 h3).1 h5
    have h7 : bR j - bL j = 0 := by rw [h6.1, h6.2, sub_self]
    have h8 : (tR - tL) * r j = 0 := by
      simp only [hbLdef, hbRdef] at h7 ⊢
      linarith [h7]
    have h9 : r j = 0 := by
      rcases (mul_eq_zero.1 h8) with h | h
      · exact absurd h (sub_ne_zero.2 htLR.ne')
      · exact h
    exact hrj0 j h9
  set p : (K.rays c → ℝ) × ℝ := midpoint ℝ pL pR with hpdef
  have hscal : ∀ j, (⅟2 : ℝ) * (cc j + tL * r j) + (⅟2 : ℝ) * (cc j + tR * r j) =
      cc j + tm * r j := by
    intro j
    rw [htmdef]
    simp only [invOf_eq_inv]
    ring
  have hp_eq : p = ∑ j, bM j • ((K.cellLattice c) (v j), w j) := by
    rw [hpdef, midpoint_eq_smul_add, hpLdef, hpRdef, smul_add, Finset.smul_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_smul, smul_smul, ← add_smul]
    simp only [hbMdef, hbLdef, hbRdef]
    rw [hscal j]
  have hp1 : p.1 = n := by
    rw [hp_eq]
    have h1 : (∑ j, bM j • ((K.cellLattice c) (v j), w j)).1 =
        ∑ j, bM j • (K.cellLattice c) (v j) := by simp [Prod.fst_sum]
    rw [h1]
    calc ∑ j, bM j • (K.cellLattice c) (v j)
        = ∑ j, (cc j • (K.cellLattice c) (v j) +
            tm • (r j • (K.cellLattice c) (v j))) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hbMdef, add_smul, mul_smul]
      _ = n := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, hcn, hr_sum]
          simp
  have hp_mid : p ∈ midray σ n := by
    rw [midray_def]
    refine PointedCone.subset_hull ⟨pL, hpLσ, pR, hpRσ, hpL1, hpR1, ?_, rfl⟩
    intro y hy hy1
    exact hminmax y hy hy1
  refine ⟨p, bM, hbMpos, hp_eq, hp_mid, hp1, ?_⟩
  choose qr hqr using hrat_r
  choose qc hqc using hrat_cc
  obtain ⟨tLq, htLq⟩ : ∃ q : ℚ, (q : ℝ) = tL := by
    obtain ⟨j, -, hj2⟩ := htL_mem
    refine ⟨-(qc j / qr j), ?_⟩
    push_cast
    rw [← hqc j, ← hqr j, ← neg_div, hj2]
  obtain ⟨tRq, htRq⟩ : ∃ q : ℚ, (q : ℝ) = tR := by
    obtain ⟨j, -, hj2⟩ := htR_mem
    refine ⟨-(qc j / qr j), ?_⟩
    push_cast
    rw [← hqc j, ← hqr j, ← neg_div, hj2]
  have hbLrat : ∀ j, ∃ q : ℚ, (q : ℝ) = bL j := fun j =>
    ⟨qc j + tLq * qr j, by
      push_cast
      rw [← hqc j, ← hqr j, htLq]⟩
  have hbRrat : ∀ j, ∃ q : ℚ, (q : ℝ) = bR j := fun j =>
    ⟨qc j + tRq * qr j, by
      push_cast
      rw [← hqc j, ← hqr j, htRq]⟩
  obtain ⟨KL, hKL0, nhatL, hnhatL⟩ := circuit_endpoint_rational B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique bL hbLrat
  obtain ⟨KR, hKR0, nhatR, hnhatR⟩ := circuit_endpoint_rational B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique bR hbRrat
  have hscalar : ((2 * (KL * KR) : ℕ) : ℝ) * (2 : ℝ)⁻¹ = (KL : ℝ) * (KR : ℝ) := by
    push_cast
    field_simp
  refine ⟨KR • nhatL + KL • nhatR, 2 * (KL * KR),
    mul_ne_zero two_ne_zero (mul_ne_zero hKL0 hKR0), ?_⟩
  calc (K.heightLattice c) (KR • nhatL + KL • nhatR)
      = (KR : ℝ) • (K.heightLattice c) nhatL + (KL : ℝ) • (K.heightLattice c) nhatR := by
        simp only [map_add, map_nsmul, Nat.cast_smul_eq_nsmul]
    _ = (KR : ℝ) • ((KL : ℝ) • pL) + (KL : ℝ) • ((KR : ℝ) • pR) := by
        rw [hnhatL, hnhatR]
    _ = ((KL * KR : ℕ) : ℝ) • (pL + pR) := by
        simp only [smul_add, smul_smul, Nat.cast_mul, mul_comm (↑KR : ℝ) (↑KL : ℝ)]
    _ = ((2 * (KL * KR) : ℕ) : ℝ) • p := by
        rw [hpdef, midpoint_eq_smul_add, smul_smul, invOf_eq_inv, hscalar, Nat.cast_mul]

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_ratio_rat (i0 : ToricRay σ) (j : ToricRay σ) :
    ∃ q : ℚ, r j = (q : ℝ) * r i0 := by
  classical
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  haveI : Fintype (K.rays c) := Fintype.ofFinite _
  have hrj0 : ∀ k, r k ≠ 0 := fun k => circuit_r_ne_zero B c σ hσ_mem hσ_simp hσ_circuit
    hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique k
  by_cases hj : j = i0
  · subst hj
    exact ⟨1, by simp⟩
  -- Rational and real families indexed by rays other than `i0`.
  set ι0 : Type _ := {k : ToricRay σ // k ≠ i0} with hι0def
  set vq : ToricRay σ → (K.rays c → ℚ) := fun k ρ => ((v k) ρ : ℚ) with hvqdef
  have hindepR : LinearIndependent ℝ
      (fun k : ι0 => (K.cellLattice c) (v k.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    -- Extend `g` by zero at `i0`.
    set t : ToricRay σ → ℝ := fun i => if h : i ≠ i0 then g ⟨i, h⟩ else 0 with htdef
    have ht_sum : ∑ i, t i • (K.cellLattice c) (v i) = 0 := by
      rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => t i • (K.cellLattice c) (v i)) i0,
        show t i0 • (K.cellLattice c) (v i0) = 0 by simp [htdef]]
      simp only [zero_add]
      refine (Finset.sum_congr rfl (fun k _ => ?_)).trans hg
      simp [htdef, k.2]
    rcases circuit_relation_support_or_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
        hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique t ht_sum with h | h
    · have h2 := congrFun h k.1
      simp only [Pi.zero_apply] at h2
      have h3 : t k.1 = g k := by simp [htdef, k.2]
      rw [h3] at h2
      exact h2
    · exfalso
      exact h i0 (by simp [htdef])
  have hindepQ : LinearIndependent ℚ (fun k : ι0 => vq k.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hgR : ∑ k : ι0, ((g k : ℚ) : ℝ) • (K.cellLattice c) (v k.1) = 0 := by
      funext ρ
      have h1 := congrFun hg ρ
      have h3 : (∑ k : ι0, g k * (vq k.1 ρ)) = 0 := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h1
      have h2 : (((∑ k : ι0, g k * (vq k.1 ρ) : ℚ)) : ℝ) = 0 := by
        rw [h3]; simp
      simp only [hvqdef] at h2
      push_cast at h2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      show (∑ k : ι0, ((g k : ℚ) : ℝ) * (((v k.1) ρ : ℤ) : ℝ)) = 0
      exact h2
    have h3 := (Fintype.linearIndependent_iff.1 hindepR) (fun k => ((g k : ℚ) : ℝ)) hgR k
    have h4 : ((g k : ℚ) : ℝ) = 0 := h3
    exact (Rat.cast_eq_zero).1 h4
  have hmemR : (fun c => (((vq i0) c : ℚ) : ℝ)) ∈
      Submodule.span ℝ (Set.range fun k : ι0 => (fun c => (((vq k.1) c : ℚ) : ℝ))) := by
    have hxi : ∀ k, (K.cellLattice c) (v k) = (fun c => (((vq k) c : ℚ) : ℝ)) := by
      intro k
      funext ρ
      simp [hvqdef]
    have hrel : (K.cellLattice c) (v i0) =
        (r i0)⁻¹ • (-∑ k : ι0, r k.1 • (K.cellLattice c) (v k.1)) := by
      have h2 : r i0 • (K.cellLattice c) (v i0) +
          ∑ k : ι0, r k.1 • (K.cellLattice c) (v k.1) = 0 := by
        rw [← Fintype.sum_eq_add_sum_subtype_ne
          (fun i => r i • (K.cellLattice c) (v i)) i0]
        exact hr_sum
      calc (K.cellLattice c) (v i0)
          = (r i0)⁻¹ • (r i0 • (K.cellLattice c) (v i0)) := by
            rw [smul_smul, inv_mul_cancel₀ (hrj0 i0), one_smul]
        _ = (r i0)⁻¹ • (-∑ k : ι0, r k.1 • (K.cellLattice c) (v k.1)) := by
            rw [eq_neg_of_add_eq_zero_left h2]
    rw [← hxi i0, hrel]
    apply Submodule.smul_mem
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro k _
    rw [hxi k.1]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨k.1, by simpa using k.2⟩, rfl⟩
  have hmemQ : vq i0 ∈ Submodule.span ℚ (Set.range fun k : ι0 => vq k.1) :=
    mem_span_rat_of_mem_span_real hindepQ hmemR
  obtain ⟨g, hg⟩ := exists_coeffs_of_mem_span_range (fun k : ι0 => vq k.1) hmemQ
  -- Cast the rational expansion and compare with the real one.
  have hcast : (K.cellLattice c) (v i0) =
      ∑ k : ι0, ((g k : ℚ) : ℝ) • (K.cellLattice c) (v k.1) := by
    funext ρ
    have h1 := congrFun hg ρ
    have h3 : (∑ k : ι0, g k * (vq k.1 ρ)) = vq i0 ρ := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
    have h2 : (((vq i0) ρ : ℚ) : ℝ) =
        ∑ k : ι0, ((g k : ℚ) : ℝ) * (((v k.1) ρ : ℤ) : ℝ) := by
      rw [← h3]
      simp only [hvqdef]
      push_cast
      rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [hvqdef, Rat.cast_intCast] at h2
    simp only [ConeComplex.cellLattice, AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom]
    exact h2
  have hrel_sub : ∑ k : ι0, (((g k : ℚ) : ℝ) + r k.1 / r i0) •
      (K.cellLattice c) (v k.1) = 0 := by
    have h1 : (K.cellLattice c) (v i0) =
        ∑ k : ι0, (-(r k.1 / r i0)) • (K.cellLattice c) (v k.1) := by
      have h2 : r i0 • (K.cellLattice c) (v i0) +
          ∑ k : ι0, r k.1 • (K.cellLattice c) (v k.1) = 0 := by
        rw [← Fintype.sum_eq_add_sum_subtype_ne
          (fun i => r i • (K.cellLattice c) (v i)) i0]
        exact hr_sum
      have h3 : (K.cellLattice c) (v i0) =
          (r i0)⁻¹ • (-∑ k : ι0, r k.1 • (K.cellLattice c) (v k.1)) := by
        calc (K.cellLattice c) (v i0)
            = (r i0)⁻¹ • (r i0 • (K.cellLattice c) (v i0)) := by
              rw [smul_smul, inv_mul_cancel₀ (hrj0 i0), one_smul]
          _ = (r i0)⁻¹ • (-∑ k : ι0, r k.1 • (K.cellLattice c) (v k.1)) := by
              rw [eq_neg_of_add_eq_zero_left h2]
      rw [h3, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [smul_smul, neg_smul, div_eq_mul_inv, mul_comm]
    have h1' : ∑ k : ι0, ((g k : ℚ) : ℝ) • (K.cellLattice c) (v k.1) =
        ∑ k : ι0, (-(r k.1 / r i0)) • (K.cellLattice c) (v k.1) :=
      hcast.symm.trans h1
    calc ∑ k : ι0, (((g k : ℚ) : ℝ) + r k.1 / r i0) •
          (K.cellLattice c) (v k.1)
        = ∑ k : ι0, (((g k : ℚ) : ℝ) • (K.cellLattice c) (v k.1) -
            (-(r k.1 / r i0)) • (K.cellLattice c) (v k.1)) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [show ((g k : ℚ) : ℝ) + r k.1 / r i0 =
            ((g k : ℚ) : ℝ) - (-(r k.1 / r i0)) by ring, sub_smul]
      _ = 0 := by rw [Finset.sum_sub_distrib, h1', sub_self]
  -- Extend the coefficient comparison to all rays and use uniqueness.
  set t : ToricRay σ → ℝ := fun i =>
    if h : i ≠ i0 then ((g ⟨i, h⟩ : ℚ) : ℝ) + r i / r i0 else 0 with htdef
  have ht_sum : ∑ i, t i • (K.cellLattice c) (v i) = 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => t i • (K.cellLattice c) (v i)) i0,
      show t i0 • (K.cellLattice c) (v i0) = 0 by simp [htdef]]
    simp only [zero_add]
    refine (Finset.sum_congr rfl (fun k _ => ?_)).trans hrel_sub
    simp only [htdef, dif_pos k.2]
  rcases circuit_relation_support_or_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique t ht_sum with h | h
  · refine ⟨-(g ⟨j, hj⟩), ?_⟩
    have h2 := congrFun h j
    simp only [Pi.zero_apply] at h2
    have h3 : t j = ((g ⟨j, hj⟩ : ℚ) : ℝ) + r j / r i0 := by simp [htdef, hj]
    rw [h3] at h2
    have h4 : ((g ⟨j, hj⟩ : ℚ) : ℝ) = -r j / r i0 :=
      (eq_neg_of_add_eq_zero_left h2).trans (neg_div (r i0) (r j)).symm
    push_cast
    rw [h4]
    field_simp [hrj0 i0]
  · exfalso
    exact h i0 (by simp [htdef])

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_pi_map_faceOfRays (S : Set (ToricRay σ)) :
    (faceOfRays σ S).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) =
      PointedCone.hull ℝ ((fun j => (K.cellLattice c) (v j)) '' S) := by
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  obtain ⟨α, hαpos, hα⟩ := circuit_rayGen_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hgen
  have hfst_g : ∀ j, (gen j).1 = (α j)⁻¹ • (K.cellLattice c) (v j) := by
    intro j
    have h : ((K.cellLattice c) (v j), w j).1 = α j • (gen j).1 :=
      congrArg Prod.fst (hα j)
    calc (gen j).1 = (α j)⁻¹ • (α j • (gen j).1) := by
          rw [smul_smul, inv_mul_cancel₀ (hαpos j).ne', one_smul]
      _ = (α j)⁻¹ • (K.cellLattice c) (v j) := by rw [← h]
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := (PointedCone.mem_map).1 hz
    obtain ⟨a, haS, ha0, haeq⟩ := (mem_faceOfRays_iff_sum S y hsal hgen).1 hy
    refine (PointedCone.mem_hull_image_iff_sum).2
      ⟨fun j => a j / α j, fun j hj => ?_, fun j => div_nonneg (ha0 j) (hαpos j).le, ?_⟩
    · show a j / α j = 0
      rw [haS j hj]; simp
    · calc ∑ j, (a j / α j) • (K.cellLattice c) (v j)
          = ∑ j, a j • (gen j).1 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hfst_g j, smul_smul, ← div_eq_mul_inv]
        _ = (∑ j, a j • gen j).1 := by simp [Prod.fst_sum]
        _ = y.1 := by rw [haeq]
  · intro hz
    obtain ⟨b, hbS, hb0, hbeq⟩ := (PointedCone.mem_hull_image_iff_sum).1 hz
    refine (PointedCone.mem_map).2 ⟨∑ j, (b j * α j) • gen j, ?_, ?_⟩
    · refine (mem_faceOfRays_iff_sum S _ hsal hgen).2
        ⟨fun j => b j * α j, fun j hj => by
          show b j * α j = 0
          rw [hbS j hj]; simp,
          fun j => mul_nonneg (hb0 j) (hαpos j).le, rfl⟩
    · calc (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) (∑ j, (b j * α j) • gen j)
          = ∑ j, b j • (K.cellLattice c) (v j) := by
            simp only [map_sum, LinearMap.fst_apply, Prod.smul_fst]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hfst_g j, smul_smul, mul_assoc,
              mul_inv_cancel₀ (hαpos j).ne', mul_one]
        _ = z := hbeq

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_x_linearIndependent_subtype (S : Set (ToricRay σ)) (hS : S ≠ Set.univ) :
    LinearIndependent ℝ (fun k : {j // j ∈ S} => (K.cellLattice c) (v k.1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  set t : ToricRay σ → ℝ := fun j => if hj : j ∈ S then g ⟨j, hj⟩ else 0 with htdef
  have ht_sum : ∑ j, t j • (K.cellLattice c) (v j) = 0 := by
    have h1 : ∑ j, t j • (K.cellLattice c) (v j) =
        ∑ j ∈ Finset.univ.filter (· ∈ S), t j • (K.cellLattice c) (v j) := by
      rw [Finset.sum_subset (Finset.filter_subset _ _)]
      intro j _ hj
      have hjS : j ∉ S := by
        simpa using hj
      simp [htdef, hjS]
    have h2 : ∑ k : {j // j ∈ S}, g k • (K.cellLattice c) (v k.1) =
        ∑ j ∈ Finset.univ.filter (· ∈ S), t j • (K.cellLattice c) (v j) := by
      rw [← Finset.sum_subtype_eq_sum_filter]
      rw [show (Finset.univ : Finset {j // j ∈ S}) =
        Finset.univ.subtype (· ∈ S) from by
        ext k
        simp only [Finset.mem_univ, Finset.mem_subtype, true_and]]
      exact Finset.sum_congr rfl (fun k _ => by
        show g k • (K.cellLattice c) (v k.1) = t k.1 • (K.cellLattice c) (v k.1)
        congr 1
        simp [htdef, k.2])
    rw [h1, ← h2]
    exact hg
  rcases circuit_relation_support_or_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique t ht_sum with h | h
  · have h2 := congrFun h k.1
    simp only [Pi.zero_apply] at h2
    have h3 : t k.1 = g k := by simp [htdef, k.2]
    rw [h3] at h2
    exact h2
  · exfalso
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
      by_contra hcon
      push_neg at hcon
      exact hS (Set.eq_univ_of_forall hcon)
    exact h j (by simp [htdef, hj])

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_span_image_omit (i : ToricRay σ) :
    Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' {j | j ≠ i}) =
      Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' Set.univ) := by
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono (fun j _ => Set.mem_univ j))
  · rw [Submodule.span_le]
    rintro _ ⟨j, -, rfl⟩
    by_cases hj : j = i
    · rw [hj]
      have hri : r i ≠ 0 := circuit_r_ne_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
        hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique i
      have h2 : r i • (K.cellLattice c) (v i) +
          ∑ k : {k // k ≠ i}, r k.1 • (K.cellLattice c) (v k.1) = 0 := by
        rw [← Fintype.sum_eq_add_sum_subtype_ne
          (fun j => r j • (K.cellLattice c) (v j)) i]
        exact hr_sum
      have hxi : (K.cellLattice c) (v i) =
          (r i)⁻¹ • (-∑ k : {k // k ≠ i}, r k.1 • (K.cellLattice c) (v k.1)) := by
        calc (K.cellLattice c) (v i)
            = (r i)⁻¹ • (r i • (K.cellLattice c) (v i)) := by
              rw [smul_smul, inv_mul_cancel₀ hri, one_smul]
          _ = (r i)⁻¹ • (-∑ k : {k // k ≠ i}, r k.1 • (K.cellLattice c) (v k.1)) := by
              rw [eq_neg_of_add_eq_zero_left h2]
      show (K.cellLattice c) (v i) ∈ _
      rw [hxi]
      refine Submodule.smul_mem _ _ (Submodule.neg_mem _ ?_)
      refine Submodule.sum_mem _ (fun k _ => ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.1, k.2, rfl⟩)
    · exact Submodule.subset_span ⟨j, hj, rfl⟩

theorem circuit_span_hull_image (T : Set (K.rays c → ℝ)) :
    Submodule.span ℝ ((PointedCone.hull ℝ T : PointedCone ℝ (K.rays c → ℝ)) :
      Set (K.rays c → ℝ)) = Submodule.span ℝ T := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro y hy
    exact PointedCone.hull_le_span ℝ T hy
  · exact Submodule.span_mono PointedCone.subset_hull

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_range_subtype_eq_image (S : Set (ToricRay σ)) :
    Set.range (fun k : {j // j ∈ S} => (K.cellLattice c) (v k.1)) =
      (fun j => (K.cellLattice c) (v j)) '' S := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.1, k.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_exists_basis_sat (S : Set (ToricRay σ)) (hS : S ≠ Set.univ) :
    Nonempty (Module.Basis {j // j ∈ S} ℤ
      ((Submodule.span ℝ (((faceOfRays σ S).map
        (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
        Set (K.rays c → ℝ))).toAddSubgroup.comap (K.cellLattice c))) := by
  classical
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  haveI : Fintype (K.rays c) := Fintype.ofFinite _
  set SatP := (Submodule.span ℝ (((faceOfRays σ S).map
    (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
    Set (K.rays c → ℝ))).toAddSubgroup.comap (K.cellLattice c) with hSatPdef
  set L : Submodule ℤ (K.rays c → ℤ) := SatP.toIntSubmodule with hLdef
  have hP := circuit_pi_map_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
    hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S
  have hspanP : Submodule.span ℝ (((faceOfRays σ S).map
      (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
      Set (K.rays c → ℝ)) =
      Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S) := by
    rw [hP]
    exact circuit_span_hull_image c _
  have hfinrank : Module.finrank ℤ L = Fintype.card {j // j ∈ S} := by
    have h1 := TauCeti.Toric.IsIntegralLattice.finrank_span_image
      (circuit_isIntegralLattice_cellLattice B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
        hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique) L
    have hspanImg : Submodule.span ℝ ((K.cellLattice c) '' (L : Set (K.rays c → ℤ))) =
        Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨n, hn, rfl⟩
        have hnmem : (K.cellLattice c) n ∈ Submodule.span ℝ
            (((faceOfRays σ S).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :
              PointedCone ℝ (K.rays c → ℝ)) : Set (K.rays c → ℝ)) := hn
        rwa [hspanP] at hnmem
      · rw [Submodule.span_le]
        rintro _ ⟨j, hjS, rfl⟩
        have hvjL : v j ∈ L := by
          show (K.cellLattice c) (v j) ∈ Submodule.span ℝ
            (((faceOfRays σ S).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :
              PointedCone ℝ (K.rays c → ℝ)) : Set (K.rays c → ℝ))
          rw [hspanP]
          exact Submodule.subset_span ⟨j, hjS, rfl⟩
        exact Submodule.subset_span ⟨v j, hvjL, rfl⟩
    rw [hspanImg] at h1
    have h2 : Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S) =
        Submodule.span ℝ (Set.range
          (fun k : {j // j ∈ S} => (K.cellLattice c) (v k.1))) := by
      rw [circuit_range_subtype_eq_image B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
        hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S]
    rw [h2, finrank_span_eq_card (circuit_x_linearIndependent_subtype B c σ hσ_mem hσ_simp
      hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one
      hr_unique S hS)] at h1
    exact h1.symm
  haveI : Module.Free ℤ L := inferInstance
  haveI : Module.Finite ℤ L := inferInstance
  let β := Module.finBasis ℤ L
  let e : {j // j ∈ S} ≃ Fin (Module.finrank ℤ L) :=
    Fintype.equivFinOfCardEq hfinrank.symm
  exact ⟨β.reindex e.symm⟩

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_piMultiplicity_faceOfRays (S : Set (ToricRay σ)) (hS : S ≠ Set.univ) :
    piMultiplicity (K.cellLattice c) (faceOfRays σ S) =
      (AddSubgroup.closure (v '' S)).relIndex
        ((Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
          (K.cellLattice c)) := by
  classical
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
    hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  have hdep : ¬ IsPiDependent (faceOfRays σ S) := fun h =>
    hS ((circuit_isPiDependent_faceOfRays_iff B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S).1 h)
  have hP := circuit_pi_map_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
    hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S
  have hrange := circuit_range_subtype_eq_image B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
    hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S
  have hcone : (faceOfRays σ S).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) =
      PointedCone.hull ℝ (Set.range
        (fun k : {j // j ∈ S} => (K.cellLattice c) (v k.1))) := by
    rw [hrange]; exact hP
  have hindep := circuit_x_linearIndependent_subtype B c σ hσ_mem hσ_simp hσ_circuit hσ_dep
    v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S hS
  set e := toricRayEquivOfLinearIndependent
    (fun k : {j // j ∈ S} => (K.cellLattice c) (v k.1)) hindep hcone with hedef
  have hprim : ∀ k : {j // j ∈ S},
      TauCeti.Toric.IsPrimitiveGenerator (K.cellLattice c) (e.symm k) (v k.1) := by
    intro k
    rw [TauCeti.Toric.isPrimitiveGenerator_iff]
    refine ⟨?_, hv_prim k.1⟩
    exact (TauCeti.Toric.apply_mem_iff_toricRayEquivOfLinearIndependent
      (fun k : {j // j ∈ S} => (K.cellLattice c) (v k.1)) hindep hcone (e.symm k) k).2
        (by simp [hedef])
  have hsalP : (((faceOfRays σ S).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :
      PointedCone ℝ (K.rays c → ℝ)) : ConvexCone ℝ (K.rays c → ℝ)).Salient := by
    rw [hcone]
    exact PointedCone.salient_hull_range hindep
  have hset : {n : K.rays c → ℤ | ∃ ρ : ToricRay ((faceOfRays σ S).map
        (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)),
      TauCeti.Toric.IsPrimitiveGenerator (K.cellLattice c) ρ n} = v '' S := by
    ext n
    constructor
    · rintro ⟨ρ, hρ⟩
      have hk := hprim (e ρ)
      rw [Equiv.symm_apply_apply] at hk
      have hsalρ : (ρ.toPointedCone : ConvexCone ℝ (K.rays c → ℝ)).Salient :=
        fun x hx hx0 hnx => hsalP x (ρ.val.isFaceOf.le hx) hx0 (ρ.val.isFaceOf.le hnx)
      have heq := hk.unique
        (circuit_isIntegralLattice_cellLattice B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
          hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique) hsalρ hρ
      exact ⟨(e ρ).1, (e ρ).2, heq⟩
    · rintro ⟨j, hjS, rfl⟩
      exact ⟨e.symm ⟨j, hjS⟩, hprim ⟨j, hjS⟩⟩
  have hspan : Submodule.span ℝ (((faceOfRays σ S).map
        (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
        Set (K.rays c → ℝ)) =
      Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S) := by
    rw [hP]
    exact circuit_span_hull_image c _
  rw [piMultiplicity_of_not_isPiDependent hdep, coneMultiplicity_def, hset, hspan]

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_piMultiplicity_faceOfRays_pos (S : Set (ToricRay σ)) (hS : S ≠ Set.univ) :
    0 < piMultiplicity (K.cellLattice c) (faceOfRays σ S) := by
  classical
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  haveI : Fintype (K.rays c) := Fintype.ofFinite _
  set SatS := (Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
    (K.cellLattice c) with hSatSdef
  have hindepR := circuit_x_linearIndependent_subtype B c σ hσ_mem hσ_simp hσ_circuit hσ_dep
    v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S hS
  have hindepQ : LinearIndependent ℚ
      (fun k : {j // j ∈ S} => fun ρ => (((v k.1 ρ : ℤ)) : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hgR : ∑ k', (g k' : ℝ) • (K.cellLattice c) (v k'.1) = 0 := by
      funext ρ
      have hρ := congrFun hg ρ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hρ ⊢
      have hcast := congrArg (Rat.cast (K := ℝ)) hρ
      push_cast at hcast
      simp only [ConeComplex.cellLattice, AddMonoidHom.compLeft_apply, Function.comp_apply,
        Int.coe_castAddHom]
      simpa using hcast
    have hk0 := (Fintype.linearIndependent_iff.1 hindepR) (fun k' => (g k' : ℝ)) hgR k
    exact Rat.cast_eq_zero.1 hk0
  have hrat : ∀ n ∈ SatS, ∃ D : ℕ, 0 < D ∧
      D • n ∈ AddSubgroup.closure (v '' S) := by
    intro n hn
    have hnmem : (K.cellLattice c) n ∈ Submodule.span ℝ
        ((fun j => (K.cellLattice c) (v j)) '' S) := hn
    have e1 : (fun ρ => (((n ρ : ℤ) : ℚ) : ℝ)) = (K.cellLattice c) n := by
      funext ρ
      simp [ConeComplex.cellLattice]
    have e2 : (fun k : {j // j ∈ S} => fun ρ => (((v k.1 ρ : ℤ) : ℚ) : ℝ)) =
        (fun k : {j // j ∈ S} => (K.cellLattice c) (v k.1)) := by
      funext k ρ
      simp [ConeComplex.cellLattice]
    have hmemQ : (fun ρ => ((n ρ : ℤ) : ℚ)) ∈ Submodule.span ℚ
        (Set.range (fun k : {j // j ∈ S} => fun ρ => (((v k.1 ρ : ℤ)) : ℚ))) := by
      refine mem_span_rat_of_mem_span_real hindepQ ?_
      rw [e1, e2, circuit_range_subtype_eq_image B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
        hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S]
      exact hnmem
    obtain ⟨coeff, hc⟩ := exists_coeffs_of_mem_span_range
      (fun k : {j // j ∈ S} => fun ρ => (((v k.1 ρ : ℤ)) : ℚ)) hmemQ
    obtain ⟨D, hD0, hD⟩ := exists_nat_mul_rat_mem_intCast coeff
    choose z hz using hD
    refine ⟨D, Nat.pos_of_ne_zero hD0, ?_⟩
    have hDn : D • n = ∑ k, z k • v k.1 := by
      funext ρ
      have hcρ := congrFun hc ρ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcρ
      have hρ : ((D • n) ρ : ℚ) = ((∑ k, z k • v k.1) ρ : ℚ) := by
        have e1 : ((D • n) ρ : ℚ) = (D : ℚ) * ((n ρ : ℤ) : ℚ) := by
          simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
        have e2 : ((∑ k, z k • v k.1) ρ : ℚ) =
            ∑ k, ((z k : ℤ) : ℚ) * ((v k.1 ρ : ℤ) : ℚ) := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          push_cast
          rfl
        rw [e1, e2]
        calc (D : ℚ) * ((n ρ : ℤ) : ℚ)
            = ∑ k, (D : ℚ) * (coeff k * ((v k.1 ρ : ℤ) : ℚ)) := by
              rw [← hcρ, Finset.mul_sum]
          _ = ∑ k, ((z k : ℤ) : ℚ) * ((v k.1 ρ : ℤ) : ℚ) := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [← mul_assoc, hz k]
      exact_mod_cast hρ
    rw [hDn]
    refine AddSubgroup.sum_mem _ (fun k _ => ?_)
    have hmem : v k.1 ∈ AddSubgroup.closure (v '' S) :=
      AddSubgroup.subset_closure ⟨k.1, k.2, rfl⟩
    exact AddSubgroup.zsmul_mem _ hmem _
  haveI : Module.Finite ℤ SatS.toIntSubmodule := inferInstance
  haveI : Module.Finite ℤ SatS := inferInstanceAs (Module.Finite ℤ SatS.toIntSubmodule)
  haveI : IsAddFG SatS := Module.Finite.iff_addGroup_fg.mp inferInstance
  set H : AddSubgroup SatS := (AddSubgroup.closure (v '' S)).addSubgroupOf SatS with hHdef
  haveI : IsAddFG (SatS ⧸ H) := QuotientAddGroup.fg H
  have htors : IsAddTorsion (SatS ⧸ H) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    obtain ⟨D, hD0, hDmem⟩ := hrat x.1 x.2
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨D, hD0, ?_⟩
    have hxH : D • x ∈ H := hDmem
    have h0 : (QuotientAddGroup.mk' H) (D • x) = 0 := by
      rw [← map_zero (QuotientAddGroup.mk' H), QuotientAddGroup.mk'_apply,
        QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      simpa using H.neg_mem hxH
    rwa [map_nsmul] at h0
  haveI : Finite (SatS ⧸ H) :=
    AddCommGroup.finite_of_fg_isAddTorsion (SatS ⧸ H) htors
  rw [circuit_piMultiplicity_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
    hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S hS]
  show 0 < Nat.card (SatS ⧸ H)
  exact Nat.card_pos

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_primGen_equiv_faceOfRays (S : Set (ToricRay σ)) (hS : S ≠ Set.univ) :
    ∃ e : {j // j ∈ S} ≃ ToricRay ((faceOfRays σ S).map
        (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)),
      (∀ k, TauCeti.Toric.IsPrimitiveGenerator (K.cellLattice c) (e k) (v k.1)) ∧
      ((faceOfRays σ S).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).IsSimplicial := by
  classical
  have hP := circuit_pi_map_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
    hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S
  have hrange := circuit_range_subtype_eq_image B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
    hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S
  have hcone : (faceOfRays σ S).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) =
      PointedCone.hull ℝ (Set.range
        (fun k : {j // j ∈ S} => (K.cellLattice c) (v k.1))) := by
    rw [hrange]; exact hP
  have hindep := circuit_x_linearIndependent_subtype B c σ hσ_mem hσ_simp hσ_circuit hσ_dep
    v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S hS
  set e := toricRayEquivOfLinearIndependent
    (fun k : {j // j ∈ S} => (K.cellLattice c) (v k.1)) hindep hcone with hedef
  refine ⟨e.symm, fun k => ?_, ?_⟩
  · rw [TauCeti.Toric.isPrimitiveGenerator_iff]
    refine ⟨?_, hv_prim k.1⟩
    exact (TauCeti.Toric.apply_mem_iff_toricRayEquivOfLinearIndependent
      (fun k : {j // j ∈ S} => (K.cellLattice c) (v k.1)) hindep hcone (e.symm k) k).2
        (by simp [hedef])
  · rw [hcone]
    exact PointedCone.IsSimplicial.hull (Set.finite_range _) hindep.linearIndepOn_id

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem exists_equiv_omit_swap (i i0 : ToricRay σ) (hii0 : i ≠ i0) :
    ∃ φ : {j // j ≠ i0} ≃ {j // j ≠ i},
      ∀ k : {j // j ≠ i0}, (φ k).1 = if k.1 = i then i0 else k.1 := by
  refine ⟨{
    toFun := fun k => if h : k.1 = i then ⟨i0, fun hh => hii0 hh.symm⟩ else ⟨k.1, h⟩
    invFun := fun k => if h : k.1 = i0 then ⟨i, hii0⟩ else ⟨k.1, h⟩
    left_inv := fun k => by
      apply Subtype.ext
      by_cases hk : k.1 = i <;> simp [hk, k.2, hii0, Ne.symm hii0]
    right_inv := fun k => by
      apply Subtype.ext
      by_cases hk : k.1 = i0 <;> simp [hk, k.2, hii0, Ne.symm hii0]
  }, fun k => by by_cases hk : k.1 = i <;> simp [hk, k.2]⟩

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_piMultiplicity_faceOfRays_eq_mul (i0 : ToricRay σ) (hi0 : |r i0| = 1)
    (i : ToricRay σ) :
    ((piMultiplicity (K.cellLattice c) (faceOfRays σ {j | j ≠ i}) : ℕ) : ℝ) =
      |r i| * ((piMultiplicity (K.cellLattice c) (faceOfRays σ {j | j ≠ i0}) : ℕ) : ℝ) := by
  classical
  by_cases hii0 : i = i0
  · subst hii0
    rw [hi0, one_mul]
  have hne_i : ({j | j ≠ i} : Set (ToricRay σ)) ≠ Set.univ := by
    intro h
    have hi : i ∈ ({j | j ≠ i} : Set (ToricRay σ)) := h.symm ▸ Set.mem_univ i
    exact hi rfl
  have hne_i0 : ({j | j ≠ i0} : Set (ToricRay σ)) ≠ Set.univ := by
    intro h
    have hi : i0 ∈ ({j | j ≠ i0} : Set (ToricRay σ)) := h.symm ▸ Set.mem_univ i0
    exact hi rfl
  obtain ⟨e_i, hprim_i, hsim_i⟩ := circuit_primGen_equiv_faceOfRays B c σ hσ_mem hσ_simp
    hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
    {j | j ≠ i} hne_i
  obtain ⟨e_i0, hprim_i0, hsim_i0⟩ := circuit_primGen_equiv_faceOfRays B c σ hσ_mem hσ_simp
    hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
    {j | j ≠ i0} hne_i0
  obtain ⟨B_i0⟩ := circuit_exists_basis_sat B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
    hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique {j | j ≠ i0} hne_i0
  have hspan_i : Submodule.span ℝ (((faceOfRays σ {j | j ≠ i}).map
        (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
        Set (K.rays c → ℝ)) =
      Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' Set.univ) := by
    rw [circuit_pi_map_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
      hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique {j | j ≠ i},
      circuit_span_hull_image c]
    exact circuit_span_image_omit B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
      hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique i
  have hspan_i0 : Submodule.span ℝ (((faceOfRays σ {j | j ≠ i0}).map
        (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
        Set (K.rays c → ℝ)) =
      Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' Set.univ) := by
    rw [circuit_pi_map_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
      hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique {j | j ≠ i0},
      circuit_span_hull_image c]
    exact circuit_span_image_omit B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
      hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique i0
  have hSatEq : (Submodule.span ℝ (((faceOfRays σ {j | j ≠ i}).map
        (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
        Set (K.rays c → ℝ))).toAddSubgroup.comap (K.cellLattice c) =
      (Submodule.span ℝ (((faceOfRays σ {j | j ≠ i0}).map
        (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
        Set (K.rays c → ℝ))).toAddSubgroup.comap (K.cellLattice c) := by
    rw [hspan_i, hspan_i0]
  set eSat := LinearEquiv.ofEq _ _
    (congrArg AddSubgroup.toIntSubmodule hSatEq.symm) with hesatdef
  obtain ⟨φ, hφ⟩ := exists_equiv_omit_swap B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
    hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique i i0 hii0
  have hmem_i : ∀ k : {j // j ∈ ({j | j ≠ i} : Set (ToricRay σ))},
      v k.1 ∈ (Submodule.span ℝ (((faceOfRays σ {j | j ≠ i}).map
        (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
        Set (K.rays c → ℝ))).toAddSubgroup.comap (K.cellLattice c) := by
    intro k
    show (K.cellLattice c) (v k.1) ∈ Submodule.span ℝ
      (((faceOfRays σ {j | j ≠ i}).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :
        PointedCone ℝ (K.rays c → ℝ)) : Set (K.rays c → ℝ))
    apply Submodule.subset_span
    rw [circuit_pi_map_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
      hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique {j | j ≠ i}]
    exact PointedCone.subset_hull ⟨k.1, k.2, rfl⟩
  have hmem_i0 : ∀ k : {j // j ∈ ({j | j ≠ i0} : Set (ToricRay σ))},
      v k.1 ∈ (Submodule.span ℝ (((faceOfRays σ {j | j ≠ i0}).map
        (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
        Set (K.rays c → ℝ))).toAddSubgroup.comap (K.cellLattice c) := by
    intro k
    show (K.cellLattice c) (v k.1) ∈ Submodule.span ℝ
      (((faceOfRays σ {j | j ≠ i0}).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :
        PointedCone ℝ (K.rays c → ℝ)) : Set (K.rays c → ℝ))
    apply Submodule.subset_span
    rw [circuit_pi_map_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
      hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique {j | j ≠ i0}]
    exact PointedCone.subset_hull ⟨k.1, k.2, rfl⟩
  have hdet_i0 : coneMultiplicity (K.cellLattice c)
        ((faceOfRays σ {j | j ≠ i0}).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) =
      (B_i0.det (fun k => ⟨v k.1, hmem_i0 k⟩)).natAbs :=
    coneMultiplicity_eq_natAbs_det
      (circuit_isIntegralLattice_cellLattice B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
        hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique)
      hsim_i0 e_i0 hprim_i0 B_i0 hmem_i0
  have hdet_i : coneMultiplicity (K.cellLattice c)
        ((faceOfRays σ {j | j ≠ i}).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) =
      (((B_i0.reindex φ).map eSat).det (fun k => ⟨v k.1, hmem_i k⟩)).natAbs :=
    coneMultiplicity_eq_natAbs_det
      (circuit_isIntegralLattice_cellLattice B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
        hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique)
      hsim_i e_i hprim_i ((B_i0.reindex φ).map eSat) hmem_i
  set F : {j // j ≠ i0} → ((Submodule.span ℝ (((faceOfRays σ {j | j ≠ i0}).map
        (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
        Set (K.rays c → ℝ))).toAddSubgroup.comap (K.cellLattice c)) :=
    fun k => ⟨v (φ k).1, by
      have hmem := hmem_i (φ k)
      rwa [hSatEq] at hmem⟩ with hFdef
  have hdet_eq : ((B_i0.reindex φ).map eSat).det (fun k => ⟨v k.1, hmem_i k⟩) =
      B_i0.det F := by
    have h1 := Module.Basis.det_map (B_i0.reindex φ) eSat (fun k => ⟨v k.1, hmem_i k⟩)
    rw [h1, Module.Basis.det_reindex]
    congr 1
  set G : {j // j ≠ i0} → ((Submodule.span ℝ (((faceOfRays σ {j | j ≠ i0}).map
        (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
        Set (K.rays c → ℝ))).toAddSubgroup.comap (K.cellLattice c)) :=
    fun k => ⟨v k.1, hmem_i0 k⟩ with hGdef
  set k0 : {j // j ≠ i0} := ⟨i, hii0⟩ with hk0def
  have hmem_i0' : v i0 ∈ (Submodule.span ℝ (((faceOfRays σ {j | j ≠ i0}).map
        (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
        Set (K.rays c → ℝ))).toAddSubgroup.comap (K.cellLattice c) := by
    show (K.cellLattice c) (v i0) ∈ Submodule.span ℝ
      (((faceOfRays σ {j | j ≠ i0}).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :
        PointedCone ℝ (K.rays c → ℝ)) : Set (K.rays c → ℝ))
    rw [hspan_i0]
    exact Submodule.subset_span ⟨i0, Set.mem_univ i0, rfl⟩
  set a_i0 : ((Submodule.span ℝ (((faceOfRays σ {j | j ≠ i0}).map
        (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
        Set (K.rays c → ℝ))).toAddSubgroup.comap (K.cellLattice c)) :=
    ⟨v i0, hmem_i0'⟩ with ha_i0def
  have hFupd : F = Function.update G k0 a_i0 := by
    funext k
    apply Subtype.ext
    by_cases hk : k.1 = i
    · have hkk : k = k0 := Subtype.ext hk
      rw [hkk]
      simp only [hFdef, ha_i0def, Function.update_self]
      rw [hφ k0]
      simp [hk0def]
    · have hkne : k ≠ k0 := fun h => hk (congrArg Subtype.val h)
      rw [Function.update_of_ne hkne]; simp [hFdef, hGdef, hφ, hk]
  have hri0 : r i0 ≠ 0 := circuit_r_ne_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
    hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique i0
  choose cq hcq using (fun k : {j // j ≠ i0} =>
    circuit_ratio_rat B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne
      hr_pos hr_max hr_max_one hr_unique i0 k.1)
  obtain ⟨D, hD0, hD⟩ := exists_nat_mul_rat_mem_intCast cq
  choose z hz using hD
  have hzR : ∀ k : {j // j ≠ i0}, ((z k : ℤ) : ℝ) = (D : ℝ) * ((cq k : ℚ) : ℝ) := by
    intro k
    have h := congrArg (Rat.cast (K := ℝ)) (hz k)
    push_cast at h
    exact h.symm
  have hx0 : (K.cellLattice c) (v i0) =
      ∑ k : {j // j ≠ i0}, (-((cq k : ℚ) : ℝ)) • (K.cellLattice c) (v k.1) := by
    have h2 : r i0 • (K.cellLattice c) (v i0) +
        ∑ k : {j // j ≠ i0}, r k.1 • (K.cellLattice c) (v k.1) = 0 := by
      rw [← Fintype.sum_eq_add_sum_subtype_ne
        (fun j => r j • (K.cellLattice c) (v j)) i0]
      exact hr_sum
    have h3 : (K.cellLattice c) (v i0) =
        (r i0)⁻¹ • (-∑ k : {j // j ≠ i0}, r k.1 • (K.cellLattice c) (v k.1)) := by
      calc (K.cellLattice c) (v i0)
          = (r i0)⁻¹ • (r i0 • (K.cellLattice c) (v i0)) := by
            rw [smul_smul, inv_mul_cancel₀ hri0, one_smul]
        _ = (r i0)⁻¹ • (-∑ k : {j // j ≠ i0}, r k.1 • (K.cellLattice c) (v k.1)) := by
            rw [eq_neg_of_add_eq_zero_left h2]
    rw [h3, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [neg_smul, smul_smul, hcq k]
    congr 1
    field_simp
  have hDrel : D • a_i0 = ∑ k : {j // j ≠ i0}, (-z k) • G k := by
    apply Subtype.ext
    have hval : (D • a_i0).1 = D • v i0 := rfl
    have hval2 : (∑ k : {j // j ≠ i0}, (-z k) • G k).1 =
        ∑ k : {j // j ≠ i0}, (-z k) • v k.1 := by
      show AddSubgroup.subtype _ (∑ k : {j // j ≠ i0}, (-z k) • G k) =
        ∑ k : {j // j ≠ i0}, (-z k) • v k.1
      rw [map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_zsmul]
      rfl
    rw [hval, hval2]
    apply (circuit_cellLattice_injective B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique)
    show (K.cellLattice c) (D • v i0) =
      (K.cellLattice c) (∑ k : {j // j ≠ i0}, (-z k) • v k.1)
    have e1 : (K.cellLattice c) (D • v i0) = (D : ℝ) • (K.cellLattice c) (v i0) := by
      rw [map_nsmul, Nat.cast_smul_eq_nsmul]
    have e2 : (K.cellLattice c) (∑ k : {j // j ≠ i0}, (-z k) • v k.1) =
        ∑ k : {j // j ≠ i0}, (-((z k : ℤ) : ℝ)) • (K.cellLattice c) (v k.1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul (R := ℝ)]
      simp
    rw [e1, e2, hx0, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [smul_smul, hzR k]; congr 1; ring
  have hdetD : (D : ℤ) * (B_i0.det F) = (-z k0) * (B_i0.det G) := by
    have hupdG : Function.update G k0 (G k0) = G := by
      funext x
      by_cases hx : x = k0
      · subst hx
        rw [Function.update_self]
      · rw [Function.update_of_ne hx]
    have hsum : ∀ (s : Finset {j // j ≠ i0}) (m : {j // j ≠ i0} → ℤ),
        B_i0.det (Function.update G k0 (∑ k ∈ s, m k • G k)) =
          ∑ k ∈ s, (m k) • (B_i0.det (Function.update G k0 (G k))) := by
      intro s m
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        rw [← zero_smul ℤ (G k0), AlternatingMap.map_update_smul]
        simp
      | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, AlternatingMap.map_update_add,
          AlternatingMap.map_update_smul, ih]
    have step1 : B_i0.det (Function.update G k0 (D • a_i0)) =
        (D : ℤ) * (B_i0.det F) := by
      have hnsmul : D • a_i0 = ((D : ℤ)) • a_i0 := (Int.cast_smul_eq_zsmul (R := ℤ) D a_i0).symm
      rw [hnsmul, hFupd, AlternatingMap.map_update_smul]
      simp [smul_eq_mul]
    have step2 : B_i0.det (Function.update G k0 (D • a_i0)) =
        (-z k0) * (B_i0.det G) := by
      rw [hDrel, hsum Finset.univ (fun k => -z k)]
      rw [Finset.sum_eq_single k0]
      · rw [hupdG]
        simp [smul_eq_mul]
      · intro k _ hk
        have hdup : B_i0.det (Function.update G k0 (G k)) = 0 := by
          apply AlternatingMap.map_eq_zero_of_eq _ _ (i := k0) (j := k)
          · rw [Function.update_self, Function.update_of_ne hk]
          · exact Ne.symm hk
        rw [hdup]
        simp
      · intro hmem
        exact absurd (Finset.mem_univ k0) hmem
    rw [← step1, step2]
  have hdep_i : ¬ IsPiDependent (faceOfRays σ {j | j ≠ i}) := fun h =>
    hne_i ((circuit_isPiDependent_faceOfRays_iff B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique {j | j ≠ i}).1 h)
  have hdep_i0 : ¬ IsPiDependent (faceOfRays σ {j | j ≠ i0}) := fun h =>
    hne_i0 ((circuit_isPiDependent_faceOfRays_iff B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique {j | j ≠ i0}).1 h)
  have hnat : D * piMultiplicity (K.cellLattice c) (faceOfRays σ {j | j ≠ i}) =
      (z k0).natAbs *
        piMultiplicity (K.cellLattice c) (faceOfRays σ {j | j ≠ i0}) := by
    rw [piMultiplicity_of_not_isPiDependent hdep_i,
      piMultiplicity_of_not_isPiDependent hdep_i0, hdet_i, hdet_i0, hdet_eq]
    have h := congrArg Int.natAbs hdetD
    simpa [Int.natAbs_mul, hGdef] using h
  have hreal : (D : ℝ) *
        ((piMultiplicity (K.cellLattice c) (faceOfRays σ {j | j ≠ i}) : ℕ) : ℝ) =
      (D : ℝ) * (|r i| *
        ((piMultiplicity (K.cellLattice c) (faceOfRays σ {j | j ≠ i0}) : ℕ) : ℝ)) := by
    have hzabs : (((z k0).natAbs : ℕ) : ℝ) = (D : ℝ) * |r i| := by
      have hc0 : ((cq k0 : ℚ) : ℝ) = r i / r i0 := by
        rw [eq_div_iff hri0]
        have hci : r i = ((cq k0 : ℚ) : ℝ) * r i0 := hcq k0
        rw [hci]
      rw [Nat.cast_natAbs, Int.cast_abs, hzR k0, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ D),
        hc0, abs_div, hi0, div_one]
    calc (D : ℝ) * ((piMultiplicity (K.cellLattice c) (faceOfRays σ {j | j ≠ i}) : ℕ) : ℝ)
        = (((z k0).natAbs : ℕ) : ℝ) *
          ((piMultiplicity (K.cellLattice c) (faceOfRays σ {j | j ≠ i0}) : ℕ) : ℝ) := by
          exact_mod_cast hnat
      _ = (D : ℝ) * (|r i| *
          ((piMultiplicity (K.cellLattice c) (faceOfRays σ {j | j ≠ i0}) : ℕ) : ℝ)) := by
          rw [hzabs]
          ring
  exact mul_left_cancel₀ (by exact_mod_cast hD0) hreal

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_satS_inf_closure (S : Set (ToricRay σ)) (hS : S ≠ Set.univ)
    (j : ToricRay σ) (hj : j ∉ S) :
    (Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
        (K.cellLattice c) ⊓
      AddSubgroup.closure (v '' {k | k ≠ j}) =
    AddSubgroup.closure (v '' S) := by
  classical
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
    hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  have hSsub : S ⊆ ({k | k ≠ j} : Set (ToricRay σ)) :=
    fun k hk hkj => hj (hkj ▸ hk)
  have hne_omit : ({k | k ≠ j} : Set (ToricRay σ)) ≠ Set.univ := by
    intro h
    have hj' : j ∈ ({k | k ≠ j} : Set (ToricRay σ)) := h.symm ▸ Set.mem_univ j
    exact hj' rfl
  apply le_antisymm
  · intro y hy
    have hyS : y ∈ (Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
        (K.cellLattice c) := hy.1
    have hyL : y ∈ AddSubgroup.closure (v '' {k | k ≠ j}) := hy.2
    have hyL' : y ∈ Submodule.span ℤ (v '' {k | k ≠ j}) := by
      have h : y ∈ (Submodule.span ℤ (v '' {k | k ≠ j})).toAddSubgroup := by
        rw [Submodule.span_int_eq_addSubgroupClosure]
        exact hyL
      exact h
    have hrange : v '' ({k | k ≠ j} : Set (ToricRay σ)) =
        Set.range (fun k : {k // k ≠ j} => v k.1) := by
      ext y'
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, hk⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k.1, k.2, rfl⟩
    rw [hrange] at hyL'
    obtain ⟨m, hm⟩ := exists_coeffs_of_mem_span_range (fun k : {k // k ≠ j} => v k.1) hyL'
    have hyS' : (K.cellLattice c) y ∈ Submodule.span ℝ
        ((fun j => (K.cellLattice c) (v j)) '' S) := hyS
    obtain ⟨c0, hc0⟩ := exists_coeffs_of_mem_span_range
      (fun k : {k // k ∈ S} => (K.cellLattice c) (v k.1)) (by
        rw [circuit_range_subtype_eq_image B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
          hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S]
        exact hyS')
    have hindep := circuit_x_linearIndependent_subtype B c σ hσ_mem hσ_simp hσ_circuit
      hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
      {k | k ≠ j} hne_omit
    have hsum0 : ∑ k : {k // k ≠ j},
        (((m k : ℝ)) - (if hk : k.1 ∈ S then c0 ⟨k.1, hk⟩ else 0)) •
          (K.cellLattice c) (v k.1) = 0 := by
      calc ∑ k : {k // k ≠ j},
            (((m k : ℝ)) - (if hk : k.1 ∈ S then c0 ⟨k.1, hk⟩ else 0)) •
              (K.cellLattice c) (v k.1)
          = (∑ k : {k // k ≠ j}, ((m k : ℝ)) • (K.cellLattice c) (v k.1)) -
              (∑ k : {k // k ≠ j},
                (if hk : k.1 ∈ S then c0 ⟨k.1, hk⟩ else 0) •
                  (K.cellLattice c) (v k.1)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun k _ => sub_smul _ _ _)
        _ = (K.cellLattice c) y - (K.cellLattice c) y := by
            congr 1
            · rw [← hm, map_sum]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [map_zsmul, ← Int.cast_smul_eq_zsmul (R := ℝ)]
            · calc (∑ k : {k // k ≠ j},
                    (if hk : k.1 ∈ S then c0 ⟨k.1, hk⟩ else 0) •
                      (K.cellLattice c) (v k.1))
                  = ∑ k : {k // k ∈ S},
                    (if hk : (⟨k.1, hSsub k.2⟩ : {k // k ≠ j}).1 ∈ S then
                      c0 ⟨(⟨k.1, hSsub k.2⟩ : {k // k ≠ j}).1, hk⟩ else 0) •
                      (K.cellLattice c) (v (⟨k.1, hSsub k.2⟩ : {k // k ≠ j}).1) :=
                    sum_subtype_subset S {k | k ≠ j} hSsub _ (fun k hk => by
                      simp [dif_neg hk])
                _ = ∑ k : {k // k ∈ S}, c0 k • (K.cellLattice c) (v k.1) := by
                      refine Finset.sum_congr rfl (fun k _ => ?_)
                      rw [dif_pos k.2]
                _ = (K.cellLattice c) y := hc0
        _ = 0 := sub_self _
    have hm0 : ∀ k : {k // k ≠ j}, k.1 ∉ S → m k = 0 := by
      intro k hk
      have hcoeff := (Fintype.linearIndependent_iff.1 hindep)
        (fun k => ((m k : ℝ)) - (if hk : k.1 ∈ S then c0 ⟨k.1, hk⟩ else 0)) hsum0 k
      simp only [dif_neg hk, sub_zero] at hcoeff
      exact_mod_cast hcoeff
    have hyLS : y ∈ Submodule.span ℤ (v '' S) := by
      have hconv := sum_subtype_subset S {k | k ≠ j} hSsub (fun k => m k • v k.1)
        (fun k hk => by rw [hm0 k hk]; exact zero_smul ℤ _)
      rw [← hm]
      exact hconv.symm ▸ Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨k.1, k.2, rfl⟩))
    rw [← Submodule.span_int_eq_addSubgroupClosure]
    exact hyLS
  · apply le_inf
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨k, hk, rfl⟩
      show (K.cellLattice c) (v k) ∈ Submodule.span ℝ
        ((fun j => (K.cellLattice c) (v j)) '' S)
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    · exact AddSubgroup.closure_mono (Set.image_mono hSsub)

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_piMultiplicity_mono (S : Set (ToricRay σ)) (hS : S ≠ Set.univ)
    (j : ToricRay σ) (hj : j ∉ S) :
    piMultiplicity (K.cellLattice c) (faceOfRays σ S) ≤
      piMultiplicity (K.cellLattice c) (faceOfRays σ {k | k ≠ j}) := by
  classical
  have hSsub : S ⊆ ({k | k ≠ j} : Set (ToricRay σ)) :=
    fun k hk hkj => hj (hkj ▸ hk)
  have hne_omit : ({k | k ≠ j} : Set (ToricRay σ)) ≠ Set.univ := by
    intro h
    have hj' : j ∈ ({k | k ≠ j} : Set (ToricRay σ)) := h.symm ▸ Set.mem_univ j
    exact hj' rfl
  rw [circuit_piMultiplicity_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem
    hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S hS,
    circuit_piMultiplicity_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem
    hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique {k | k ≠ j} hne_omit,
    circuit_span_image_omit B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
    hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique j]
  set SatW : AddSubgroup (K.rays c → ℤ) :=
    (Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' Set.univ)).toAddSubgroup.comap
      (K.cellLattice c) with hSatWdef
  have hSatS_le : (Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
        (K.cellLattice c) ≤ SatW := by
    intro n hn
    show (K.cellLattice c) n ∈ Submodule.span ℝ
      ((fun j => (K.cellLattice c) (v j)) '' Set.univ)
    have hn' : (K.cellLattice c) n ∈ Submodule.span ℝ
        ((fun j => (K.cellLattice c) (v j)) '' S) := hn
    rw [← circuit_span_image_omit B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
      hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique j]
    exact Submodule.span_mono (Set.image_mono hSsub) hn'
  have hLomit_le : AddSubgroup.closure (v '' {k | k ≠ j}) ≤ SatW := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨k, -, rfl⟩
    show (K.cellLattice c) (v k) ∈ Submodule.span ℝ
      ((fun j => (K.cellLattice c) (v j)) '' Set.univ)
    exact Submodule.subset_span ⟨k, Set.mem_univ k, rfl⟩
  have hinf := circuit_satS_inf_closure B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem
    hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S hS j hj
  have hrel : (AddSubgroup.closure (v '' {k | k ≠ j})).relIndex
        ((Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
          (K.cellLattice c) ⊔ AddSubgroup.closure (v '' {k | k ≠ j})) =
      (AddSubgroup.closure (v '' S)).relIndex
        ((Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
          (K.cellLattice c)) := by
    calc (AddSubgroup.closure (v '' {k | k ≠ j})).relIndex
          ((Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
            (K.cellLattice c) ⊔ AddSubgroup.closure (v '' {k | k ≠ j}))
        = (AddSubgroup.closure (v '' {k | k ≠ j})).relIndex
          ((Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
            (K.cellLattice c)) := by
          rw [sup_comm]
          exact AddSubgroup.relIndex_sup_left _ _
      _ = ((AddSubgroup.closure (v '' {k | k ≠ j})) ⊓
          ((Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
            (K.cellLattice c))).relIndex
          ((Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
            (K.cellLattice c)) :=
          (AddSubgroup.inf_relIndex_right _ _).symm
      _ = (AddSubgroup.closure (v '' S)).relIndex
          ((Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
            (K.cellLattice c)) := by
          rw [inf_comm, hinf]
  have htower2 : (AddSubgroup.closure (v '' {k | k ≠ j})).relIndex
        ((Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
          (K.cellLattice c) ⊔ AddSubgroup.closure (v '' {k | k ≠ j})) *
        (((Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
          (K.cellLattice c) ⊔ AddSubgroup.closure (v '' {k | k ≠ j})).relIndex SatW) =
      (AddSubgroup.closure (v '' {k | k ≠ j})).relIndex SatW :=
    AddSubgroup.relIndex_mul_relIndex _ _ _ le_sup_right (sup_le hSatS_le hLomit_le)
  have hpos : 0 < (AddSubgroup.closure (v '' {k | k ≠ j})).relIndex SatW := by
    have h := circuit_piMultiplicity_faceOfRays_pos B c σ hσ_mem hσ_simp hσ_circuit hσ_dep
      v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique {k | k ≠ j} hne_omit
    rwa [circuit_piMultiplicity_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem
      hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique {k | k ≠ j} hne_omit,
      circuit_span_image_omit B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
      hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique j] at h
  have hdvd : (AddSubgroup.closure (v '' S)).relIndex
        ((Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
          (K.cellLattice c)) ∣
      (AddSubgroup.closure (v '' {k | k ≠ j})).relIndex SatW := by
    refine ⟨(((Submodule.span ℝ ((fun j => (K.cellLattice c) (v j)) '' S)).toAddSubgroup.comap
          (K.cellLattice c) ⊔ AddSubgroup.closure (v '' {k | k ≠ j})).relIndex SatW), ?_⟩
    rw [← htower2, hrel]
  exact Nat.le_of_dvd hpos hdvd

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_face_eq_faceOfRays {γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hγ : γ.IsFaceOf σ) {gen : ToricRay σ → ((K.rays c → ℝ) × ℝ)}
    (hgen : ∀ j, gen j ∈ j.toPointedCone ∧ gen j ≠ 0) :
    γ = faceOfRays σ {j | gen j ∈ γ} := by
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
    hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  rw [faceOfRays_eq_hull_image hsal hgen]
  exact PointedCone.Face.eq_hull_image ⟨γ, hγ⟩
    (hull_range_rayGen_of_isSimplicial hσ_simp hsal hgen)

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_piTopMultiplicity_eq (i0 : ToricRay σ) (hi0 : |r i0| = 1) :
    piTopMultiplicity (K.cellLattice c) σ =
      piMultiplicity (K.cellLattice c) (faceOfRays σ {j | j ≠ i0}) := by
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  classical
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
    hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  have hne_i0 : ({j | j ≠ i0} : Set (ToricRay σ)) ≠ Set.univ := by
    intro h
    have hi : i0 ∈ ({j | j ≠ i0} : Set (ToricRay σ)) := h.symm ▸ Set.mem_univ i0
    exact hi rfl
  have hdep_i0 : ¬ IsPiDependent (faceOfRays σ {j | j ≠ i0}) := fun h =>
    hne_i0 ((circuit_isPiDependent_faceOfRays_iff B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique {j | j ≠ i0}).1 h)
  rw [piTopMultiplicity_def]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨piMultiplicity (K.cellLattice c) (faceOfRays σ {j | j ≠ i0}),
        ⟨faceOfRays σ {j | j ≠ i0},
          ⟨faceOfRays_isFaceOf hσ_simp hsal _, hdep_i0⟩, rfl⟩⟩
    · rintro _ ⟨γ, ⟨hγface, hγdep⟩, rfl⟩
      have hγeq := circuit_face_eq_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
        hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hγface hgen
      have hSγ : ({j | gen j ∈ γ} : Set (ToricRay σ)) ≠ Set.univ := by
        intro h
        apply hγdep
        have hdep := (circuit_isPiDependent_faceOfRays_iff B c σ hσ_mem hσ_simp hσ_circuit
          hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
          {j | gen j ∈ γ}).2 h
        rwa [← hγeq] at hdep
      rw [hγeq]
      by_cases hi0S : i0 ∈ ({j | gen j ∈ γ} : Set (ToricRay σ))
      · obtain ⟨j, hj⟩ : ∃ j, j ∉ ({j | gen j ∈ γ} : Set (ToricRay σ)) := by
          by_contra hcon
          push_neg at hcon
          exact hSγ (Set.eq_univ_of_forall hcon)
        calc piMultiplicity (K.cellLattice c) (faceOfRays σ {j | gen j ∈ γ})
            ≤ piMultiplicity (K.cellLattice c) (faceOfRays σ {k | k ≠ j}) :=
              circuit_piMultiplicity_mono B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem
                hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique _ hSγ j hj
          _ ≤ piMultiplicity (K.cellLattice c) (faceOfRays σ {k | k ≠ i0}) := by
              have hratio := circuit_piMultiplicity_faceOfRays_eq_mul B c σ hσ_mem hσ_simp
                hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one
                hr_unique i0 hi0 j
              have hle : ((piMultiplicity (K.cellLattice c)
                    (faceOfRays σ {k | k ≠ j}) : ℕ) : ℝ) ≤
                  ((piMultiplicity (K.cellLattice c)
                    (faceOfRays σ {k | k ≠ i0}) : ℕ) : ℝ) := by
                rw [hratio]
                calc |r j| * ((piMultiplicity (K.cellLattice c)
                        (faceOfRays σ {k | k ≠ i0}) : ℕ) : ℝ)
                    ≤ 1 * ((piMultiplicity (K.cellLattice c)
                        (faceOfRays σ {k | k ≠ i0}) : ℕ) : ℝ) :=
                      mul_le_mul_of_nonneg_right (hr_max j) (by positivity)
                  _ = ((piMultiplicity (K.cellLattice c)
                        (faceOfRays σ {k | k ≠ i0}) : ℕ) : ℝ) := one_mul _
              exact_mod_cast hle
      · exact circuit_piMultiplicity_mono B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem
          hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique _ hSγ i0 hi0S
  · apply le_csSup
    · apply Set.Finite.bddAbove
      apply Set.Finite.subset (Set.finite_range
        (fun S : Set (ToricRay σ) =>
          piMultiplicity (K.cellLattice c) (faceOfRays σ S)))
      rintro _ ⟨γ, hγ, rfl⟩
      exact ⟨{j | gen j ∈ γ},
        congrArg (piMultiplicity (K.cellLattice c))
          (circuit_face_eq_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem
            hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hγ.1 hgen).symm⟩
    · exact ⟨faceOfRays σ {j | j ≠ i0},
        ⟨faceOfRays_isFaceOf hσ_simp hsal _, hdep_i0⟩, rfl⟩

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_mult_criterion (i : ToricRay σ) :
    |r i| = 1 ↔
      ∃ ζ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
        ζ.IsFaceOf σ ∧ ζ ≠ σ ∧ ¬ IsPiDependent ζ ∧
        ¬ (i.toPointedCone ≤ ζ) ∧
        (∀ j : ToricRay σ, j ≠ i → j.toPointedCone ≤ ζ) ∧
        Maximal (fun γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) => γ.IsFaceOf σ ∧ γ ≠ σ) ζ ∧
        piMultiplicity (K.cellLattice c) ζ = piTopMultiplicity (K.cellLattice c) σ := by
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  classical
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
    hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  have hr_max_one_c := hr_max_one
  obtain ⟨i1, hi1⟩ := hr_max_one_c
  have htop := circuit_piTopMultiplicity_eq B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
    hv_mem hv_prim hr_sum hr_ne hr_pos hr_max ⟨i1, hi1⟩ hr_unique i1 hi1
  have hne_i : ({j | j ≠ i} : Set (ToricRay σ)) ≠ Set.univ := by
    intro h
    have hi : i ∈ ({j | j ≠ i} : Set (ToricRay σ)) := h.symm ▸ Set.mem_univ i
    exact hi rfl
  have hne_i1 : ({j | j ≠ i1} : Set (ToricRay σ)) ≠ Set.univ := by
    intro h
    have hi : i1 ∈ ({j | j ≠ i1} : Set (ToricRay σ)) := h.symm ▸ Set.mem_univ i1
    exact hi rfl
  constructor
  · intro hi
    refine ⟨faceOfRays σ {j | j ≠ i}, faceOfRays_isFaceOf hσ_simp hsal _, ?_, ?_, ?_, ?_,
      circuit_faceOfRays_maximal B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
        hr_sum hr_ne hr_pos hr_max ⟨i1, hi1⟩ hr_unique i, ?_⟩
    · intro heq
      have hmem1 : gen i ∈ faceOfRays σ {j | j ≠ i} :=
        (congrArg (fun C : PointedCone ℝ ((K.rays c → ℝ) × ℝ) => gen i ∈ C) heq.symm) ▸
          i.val.isFaceOf.le ((hgen i).1)
      exact (rayGen_mem_faceOfRays_iff hσ_simp hsal {j | j ≠ i} i hgen).1 hmem1 rfl
    · exact fun h => hne_i ((circuit_isPiDependent_faceOfRays_iff B c σ hσ_mem hσ_simp
        hσ_circuit hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max ⟨i1, hi1⟩ hr_unique
        {j | j ≠ i}).1 h)
    · exact fun h => (toricRay_le_faceOfRays_iff hσ_simp hsal {j | j ≠ i} i).1 h rfl
    · intro j hj
      exact (toricRay_le_faceOfRays_iff hσ_simp hsal {j | j ≠ i} j).2 hj
    · rw [htop]
      have hratio := circuit_piMultiplicity_faceOfRays_eq_mul B c σ hσ_mem hσ_simp hσ_circuit
        hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max ⟨i1, hi1⟩ hr_unique i1 hi1 i
      rw [hi, one_mul] at hratio
      exact_mod_cast hratio
  · rintro ⟨ζ, hζface, -, -, hζray, hζrays, -, hζmult⟩
    have hζeq : ζ = faceOfRays σ {j | j ≠ i} := by
      have h1 := circuit_face_eq_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
        hv_mem hv_prim hr_sum hr_ne hr_pos hr_max ⟨i1, hi1⟩ hr_unique hζface hgen
      have h2 : ({j | gen j ∈ ζ} : Set (ToricRay σ)) = {j | j ≠ i} := by
        ext j
        constructor
        · intro hj hji
          apply hζray
          rw [toricRay_toPointedCone_eq_hull_rayGen hsal i hgen]
          subst hji
          exact pointedHull_le_of_subset (Set.singleton_subset_iff.mpr hj)
        · intro hj
          exact hζrays j hj ((hgen j).1)
      rw [h1, h2]
    rw [hζeq, htop] at hζmult
    have hratio := circuit_piMultiplicity_faceOfRays_eq_mul B c σ hσ_mem hσ_simp hσ_circuit
      hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max ⟨i1, hi1⟩ hr_unique i1 hi1 i
    have hpos : (0 : ℝ) < ((piMultiplicity (K.cellLattice c)
        (faceOfRays σ {j | j ≠ i1}) : ℕ) : ℝ) := by
      exact_mod_cast circuit_piMultiplicity_faceOfRays_pos B c σ hσ_mem hσ_simp hσ_circuit
        hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max ⟨i1, hi1⟩ hr_unique
        {j | j ≠ i1} hne_i1
    have heq : |r i| * ((piMultiplicity (K.cellLattice c)
          (faceOfRays σ {j | j ≠ i1}) : ℕ) : ℝ) =
        ((piMultiplicity (K.cellLattice c) (faceOfRays σ {j | j ≠ i1}) : ℕ) : ℝ) := by
      rw [← hratio]
      exact_mod_cast hζmult
    exact mul_right_cancel₀ hpos.ne' (by simpa using heq)

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_exists_fan (p : (K.rays c → ℝ) × ℝ) (hp0 : p ≠ 0)
    (b : ToricRay σ → ℝ) (hb : ∀ j, 0 < b j)
    (hp : p = ∑ j, b j • ((K.cellLattice c) (v j), w j))
    (hrat : ∃ nhat : (K.rays c → ℤ) × ℤ, ∃ k : ℕ, k ≠ 0 ∧ (K.heightLattice c) nhat = (k : ℝ) • p) :
    ∃ Φ' : TauCeti.Toric.Fan (K.heightLattice c),
      IsFanRationalStarSubdivision (B.fan c) Φ' σ p ∧
      ∀ C ∈ Φ'.cones, C ≤ σ → ∃ S : Set (ToricRay σ), S ≠ Set.univ ∧
        (C = faceOfRays σ S ∨
          C = faceOfRays σ S ⊔ PointedCone.hull ℝ {p}) := by
  classical
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
    hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  obtain ⟨α, hαpos, hα⟩ := circuit_rayGen_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
    hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hgen
  set Φ := B.fan c with hΦdef
  set hpcone : PointedCone ℝ ((K.rays c → ℝ) × ℝ) := PointedCone.hull ℝ {p} with hhpdef
  have hp_mem : p ∈ σ := by
    rw [hp]
    exact Submodule.sum_mem _ (fun j _ => σ.smul_mem (hb j).le
      (j.val.isFaceOf.le (hv_mem j)))
  have hpσ : p = ∑ j, (b j * α j) • gen j := by
    rw [hp]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hα j, smul_smul]
  have hp_notin : ∀ τ0 : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ0.IsFaceOf σ → τ0 ≠ σ →
      p ∉ τ0 := by
    intro τ0 hτ0 hne hpτ0
    have hτ0eq := circuit_face_eq_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hτ0 hgen
    have hS0 : ({j | gen j ∈ τ0} : Set (ToricRay σ)) ≠ Set.univ := by
      intro hS
      apply hne
      rw [hτ0eq, hS, faceOfRays_univ hσ_simp hsal]
    obtain ⟨j, hj⟩ : ∃ j, j ∉ ({j | gen j ∈ τ0} : Set (ToricRay σ)) := by
      by_contra hcon
      push_neg at hcon
      exact hS0 (Set.eq_univ_of_forall hcon)
    have hpτ0' : p ∈ PointedCone.hull ℝ (gen '' {j | gen j ∈ τ0}) := by
      rw [← faceOfRays_eq_hull_image hsal hgen]
      exact (le_of_eq hτ0eq) hpτ0
    have hzero := coord_eq_zero_of_mem_hull_image
      (linearIndependent_rayGen_of_isSimplicial hσ_simp hsal hgen) {j | gen j ∈ τ0}
      hpτ0' hpσ.symm j hj
    exact (mul_pos (hb j) (hαpos j)).ne' hzero
  have hτface : ∀ τ ∈ Φ.cones, σ ≤ τ → σ.IsFaceOf τ := by
    intro τ hτ hστ
    have h := Φ.inf_isFaceOf_left hτ hσ_mem
    rwa [inf_eq_right.mpr hστ] at h
  have hcoords_p : ∀ (τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (_ : τ ∈ Φ.cones)
      [Fintype (ToricRay τ)], σ ≤ τ →
      ∀ {genτ : ToricRay τ → ((K.rays c → ℝ) × ℝ)}
        (hgenτ : ∀ j, genτ j ∈ j.toPointedCone ∧ genτ j ≠ 0), ∀ ξ : ToricRay τ → ℝ,
      (∀ j, 0 ≤ ξ j) → (∑ j, ξ j • genτ j = p) →
      ∀ ρ : ToricRay τ, 0 < ξ ρ ↔ genτ ρ ∈ σ := by
    intro τ hτ _ hστ genτ hgenτ ξ hξ0 hξsum ρ
    have hτsim := B.isSimplicial c τ hτ
    have hτsal := (Φ.isToricCone hτ).salient
    have hindepτ := linearIndependent_rayGen_of_isSimplicial hτsim hτsal hgenτ
    have hσface : σ.IsFaceOf τ := hτface τ hτ hστ
    have hσeq : σ = PointedCone.hull ℝ (genτ '' {ρ | genτ ρ ∈ σ}) :=
      PointedCone.Face.eq_hull_image ⟨σ, hσface⟩
        (hull_range_rayGen_of_isSimplicial hτsim hτsal hgenτ)
    have hpσ' : p ∈ PointedCone.hull ℝ (genτ '' {ρ | genτ ρ ∈ σ}) :=
      (le_of_eq hσeq) hp_mem
    have hξzero_out : ∀ ρ' : ToricRay τ, genτ ρ' ∉ σ → ξ ρ' = 0 := fun ρ' hρ' =>
      coord_eq_zero_of_mem_hull_image hindepτ {ρ | genτ ρ ∈ σ} hpσ' hξsum ρ' hρ'
    constructor
    · intro hξρ
      by_contra hρσ
      exact hξρ.ne' (hξzero_out ρ hρσ)
    · intro hρσ
      apply lt_of_le_of_ne (hξ0 ρ)
      intro h0eq
      have hξρ0 : ξ ρ = 0 := h0eq.symm
      -- p lies in the proper face of σ omitting ρ, contradicting positivity of σ-coordinates.
      set Fρ := faceOfRays τ (({ρ' | genτ ρ' ∈ σ} : Set (ToricRay τ)) \ {ρ}) with hFρdef
      have hFρfaceτ : Fρ.IsFaceOf τ := faceOfRays_isFaceOf hτsim hτsal _
      have hpFρ : p ∈ Fρ := by
        rw [hFρdef, mem_faceOfRays_iff_sum _ _ hτsal hgenτ]
        refine ⟨ξ, ?_, hξ0, hξsum⟩
        intro ρ' hρ'
        simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hρ'
        by_cases hρ'ρ : ρ' = ρ
        · subst hρ'ρ
          exact hξρ0
        · exact hξzero_out ρ' (fun h => hρ' ⟨h, hρ'ρ⟩)
      have hFρleσ : Fρ ≤ σ := by
        rw [hFρdef, faceOfRays_eq_hull_image hτsal hgenτ]
        exact (pointedHull_le_of_subset
          ((Set.image_mono Set.diff_subset).trans PointedCone.subset_hull)).trans
          (le_of_eq hσeq.symm)
      have hFρfaceσ : Fρ.IsFaceOf σ := by
        have hinf_face := PointedCone.IsFaceOf.inf_of_le hFρfaceτ hσface.le
        have hinf_eq : σ ⊓ Fρ = Fρ := inf_eq_right.mpr hFρleσ
        exact Eq.mpr (congrArg (fun X => X.IsFaceOf σ) hinf_eq).symm hinf_face
      have hFρne : Fρ ≠ σ := by
        intro heq
        have hmem : genτ ρ ∈ Fρ := heq.symm ▸ hρσ
        have hnotmem : genτ ρ ∉ Fρ := by
          rw [hFρdef, rayGen_mem_faceOfRays_iff hτsim hτsal _ _ hgenτ]
          exact fun h => h.2 (Set.mem_singleton ρ)
        exact hnotmem hmem
      obtain ⟨j, hj⟩ : ∃ j : ToricRay σ, gen j ∉ Fρ := by
        by_contra hcon
        push_neg at hcon
        apply hFρne
        have heq1 : Fρ = faceOfRays σ {j | gen j ∈ Fρ} :=
          circuit_face_eq_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
            hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hFρfaceσ hgen
        have hSeq : ({j | gen j ∈ Fρ} : Set (ToricRay σ)) = Set.univ :=
          Set.eq_univ_of_forall hcon
        rw [heq1, hSeq, faceOfRays_univ hσ_simp hsal]
      have hpFρ' : p ∈ PointedCone.hull ℝ (gen '' {j | gen j ∈ Fρ}) := by
        have heq1 : Fρ = faceOfRays σ {j | gen j ∈ Fρ} :=
          circuit_face_eq_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
            hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hFρfaceσ hgen
        rw [← faceOfRays_eq_hull_image hsal hgen]
        exact (le_of_eq heq1) hpFρ
      have hzero := coord_eq_zero_of_mem_hull_image
        (linearIndependent_rayGen_of_isSimplicial hσ_simp hsal hgen) {j | gen j ∈ Fρ}
        hpFρ' hpσ.symm j hj
      exact (mul_pos (hb j) (hαpos j)).ne' hzero
  have hpspan : ∀ τ ∈ Φ.cones, ∀ hστ : σ ≤ τ, ∀ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
      γ.IsFaceOf τ → ¬ σ ≤ γ → p ∉ Submodule.span ℝ (γ : Set ((K.rays c → ℝ) × ℝ)) := by
    intro τ hτ hστ γ hγ hσγ hpγspan
    haveI : Finite (ToricRay τ) := ToricRay.finite_of_fg (Φ.isToricCone hτ).fg
    haveI : Fintype (ToricRay τ) := Fintype.ofFinite _
    have hτsim := B.isSimplicial c τ hτ
    have hτsal := (Φ.isToricCone hτ).salient
    choose genτ hgenτ using fun i : ToricRay τ => exists_mem_toricRay_ne_zero i
    have hindepτ := linearIndependent_rayGen_of_isSimplicial hτsim hτsal hgenτ
    have hσface : σ.IsFaceOf τ := hτface τ hτ hστ
    have hσeq : σ = PointedCone.hull ℝ (genτ '' {ρ | genτ ρ ∈ σ}) :=
      PointedCone.Face.eq_hull_image ⟨σ, hσface⟩
        (hull_range_rayGen_of_isSimplicial hτsim hτsal hgenτ)
    have hγeq : γ = PointedCone.hull ℝ (genτ '' {ρ | genτ ρ ∈ γ}) :=
      PointedCone.Face.eq_hull_image ⟨γ, hγ⟩
        (hull_range_rayGen_of_isSimplicial hτsim hτsal hgenτ)
    have hspaneq : Submodule.span ℝ (γ : Set ((K.rays c → ℝ) × ℝ)) =
        Submodule.span ℝ (genτ '' {ρ | genτ ρ ∈ γ}) := by
      have hcoe : (γ : Set ((K.rays c → ℝ) × ℝ)) =
          ((PointedCone.hull ℝ (genτ '' {ρ | genτ ρ ∈ γ})) :
            Set ((K.rays c → ℝ) × ℝ)) :=
        congrArg (fun C : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
          (C : Set ((K.rays c → ℝ) × ℝ))) hγeq
      rw [hcoe]
      apply le_antisymm
      · rw [Submodule.span_le]
        intro y hy
        exact PointedCone.hull_le_span ℝ _ hy
      · exact Submodule.span_mono PointedCone.subset_hull
    obtain ⟨ξ, -, hξ0, hξsum⟩ := exists_coords_of_mem_hull_image Set.univ
      (show p ∈ PointedCone.hull ℝ (genτ '' Set.univ) from by
        rw [Set.image_univ, ← hull_range_rayGen_of_isSimplicial hτsim hτsal hgenτ]
        exact hστ hp_mem)
    obtain ⟨c0, hc0⟩ := exists_coeffs_of_mem_span_range
      (fun ρ : {ρ // ρ ∈ ({ρ | genτ ρ ∈ γ} : Set (ToricRay τ))} => genτ ρ.1) (by
        have hrange : Set.range (fun ρ : {ρ // ρ ∈ ({ρ | genτ ρ ∈ γ} : Set (ToricRay τ))} =>
            genτ ρ.1) = genτ '' {ρ | genτ ρ ∈ γ} := by
          ext y
          constructor
          · rintro ⟨ρ, rfl⟩
            exact ⟨ρ.1, ρ.2, rfl⟩
          · rintro ⟨ρ, hρ, rfl⟩
            exact ⟨⟨ρ, hρ⟩, rfl⟩
        rw [hrange, ← hspaneq]
        exact hpγspan)
    set c' : ToricRay τ → ℝ := fun ρ => if h : ρ ∈ ({ρ | genτ ρ ∈ γ} : Set (ToricRay τ))
      then c0 ⟨ρ, h⟩ else 0 with hc'def
    have hc'sum : ∑ ρ, c' ρ • genτ ρ = p := by
      calc ∑ ρ, c' ρ • genτ ρ
          = ∑ ρ ∈ Finset.univ.filter (· ∈ ({ρ | genτ ρ ∈ γ} : Set (ToricRay τ))),
              c' ρ • genτ ρ :=
            (Finset.sum_filter_of_ne (fun ρ _ hρ => by
              by_contra hρS
              exact hρ (by simp only [hc'def, dif_neg hρS, zero_smul]))).symm
        _ = ∑ ρ : {ρ // ρ ∈ ({ρ | genτ ρ ∈ γ} : Set (ToricRay τ))},
              c0 ρ • genτ ρ.1 := by
            apply Finset.sum_bij
              (fun ρ hρ => (⟨ρ, (Finset.mem_filter.1 hρ).2⟩ :
                {ρ // ρ ∈ ({ρ | genτ ρ ∈ γ} : Set (ToricRay τ))}))
            · intro ρ _
              exact Finset.mem_univ _
            · intro ρ₁ _ ρ₂ _ h
              exact Subtype.ext (congrArg (fun ω : ToricRay τ => ω.1)
                (congrArg (fun x : {ρ // ρ ∈ ({ρ | genτ ρ ∈ γ} :
                  Set (ToricRay τ))} => x.1) h))
            · intro ρ _
              exact ⟨ρ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ρ.2⟩, Subtype.ext rfl⟩
            · intro ρ hρ
              simp only [hc'def, dif_pos (Finset.mem_filter.1 hρ).2]
        _ = p := hc0
    have hξeq : ξ = c' :=
      coords_eq_of_linearIndependent hindepτ (hξsum.trans hc'sum.symm)
    have hsub : ({ρ | genτ ρ ∈ σ} : Set (ToricRay τ)) ⊆ {ρ | genτ ρ ∈ γ} := by
      intro ρ hρ
      by_contra hρS
      have hξρ : 0 < ξ ρ :=
        (hcoords_p τ hτ hστ hgenτ ξ hξ0 hξsum ρ).2 hρ
      have hzero : ξ ρ = 0 := by
        rw [hξeq]
        simp only [hc'def, dif_neg hρS]
      exact hξρ.ne' hzero
    apply hσγ
    rw [hσeq, hγeq]
    exact pointedHull_le_of_subset
      ((Set.image_mono hsub).trans PointedCone.subset_hull)
  have hfam : ∀ τ ∈ Φ.cones, ∀ hστ : σ ≤ τ, ∀ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
      γ.IsFaceOf τ → ¬ σ ≤ γ →
      ∀ {genτ : ToricRay τ → ((K.rays c → ℝ) × ℝ)}
        (hgenτ : ∀ j, genτ j ∈ j.toPointedCone ∧ genτ j ≠ 0),
      ∃ fam : Option {ρ // ρ ∈ ({ρ | genτ ρ ∈ γ} : Set (ToricRay τ))} →
          ((K.rays c → ℝ) × ℝ),
        LinearIndependent ℝ fam ∧ fam none = p ∧
        (∀ ρ, fam (some ρ) = genτ ρ.1) ∧
        γ ⊔ hpcone = PointedCone.hull ℝ (Set.range fam) := by
    intro τ hτ hστ γ hγ hσγ genτ hgenτ
    haveI : Finite (ToricRay τ) := ToricRay.finite_of_fg (Φ.isToricCone hτ).fg
    haveI : Fintype (ToricRay τ) := Fintype.ofFinite _
    have hτsim := B.isSimplicial c τ hτ
    have hτsal := (Φ.isToricCone hτ).salient
    have hγeq : γ = PointedCone.hull ℝ (genτ '' {ρ | genτ ρ ∈ γ}) :=
      PointedCone.Face.eq_hull_image ⟨γ, hγ⟩
        (hull_range_rayGen_of_isSimplicial hτsim hτsal hgenτ)
    set fam : Option {ρ // ρ ∈ ({ρ | genτ ρ ∈ γ} : Set (ToricRay τ))} →
        ((K.rays c → ℝ) × ℝ) :=
      fun k => match k with | none => p | some ρ => genτ ρ.1 with hfamdef
    have hfam_indep : LinearIndependent ℝ fam := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      rw [Fintype.sum_option] at hg
      have hgnone : g none = 0 := by
        by_contra hne
        have hsumγ : (∑ ρ : {ρ // ρ ∈ ({ρ | genτ ρ ∈ γ} : Set (ToricRay τ))},
            g (some ρ) • genτ ρ.1) ∈
            Submodule.span ℝ (γ : Set ((K.rays c → ℝ) × ℝ)) := by
          refine Submodule.sum_mem _ (fun ρ _ => ?_)
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact ρ.2
        have hmem : g none • p ∈ Submodule.span ℝ (γ : Set ((K.rays c → ℝ) × ℝ)) := by
          have heq : g none • p = -(∑ ρ : {ρ // ρ ∈ ({ρ | genτ ρ ∈ γ} :
              Set (ToricRay τ))}, g (some ρ) • genτ ρ.1) :=
            eq_neg_of_add_eq_zero_left hg
          rw [heq]
          exact Submodule.neg_mem _ hsumγ
        have hpτ : p ∈ Submodule.span ℝ (γ : Set ((K.rays c → ℝ) × ℝ)) := by
          have h := Submodule.smul_mem _ (g none)⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
        exact hpspan τ hτ hστ γ hγ hσγ hpτ
      cases k with
      | none => exact hgnone
      | some ρ =>
        have hsum0 : ∑ ρ' : {ρ // ρ ∈ ({ρ | genτ ρ ∈ γ} : Set (ToricRay τ))},
            g (some ρ') • genτ ρ'.1 = 0 := by
          simpa [hgnone] using hg
        exact (Fintype.linearIndependent_iff.1
          ((linearIndependent_rayGen_of_isSimplicial hτsim hτsal hgenτ).comp Subtype.val
            Subtype.val_injective) (fun ρ' => g (some ρ')) hsum0 ρ)
    refine ⟨fam, hfam_indep, rfl, fun ρ => rfl, ?_⟩
    have hrange : Set.range fam =
        genτ '' {ρ | genτ ρ ∈ γ} ∪ {p} := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        cases k with
        | none => exact Or.inr rfl
        | some ρ => exact Or.inl ⟨ρ.1, ρ.2, rfl⟩
      · rintro (⟨ρ, hρ, rfl⟩ | rfl)
        · exact ⟨some ⟨ρ, hρ⟩, rfl⟩
        · exact ⟨none, rfl⟩
    rw [hrange, ← hull_sup_hull, ← hγeq]
  have hγface_join : ∀ τ ∈ Φ.cones, σ ≤ τ → ∀ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
      γ.IsFaceOf τ → ¬ σ ≤ γ → γ.IsFaceOf (γ ⊔ hpcone) := by
    intro τ hτ hστ γ hγ hσγ
    choose genτ hgenτ using fun i : ToricRay τ => exists_mem_toricRay_ne_zero i
    obtain ⟨fam, hfam_indep, -, hfam_some, hfam_eq⟩ := hfam τ hτ hστ γ hγ hσγ hgenτ
    have hγeq : γ = PointedCone.hull ℝ (fam '' Set.range some) := by
      have h1 : γ = PointedCone.hull ℝ (genτ '' {ρ | genτ ρ ∈ γ}) :=
        PointedCone.Face.eq_hull_image ⟨γ, hγ⟩
          (hull_range_rayGen_of_isSimplicial (B.isSimplicial c τ hτ)
            (Φ.isToricCone hτ).salient hgenτ)
      have himg : genτ '' {ρ | genτ ρ ∈ γ} =
          fam '' Set.range some := by
        ext y
        constructor
        · rintro ⟨ρ, hρ, rfl⟩
          exact ⟨some ⟨ρ, hρ⟩, ⟨⟨ρ, hρ⟩, rfl⟩, hfam_some ⟨ρ, hρ⟩⟩
        · rintro ⟨x, ⟨ρ, rfl⟩, rfl⟩
          exact ⟨ρ.1, ρ.2, (hfam_some ρ).symm⟩
      exact h1.trans (congrArg (PointedCone.hull ℝ) himg)
    have hface : (PointedCone.hull ℝ (fam '' Set.range some)).IsFaceOf (γ ⊔ hpcone) := by
      rw [hfam_eq]
      exact PointedCone.isFaceOf_hull_image hfam_indep rfl _
    exact Eq.mpr (congrArg (fun X => X.IsFaceOf (γ ⊔ hpcone)) hγeq) hface
  have hclass : ∀ τ ∈ Φ.cones, ∀ hστ : σ ≤ τ, ∀ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
      γ.IsFaceOf τ → ¬ σ ≤ γ → ∀ F : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
      F.IsFaceOf (γ ⊔ hpcone) → (F ⊓ γ).IsFaceOf γ ∧
        (F = F ⊓ γ ∨ F = (F ⊓ γ) ⊔ hpcone) := by
    intro τ hτ hστ γ hγ hσγ F hF
    haveI : Finite (ToricRay τ) := ToricRay.finite_of_fg (Φ.isToricCone hτ).fg
    haveI : Fintype (ToricRay τ) := Fintype.ofFinite _
    have hτsim := B.isSimplicial c τ hτ
    have hτsal := (Φ.isToricCone hτ).salient
    choose genτ hgenτ using fun i : ToricRay τ => exists_mem_toricRay_ne_zero i
    obtain ⟨fam, hfam_indep, hfam_none, hfam_some, hfam_eq⟩ := hfam τ hτ hστ γ hγ hσγ hgenτ
    have hFγ : (F ⊓ γ).IsFaceOf γ := by
      rw [inf_comm]
      exact PointedCone.IsFaceOf.inf_of_le hF (hγface_join τ hτ hστ γ hγ hσγ).le
    refine ⟨hFγ, ?_⟩
    have hγeq : γ = PointedCone.hull ℝ (fam '' Set.range some) := by
      have h1 : γ = PointedCone.hull ℝ (genτ '' {ρ | genτ ρ ∈ γ}) :=
        PointedCone.Face.eq_hull_image ⟨γ, hγ⟩
          (hull_range_rayGen_of_isSimplicial hτsim hτsal hgenτ)
      have himg : genτ '' {ρ | genτ ρ ∈ γ} =
          fam '' Set.range some := by
        ext y
        constructor
        · rintro ⟨ρ, hρ, rfl⟩
          exact ⟨some ⟨ρ, hρ⟩, ⟨⟨ρ, hρ⟩, rfl⟩, hfam_some ⟨ρ, hρ⟩⟩
        · rintro ⟨x, ⟨ρ, rfl⟩, rfl⟩
          exact ⟨ρ.1, ρ.2, (hfam_some ρ).symm⟩
      exact h1.trans (congrArg (PointedCone.hull ℝ) himg)
    have hFeq : F = PointedCone.hull ℝ (fam '' {k | fam k ∈ F}) :=
      PointedCone.Face.eq_hull_image ⟨F, hF⟩ hfam_eq
    have hFγeq : F ⊓ γ =
        PointedCone.hull ℝ (fam '' ({k | fam k ∈ F} ∩ Set.range some)) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨hxF, hxγ⟩ := hx
        have hxC : x ∈ PointedCone.hull ℝ (fam '' Set.univ) := by
          rw [Set.image_univ]
          exact (le_of_eq hfam_eq) (hF.le hxF)
        obtain ⟨ξ, -, hξ0, hξsum⟩ := exists_coords_of_mem_hull_image Set.univ hxC
        rw [← hξsum]
        refine mem_hull_image_of_coords_eq_zero _ hξ0 (fun k hk => ?_)
        by_cases hkF : fam k ∈ F
        · have hkR : k ∉ Set.range some := fun hkR => hk ⟨hkF, hkR⟩
          exact coord_eq_zero_of_mem_hull_image hfam_indep _
            ((le_of_eq hγeq) hxγ) hξsum k hkR
        · exact coord_eq_zero_of_mem_hull_image hfam_indep _
            ((le_of_eq hFeq) hxF) hξsum k hkF
      · apply le_inf
        · exact (pointedHull_le_of_subset
            ((Set.image_mono Set.inter_subset_left).trans
              PointedCone.subset_hull)).trans (le_of_eq hFeq.symm)
        · exact (pointedHull_le_of_subset
            ((Set.image_mono Set.inter_subset_right).trans
              PointedCone.subset_hull)).trans (le_of_eq hγeq.symm)
    by_cases hnone : fam none ∈ F
    · right
      have hSF : {k | fam k ∈ F} = ({k | fam k ∈ F} ∩ Set.range some) ∪ {none} := by
        ext k
        cases k with
        | none => simp [hnone]
        | some ρ => simp
      calc F = PointedCone.hull ℝ (fam '' {k | fam k ∈ F}) := hFeq
        _ = PointedCone.hull ℝ (fam '' (({k | fam k ∈ F} ∩ Set.range some) ∪ {none})) :=
            congrArg (fun S => PointedCone.hull ℝ (fam '' S)) hSF
        _ = (F ⊓ γ) ⊔ hpcone := by
            have e1 : PointedCone.hull ℝ (fam '' (({k | fam k ∈ F} ∩ Set.range some) ∪ {none})) =
                PointedCone.hull ℝ (fam '' ({k | fam k ∈ F} ∩ Set.range some)) ⊔ hpcone := by
              rw [Set.image_union, ← hull_sup_hull, Set.image_singleton, hfam_none]
            exact e1.trans (congrArg (fun X => X ⊔ hpcone) hFγeq.symm)
    · left
      have hSF : {k | fam k ∈ F} = {k | fam k ∈ F} ∩ Set.range some := by
        ext k
        cases k with
        | none => simp [hnone]
        | some ρ => simp
      calc F = PointedCone.hull ℝ (fam '' {k | fam k ∈ F}) := hFeq
        _ = PointedCone.hull ℝ (fam '' ({k | fam k ∈ F} ∩ Set.range some)) :=
            congrArg (fun S => PointedCone.hull ℝ (fam '' S)) hSF
        _ = F ⊓ γ := hFγeq.symm
  have hcoord_add : ∀ (τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (_ : τ ∈ Φ.cones)
      [Fintype (ToricRay τ)] (hστ : σ ≤ τ)
      {genτ : ToricRay τ → ((K.rays c → ℝ) × ℝ)}
      (hgenτ : ∀ j, genτ j ∈ j.toPointedCone ∧ genτ j ≠ 0)
      (x u : (K.rays c → ℝ) × ℝ) (t : ℝ) (hx : x ∈ τ) (hu : u ∈ τ) (hxp : x = u + t • p),
      ∃ ξx ξu ξp : ToricRay τ → ℝ, (∀ j, 0 ≤ ξx j) ∧ (∀ j, 0 ≤ ξu j) ∧
        (∀ j, 0 ≤ ξp j) ∧ (∑ j, ξx j • genτ j = x) ∧ (∑ j, ξu j • genτ j = u) ∧
        (∑ j, ξp j • genτ j = p) ∧ ∀ ρ, ξx ρ = ξu ρ + t * ξp ρ := by
    intro τ hτ _ hστ genτ hgenτ x u t hx hu hxp
    have hτsim := B.isSimplicial c τ hτ
    have hτsal := (Φ.isToricCone hτ).salient
    have hindepτ := linearIndependent_rayGen_of_isSimplicial hτsim hτsal hgenτ
    obtain ⟨ξx, -, hξx0, hξxsum⟩ := exists_coords_of_mem_hull_image Set.univ
      (show x ∈ PointedCone.hull ℝ (genτ '' Set.univ) from by
        rw [Set.image_univ, ← hull_range_rayGen_of_isSimplicial hτsim hτsal hgenτ]
        exact hx)
    obtain ⟨ξu, -, hξu0, hξusum⟩ := exists_coords_of_mem_hull_image Set.univ
      (show u ∈ PointedCone.hull ℝ (genτ '' Set.univ) from by
        rw [Set.image_univ, ← hull_range_rayGen_of_isSimplicial hτsim hτsal hgenτ]
        exact hu)
    obtain ⟨ξp, -, hξp0, hξpsum⟩ := exists_coords_of_mem_hull_image Set.univ
      (show p ∈ PointedCone.hull ℝ (genτ '' Set.univ) from by
        rw [Set.image_univ, ← hull_range_rayGen_of_isSimplicial hτsim hτsal hgenτ]
        exact hστ hp_mem)
    refine ⟨ξx, ξu, ξp, hξx0, hξu0, hξp0, hξxsum, hξusum, hξpsum, fun ρ => ?_⟩
    have hsum : ∑ j, ξx j • genτ j = ∑ j, (ξu j + t * ξp j) • genτ j := by
      rw [hξxsum, hxp, ← hξusum, ← hξpsum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [add_smul, smul_smul]
    exact congrFun (coords_eq_of_linearIndependent hindepτ hsum) ρ
  have hmix_eq : ∀ (C : PointedCone ℝ ((K.rays c → ℝ) × ℝ)), C ∈ Φ.cones → ¬ σ ≤ C →
      ∀ τ ∈ Φ.cones, σ ≤ τ → ∀ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
      γ.IsFaceOf τ → ¬ σ ≤ γ → C ⊓ (γ ⊔ hpcone) = (C ⊓ τ) ⊓ γ := by
    intro C hC hσC τ hτ hστ γ hγ hσγ
    haveI : Finite (ToricRay τ) := ToricRay.finite_of_fg (Φ.isToricCone hτ).fg
    haveI : Fintype (ToricRay τ) := Fintype.ofFinite _
    have hτsim := B.isSimplicial c τ hτ
    have hτsal := (Φ.isToricCone hτ).salient
    choose genτ hgenτ using fun i : ToricRay τ => exists_mem_toricRay_ne_zero i
    have hindepτ := linearIndependent_rayGen_of_isSimplicial hτsim hτsal hgenτ
    have hCτface : (C ⊓ τ).IsFaceOf τ := by
      rw [inf_comm]
      exact Φ.inf_isFaceOf_left hτ hC
    have hσface : σ.IsFaceOf τ := hτface τ hτ hστ
    have hpτ : p ∈ τ := hστ hp_mem
    have hple : hpcone ≤ τ :=
      pointedHull_le_of_subset (Set.singleton_subset_iff.mpr hpτ)
    have hσeq : σ = PointedCone.hull ℝ (genτ '' {ρ | genτ ρ ∈ σ}) :=
      PointedCone.Face.eq_hull_image ⟨σ, hσface⟩
        (hull_range_rayGen_of_isSimplicial hτsim hτsal hgenτ)
    apply le_antisymm
    · intro x hx
      obtain ⟨hxC, hxD⟩ := hx
      have hxτ : x ∈ τ := (sup_le hγ.le hple) hxD
      obtain ⟨u, hu, t, ht0, hxeq⟩ : ∃ u ∈ γ, ∃ t : ℝ, 0 ≤ t ∧ u + t • p = x := by
        obtain ⟨u, hu, z, hz, hux⟩ := Submodule.mem_sup.1 hxD
        obtain ⟨t, ht0, htz⟩ := PointedCone.mem_hull_singleton.1 hz
        exact ⟨u, hu, t, ht0, by rw [htz]; exact hux⟩
      obtain ⟨ξx, ξu, ξp, hξx0, hξu0, hξp0, hξxsum, -, hξpsum, hξeq⟩ :=
        hcoord_add τ hτ hστ hgenτ x u t hxτ (hγ.le hu) hxeq.symm
      obtain ⟨ρ0, hρ0σ, hρ0C⟩ : ∃ ρ : ToricRay τ, genτ ρ ∈ σ ∧ genτ ρ ∉ C ⊓ τ := by
        by_contra hcon
        push_neg at hcon
        apply hσC
        have h1 : σ ≤ C ⊓ τ := by
          rw [hσeq]
          exact pointedHull_le_of_subset (fun y hy => by
            obtain ⟨ρ, hρ, rfl⟩ := hy
            exact hcon ρ hρ)
        exact h1.trans inf_le_left
      have hξp0 : 0 < ξp ρ0 :=
        (hcoords_p τ hτ hστ hgenτ ξp hξp0 hξpsum ρ0).2 hρ0σ
      have hxCτ : x ∈ C ⊓ τ := ⟨hxC, hxτ⟩
      have hCτeq : C ⊓ τ = PointedCone.hull ℝ (genτ '' {ρ | genτ ρ ∈ C ⊓ τ}) :=
        PointedCone.Face.eq_hull_image ⟨C ⊓ τ, hCτface⟩
          (hull_range_rayGen_of_isSimplicial hτsim hτsal hgenτ)
      have hξx0 : ξx ρ0 = 0 :=
        coord_eq_zero_of_mem_hull_image hindepτ {ρ | genτ ρ ∈ C ⊓ τ}
          ((le_of_eq hCτeq) hxCτ) hξxsum ρ0 hρ0C
      have ht00 : t = 0 := by
        by_contra htne
        have hpos : 0 < ξu ρ0 + t * ξp ρ0 :=
          add_pos_of_nonneg_of_pos (hξu0 ρ0)
            (mul_pos (lt_of_le_of_ne ht0 (Ne.symm htne)) hξp0)
        rw [← hξeq ρ0, hξx0] at hpos
        exact lt_irrefl 0 hpos
      have hxu : x = u := by
        rw [← hxeq, ht00]
        simp
      exact ⟨hxCτ, Eq.mpr (congrArg (fun X => X ∈ γ) hxu) hu⟩
    · exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans le_sup_left)
  have hinf_join : ∀ τ₁ ∈ Φ.cones, σ ≤ τ₁ → ∀ γ₁ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
      γ₁.IsFaceOf τ₁ → ¬ σ ≤ γ₁ → ∀ τ₂ ∈ Φ.cones, σ ≤ τ₂ →
      ∀ γ₂ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), γ₂.IsFaceOf τ₂ → ¬ σ ≤ γ₂ →
      ((γ₁ ⊔ hpcone) ⊓ (γ₂ ⊔ hpcone)).IsFaceOf (γ₁ ⊔ hpcone) := by
    intro τ₁ hτ₁ hσ₁ γ₁ hγ₁ hσγ₁ τ₂ hτ₂ hσ₂ γ₂ hγ₂ hσγ₂
    haveI : Finite (ToricRay τ₁) := ToricRay.finite_of_fg (Φ.isToricCone hτ₁).fg
    haveI : Fintype (ToricRay τ₁) := Fintype.ofFinite _
    haveI : Finite (ToricRay τ₂) := ToricRay.finite_of_fg (Φ.isToricCone hτ₂).fg
    haveI : Fintype (ToricRay τ₂) := Fintype.ofFinite _
    set τ12 : PointedCone ℝ ((K.rays c → ℝ) × ℝ) := τ₁ ⊓ τ₂ with hτ12def
    have hτ12mem : τ12 ∈ Φ.cones := Φ.inf_mem hτ₁ hτ₂
    haveI : Finite (ToricRay τ12) := ToricRay.finite_of_fg (Φ.isToricCone hτ12mem).fg
    haveI : Fintype (ToricRay τ12) := Fintype.ofFinite _
    have hσ12 : σ ≤ τ12 := le_inf hσ₁ hσ₂
    have hτ12face1 : τ12.IsFaceOf τ₁ := Φ.inf_isFaceOf_left hτ₁ hτ₂
    have hτ12face2 : τ12.IsFaceOf τ₂ := Φ.inf_isFaceOf_right hτ₁ hτ₂
    have hτ12sim := B.isSimplicial c τ12 hτ12mem
    have hτ12sal := (Φ.isToricCone hτ12mem).salient
    choose gen12 hgen12 using fun i : ToricRay τ12 => exists_mem_toricRay_ne_zero i
    have hindep12 := linearIndependent_rayGen_of_isSimplicial hτ12sim hτ12sal hgen12
    set γ1' : PointedCone ℝ ((K.rays c → ℝ) × ℝ) := γ₁ ⊓ τ12 with hγ1'def
    set γ2' : PointedCone ℝ ((K.rays c → ℝ) × ℝ) := γ₂ ⊓ τ12 with hγ2'def
    have hγ1'face12 : γ1'.IsFaceOf τ12 := by
      refine ⟨inf_le_right, ?_⟩
      intro x y a hx hy ha h
      exact ⟨hγ₁.mem_of_smul_add_mem (hτ12face1.le hx) (hτ12face1.le hy) ha h.1, hx⟩
    have hγ2'face12 : γ2'.IsFaceOf τ12 := by
      refine ⟨inf_le_right, ?_⟩
      intro x y a hx hy ha h
      exact ⟨hγ₂.mem_of_smul_add_mem (hτ12face2.le hx) (hτ12face2.le hy) ha h.1, hx⟩
    have hγ12eq : γ1' ⊓ γ2' = γ₁ ⊓ γ₂ := by
      have hle12 : γ₁ ⊓ γ₂ ≤ τ12 :=
        le_inf (le_trans inf_le_left hγ₁.le) (le_trans inf_le_right hγ₂.le)
      apply le_antisymm
      · exact le_inf (le_trans inf_le_left inf_le_left) (le_trans inf_le_right inf_le_left)
      · exact le_inf (le_inf inf_le_left hle12) (le_inf inf_le_right hle12)
    have hγ12faceγ1 : (γ₁ ⊓ γ₂).IsFaceOf γ₁ := by
      have h1 : (γ1' ⊓ γ2').IsFaceOf γ₁ :=
        isFaceOf_trans (PointedCone.IsFaceOf.inf_of_le hγ2'face12 hγ1'face12.le)
          (PointedCone.IsFaceOf.inf_of_le hτ12face1 hγ₁.le)
      exact Eq.mpr (congrArg (fun X => X.IsFaceOf γ₁) hγ12eq.symm) h1
    have hple1 : hpcone ≤ τ₁ :=
      pointedHull_le_of_subset (Set.singleton_subset_iff.mpr (hσ₁ hp_mem))
    have hple2 : hpcone ≤ τ₂ :=
      pointedHull_le_of_subset (Set.singleton_subset_iff.mpr (hσ₂ hp_mem))
    have hp12 : p ∈ τ12 := hσ12 hp_mem
    choose genτ₁ hgenτ₁ using fun i : ToricRay τ₁ => exists_mem_toricRay_ne_zero i
    choose genτ₂ hgenτ₂ using fun i : ToricRay τ₂ => exists_mem_toricRay_ne_zero i
    have hEq : (γ₁ ⊔ hpcone) ⊓ (γ₂ ⊔ hpcone) = (γ₁ ⊓ γ₂) ⊔ hpcone := by
      apply le_antisymm
      · intro x hx
        obtain ⟨hx1, hx2⟩ := hx
        have hxτ12 : x ∈ τ12 :=
          ⟨(sup_le hγ₁.le hple1) hx1, (sup_le hγ₂.le hple2) hx2⟩
        obtain ⟨u1, hu1, t1, ht1, hx1eq⟩ : ∃ u ∈ γ₁, ∃ t : ℝ, 0 ≤ t ∧ u + t • p = x := by
          obtain ⟨u, hu, z, hz, hux⟩ := Submodule.mem_sup.1 hx1
          obtain ⟨t, ht0, htz⟩ := PointedCone.mem_hull_singleton.1 hz
          exact ⟨u, hu, t, ht0, by rw [htz]; exact hux⟩
        obtain ⟨u2, hu2, t2, ht2, hx2eq⟩ : ∃ u ∈ γ₂, ∃ t : ℝ, 0 ≤ t ∧ u + t • p = x := by
          obtain ⟨u, hu, z, hz, hux⟩ := Submodule.mem_sup.1 hx2
          obtain ⟨t, ht0, htz⟩ := PointedCone.mem_hull_singleton.1 hz
          exact ⟨u, hu, t, ht0, by rw [htz]; exact hux⟩
        have hscale : ∀ (τi : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (_ : τi ∈ Φ.cones)
            [Fintype (ToricRay τi)], τ12 ≤ τi → τ12.IsFaceOf τi →
            ∀ {gen12 : ToricRay τ12 → ((K.rays c → ℝ) × ℝ)}
              (hgen12 : ∀ j, gen12 j ∈ j.toPointedCone ∧ gen12 j ≠ 0)
              {geni : ToricRay τi → ((K.rays c → ℝ) × ℝ)}
              (hgeni : ∀ j, geni j ∈ j.toPointedCone ∧ geni j ≠ 0),
            ∃ (corr : ToricRay τ12 → ToricRay τi) (ccorr : ToricRay τ12 → ℝ),
              (∀ ρ', 0 < ccorr ρ' ∧ gen12 ρ' = ccorr ρ' • geni (corr ρ')) ∧
              ∀ (y : (K.rays c → ℝ) × ℝ) (_ : y ∈ τ12) (ρ : ToricRay τ12)
              (ξ12 : ToricRay τ12 → ℝ) (ξi : ToricRay τi → ℝ),
              (∑ j, ξ12 j • gen12 j = y) → (∑ j, ξi j • geni j = y) →
              ξi (corr ρ) = ccorr ρ * ξ12 ρ := by
          intro τi hτi _ hτ12i hτ12face gen12 hgen12 geni hgeni
          have hτisim := B.isSimplicial c τi hτi
          have hτisal := (Φ.isToricCone hτi).salient
          have hindepi := linearIndependent_rayGen_of_isSimplicial hτisim hτisal hgeni
          have hindep12i := linearIndependent_rayGen_of_isSimplicial hτ12sim hτ12sal hgen12
          have hex : ∀ ρ' : ToricRay τ12, ∃ (ρi' : ToricRay τi) (cc' : ℝ),
              0 < cc' ∧ gen12 ρ' = cc' • geni ρi' := by
            intro ρ'
            obtain ⟨ξi', -, hξi'0, hξi'sum⟩ := exists_coords_of_mem_hull_image Set.univ
              (show gen12 ρ' ∈ PointedCone.hull ℝ (geni '' Set.univ) from by
                rw [Set.image_univ, ← hull_range_rayGen_of_isSimplicial hτisim hτisal hgeni]
                exact hτ12i (ρ'.val.isFaceOf.le ((hgen12 ρ').1)))
            have hFeq : PointedCone.hull ℝ {gen12 ρ'} = faceOfRays τ12 {ρ'} := by
              rw [faceOfRays_eq_hull_image hτ12sal hgen12, Set.image_singleton]
            have hFface : (PointedCone.hull ℝ {gen12 ρ'}).IsFaceOf τi := by
              rw [hFeq]
              exact isFaceOf_trans (faceOfRays_isFaceOf hτ12sim hτ12sal {ρ'}) hτ12face
            have hFeq2 : PointedCone.hull ℝ {gen12 ρ'} =
                PointedCone.hull ℝ (geni '' {ρi | geni ρi ∈
                  PointedCone.hull ℝ {gen12 ρ'}}) :=
              PointedCone.Face.eq_hull_image ⟨_, hFface⟩
                (hull_range_rayGen_of_isSimplicial hτisim hτisal hgeni)
            obtain ⟨ρi', hρi'⟩ : ∃ ρi', ξi' ρi' ≠ 0 := by
              by_contra hcon
              push_neg at hcon
              have hz : gen12 ρ' = 0 := by
                rw [← hξi'sum]
                exact Finset.sum_eq_zero (fun j _ => by rw [hcon j]; simp)
              exact (hgen12 ρ').2 hz
            have hsupp : ∀ ρi'' : ToricRay τi, ρi'' ≠ ρi' → ξi' ρi'' = 0 := by
              intro ρi'' hne
              by_contra hne0
              have hmemF : geni ρi'' ∈ PointedCone.hull ℝ {gen12 ρ'} := by
                by_contra hnotF
                exact hne0 (coord_eq_zero_of_mem_hull_image hindepi
                  {ρi | geni ρi ∈ PointedCone.hull ℝ {gen12 ρ'}}
                  ((le_of_eq hFeq2) (PointedCone.subset_hull (Set.mem_singleton _)))
                  hξi'sum ρi'' hnotF)
              obtain ⟨a, ha0, haeq⟩ := PointedCone.mem_hull_singleton.1 hmemF
              have hane : a ≠ 0 := fun ha =>
                (hgeni ρi'').2 (by rw [← haeq, ha]; simp)
              have hray : gen12 ρ' = a⁻¹ • geni ρi'' := by
                rw [← haeq]
                simp [smul_smul, inv_mul_cancel₀ hane]
              have hsum1 : ∑ j, ξi' j • geni j =
                  ∑ j, (Function.update (0 : ToricRay τi → ℝ) ρi'' a⁻¹) j • geni j := by
                rw [hξi'sum, hray]
                rw [Finset.sum_eq_single ρi'']
                · simp
                · intro j _ hj
                  simp [Function.update_of_ne hj]
                · intro hmem
                  exact absurd (Finset.mem_univ ρi'') hmem
              have hξeq : ξi' = Function.update (0 : ToricRay τi → ℝ) ρi'' a⁻¹ :=
                coords_eq_of_linearIndependent hindepi hsum1
              have h1 : ξi' ρi' = 0 := by
                rw [hξeq, Function.update_of_ne (Ne.symm hne)]
                exact Pi.zero_apply ρi'
              exact hρi' h1
            refine ⟨ρi', ξi' ρi', lt_of_le_of_ne (hξi'0 ρi') (Ne.symm hρi'), ?_⟩
            calc gen12 ρ' = ∑ j, ξi' j • geni j := hξi'sum.symm
              _ = ξi' ρi' • geni ρi' := by
                  rw [Finset.sum_eq_single ρi']
                  · intro j _ hj
                    rw [hsupp j hj]
                    simp
                  · intro hmem
                    exact absurd (Finset.mem_univ ρi') hmem
          choose corr ccorr hcpos hceq using hex
          have hcorr_inj : ∀ ρ' ρ'' : ToricRay τ12, corr ρ' = corr ρ'' → ρ' = ρ'' := by
            intro ρ' ρ'' hcorr
            by_contra hne
            have hrel : ccorr ρ'' • gen12 ρ' - ccorr ρ' • gen12 ρ'' = 0 := by
              rw [hceq ρ', hceq ρ'', hcorr]
              simp [smul_smul, mul_comm]
            have hsum0 : ∑ j, (Function.update (Function.update (0 : ToricRay τ12 → ℝ) ρ' (ccorr ρ'')) ρ''
                (-(ccorr ρ'))) j • gen12 j = 0 := by
              calc ∑ j, (Function.update (Function.update (0 : ToricRay τ12 → ℝ) ρ' (ccorr ρ'')) ρ''
                    (-(ccorr ρ'))) j • gen12 j
                  = ∑ j ∈ ({ρ', ρ''} : Finset (ToricRay τ12)),
                      (Function.update (Function.update (0 : ToricRay τ12 → ℝ) ρ' (ccorr ρ'')) ρ''
                        (-(ccorr ρ'))) j • gen12 j := by
                    refine (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)).symm
                    have hj1 : j ≠ ρ' := fun h => hj (h ▸ Finset.mem_insert_self _ _)
                    have hj2 : j ≠ ρ'' := fun h => hj (h ▸ Finset.mem_insert_of_mem
                      (Finset.mem_singleton_self _))
                    simp [Function.update_of_ne hj2, Function.update_of_ne hj1]
                _ = ccorr ρ'' • gen12 ρ' - ccorr ρ' • gen12 ρ'' := by
                    rw [Finset.sum_pair hne]
                    simp [Function.update_self, Function.update_of_ne hne, sub_eq_add_neg,
                      neg_smul]
                _ = 0 := hrel
            have hcoeff := (Fintype.linearIndependent_iff.1 hindep12i)
              (Function.update (Function.update (0 : ToricRay τ12 → ℝ) ρ' (ccorr ρ'')) ρ''
                (-(ccorr ρ'))) hsum0 ρ'
            simp only [Function.update_self, Function.update_of_ne hne] at hcoeff
            exact (hcpos ρ'').ne' hcoeff
          refine ⟨corr, ccorr, fun ρ' => ⟨hcpos ρ', hceq ρ'⟩, ?_⟩
          intro y hy ρ ξ12 ξi hξ12sum hξisum
          have hsum_eq : ∑ j, ξi j • geni j =
              ∑ j, (∑ ρ' ∈ Finset.univ.filter (fun ρ' => corr ρ' = j),
                ξ12 ρ' * ccorr ρ') • geni j := by
            rw [hξisum, ← hξ12sum,
              ← Finset.sum_fiberwise_of_maps_to (fun ρ' _ => Finset.mem_univ (corr ρ'))]
            refine Finset.sum_congr rfl (fun ρi' _ => ?_)
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl (fun ρ' hρ' => ?_)
            have hcorrρ' : corr ρ' = ρi' := (Finset.mem_filter.1 hρ').2
            rw [hceq ρ', hcorrρ', smul_smul]
          have hξiη : ξi = fun ρi' => ∑ ρ' ∈ Finset.univ.filter (fun ρ' => corr ρ' = ρi'),
              ξ12 ρ' * ccorr ρ' :=
            coords_eq_of_linearIndependent hindepi hsum_eq
          rw [hξiη]
          have hfilter : Finset.univ.filter (fun ρ' => corr ρ' = corr ρ) = {ρ} := by
            ext ρ'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => hcorr_inj ρ' ρ h, fun h => by rw [h]⟩
          show (∑ ρ' ∈ Finset.univ.filter (fun ρ' => corr ρ' = corr ρ),
              ξ12 ρ' * ccorr ρ') = ccorr ρ * ξ12 ρ
          rw [hfilter]
          simp [mul_comm]
        obtain ⟨ξ12x, -, hξ12x0, hξ12xsum⟩ := exists_coords_of_mem_hull_image Set.univ
          (show x ∈ PointedCone.hull ℝ (gen12 '' Set.univ) from by
            rw [Set.image_univ, ← hull_range_rayGen_of_isSimplicial hτ12sim hτ12sal hgen12]
            exact hxτ12)
        obtain ⟨ξ12p, -, hξ12p0, hξ12psum⟩ := exists_coords_of_mem_hull_image Set.univ
          (show p ∈ PointedCone.hull ℝ (gen12 '' Set.univ) from by
            rw [Set.image_univ, ← hull_range_rayGen_of_isSimplicial hτ12sim hτ12sal hgen12]
            exact hp12)
        obtain ⟨ξ1x, ξ1u1, ξ1p, hξ1x0, hξ1u10, hξ1p0, hξ1xsum, hξ1u1sum, hξ1psum, hξ1eq⟩ :=
          hcoord_add τ₁ hτ₁ hσ₁ hgenτ₁ x u1 t1 ((sup_le hγ₁.le hple1) hx1) (hγ₁.le hu1) hx1eq.symm
        obtain ⟨ξ2x, ξ2u2, ξ2p, hξ2x0, hξ2u20, hξ2p0, hξ2xsum, hξ2u2sum, hξ2psum, hξ2eq⟩ :=
          hcoord_add τ₂ hτ₂ hσ₂ hgenτ₂ x u2 t2 ((sup_le hγ₂.le hple2) hx2) (hγ₂.le hu2) hx2eq.symm
        obtain ⟨ρ1, hρ1σ, hρ1γ1'⟩ : ∃ ρ : ToricRay τ12,
            gen12 ρ ∈ σ ∧ gen12 ρ ∉ γ1' := by
          by_contra hcon
          push_neg at hcon
          apply hσγ₁
          have hσeq : σ = PointedCone.hull ℝ (gen12 '' {ρ | gen12 ρ ∈ σ}) :=
            PointedCone.Face.eq_hull_image ⟨σ, hτface τ12 hτ12mem hσ12⟩
              (hull_range_rayGen_of_isSimplicial hτ12sim hτ12sal hgen12)
          have h1 : σ ≤ γ1' := by
            rw [hσeq]
            exact pointedHull_le_of_subset (fun y hy => by
              obtain ⟨ρ, hρ, rfl⟩ := hy
              exact hcon ρ hρ)
          exact h1.trans inf_le_left
        obtain ⟨ρ2, hρ2σ, hρ2γ2'⟩ : ∃ ρ : ToricRay τ12,
            gen12 ρ ∈ σ ∧ gen12 ρ ∉ γ2' := by
          by_contra hcon
          push_neg at hcon
          apply hσγ₂
          have hσeq : σ = PointedCone.hull ℝ (gen12 '' {ρ | gen12 ρ ∈ σ}) :=
            PointedCone.Face.eq_hull_image ⟨σ, hτface τ12 hτ12mem hσ12⟩
              (hull_range_rayGen_of_isSimplicial hτ12sim hτ12sal hgen12)
          have h1 : σ ≤ γ2' := by
            rw [hσeq]
            exact pointedHull_le_of_subset (fun y hy => by
              obtain ⟨ρ, hρ, rfl⟩ := hy
              exact hcon ρ hρ)
          exact h1.trans inf_le_left
        obtain ⟨corr1, ccorr1, hcorr1, hscale1⟩ :=
          hscale τ₁ hτ₁ inf_le_left hτ12face1 hgen12 hgenτ₁
        obtain ⟨corr2, ccorr2, hcorr2, hscale2⟩ :=
          hscale τ₂ hτ₂ inf_le_right hτ12face2 hgen12 hgenτ₂
        have hγ1eqτ1 : γ₁ = PointedCone.hull ℝ (genτ₁ '' {ρ | genτ₁ ρ ∈ γ₁}) :=
          PointedCone.Face.eq_hull_image ⟨γ₁, hγ₁⟩
            (hull_range_rayGen_of_isSimplicial (B.isSimplicial c τ₁ hτ₁)
              (Φ.isToricCone hτ₁).salient hgenτ₁)
        have hγ2eqτ2 : γ₂ = PointedCone.hull ℝ (genτ₂ '' {ρ | genτ₂ ρ ∈ γ₂}) :=
          PointedCone.Face.eq_hull_image ⟨γ₂, hγ₂⟩
            (hull_range_rayGen_of_isSimplicial (B.isSimplicial c τ₂ hτ₂)
              (Φ.isToricCone hτ₂).salient hgenτ₂)
        have hξ12p1 : 0 < ξ12p ρ1 :=
          (hcoords_p τ12 hτ12mem hσ12 hgen12 ξ12p hξ12p0 hξ12psum ρ1).2 hρ1σ
        have hξ12p2 : 0 < ξ12p ρ2 :=
          (hcoords_p τ12 hτ12mem hσ12 hgen12 ξ12p hξ12p0 hξ12psum ρ2).2 hρ2σ
        have ht12 : t1 = t2 := by
          have hρ1τ1 : genτ₁ (corr1 ρ1) ∉ γ₁ := by
            intro hmem
            apply hρ1γ1'
            constructor
            · rw [(hcorr1 ρ1).2]
              exact γ₁.smul_mem (hcorr1 ρ1).1.le hmem
            · exact ρ1.val.isFaceOf.le ((hgen12 ρ1).1)
          have hξ1u1ρ1 : ξ1u1 (corr1 ρ1) = 0 :=
            coord_eq_zero_of_mem_hull_image
              (linearIndependent_rayGen_of_isSimplicial (B.isSimplicial c τ₁ hτ₁)
                (Φ.isToricCone hτ₁).salient hgenτ₁) {ρ | genτ₁ ρ ∈ γ₁}
              ((le_of_eq hγ1eqτ1) hu1) hξ1u1sum (corr1 ρ1) hρ1τ1
          have heq1 : ξ12x ρ1 = t1 * ξ12p ρ1 := by
            have h1 := hξ1eq (corr1 ρ1)
            rw [hξ1u1ρ1, hscale1 x hxτ12 ρ1 ξ12x ξ1x hξ12xsum hξ1xsum,
              hscale1 p hp12 ρ1 ξ12p ξ1p hξ12psum hξ1psum] at h1
            have hc1 := (hcorr1 ρ1).1.ne'
            have : ccorr1 ρ1 * ξ12x ρ1 = ccorr1 ρ1 * (t1 * ξ12p ρ1) := by
              linarith [h1]
            exact mul_left_cancel₀ hc1 this
          have hρ2τ2 : genτ₂ (corr2 ρ2) ∉ γ₂ := by
            intro hmem
            apply hρ2γ2'
            constructor
            · rw [(hcorr2 ρ2).2]
              exact γ₂.smul_mem (hcorr2 ρ2).1.le hmem
            · exact ρ2.val.isFaceOf.le ((hgen12 ρ2).1)
          have hξ2u2ρ2 : ξ2u2 (corr2 ρ2) = 0 :=
            coord_eq_zero_of_mem_hull_image
              (linearIndependent_rayGen_of_isSimplicial (B.isSimplicial c τ₂ hτ₂)
                (Φ.isToricCone hτ₂).salient hgenτ₂) {ρ | genτ₂ ρ ∈ γ₂}
              ((le_of_eq hγ2eqτ2) hu2) hξ2u2sum (corr2 ρ2) hρ2τ2
          have heq2 : ξ12x ρ2 = t2 * ξ12p ρ2 := by
            have h2 := hξ2eq (corr2 ρ2)
            rw [hξ2u2ρ2, hscale2 x hxτ12 ρ2 ξ12x ξ2x hξ12xsum hξ2xsum,
              hscale2 p hp12 ρ2 ξ12p ξ2p hξ12psum hξ2psum] at h2
            have hc2 := (hcorr2 ρ2).1.ne'
            have : ccorr2 ρ2 * ξ12x ρ2 = ccorr2 ρ2 * (t2 * ξ12p ρ2) := by
              linarith [h2]
            exact mul_left_cancel₀ hc2 this
          have hle12 : t2 ≤ t1 := by
            have h1 := hξ2eq (corr2 ρ1)
            rw [hscale2 x hxτ12 ρ1 ξ12x ξ2x hξ12xsum hξ2xsum,
              hscale2 p hp12 ρ1 ξ12p ξ2p hξ12psum hξ2psum] at h1
            have hnn : 0 ≤ ξ2u2 (corr2 ρ1) := hξ2u20 _
            have hge : t2 * ξ12p ρ1 ≤ ξ12x ρ1 := by
              have hc2 := (hcorr2 ρ1).1
              have hcc : ccorr2 ρ1 * (t2 * ξ12p ρ1) ≤ ccorr2 ρ1 * ξ12x ρ1 := by
                linarith [h1, hnn]
              nlinarith [hcc, hc2]
            rw [heq1] at hge
            nlinarith [hge, hξ12p1]
          have hle21 : t1 ≤ t2 := by
            have h2 := hξ1eq (corr1 ρ2)
            rw [hscale1 x hxτ12 ρ2 ξ12x ξ1x hξ12xsum hξ1xsum,
              hscale1 p hp12 ρ2 ξ12p ξ1p hξ12psum hξ1psum] at h2
            have hnn : 0 ≤ ξ1u1 (corr1 ρ2) := hξ1u10 _
            have hge : t1 * ξ12p ρ2 ≤ ξ12x ρ2 := by
              have hc1 := (hcorr1 ρ2).1
              have hcc : ccorr1 ρ2 * (t1 * ξ12p ρ2) ≤ ccorr1 ρ2 * ξ12x ρ2 := by
                linarith [h2, hnn]
              nlinarith [hcc, hc1]
            rw [heq2] at hge
            nlinarith [hge, hξ12p2]
          exact le_antisymm hle21 hle12
        have hu12 : u1 = u2 := by
          have h := hx1eq.trans hx2eq.symm
          rw [ht12] at h
          exact add_right_cancel h
        have hu12mem : u1 ∈ γ₁ ⊓ γ₂ :=
          ⟨hu1, Eq.mpr (congrArg (fun X => X ∈ γ₂) hu12) hu2⟩
        rw [← hx1eq]
        exact add_mem ((SetLike.le_def.1 le_sup_left) hu12mem)
          ((SetLike.le_def.1 le_sup_right)
            (hpcone.smul_mem ht1 (PointedCone.subset_hull (Set.mem_singleton p))))
      · exact le_inf (sup_le_sup inf_le_left le_rfl) (sup_le_sup inf_le_right le_rfl)
    rw [hEq]
    obtain ⟨fam, hfam_indep, hfam_none, hfam_some, hfam_eq⟩ := hfam τ₁ hτ₁ hσ₁ γ₁ hγ₁ hσγ₁ hgenτ₁
    have hγ12eq2 : (γ₁ ⊓ γ₂) ⊔ hpcone =
        PointedCone.hull ℝ (fam '' ({k | fam k ∈ γ₁ ⊓ γ₂} ∪ {none})) := by
      apply le_antisymm
      · apply sup_le
        · have hγ12eqτ1 : γ₁ ⊓ γ₂ =
              PointedCone.hull ℝ (genτ₁ '' {ρ | genτ₁ ρ ∈ γ₁ ⊓ γ₂}) :=
            PointedCone.Face.eq_hull_image
              ⟨γ₁ ⊓ γ₂, isFaceOf_trans hγ12faceγ1 hγ₁⟩
              (hull_range_rayGen_of_isSimplicial (B.isSimplicial c τ₁ hτ₁)
                (Φ.isToricCone hτ₁).salient hgenτ₁)
          refine (le_of_eq hγ12eqτ1).trans (pointedHull_le_of_subset (fun y hy => ?_))
          obtain ⟨ρ, hρ, rfl⟩ := hy
          have hρ1 : genτ₁ ρ ∈ γ₁ := (SetLike.le_def.1 inf_le_left) hρ
          exact PointedCone.subset_hull
            ⟨some ⟨ρ, hρ1⟩, Or.inl (by
              show fam (some ⟨ρ, hρ1⟩) ∈ γ₁ ⊓ γ₂
              rw [hfam_some ⟨ρ, hρ1⟩]
              exact hρ),
              hfam_some ⟨ρ, hρ1⟩⟩
        · exact pointedHull_le_of_subset (Set.singleton_subset_iff.mpr
            (PointedCone.subset_hull ⟨none, Or.inr (Set.mem_singleton none), by
              rw [hfam_none]⟩))
      · refine pointedHull_le_of_subset (Set.image_subset_iff.mpr (fun k hk => ?_))
        rcases hk with hkγ | hk
        · exact (le_sup_left : (γ₁ ⊓ γ₂) ≤ (γ₁ ⊓ γ₂) ⊔ hpcone) hkγ
        · subst hk
          exact (le_sup_right : hpcone ≤ (γ₁ ⊓ γ₂) ⊔ hpcone)
            (by rw [hfam_none]; exact PointedCone.subset_hull (Set.mem_singleton p))
    exact Eq.mpr (congrArg (fun X => X.IsFaceOf (γ₁ ⊔ hpcone)) hγ12eq2)
      (PointedCone.isFaceOf_hull_image hfam_indep hfam_eq _)
  set D : Set (PointedCone ℝ ((K.rays c → ℝ) × ℝ)) :=
    {C | C ∈ Φ.cones ∧ ¬ σ ≤ C} ∪
      {C | ∃ τ ∈ Φ.cones, σ ≤ τ ∧ ∃ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
        γ.IsFaceOf τ ∧ ¬ σ ≤ γ ∧ C = γ ⊔ hpcone} with hDdef
  have hDfin : D.Finite := by
    apply Set.Finite.union
    · exact Φ.finite_cones.subset (fun C hC => hC.1)
    · apply Set.Finite.subset _ (s := (fun γ => γ ⊔ hpcone) ''
        (⋃ τ ∈ Φ.cones, {γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) | γ.IsFaceOf τ}))
      · rintro C ⟨τ, hτ, -, γ, hγ, -, rfl⟩
        exact ⟨γ, Set.mem_biUnion hτ hγ, rfl⟩
      · apply Set.Finite.image
        apply Φ.finite_cones.biUnion
        intro τ hτ
        have hfin : Finite τ.Face := PointedCone.FG.finite_face (Φ.isToricCone hτ).fg
        have heq : {γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) | γ.IsFaceOf τ} =
            Set.range (fun F : τ.Face => F.toPointedCone) := by
          ext γ
          exact ⟨fun h => ⟨⟨γ, h⟩, rfl⟩, fun ⟨F, hF⟩ => hF ▸ F.isFaceOf⟩
        rw [heq]
        exact Set.finite_range _
  have hDtoric : ∀ ⦃C : PointedCone ℝ ((K.rays c → ℝ) × ℝ)⦄, C ∈ D →
      TauCeti.Toric.IsToricCone (K.heightLattice c) C := by
    rintro C (⟨hC, -⟩ | ⟨τ, hτ, hστ, γ, hγ, -, rfl⟩)
    · exact Φ.isToricCone hC
    · obtain ⟨nhat, k, hk0, hnhat⟩ := hrat
      have hhp_eq : hpcone = PointedCone.hull ℝ {(K.heightLattice c) nhat} := by
        apply le_antisymm
        · apply pointedHull_le_of_subset
          intro x hx
          simp only [hhpdef, Set.mem_singleton_iff] at hx
          subst hx
          exact PointedCone.mem_hull_singleton.mpr ⟨(k : ℝ)⁻¹, by positivity, by
            rw [hnhat, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hk0 : (k : ℝ) ≠ 0),
              one_smul]⟩
        · apply pointedHull_le_of_subset
          intro x hx
          simp only [Set.mem_singleton_iff] at hx
          subst hx
          exact PointedCone.mem_hull_singleton.mpr ⟨(k : ℝ), by positivity, hnhat.symm⟩
      have htor_p : TauCeti.Toric.IsToricCone (K.heightLattice c) hpcone :=
        hhp_eq.symm ▸ TauCeti.Toric.isToricCone_hull_singleton _ _
      have hle : γ ⊔ hpcone ≤ τ := sup_le hγ.le
        (pointedHull_le_of_subset (Set.singleton_subset_iff.mpr (hστ hp_mem)))
      refine ⟨((Φ.isToricCone hτ).of_isFaceOf hγ).rational.sup htor_p.rational, ?_⟩
      intro x hx hx0 hnx
      exact (Φ.isToricCone hτ).salient x (hle hx) hx0 (hle hnx)
  have hDinf : ∀ ⦃C₁ C₂ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)⦄, C₁ ∈ D → C₂ ∈ D →
      (C₁ ⊓ C₂).IsFaceOf C₁ := by
    intro C₁ C₂ hC₁ hC₂
    have hC₁' : C₁ ∈ ({C | C ∈ Φ.cones ∧ ¬ σ ≤ C} ∪
        {C | ∃ τ ∈ Φ.cones, σ ≤ τ ∧ ∃ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
          γ.IsFaceOf τ ∧ ¬ σ ≤ γ ∧ C = γ ⊔ hpcone}) := hC₁
    have hC₂' : C₂ ∈ ({C | C ∈ Φ.cones ∧ ¬ σ ≤ C} ∪
        {C | ∃ τ ∈ Φ.cones, σ ≤ τ ∧ ∃ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
          γ.IsFaceOf τ ∧ ¬ σ ≤ γ ∧ C = γ ⊔ hpcone}) := hC₂
    rcases hC₁' with ⟨hC₁, hσC₁⟩ | ⟨τ₁, hτ₁, hσ₁, γ₁, hγ₁, hσγ₁, rfl⟩ <;>
      rcases hC₂' with ⟨hC₂, hσC₂⟩ | ⟨τ₂, hτ₂, hσ₂, γ₂, hγ₂, hσγ₂, rfl⟩
    · exact Φ.inf_isFaceOf_left hC₁ hC₂
    · have hCτface : (C₁ ⊓ τ₂).IsFaceOf τ₂ := by
        rw [inf_comm]
        exact Φ.inf_isFaceOf_left hτ₂ hC₁
      rw [hmix_eq C₁ hC₁ hσC₁ τ₂ hτ₂ hσ₂ γ₂ hγ₂ hσγ₂]
      exact isFaceOf_trans (PointedCone.IsFaceOf.inf_of_le hγ₂ hCτface.le)
        (Φ.inf_isFaceOf_left hC₁ hτ₂)
    · have hCτface : (C₂ ⊓ τ₁).IsFaceOf τ₁ := by
        rw [inf_comm]
        exact Φ.inf_isFaceOf_left hτ₁ hC₂
      rw [inf_comm, hmix_eq C₂ hC₂ hσC₂ τ₁ hτ₁ hσ₁ γ₁ hγ₁ hσγ₁, inf_comm]
      exact isFaceOf_trans (PointedCone.IsFaceOf.inf_of_le hCτface hγ₁.le)
        (hγface_join τ₁ hτ₁ hσ₁ γ₁ hγ₁ hσγ₁)
    · exact hinf_join τ₁ hτ₁ hσ₁ γ₁ hγ₁ hσγ₁ τ₂ hτ₂ hσ₂ γ₂ hγ₂ hσγ₂
  set Φ' := TauCeti.Toric.Fan.ofCones Φ.lattice D hDfin hDtoric hDinf with hΦ'def
  have hΦ'cones : Φ'.cones = D := by
    ext C
    constructor
    · intro hC
      obtain ⟨C0, hC0, hCface⟩ := (TauCeti.Toric.Fan.mem_ofCones_cones Φ.lattice D hDfin hDtoric hDinf).1 hC
      rcases hC0 with ⟨hC0, hσC0⟩ | ⟨τ, hτ, hστ, γ, hγ, hσγ, rfl⟩
      · exact Or.inl ⟨Φ.mem_of_isFaceOf hC0 hCface, fun hle => hσC0 (hle.trans hCface.le)⟩
      · obtain ⟨hFγ, hF⟩ := hclass τ hτ hστ γ hγ hσγ C hCface
        rcases hF with hF | hF
        · exact Or.inl ⟨Φ.mem_of_isFaceOf hτ (hF.symm ▸ isFaceOf_trans hFγ hγ),
            fun hle => hσγ (hle.trans ((le_of_eq hF).trans inf_le_right))⟩
        · exact Or.inr ⟨τ, hτ, hστ, C ⊓ γ, isFaceOf_trans hFγ hγ,
            fun hle => hσγ (hle.trans inf_le_right), hF⟩
    · intro hC
      exact (TauCeti.Toric.Fan.mem_ofCones_cones Φ.lattice D hDfin hDtoric hDinf).2 ⟨C, hC, PointedCone.IsFaceOf.refl C⟩
  refine ⟨Φ', ?_, ?_⟩
  · rw [isFanRationalStarSubdivision_iff]
    refine ⟨hσ_mem, hp_mem, hp_notin, hrat, fun h => (hp0 h).elim, fun _ => ?_⟩
    rw [hΦ'cones]
  · intro C hCΦ' hCσ
    rw [hΦ'cones] at hCΦ'
    rcases hCΦ' with ⟨hCΦ, hσC⟩ | ⟨τ, hτ, hστ, γ, hγ, hσγ, rfl⟩
    · have hCface : C.IsFaceOf σ := by
        have h := Φ.inf_isFaceOf_left hσ_mem hCΦ
        rwa [inf_eq_right.mpr hCσ] at h
      refine ⟨{j | gen j ∈ C}, ?_, Or.inl
        (circuit_face_eq_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
          hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hCface hgen)⟩
      intro hS
      apply hσC
      have heq : C = σ := by
        rw [circuit_face_eq_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem
          hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hCface hgen, hS,
          faceOfRays_univ hσ_simp hsal]
      exact heq.ge
    · have hγσ : γ ≤ σ := le_trans le_sup_left hCσ
      have hγΦ : γ ∈ Φ.cones := Φ.mem_of_isFaceOf hτ hγ
      have hγface : γ.IsFaceOf σ := by
        have h := Φ.inf_isFaceOf_left hσ_mem hγΦ
        rwa [inf_eq_right.mpr hγσ] at h
      refine ⟨{j | gen j ∈ γ}, ?_, Or.inr ?_⟩
      · intro hS
        apply hσγ
        have heq : γ = σ := by
          rw [circuit_face_eq_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem
            hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hγface hgen, hS,
            faceOfRays_univ hσ_simp hsal]
        exact heq.ge
      · congr 1
        exact circuit_face_eq_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem
          hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hγface hgen

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_p_notin_span_faceOfRays (p : (K.rays c → ℝ) × ℝ) (b : ToricRay σ → ℝ)
    (hb : ∀ j, 0 < b j)
    (hp : p = ∑ j, b j • ((K.cellLattice c) (v j), w j))
    (j : ToricRay σ) (S : Set (ToricRay σ)) (hjS : j ∉ S) :
    p ∉ Submodule.span ℝ (faceOfRays σ S : Set ((K.rays c → ℝ) × ℝ)) := by
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  classical
  obtain ⟨α, hαpos, hα⟩ := circuit_rayGen_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
    hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hgen
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
    hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  have hpσrep : p = ∑ j, (b j * α j) • gen j := by
    rw [hp]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hα j, smul_smul]
  intro hpS
  have hspaneq : Submodule.span ℝ (faceOfRays σ S : Set ((K.rays c → ℝ) × ℝ)) =
      Submodule.span ℝ (gen '' S) := by
    have hcoe : (faceOfRays σ S : Set ((K.rays c → ℝ) × ℝ)) =
        ((PointedCone.hull ℝ (gen '' S)) : Set ((K.rays c → ℝ) × ℝ)) := by
      rw [faceOfRays_eq_hull_image hsal hgen S]
    rw [hcoe]
    apply le_antisymm
    · rw [Submodule.span_le]
      intro y hy
      exact PointedCone.hull_le_span ℝ _ hy
    · exact Submodule.span_mono PointedCone.subset_hull
  obtain ⟨c0, hc0⟩ := exists_coeffs_of_mem_span_range
    (fun ρ : {i // i ∈ S} => gen ρ.1) (by
      have hrange : Set.range (fun ρ : {i // i ∈ S} => gen ρ.1) = gen '' S := by
        ext y
        constructor
        · rintro ⟨ρ, rfl⟩
          exact ⟨ρ.1, ρ.2, rfl⟩
        · rintro ⟨ρ, hρ, rfl⟩
          exact ⟨⟨ρ, hρ⟩, rfl⟩
      rw [hrange, ← hspaneq]
      exact hpS)
  have hc'sum : ∑ i, (if h : i ∈ S then c0 ⟨i, h⟩ else 0) • gen i = p := by
    calc ∑ i, (if h : i ∈ S then c0 ⟨i, h⟩ else 0) • gen i
        = ∑ i ∈ Finset.univ.filter (· ∈ S),
            (if h : i ∈ S then c0 ⟨i, h⟩ else 0) • gen i :=
          (Finset.sum_filter_of_ne (fun i _ hi => by
            by_contra hc
            exact hi (by simp only [dif_neg hc, zero_smul]))).symm
      _ = ∑ i : {i // i ∈ S}, c0 i • gen i.1 := by
          apply Finset.sum_bij
            (fun i hi => (⟨i, (Finset.mem_filter.1 hi).2⟩ : {i // i ∈ S}))
          · intro i _
            exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h
            exact Subtype.ext (congrArg (fun ω : ToricRay σ => ω.1)
              (congrArg (fun x : {i // i ∈ S} => x.1) h))
          · intro i _
            exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Subtype.ext rfl⟩
          · intro i hi
            simp only [dif_pos (Finset.mem_filter.1 hi).2]
      _ = p := hc0
  have hcoeff := congrFun (coords_eq_of_linearIndependent
    (linearIndependent_rayGen_of_isSimplicial hσ_simp hsal hgen)
    (hc'sum.trans hpσrep)) j
  have h0 : (if h : j ∈ S then c0 ⟨j, h⟩ else (0 : ℝ)) = 0 := dif_neg hjS
  rw [h0] at hcoeff
  exact (mul_pos (hb j) (hαpos j)).ne' hcoeff.symm

include B hσ_mem hσ_simp hσ_circuit hσ_dep hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique in
theorem circuit_isCodefiniteInFan_center (Φ' : TauCeti.Toric.Fan (K.heightLattice c))
    (p : (K.rays c → ℝ) × ℝ) (b : ToricRay σ → ℝ) (hb : ∀ j, 0 < b j)
    (hp : p = ∑ j, b j • ((K.cellLattice c) (v j), w j))
    (n : K.rays c → ℝ) (cc : ToricRay σ → ℝ) (hcc : ∀ j, 0 < cc j)
    (hcn : ∑ j, cc j • (K.cellLattice c) (v j) = n) (hpn : p.1 = n)
    (j : ToricRay σ) (hj : |r j| = 1)
    (hone : ∀ i, i ≠ j → cc j * r i / r j - cc i ≤ 0)
    (hprim : ∃ u : K.rays c → ℤ, ∃ lam : ℝ, TauCeti.IsPrimitive u ∧ 0 < lam ∧
      p.1 = lam • (K.cellLattice c) u)
    (hκ : faceOfRays σ {i | i ≠ j} ⊔ PointedCone.hull ℝ {p} ∈ Φ'.cones) :
    ConeComplex.Cobordism.IsCodefiniteInFan c Φ'
      (faceOfRays σ {i | i ≠ j} ⊔ PointedCone.hull ℝ {p}) (faceOfRays σ {i | i ≠ j}) hκ := by
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  classical
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
    hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  obtain ⟨α, hαpos, hα⟩ := circuit_rayGen_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
    hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hgen
  set ζ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) := faceOfRays σ {i | i ≠ j} with hζdef
  set κ0 : PointedCone ℝ ((K.rays c → ℝ) × ℝ) :=
    ζ ⊔ PointedCone.hull ℝ {p} with hκ0def
  letI : Finite (ToricRay κ0) := ToricRay.finite_of_fg (Φ'.isToricCone hκ).fg
  letI : Fintype (ToricRay κ0) := Fintype.ofFinite _
  have hrj : r j ≠ 0 := circuit_r_ne_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
    hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique j
  have hne : ({i | i ≠ j} : Set (ToricRay σ)) ≠ Set.univ := by
    intro h
    have hj' : j ∈ ({i | i ≠ j} : Set (ToricRay σ)) := h.symm ▸ Set.mem_univ j
    exact hj' rfl
  have hpσrep : p = ∑ j, (b j * α j) • gen j := by
    rw [hp]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hα j, smul_smul]
  have hp1 : ∑ j, b j • (K.cellLattice c) (v j) = p.1 := by
    rw [hp]
    simp [Prod.fst_sum]
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, ∀ k, b k - cc k = μ * r k := by
    have hsum0 : ∑ k, (b k - cc k) • (K.cellLattice c) (v k) = 0 := by
      calc ∑ k, (b k - cc k) • (K.cellLattice c) (v k)
          = (∑ k, b k • (K.cellLattice c) (v k)) - (∑ k, cc k • (K.cellLattice c) (v k)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun k _ => sub_smul _ _ _)
        _ = p.1 - n := by rw [hp1, hcn]
        _ = 0 := by rw [hpn, sub_self]
    exact circuit_relation_eq_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
      hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique (fun k => b k - cc k) hsum0
  set d : ToricRay σ → ℝ := fun k => cc k - cc j * r k / r j with hddef
  have hd : ∀ k, k ≠ j → b k - b j * r k / r j = d k := by
    intro k _
    have hk1 : b k = cc k + μ * r k := by linarith [hμ k]
    have hj1 : b j = cc j + μ * r j := by linarith [hμ j]
    rw [hk1, hj1]
    simp only [hddef]
    field_simp
    ring
  have hdnn : ∀ k, k ≠ j → 0 ≤ d k := by
    intro k hk
    have h := hone k hk
    simp only [hddef]
    linarith [h]
  have hdj : d j = 0 := by
    simp only [hddef]
    rw [mul_div_cancel_right₀ (cc j) hrj, sub_self]
  have hrelx : p.1 = ∑ k : {k // k ≠ j}, d k.1 • (K.cellLattice c) (v k.1) := by
    have hxj : (K.cellLattice c) (v j) =
        (r j)⁻¹ • (-∑ k : {k // k ≠ j}, r k.1 • (K.cellLattice c) (v k.1)) := by
      have h2 : r j • (K.cellLattice c) (v j) +
          ∑ k : {k // k ≠ j}, r k.1 • (K.cellLattice c) (v k.1) = 0 := by
        rw [← Fintype.sum_eq_add_sum_subtype_ne
          (fun j => r j • (K.cellLattice c) (v j)) j]
        exact hr_sum
      calc (K.cellLattice c) (v j)
          = (r j)⁻¹ • (r j • (K.cellLattice c) (v j)) := by
            rw [smul_smul, inv_mul_cancel₀ hrj, one_smul]
        _ = (r j)⁻¹ • (-∑ k : {k // k ≠ j}, r k.1 • (K.cellLattice c) (v k.1)) := by
            rw [eq_neg_of_add_eq_zero_left h2]
    calc p.1 = ∑ k, b k • (K.cellLattice c) (v k) := hp1.symm
      _ = b j • (K.cellLattice c) (v j) +
            ∑ k : {k // k ≠ j}, b k.1 • (K.cellLattice c) (v k.1) :=
          Fintype.sum_eq_add_sum_subtype_ne (fun k => b k • (K.cellLattice c) (v k)) j
      _ = ∑ k : {k // k ≠ j}, d k.1 • (K.cellLattice c) (v k.1) := by
          rw [hxj, smul_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          have hcoeff : b k.1 - b j * (r j)⁻¹ * r k.1 = d k.1 := by
            rw [← hd k.1 k.2, div_eq_mul_inv]
            ring
          rw [add_comm, smul_smul, ← sub_eq_add_neg, ← sub_smul, hcoeff]
  have hζeq2 : ζ = PointedCone.hull ℝ (gen '' {i | i ≠ j}) :=
    faceOfRays_eq_hull_image hsal hgen {i | i ≠ j}
  have hp_notin_span : p ∉ Submodule.span ℝ (ζ : Set ((K.rays c → ℝ) × ℝ)) := by
    intro hpζ
    have hspaneq : Submodule.span ℝ (ζ : Set ((K.rays c → ℝ) × ℝ)) =
        Submodule.span ℝ (gen '' {i | i ≠ j}) := by
      rw [hζeq2]
      apply le_antisymm
      · rw [Submodule.span_le]
        intro y hy
        exact PointedCone.hull_le_span ℝ _ hy
      · exact Submodule.span_mono PointedCone.subset_hull
    obtain ⟨c0, hc0⟩ := exists_coeffs_of_mem_span_range
      (fun ρ : {i // i ≠ j} => gen ρ.1) (by
        have hrange : Set.range (fun ρ : {i // i ≠ j} => gen ρ.1) =
            gen '' {i | i ≠ j} := by
          ext y
          constructor
          · rintro ⟨ρ, rfl⟩
            exact ⟨ρ.1, ρ.2, rfl⟩
          · rintro ⟨ρ, hρ, rfl⟩
            exact ⟨⟨ρ, hρ⟩, rfl⟩
        rw [hrange, ← hspaneq]
        exact hpζ)
    have hc'sum : ∑ i, (if h : i ≠ j then c0 ⟨i, h⟩ else 0) • gen i = p := by
      calc ∑ i, (if h : i ≠ j then c0 ⟨i, h⟩ else 0) • gen i
          = ∑ i ∈ Finset.univ.filter (· ≠ j),
              (if h : i ≠ j then c0 ⟨i, h⟩ else 0) • gen i :=
            (Finset.sum_filter_of_ne (fun i _ hi => by
              by_contra hc
              exact hi (by simp only [dif_neg (not_not_intro hc), zero_smul]))).symm
        _ = ∑ i : {i // i ≠ j}, c0 i • gen i.1 := by
            apply Finset.sum_bij
              (fun i hi => (⟨i, (Finset.mem_filter.1 hi).2⟩ : {i // i ≠ j}))
            · intro i _
              exact Finset.mem_univ _
            · intro i₁ _ i₂ _ h
              exact Subtype.ext (congrArg (fun ω : ToricRay σ => ω.1)
                (congrArg (fun x : {i // i ≠ j} => x.1) h))
            · intro i _
              exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Subtype.ext rfl⟩
            · intro i hi
              simp only [dif_pos (Finset.mem_filter.1 hi).2]
        _ = p := hc0
    have hcoeff := congrFun (coords_eq_of_linearIndependent
      (linearIndependent_rayGen_of_isSimplicial hσ_simp hsal hgen)
      (hc'sum.trans hpσrep)) j
    rw [dif_neg (not_not_intro rfl)] at hcoeff
    exact (mul_pos (hb j) (hαpos j)).ne' hcoeff.symm
  set fam : Option {ρ // ρ ≠ j} → ((K.rays c → ℝ) × ℝ) :=
    fun k => match k with | none => p | some ρ => gen ρ.1 with hfamdef
  have hfam_indep : LinearIndependent ℝ fam := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    rw [Fintype.sum_option] at hg
    have hgnone : g none = 0 := by
      by_contra hne0
      have hsumζ : (∑ ρ : {ρ // ρ ≠ j}, g (some ρ) • gen ρ.1) ∈
          Submodule.span ℝ (ζ : Set ((K.rays c → ℝ) × ℝ)) := by
        refine Submodule.sum_mem _ (fun ρ _ => ?_)
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact (rayGen_mem_faceOfRays_iff hσ_simp hsal {i | i ≠ j} ρ.1 hgen).2 ρ.2
      have hmem : g none • p ∈ Submodule.span ℝ (ζ : Set ((K.rays c → ℝ) × ℝ)) := by
        have heq : g none • p = -(∑ ρ : {ρ // ρ ≠ j}, g (some ρ) • gen ρ.1) :=
          eq_neg_of_add_eq_zero_left hg
        rw [heq]
        exact Submodule.neg_mem _ hsumζ
      have hpτ : p ∈ Submodule.span ℝ (ζ : Set ((K.rays c → ℝ) × ℝ)) := by
        have h := Submodule.smul_mem _ (g none)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at h
      exact hp_notin_span hpτ
    cases k with
    | none => exact hgnone
    | some ρ =>
      have hsum0 : ∑ ρ' : {ρ // ρ ≠ j}, g (some ρ') • gen ρ'.1 = 0 := by
        simpa [hgnone] using hg
      exact (Fintype.linearIndependent_iff.1
        ((linearIndependent_rayGen_of_isSimplicial hσ_simp hsal hgen).comp Subtype.val
          Subtype.val_injective) (fun ρ' => g (some ρ')) hsum0 ρ)
  have hκ0eq : κ0 = PointedCone.hull ℝ (Set.range fam) := by
    have hrange : Set.range fam = gen '' {i | i ≠ j} ∪ {p} := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        cases k with
        | none => exact Or.inr rfl
        | some ρ => exact Or.inl ⟨ρ.1, ρ.2, rfl⟩
      · rintro (⟨ρ, hρ, rfl⟩ | rfl)
        · exact ⟨some ⟨ρ, hρ⟩, rfl⟩
        · exact ⟨none, rfl⟩
    rw [hrange, ← hull_sup_hull, ← hζeq2]
  have hζeq : ζ = PointedCone.hull ℝ (fam '' Set.range some) := by
    have himg : gen '' {i | i ≠ j} = fam '' Set.range some := by
      ext y
      constructor
      · rintro ⟨ρ, hρ, rfl⟩
        exact ⟨some ⟨ρ, hρ⟩, ⟨⟨ρ, hρ⟩, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨ρ, rfl⟩, rfl⟩
        exact ⟨ρ.1, ρ.2, rfl⟩
    exact hζeq2.trans (congrArg (PointedCone.hull ℝ) himg)
  have hζface : ζ.IsFaceOf κ0 :=
    Eq.mpr (congrArg (fun X => X.IsFaceOf κ0) hζeq) (by
      rw [hκ0eq]
      exact PointedCone.isFaceOf_hull_image hfam_indep rfl _)
  have hζindep : ¬ IsPiDependent ζ := fun h =>
    hne ((circuit_isPiDependent_faceOfRays_iff B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique {i | i ≠ j}).1 h)
  have hfst : ∀ k, (gen k).1 = (α k)⁻¹ • (K.cellLattice c) (v k) := by
    intro k
    have hfst1 : (K.cellLattice c) (v k) = α k • (gen k).1 :=
      congrArg Prod.fst (hα k)
    calc (gen k).1 = (α k)⁻¹ • (α k • (gen k).1) := by
          rw [smul_smul, inv_mul_cancel₀ (hαpos k).ne', one_smul]
      _ = (α k)⁻¹ • (K.cellLattice c) (v k) := by rw [← hfst1]
  have hterm : ∀ k : ToricRay σ,
      (-(d k * α k)) • (gen k).1 = -(d k • (K.cellLattice c) (v k)) := by
    intro k
    have hcoeff : (-(d k * α k)) * (α k)⁻¹ = -d k := by
      simp [mul_assoc, mul_inv_cancel₀ (hαpos k).ne']
    rw [hfst k, smul_smul, hcoeff, neg_smul]
  have hdepκ : IsPiDependent κ0 := by
    set t : Option {ρ // ρ ≠ j} → ℝ :=
      fun o => match o with | none => 1 | some k => -(d k.1 * α k.1) with htdef
    have hrel : ∑ o, t o • (fam o).1 = 0 := by
      rw [Fintype.sum_option]
      show (1 : ℝ) • p.1 + ∑ k : {ρ // ρ ≠ j}, (-(d k.1 * α k.1)) • (gen k.1).1 = 0
      rw [Finset.sum_congr rfl (fun k _ => hterm k.1), Finset.sum_neg_distrib, ← hrelx]
      simp
    have h := isPiDependent_hull_of_relation (w := fam) (y := fam) (α := fun _ => 1)
      (S := Set.univ) (t := t) hfam_indep (fun _ => one_pos)
      (fun o => (one_smul ℝ (fam o)).symm)
      (by
        intro ht
        have h1 : t none = (0 : Option {ρ // ρ ≠ j} → ℝ) none := by rw [ht]
        simp only [htdef, Pi.zero_apply] at h1
        exact one_ne_zero h1)
      hrel (fun o ho => (ho (Set.mem_univ o)).elim)
    have hκ0eq2 : κ0 = PointedCone.hull ℝ (fam '' Set.univ) := by
      rw [Set.image_univ]
      exact hκ0eq
    exact Eq.mpr (congrArg IsPiDependent hκ0eq2) h
  have hκsim : κ0.IsSimplicial := by
    rw [hκ0eq]
    exact PointedCone.IsSimplicial.hull (Set.finite_range _) hfam_indep.linearIndepOn_id
  have hclassκ := hull_face_classification p fam hfam_indep rfl κ0 ζ hκ0eq hζeq
  set supp : Set (ToricRay σ) := {k | d k ≠ 0} with hsuppdef
  have hsupp_sub : supp ⊆ ({k | k ≠ j} : Set (ToricRay σ)) := by
    intro k hk hkj
    subst hkj
    exact hk hdj
  have hjsupp : j ∉ supp := fun hj => hj hdj
  set ζ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ) := faceOfRays σ supp with hζ'def
  set σ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ) :=
    ζ' ⊔ PointedCone.hull ℝ {p} with hσ'def
  set famσ' : Option {ρ // ρ ∈ supp} → ((K.rays c → ℝ) × ℝ) :=
    fun k => match k with | none => p | some ρ => fam (some ⟨ρ.1, hsupp_sub ρ.2⟩) with hfamσ'def
  have hfamσ'_indep : LinearIndependent ℝ famσ' := by
    have hinj : Function.Injective
        (fun k : Option {ρ // ρ ∈ supp} => match k with
        | none => (none : Option {ρ // ρ ≠ j})
        | some ρ => some ⟨ρ.1, hsupp_sub ρ.2⟩) := by
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some ρ => simp at hab
      | some ρ =>
        cases b with
        | none => simp at hab
        | some ρ' =>
          have h1 : ρ.1 = ρ'.1 :=
            Option.some.inj (congrArg (Option.map Subtype.val) hab)
          exact congrArg some (Subtype.ext h1)
    have hfamσ'eq : famσ' = fam ∘ (fun k : Option {ρ // ρ ∈ supp} => match k with
        | none => (none : Option {ρ // ρ ≠ j})
        | some ρ => some ⟨ρ.1, hsupp_sub ρ.2⟩) := by
      funext k
      cases k <;> rfl
    rw [hfamσ'eq]
    exact hfam_indep.comp _ hinj
  have hσ'eq : σ' = PointedCone.hull ℝ (Set.range famσ') := by
    have hrange : Set.range famσ' = gen '' supp ∪ {p} := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        cases k with
        | none => exact Or.inr rfl
        | some ρ => exact Or.inl ⟨ρ.1, ρ.2, rfl⟩
      · rintro (⟨ρ, hρ, rfl⟩ | rfl)
        · exact ⟨some ⟨ρ, hρ⟩, rfl⟩
        · exact ⟨none, rfl⟩
    have hζ'eq : ζ' = PointedCone.hull ℝ (gen '' supp) :=
      faceOfRays_eq_hull_image hsal hgen supp
    rw [hrange, ← hull_sup_hull, ← hζ'eq]
  have hζ'eqfam : ζ' = PointedCone.hull ℝ (famσ' '' Set.range some) := by
    have himg : gen '' supp = famσ' '' Set.range some := by
      ext y
      constructor
      · rintro ⟨ρ, hρ, rfl⟩
        exact ⟨some ⟨ρ, hρ⟩, ⟨⟨ρ, hρ⟩, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨ρ, rfl⟩, rfl⟩
        exact ⟨ρ.1, ρ.2, rfl⟩
    have hζ'eq : ζ' = PointedCone.hull ℝ (gen '' supp) :=
      faceOfRays_eq_hull_image hsal hgen supp
    exact hζ'eq.trans (congrArg (PointedCone.hull ℝ) himg)
  have hclassσ' := hull_face_classification p famσ' hfamσ'_indep rfl σ' ζ' hσ'eq hζ'eqfam
  have hσ'face : σ'.IsFaceOf κ0 := by
    have hσ'face2 : (PointedCone.hull ℝ (fam '' ({k | fam k ∈ σ'} ∪ {none}))).IsFaceOf κ0 :=
      PointedCone.isFaceOf_hull_image hfam_indep hκ0eq _
    have hσ'eq2 : σ' = PointedCone.hull ℝ (fam '' ({k | fam k ∈ σ'} ∪ {none})) := by
      apply le_antisymm
      · apply sup_le
        · have hζ'eq2 : ζ' = PointedCone.hull ℝ (gen '' supp) :=
            faceOfRays_eq_hull_image hsal hgen supp
          rw [hζ'eq2]
          refine pointedHull_le_of_subset (fun y hy => ?_)
          obtain ⟨ρ, hρ, rfl⟩ := hy
          exact PointedCone.subset_hull
            ⟨some ⟨ρ, hsupp_sub hρ⟩, Or.inl (by
              show fam (some ⟨ρ, hsupp_sub hρ⟩) ∈ σ'
              rw [show fam (some ⟨ρ, hsupp_sub hρ⟩) = gen ρ from rfl]
              exact (le_sup_left : ζ' ≤ σ')
                ((rayGen_mem_faceOfRays_iff hσ_simp hsal supp ρ hgen).2 hρ)),
              rfl⟩
        · exact pointedHull_le_of_subset (Set.singleton_subset_iff.mpr
            (PointedCone.subset_hull ⟨none, Or.inr (Set.mem_singleton none), rfl⟩))
      · refine pointedHull_le_of_subset (Set.image_subset_iff.mpr (fun k hk => ?_))
        rcases hk with hkσ' | hk
        · exact hkσ'
        · subst hk
          exact (le_sup_right : PointedCone.hull ℝ {p} ≤ σ')
            (PointedCone.subset_hull (Set.mem_singleton p))
    exact Eq.mpr (congrArg (fun X => X.IsFaceOf κ0) hσ'eq2) hσ'face2
  have hσ'mem : σ' ∈ Φ'.cones := Φ'.mem_of_isFaceOf hκ hσ'face
  have hdepσ' : IsPiDependent σ' := by
    set t : Option {ρ // ρ ∈ supp} → ℝ :=
      fun o => match o with | none => 1 | some k => -(d k.1 * α k.1) with htdef2
    have hrel : ∑ o, t o • (famσ' o).1 = 0 := by
      rw [Fintype.sum_option]
      show (1 : ℝ) • p.1 + ∑ k : {ρ // ρ ∈ supp}, (-(d k.1 * α k.1)) • (gen k.1).1 = 0
      rw [Finset.sum_congr rfl (fun k _ => hterm k.1), Finset.sum_neg_distrib]
      have hpsum : (∑ k : {k // k ∈ supp}, d k.1 • (K.cellLattice c) (v k.1)) = p.1 := by
        rw [hrelx]
        exact (sum_subtype_subset supp {k | k ≠ j} hsupp_sub
          (fun k => d k.1 • (K.cellLattice c) (v k.1)) (fun k hk => by
            have hd0 : d k.1 = 0 := by
              by_contra hd0
              exact hk hd0
            rw [hd0, zero_smul])).symm
      rw [hpsum, one_smul, add_neg_cancel]
    have h := isPiDependent_hull_of_relation (w := famσ') (y := famσ') (α := fun _ => 1)
      (S := Set.univ) (t := t) hfamσ'_indep (fun _ => one_pos)
      (fun o => (one_smul ℝ (famσ' o)).symm)
      (by
        intro ht
        have h1 : t none = (0 : Option {ρ // ρ ∈ supp} → ℝ) none := by rw [ht]
        simp only [htdef2, Pi.zero_apply] at h1
        exact one_ne_zero h1)
      hrel (fun o ho => (ho (Set.mem_univ o)).elim)
    have hσ'eq2' : σ' = PointedCone.hull ℝ (famσ' '' Set.univ) := by
      rw [Set.image_univ]
      exact hσ'eq
    exact Eq.mpr (congrArg IsPiDependent hσ'eq2') h
  have hdep_support_gen : ∀ (S : Set (ToricRay σ)) (hSsub : S ⊆ {k | k ≠ j})
      (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (_ : γ ∈ Φ'.cones) (_ : IsPiDependent γ)
      (_ : γ = faceOfRays σ S ⊔ PointedCone.hull ℝ {p}), supp ⊆ S := by
    intro S hSsub γ hγmem hγdep hγeq
    set famS : Option {ρ // ρ ∈ S} → ((K.rays c → ℝ) × ℝ) :=
      fun k => match k with | none => p | some ρ => gen ρ.1 with hfamSdef
    have hfamS_indep : LinearIndependent ℝ famS := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      rw [Fintype.sum_option] at hg
      have hgnone : g none = 0 := by
        by_contra hne0
        have hsumS : (∑ ρ : {ρ // ρ ∈ S}, g (some ρ) • gen ρ.1) ∈
            Submodule.span ℝ (faceOfRays σ S : Set ((K.rays c → ℝ) × ℝ)) := by
          refine Submodule.sum_mem _ (fun ρ _ => ?_)
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact (rayGen_mem_faceOfRays_iff hσ_simp hsal S ρ.1 hgen).2 ρ.2
        have hmem : g none • p ∈ Submodule.span ℝ (faceOfRays σ S : Set ((K.rays c → ℝ) × ℝ)) := by
          have heq : g none • p = -(∑ ρ : {ρ // ρ ∈ S}, g (some ρ) • gen ρ.1) :=
            eq_neg_of_add_eq_zero_left hg
          rw [heq]
          exact Submodule.neg_mem _ hsumS
        have hpτ : p ∈ Submodule.span ℝ (faceOfRays σ S : Set ((K.rays c → ℝ) × ℝ)) := by
          have h := Submodule.smul_mem _ (g none)⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at h
        exact circuit_p_notin_span_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
          hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique p b hb hp j S
          (fun hjS => (hSsub hjS) rfl) hpτ
      cases k with
      | none => exact hgnone
      | some ρ =>
        have hsum0 : ∑ ρ' : {ρ // ρ ∈ S}, g (some ρ') • gen ρ'.1 = 0 := by
          simpa [hgnone] using hg
        exact (Fintype.linearIndependent_iff.1
          ((linearIndependent_rayGen_of_isSimplicial hσ_simp hsal hgen).comp Subtype.val
            Subtype.val_injective) (fun ρ' => g (some ρ')) hsum0 ρ)
    have hγeqfam : γ = PointedCone.hull ℝ (Set.range famS) := by
      have hrange : Set.range famS = gen '' S ∪ {p} := by
        ext y
        constructor
        · rintro ⟨k, rfl⟩
          cases k with
          | none => exact Or.inr rfl
          | some ρ => exact Or.inl ⟨ρ.1, ρ.2, rfl⟩
        · rintro (⟨ρ, hρ, rfl⟩ | rfl)
          · exact ⟨some ⟨ρ, hρ⟩, rfl⟩
          · exact ⟨none, rfl⟩
      have hSeq : faceOfRays σ S = PointedCone.hull ℝ (gen '' S) :=
        faceOfRays_eq_hull_image hsal hgen S
      rw [hγeq, hrange, ← hull_sup_hull, ← hSeq]
    obtain ⟨t, ht0, -, htrel⟩ := exists_relation_of_isPiDependent_hull (w := famS)
      (y := famS) (α := fun _ => 1) (S := Set.univ) hfamS_indep (fun _ => one_pos)
      (fun o => (one_smul ℝ (famS o)).symm)
      (by
        have hγeq2 : γ = PointedCone.hull ℝ (famS '' Set.univ) := by
          rw [Set.image_univ]
          exact hγeqfam
        rw [← hγeq2]
        exact hγdep)
    rw [Fintype.sum_option] at htrel
    have htnone : t none ≠ 0 := by
      intro htn0
      apply ht0
      funext o
      cases o with
      | none => simp [htn0]
      | some ρ =>
        have hsum0 : ∑ ρ' : {ρ // ρ ∈ S}, (t (some ρ') * (α ρ'.1)⁻¹) •
            (K.cellLattice c) (v ρ'.1) = 0 := by
          calc ∑ ρ' : {ρ // ρ ∈ S}, (t (some ρ') * (α ρ'.1)⁻¹) •
                (K.cellLattice c) (v ρ'.1)
              = ∑ ρ' : {ρ // ρ ∈ S}, t (some ρ') • (gen ρ'.1).1 := by
                refine Finset.sum_congr rfl (fun ρ' _ => ?_)
                rw [hfst ρ'.1, smul_smul]
            _ = 0 := by simpa [htn0] using htrel
        have hc := (Fintype.linearIndependent_iff.1
          (circuit_x_linearIndependent_subtype B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
            hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique S (fun hS =>
              (fun hjS => (hSsub hjS) rfl) (hS.symm ▸ Set.mem_univ j)))
          (fun ρ' => t (some ρ') * (α ρ'.1)⁻¹) hsum0 ρ)
        have : t (some ρ) * (α ρ.1)⁻¹ = 0 := hc
        simp only [Pi.zero_apply]
        exact (mul_eq_zero.mp this).resolve_right (inv_ne_zero (hαpos ρ.1).ne')
    intro k hk
    by_contra hkS
    have hcoeffsum : ∑ k' : {k // k ≠ j},
        ((if h : k'.1 ∈ S then t (some ⟨k'.1, h⟩) * (α k'.1)⁻¹ else 0) +
          t none * d k'.1) • (K.cellLattice c) (v k'.1) = 0 := by
      calc ∑ k' : {k // k ≠ j},
            ((if h : k'.1 ∈ S then t (some ⟨k'.1, h⟩) * (α k'.1)⁻¹ else 0) +
              t none * d k'.1) • (K.cellLattice c) (v k'.1)
          = (∑ k' : {k // k ≠ j},
              (if h : k'.1 ∈ S then t (some ⟨k'.1, h⟩) * (α k'.1)⁻¹ else 0) •
                (K.cellLattice c) (v k'.1)) +
            (∑ k' : {k // k ≠ j}, (t none * d k'.1) • (K.cellLattice c) (v k'.1)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun k' _ => add_smul _ _ _)
        _ = (∑ k' : {k // k ∈ S}, (t (some k') * (α k'.1)⁻¹) •
              (K.cellLattice c) (v k'.1)) +
            t none • (∑ k' : {k // k ≠ j}, d k'.1 • (K.cellLattice c) (v k'.1)) := by
            have hA : (∑ k' : {k // k ≠ j},
                (if h : k'.1 ∈ S then t (some ⟨k'.1, h⟩) * (α k'.1)⁻¹ else 0) •
                  (K.cellLattice c) (v k'.1)) =
                ∑ k' : {k // k ∈ S}, (t (some k') * (α k'.1)⁻¹) •
                  (K.cellLattice c) (v k'.1) := by
              have hsub : (∑ k' : {k // k ≠ j},
                  (if h : k'.1 ∈ S then t (some ⟨k'.1, h⟩) * (α k'.1)⁻¹ else 0) •
                    (K.cellLattice c) (v k'.1)) =
                  ∑ k' : {k // k ∈ S},
                    (if h : k'.1 ∈ S then t (some ⟨k'.1, h⟩) * (α k'.1)⁻¹ else 0) •
                      (K.cellLattice c) (v k'.1) :=
                sum_subtype_subset S {k | k ≠ j} hSsub
                  (fun k' => (if h : k'.1 ∈ S then t (some ⟨k'.1, h⟩) * (α k'.1)⁻¹
                    else 0) • (K.cellLattice c) (v k'.1)) (fun k' hk' => by
                    simp only [dif_neg hk', zero_smul])
              rw [hsub]
              refine Finset.sum_congr rfl (fun k' _ => ?_)
              simp only [dif_pos k'.2]
            have hB : (∑ k' : {k // k ≠ j}, (t none * d k'.1) •
                (K.cellLattice c) (v k'.1)) =
                t none • (∑ k' : {k // k ≠ j}, d k'.1 • (K.cellLattice c) (v k'.1)) := by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl
                (fun k' _ => (smul_smul (t none) (d k'.1) _).symm)
            rw [hA, hB]
        _ = 0 := by
            have hconv : (∑ k' : {k // k ∈ S}, (t (some k') * (α k'.1)⁻¹) •
                  (K.cellLattice c) (v k'.1)) =
                ∑ k' : {k // k ∈ S}, t (some k') • (gen k'.1).1 := by
              apply Finset.sum_congr rfl
              intro k' _
              rw [hfst k'.1, smul_smul]
            rw [hconv]
            have h1 : t none • p.1 +
                ∑ k' : {k // k ∈ S}, t (some k') • (gen k'.1).1 = 0 := htrel
            rw [← hrelx, add_comm]
            exact h1
    have hcoeff := (Fintype.linearIndependent_iff.1
      (circuit_x_linearIndependent_subtype B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
        hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique {k | k ≠ j} hne)
      (fun k' => (if h : k'.1 ∈ S then t (some ⟨k'.1, h⟩) * (α k'.1)⁻¹ else 0) +
        t none * d k'.1) hcoeffsum) ⟨k, hsupp_sub hk⟩
    simp only [dif_neg hkS, zero_add] at hcoeff
    exact hk ((mul_eq_zero.mp hcoeff).resolve_left htnone)
  have hζ'indep : ¬ IsPiDependent ζ' := fun h =>
    hjsupp (((circuit_isPiDependent_faceOfRays_iff B c σ hσ_mem hσ_simp hσ_circuit hσ_dep
      v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique supp).1 h).symm ▸
      Set.mem_univ j)
  have hdepmono : ∀ {τ₁ τ₂ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}, τ₁ ≤ τ₂ →
      IsPiDependent τ₁ → IsPiDependent τ₂ := by
    intro τ₁ τ₂ hle hdep
    rw [isPiDependent_iff] at hdep ⊢
    intro hinj
    exact hdep (hinj.mono (SetLike.le_def.1 hle))
  have hσ'min : Minimal (fun γ => γ ∈ Φ'.cones ∧ IsPiDependent γ) σ' := by
    refine ⟨⟨hσ'mem, hdepσ'⟩, ?_⟩
    intro γ hγ hγσ'
    obtain ⟨hγmem, hγdep⟩ := hγ
    have hγfaceσ' : γ.IsFaceOf σ' := by
      have h := Φ'.inf_isFaceOf_left hσ'mem hγmem
      rwa [inf_eq_right.mpr hγσ'] at h
    obtain ⟨hγζ', hγeq⟩ := hclassσ' γ hγfaceσ'
    rcases hγeq with hγeq | hγeq
    · exfalso
      exact hζ'indep (hdepmono ((le_of_eq hγeq).trans inf_le_right) hγdep)
    · have hγζ'faceσ : (γ ⊓ ζ').IsFaceOf σ :=
        isFaceOf_trans hγζ' (faceOfRays_isFaceOf hσ_simp hsal supp)
      have hγζ'eq : γ ⊓ ζ' = faceOfRays σ {i | gen i ∈ γ ⊓ ζ'} :=
        circuit_face_eq_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
          hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hγζ'faceσ hgen
      have hSeq : γ = faceOfRays σ {i | gen i ∈ γ ⊓ ζ'} ⊔ PointedCone.hull ℝ {p} := by
        calc γ = (γ ⊓ ζ') ⊔ PointedCone.hull ℝ {p} := hγeq
          _ = faceOfRays σ {i | gen i ∈ γ ⊓ ζ'} ⊔ PointedCone.hull ℝ {p} :=
              congrArg (· ⊔ PointedCone.hull ℝ {p}) hγζ'eq
      have hsuppSsub : ({i | gen i ∈ γ ⊓ ζ'} : Set (ToricRay σ)) ⊆ {k | k ≠ j} := by
        intro i hi
        exact hsupp_sub ((rayGen_mem_faceOfRays_iff hσ_simp hsal supp i hgen).1
          ((SetLike.le_def.1 inf_le_right) hi))
      have hsupp_le : supp ⊆ {i | gen i ∈ γ ⊓ ζ'} :=
        hdep_support_gen {i | gen i ∈ γ ⊓ ζ'} hsuppSsub γ hγmem hγdep hSeq
      have hSeq2 : supp = {i | gen i ∈ γ ⊓ ζ'} := by
        apply le_antisymm hsupp_le
        intro i hi
        exact (rayGen_mem_faceOfRays_iff hσ_simp hsal supp i hgen).1
          ((SetLike.le_def.1 inf_le_right) hi)
      have hγeff : γ = σ' := by
        have h1 : faceOfRays σ {i | gen i ∈ γ ⊓ ζ'} = ζ' := by
          conv_rhs => rw [hζ'def]
          rw [hSeq2]
        rw [hSeq, hσ'def, h1]
      exact hγeff.ge
  have huniq : ∀ σ'', (Minimal (fun γ => γ ∈ Φ'.cones ∧ IsPiDependent γ) σ'' ∧
      σ''.IsFaceOf κ0) → σ'' = σ' := by
    intro σ'' ⟨hσ''min, hσ''face⟩
    obtain ⟨⟨hσ''mem, hσ''dep⟩, hσ''le⟩ := hσ''min
    obtain ⟨hσ''ζ, hσ''eq⟩ := hclassκ σ'' hσ''face
    rcases hσ''eq with hσ''eq | hσ''eq
    · exfalso
      exact hζindep (hdepmono ((le_of_eq hσ''eq).trans inf_le_right) hσ''dep)
    · have hσ''ζfaceσ : (σ'' ⊓ ζ).IsFaceOf σ :=
        isFaceOf_trans hσ''ζ (faceOfRays_isFaceOf hσ_simp hsal {i | i ≠ j})
      have hσ''ζeq : σ'' ⊓ ζ = faceOfRays σ {i | gen i ∈ σ'' ⊓ ζ} :=
        circuit_face_eq_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
          hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hσ''ζfaceσ hgen
      have hsupp''sub : ({i | gen i ∈ σ'' ⊓ ζ} : Set (ToricRay σ)) ⊆
          {k | k ≠ j} := by
        intro i hi
        exact (rayGen_mem_faceOfRays_iff hσ_simp hsal {i | i ≠ j} i hgen).1
          ((SetLike.le_def.1 inf_le_right) hi)
      have hσ''eq2 : σ'' = faceOfRays σ {i | gen i ∈ σ'' ⊓ ζ} ⊔
          PointedCone.hull ℝ {p} := by
        calc σ'' = (σ'' ⊓ ζ) ⊔ PointedCone.hull ℝ {p} := hσ''eq
          _ = faceOfRays σ {i | gen i ∈ σ'' ⊓ ζ} ⊔ PointedCone.hull ℝ {p} :=
              congrArg (· ⊔ PointedCone.hull ℝ {p}) hσ''ζeq
      have hsupp_le : supp ⊆ {i | gen i ∈ σ'' ⊓ ζ} :=
        hdep_support_gen {i | gen i ∈ σ'' ⊓ ζ} hsupp''sub σ'' hσ''mem hσ''dep hσ''eq2
      have hσ'le : σ' ≤ σ'' := by
        rw [hσ''eq2]
        refine sup_le_sup ?_ le_rfl
        refine pointedHull_le_of_subset ?_
        intro x hx
        obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
        exact PointedCone.subset_hull (Set.mem_iUnion₂.mpr ⟨i, hsupp_le hi, hxi⟩)
      have hσ''le' : σ'' ≤ σ' := hσ''le ⟨hσ'mem, hdepσ'⟩ hσ'le
      exact le_antisymm hσ''le' hσ'le
  obtain ⟨u, lam, hu_prim, hlam, hpu⟩ := hprim
  have hκsal : (κ0 : ConvexCone ℝ ((K.rays c → ℝ) × ℝ)).Salient :=
    (Φ'.isToricCone hκ).salient
  have hinj : Function.Injective (K.cellLattice c) :=
    circuit_cellLattice_injective B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
      hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  have hp1ne : p.1 ≠ 0 := by
    rw [hpu]
    exact smul_ne_zero hlam.ne' ((map_eq_zero_iff _ hinj).not.2 hu_prim.ne_zero)
  have hpne : p ≠ 0 := fun hp0 => hp1ne (by rw [hp0]; rfl)
  have hfamne : ∀ a, fam a ≠ 0 := by
    intro a
    cases a with
    | none => exact hpne
    | some ρ =>
      show gen ρ.1 ≠ 0
      exact (hgen ρ.1).2
  have hfam1ne : ∀ a, (fam a).1 ≠ 0 := by
    intro a
    cases a with
    | none => exact hp1ne
    | some ρ =>
      show (gen ρ.1).1 ≠ 0
      rw [hfst ρ.1]
      exact smul_ne_zero (inv_ne_zero (hαpos ρ.1).ne')
        ((map_eq_zero_iff _ hinj).not.2
          (circuit_v_ne_zero B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
            hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique ρ.1))
  set e : ToricRay κ0 ≃ Option {ρ // ρ ≠ j} :=
    TauCeti.Toric.toricRayEquivOfLinearIndependent fam hfam_indep hκ0eq with hedef
  have he_apply : ∀ a, fam a ∈ (e.symm a).toPointedCone := fun a =>
    (TauCeti.Toric.apply_mem_iff_toricRayEquivOfLinearIndependent fam hfam_indep hκ0eq
      (e.symm a) a).2 (Equiv.apply_symm_apply e a).symm
  have hray_eq : ∀ i : ToricRay κ0, i.toPointedCone = PointedCone.hull ℝ {fam (e i)} := by
    intro i
    obtain ⟨a, rfl⟩ := e.symm.surjective i
    rw [Equiv.apply_symm_apply]
    exact (e.symm a).eq_hull_singleton (salient_toricRay_toPointedCone hκsal (e.symm a))
      (he_apply a) (hfamne a)
  set vopt : Option {ρ // ρ ≠ j} → (K.rays c → ℤ) :=
    fun a => match a with | none => u | some ρ => v ρ.1 with hvoptdef
  set wopt : Option {ρ // ρ ≠ j} → ℝ :=
    fun a => match a with | none => p.2 / lam | some ρ => w ρ.1 with hwoptdef
  set r0opt : Option {ρ // ρ ≠ j} → ℝ :=
    fun a => match a with | none => -lam | some ρ => d ρ.1 with hr0def
  have hcell_opt : ∀ a, (K.cellLattice c) (vopt a) =
      match a with | none => lam⁻¹ • p.1 | some ρ => (K.cellLattice c) (v ρ.1) := by
    intro a
    cases a with
    | none =>
      show (K.cellLattice c) u = lam⁻¹ • p.1
      rw [hpu, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    | some ρ => rfl
  have hmem_opt : ∀ a, ((K.cellLattice c) (vopt a), wopt a) ∈
      PointedCone.hull ℝ {fam a} := by
    intro a
    cases a with
    | none =>
      show ((K.cellLattice c) u, p.2 / lam) ∈ PointedCone.hull ℝ {p}
      refine PointedCone.mem_hull_singleton.2 ⟨lam⁻¹, inv_nonneg.2 hlam.le, ?_⟩
      apply Prod.ext
      · show lam⁻¹ • p.1 = (K.cellLattice c) u
        rw [hpu, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
      · show lam⁻¹ • p.2 = p.2 / lam
        rw [smul_eq_mul, div_eq_mul_inv, mul_comm]
    | some ρ =>
      show ((K.cellLattice c) (v ρ.1), w ρ.1) ∈ PointedCone.hull ℝ {gen ρ.1}
      exact PointedCone.mem_hull_singleton.2 ⟨α ρ.1, (hαpos ρ.1).le, (hα ρ.1).symm⟩
  have hprim_opt : ∀ a, TauCeti.IsPrimitive (vopt a) := by
    intro a
    cases a with
    | none => exact hu_prim
    | some ρ => exact hv_prim ρ.1
  have hp2 : p.2 = ∑ k, b k * w k := by
    have h := congrArg Prod.snd hp
    simpa [Prod.snd_sum] using h
  have hS0 : (∑ ρ : {ρ // ρ ≠ j}, d ρ.1 * w ρ.1) - p.2 =
      -(b j / r j) * (∑ k, r k * w k) := by
    have hbj : (b j / r j) * (r j * w j) = b j * w j := by
      rw [div_mul_eq_mul_div, div_eq_iff hrj]; ring
    calc (∑ ρ : {ρ // ρ ≠ j}, d ρ.1 * w ρ.1) - p.2
        = (∑ ρ : {ρ // ρ ≠ j}, d ρ.1 * w ρ.1) -
            (b j * w j + ∑ ρ : {ρ // ρ ≠ j}, b ρ.1 * w ρ.1) := by
          rw [hp2, Fintype.sum_eq_add_sum_subtype_ne (fun k => b k * w k) j]
      _ = (∑ ρ : {ρ // ρ ≠ j}, (b ρ.1 * w ρ.1 - (b j / r j) * (r ρ.1 * w ρ.1))) -
            (b j * w j + ∑ ρ : {ρ // ρ ≠ j}, b ρ.1 * w ρ.1) := by
          congr 1
          apply Finset.sum_congr rfl
          intro ρ _
          have hdk := hd ρ.1 ρ.2
          have h1 : d ρ.1 = b ρ.1 - b j * r ρ.1 / r j := by linarith [hdk]
          rw [h1]; ring
      _ = -(b j / r j) * (∑ ρ : {ρ // ρ ≠ j}, r ρ.1 * w ρ.1) - b j * w j := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      _ = -(b j / r j) * (r j * w j + ∑ ρ : {ρ // ρ ≠ j}, r ρ.1 * w ρ.1) := by
          rw [mul_add, neg_mul, neg_mul, hbj]; ring
      _ = -(b j / r j) * (∑ k, r k * w k) := by
          rw [Fintype.sum_eq_add_sum_subtype_ne (fun k => r k * w k) j]
  obtain ⟨ε, hε0, hεS0, hεsign⟩ : ∃ ε : ℝ, ε ≠ 0 ∧
      0 < ε * ((∑ ρ : {ρ // ρ ≠ j}, d ρ.1 * w ρ.1) - p.2) ∧
      ((∀ k, k ≠ j → 0 ≤ ε * d k) ∨ (∀ k, k ≠ j → ε * d k ≤ 0)) := by
    by_cases hrjpos : 0 < r j
    · refine ⟨-1, by norm_num, ?_, Or.inr ?_⟩
      · rw [hS0]
        have h1 : 0 < (b j / r j) := div_pos (hb j) hrjpos
        have h2 : (-1 : ℝ) * (-(b j / r j) * (∑ k, r k * w k)) =
            (b j / r j) * (∑ k, r k * w k) := by ring
        rw [h2]; exact mul_pos h1 hr_pos
      · intro k hk; linarith [hdnn k hk]
    · have hrjneg : r j < 0 := lt_of_le_of_ne' (le_of_not_gt hrjpos) hrj.symm
      refine ⟨1, one_ne_zero, ?_, Or.inl ?_⟩
      · rw [hS0, one_mul]
        have h1 : (b j / r j) < 0 := div_neg_of_pos_of_neg (hb j) hrjneg
        exact mul_pos (neg_pos.2 h1) hr_pos
      · intro k hk; simpa using hdnn k hk
  set v' : ToricRay κ0 → (K.rays c → ℤ) := fun i => vopt (e i) with hv'def
  set w' : ToricRay κ0 → ℝ := fun i => wopt (e i) with hw'def
  set r' : ToricRay κ0 → ℝ := fun i => ε * r0opt (e i) with hr'def
  have hvi : ∀ a, v' (e.symm a) = vopt a := by
    intro a
    show vopt (e (e.symm a)) = vopt a
    rw [Equiv.apply_symm_apply]
  have hwi : ∀ a, w' (e.symm a) = wopt a := by
    intro a
    show wopt (e (e.symm a)) = wopt a
    rw [Equiv.apply_symm_apply]
  have hri : ∀ a, r' (e.symm a) = ε * r0opt a := by
    intro a
    show ε * r0opt (e (e.symm a)) = ε * r0opt a
    rw [Equiv.apply_symm_apply]
  have hv'mem : ∀ i, ((K.cellLattice c) (v' i), w' i) ∈ i.toPointedCone := by
    intro i
    obtain ⟨a, rfl⟩ := e.symm.surjective i
    rw [hvi a, hwi a, hray_eq (e.symm a), Equiv.apply_symm_apply]
    exact hmem_opt a
  have hprim' : ∀ i, TauCeti.IsPrimitive (v' i) := by
    intro i
    obtain ⟨a, rfl⟩ := e.symm.surjective i
    rw [hvi a]
    exact hprim_opt a
  have hsum' : ∑ i, r' i • (K.cellLattice c) (v' i) = 0 := by
    have h2 : ∑ a, r0opt a • (K.cellLattice c) (vopt a) = 0 := by
      rw [Fintype.sum_option]
      show (-lam) • (K.cellLattice c) u +
          ∑ ρ : {ρ // ρ ≠ j}, d ρ.1 • (K.cellLattice c) (v ρ.1) = 0
      have hcu : (K.cellLattice c) u = lam⁻¹ • p.1 := by
        rw [hpu, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
      have hll : (-lam) * lam⁻¹ = -1 := by
        rw [neg_mul, mul_inv_cancel₀ hlam.ne']
      rw [hcu, smul_smul, hll, neg_one_smul, hrelx, neg_add_cancel]
    calc ∑ i, r' i • (K.cellLattice c) (v' i)
        = ∑ a, (ε * r0opt a) • (K.cellLattice c) (vopt a) :=
          Equiv.sum_comp e (fun a => (ε * r0opt a) • (K.cellLattice c) (vopt a))
      _ = ε • (∑ a, r0opt a • (K.cellLattice c) (vopt a)) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl (fun a _ => (smul_smul ε _ _).symm)
      _ = 0 := by rw [h2, smul_zero]
  have hne' : ∃ i, r' i ≠ 0 := by
    refine ⟨e.symm none, ?_⟩
    rw [hri none]
    show ε * (-lam) ≠ 0
    exact mul_ne_zero hε0 (neg_ne_zero.2 hlam.ne')
  have hsumr' : ∑ i, r' i * w' i =
      ε * ((∑ ρ : {ρ // ρ ≠ j}, d ρ.1 * w ρ.1) - p.2) := by
    have e1 : (ε * (-lam)) * (p.2 / lam) = -ε * p.2 := by
      rw [div_eq_mul_inv]
      calc (ε * (-lam)) * (p.2 * lam⁻¹) = -(ε * p.2) * (lam * lam⁻¹) := by ring
        _ = -ε * p.2 := by rw [mul_inv_cancel₀ hlam.ne']; ring
    have e2 : ∑ ρ : {ρ // ρ ≠ j}, (ε * d ρ.1) * w ρ.1 =
        ε * (∑ ρ : {ρ // ρ ≠ j}, d ρ.1 * w ρ.1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun ρ _ => by ring)
    calc ∑ i, r' i * w' i = ∑ a, (ε * r0opt a) * wopt a :=
          Equiv.sum_comp e (fun a => (ε * r0opt a) * wopt a)
      _ = (ε * (-lam)) * (p.2 / lam) +
            ∑ ρ : {ρ // ρ ≠ j}, (ε * d ρ.1) * w ρ.1 := by
          rw [Fintype.sum_option]
      _ = ε * ((∑ ρ : {ρ // ρ ≠ j}, d ρ.1 * w ρ.1) - p.2) := by rw [e1, e2]; ring
  have hpos' : 0 < ∑ i, r' i * w' i := by rw [hsumr']; exact hεS0
  have hsupp_iff : ∀ ρ : {ρ // ρ ≠ j}, ((e.symm (some ρ)).toPointedCone ≤ σ') ↔
      ρ.1 ∈ supp := by
    intro ρ
    constructor
    · intro hle
      have hmemσ' : gen ρ.1 ∈ σ' := by
        have h1 : gen ρ.1 ∈ (e.symm (some ρ)).toPointedCone := by
          rw [hray_eq (e.symm (some ρ)), Equiv.apply_symm_apply]
          exact PointedCone.subset_hull (Set.mem_singleton _)
        exact hle h1
      rw [hσ'eq] at hmemσ'
      have hmem2 : gen ρ.1 ∈ PointedCone.hull ℝ (famσ' '' Set.univ) := by
        rw [Set.image_univ]; exact hmemσ'
      obtain ⟨ξ, -, -, hξsum⟩ := exists_coords_of_mem_hull_image Set.univ hmem2
      set η : Option {ρ // ρ ≠ j} → ℝ := fun o => match o with
        | none => ξ none
        | some k => if h : k.1 ∈ supp then ξ (some ⟨k.1, h⟩) else 0 with hηdef
      have hηsum : ∑ o, η o • fam o = gen ρ.1 := by
        have hstep : ∑ k : {k // k ≠ j}, η (some k) • fam (some k) =
            ∑ k : {k // k ∈ supp}, ξ (some k) • famσ' (some k) := by
          calc ∑ k : {k // k ≠ j}, η (some k) • fam (some k)
              = ∑ k : {k // k ∈ supp}, η (some ⟨k.1, hsupp_sub k.2⟩) •
                  fam (some ⟨k.1, hsupp_sub k.2⟩) :=
                sum_subtype_subset supp {k | k ≠ j} hsupp_sub
                  (fun k => η (some k) • fam (some k)) (fun k hk => by
                    have hη0 : η (some k) = 0 := dif_neg hk
                    rw [hη0, zero_smul])
            _ = ∑ k : {k // k ∈ supp}, ξ (some k) • famσ' (some k) := by
                apply Finset.sum_congr rfl
                intro k _
                have hηk : η (some ⟨k.1, hsupp_sub k.2⟩) = ξ (some k) := by
                  show (if h : k.1 ∈ supp then ξ (some ⟨k.1, h⟩) else 0) = ξ (some k)
                  rw [dif_pos k.2]
                rw [hηk]
        have hnone : η none • fam none = ξ none • famσ' none := rfl
        calc ∑ o, η o • fam o = η none • fam none +
              ∑ k : {k // k ≠ j}, η (some k) • fam (some k) := Fintype.sum_option _
          _ = ξ none • famσ' none +
              ∑ k : {k // k ∈ supp}, ξ (some k) • famσ' (some k) := by rw [hstep, hnone]
          _ = ∑ o, ξ o • famσ' o := by rw [Fintype.sum_option]
          _ = gen ρ.1 := hξsum
      have hsingle : (∑ o, (if o = some ρ then (1 : ℝ) else 0) • fam o) =
          gen ρ.1 := by
        rw [Finset.sum_eq_single (some ρ)]
        · simp [hfamdef]
        · intro o _ ho
          rw [if_neg ho, zero_smul]
        · simp
      have hδ := congrFun (coords_eq_of_linearIndependent hfam_indep
        (hηsum.trans hsingle.symm)) (some ρ)
      by_contra hρsupp
      have hη0 : η (some ρ) = 0 := dif_neg hρsupp
      rw [hη0] at hδ
      simp at hδ
    · intro hρsupp
      rw [hray_eq (e.symm (some ρ)), Equiv.apply_symm_apply]
      exact (pointedHull_le_of_subset (Set.singleton_subset_iff.2
        ((rayGen_mem_faceOfRays_iff hσ_simp hsal supp ρ.1 hgen).2 hρsupp))).trans le_sup_left
  have hsupp' : ∀ i, ¬ i.toPointedCone ≤ σ' → r' i = 0 := by
    intro i hi
    obtain ⟨a, rfl⟩ := e.symm.surjective i
    cases a with
    | none =>
      exfalso
      apply hi
      rw [hray_eq (e.symm none), Equiv.apply_symm_apply]
      exact le_sup_right
    | some ρ =>
      have hρ : ρ.1 ∉ supp := fun h => hi ((hsupp_iff ρ).2 h)
      have hd0 : d ρ.1 = 0 := by
        by_contra hd0
        exact hρ hd0
      rw [hri (some ρ)]
      show ε * d ρ.1 = 0
      rw [hd0, mul_zero]
  have hprim_eq : ∀ (z1 z2 : K.rays c → ℤ), TauCeti.IsPrimitive z1 →
      TauCeti.IsPrimitive z2 → ∀ t : ℝ, 0 < t →
      (K.cellLattice c) z1 = t • (K.cellLattice c) z2 → z1 = z2 := by
    intro z1 z2 hz1 hz2 t ht hcast
    obtain ⟨ρ0, hρ0⟩ : ∃ ρ, z2 ρ ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hz2.ne_zero (funext fun ρ => hcon ρ)
    have hcoord : ∀ ρ, ((z1 ρ : ℤ) : ℝ) = t * ((z2 ρ : ℤ) : ℝ) := by
      intro ρ
      have h := congrFun hcast ρ
      exact h
    have hcast' : (z2 ρ0) • z1 = (z1 ρ0) • z2 := by
      funext ρ
      show (z2 ρ0) * (z1 ρ) = (z1 ρ0) * (z2 ρ)
      have h1 : (((z2 ρ0 * z1 ρ : ℤ)) : ℝ) = (((z1 ρ0 * z2 ρ : ℤ)) : ℝ) := by
        push_cast
        rw [hcoord ρ, hcoord ρ0]
        ring
      exact_mod_cast h1
    have hprod : 0 < (z1 ρ0) * (z2 ρ0) := by
      have h1 : (((z1 ρ0 * z2 ρ0 : ℤ)) : ℝ) =
          t * (((z2 ρ0 : ℤ) : ℝ) * ((z2 ρ0 : ℤ) : ℝ)) := by
        push_cast
        rw [hcoord ρ0]
        ring
      have h2 : (0 : ℝ) < t * (((z2 ρ0 : ℤ) : ℝ) * ((z2 ρ0 : ℤ) : ℝ)) := by
        apply mul_pos ht
        exact mul_self_pos.2 (by exact_mod_cast hρ0)
      rw [← h1] at h2
      exact_mod_cast h2
    by_cases hB : 0 < z2 ρ0
    · have hA : 0 < z1 ρ0 := (mul_pos_iff_of_pos_right hB).1 hprod
      exact TauCeti.IsPrimitive.eq_of_pos_zsmul_eq hz1 hz2 hB hA hcast'
    · have hBn : z2 ρ0 < 0 := by omega
      have hB' : 0 < -(z2 ρ0) := by omega
      have hA' : 0 < -(z1 ρ0) := by
        by_contra hcon
        push_neg at hcon
        have hA0 : 0 ≤ z1 ρ0 := by linarith [hcon]
        have hle0 : (z1 ρ0) * (z2 ρ0) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hA0 hBn.le
        linarith [hprod, hle0]
      have hcast'' : (-(z2 ρ0)) • z1 = (-(z1 ρ0)) • z2 := by
        rw [neg_smul, neg_smul, hcast']
      exact TauCeti.IsPrimitive.eq_of_pos_zsmul_eq hz1 hz2 hB' hA' hcast''
  have huniq_vw : ∀ (v'' : ToricRay κ0 → (K.rays c → ℤ)) (w'' : ToricRay κ0 → ℝ),
      (∀ i, ((K.cellLattice c) (v'' i), w'' i) ∈ i.toPointedCone) →
      (∀ i, TauCeti.IsPrimitive (v'' i)) → ∀ i, v'' i = v' i ∧ w'' i = w' i := by
    intro v'' w'' hmem'' hprim'' i
    obtain ⟨a, rfl⟩ := e.symm.surjective i
    rw [hvi a, hwi a]
    have hm := hmem'' (e.symm a)
    rw [hray_eq (e.symm a), Equiv.apply_symm_apply] at hm
    obtain ⟨s'', hs''0, hs''⟩ := PointedCone.mem_hull_singleton.1 hm
    obtain ⟨s', hs'0, hs'⟩ := PointedCone.mem_hull_singleton.1 (hmem_opt a)
    have hs'pos : 0 < s' := hs'0.lt_of_ne' (fun h0 => by
      have h1 : ((K.cellLattice c) (vopt a), wopt a) = 0 := by
        rw [← hs', h0, zero_smul]
      exact ((map_eq_zero_iff _ hinj).not.2 (hprim_opt a).ne_zero) (congrArg Prod.fst h1))
    have hs''pos : 0 < s'' := hs''0.lt_of_ne' (fun h0 => by
      have h1 : ((K.cellLattice c) (v'' (e.symm a)), w'' (e.symm a)) = 0 := by
        rw [← hs'', h0, zero_smul]
      exact ((map_eq_zero_iff _ hinj).not.2 (hprim'' (e.symm a)).ne_zero)
        (congrArg Prod.fst h1))
    have ht : (0 : ℝ) < s'' / s' := div_pos hs''pos hs'pos
    have hcast : (K.cellLattice c) (v'' (e.symm a)) =
        (s'' / s') • (K.cellLattice c) (vopt a) := by
      have h1 : (K.cellLattice c) (v'' (e.symm a)) = s'' • (fam a).1 :=
        congrArg Prod.fst hs''.symm
      have h2 : (K.cellLattice c) (vopt a) = s' • (fam a).1 :=
        congrArg Prod.fst hs'.symm
      rw [h1, h2, smul_smul, div_mul_cancel₀ _ hs'pos.ne']
    have hvveq : v'' (e.symm a) = vopt a :=
      hprim_eq _ _ (hprim'' (e.symm a)) (hprim_opt a) _ ht hcast
    have hsseq : s'' = s' := by
      have h1a : (K.cellLattice c) (v'' (e.symm a)) = s'' • (fam a).1 :=
        congrArg Prod.fst hs''.symm
      have h2a : (K.cellLattice c) (vopt a) = s' • (fam a).1 :=
        congrArg Prod.fst hs'.symm
      have h1 : s'' • (fam a).1 = s' • (fam a).1 := by
        rw [← h1a, hvveq, h2a]
      have hsub : (s'' - s') • (fam a).1 = 0 := by
        rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.1 hsub with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h (hfam1ne a)
    refine ⟨hvveq, ?_⟩
    have h3 : w'' (e.symm a) = s'' * (fam a).2 := congrArg Prod.snd hs''.symm
    have h4 : wopt a = s' * (fam a).2 := congrArg Prod.snd hs'.symm
    rw [h3, h4, hsseq]
  have hpsum : (∑ k : {k // k ∈ supp}, d k.1 • (K.cellLattice c) (v k.1)) = p.1 := by
    rw [hrelx]
    exact (sum_subtype_subset supp {k | k ≠ j} hsupp_sub
      (fun k => d k.1 • (K.cellLattice c) (v k.1)) (fun k hk => by
        have hd0 : d k.1 = 0 := by
          by_contra hd0
          exact hk hd0
        rw [hd0, zero_smul])).symm
  have huniq' : ∀ (v'' : ToricRay κ0 → (K.rays c → ℤ)) (w'' : ToricRay κ0 → ℝ)
      (r'' : ToricRay κ0 → ℝ),
      (∀ i, ((K.cellLattice c) (v'' i), w'' i) ∈ i.toPointedCone) →
      (∀ i, TauCeti.IsPrimitive (v'' i)) →
      (∑ i, r'' i • (K.cellLattice c) (v'' i) = 0) →
      (∃ i, r'' i ≠ 0) →
      (0 < ∑ i, r'' i * w'' i) →
      (∀ i, ¬ i.toPointedCone ≤ σ' → r'' i = 0) →
      ∃ l : ℝ, 0 < l ∧ ∀ i, r'' i = l * r' i := by
    intro v'' w'' r'' hmem'' hprim'' hsum'' _ hpos'' hsupp''
    have hvw := huniq_vw v'' w'' hmem'' hprim''
    set r''opt : Option {ρ // ρ ≠ j} → ℝ := fun a => r'' (e.symm a) with hr''def
    have hsum_opt : ∑ a, r''opt a • (K.cellLattice c) (vopt a) = 0 := by
      calc ∑ a, r''opt a • (K.cellLattice c) (vopt a)
          = ∑ i, r''opt (e i) • (K.cellLattice c) (vopt (e i)) :=
            (Equiv.sum_comp e _).symm
        _ = ∑ i, r'' i • (K.cellLattice c) (v'' i) := by
            apply Finset.sum_congr rfl
            intro i _
            obtain ⟨a, rfl⟩ := e.symm.surjective i
            rw [Equiv.apply_symm_apply, (hvw (e.symm a)).1, hvi a]
        _ = 0 := hsum''
    rw [Fintype.sum_option] at hsum_opt
    have hrc : ∀ ρ : {ρ // ρ ≠ j}, ρ.1 ∉ supp → r''opt (some ρ) = 0 := by
      intro ρ hρ
      apply hsupp''
      rw [hsupp_iff ρ]
      exact hρ
    have hrel0 : ∑ k : {k // k ∈ supp},
        (r''opt (some ⟨k.1, hsupp_sub k.2⟩) + r''opt none * lam⁻¹ * d k.1) •
          (K.cellLattice c) (v k.1) = 0 := by
      have h1 : r''opt none • (K.cellLattice c) (vopt none) +
          ∑ k : {k // k ∈ supp}, r''opt (some ⟨k.1, hsupp_sub k.2⟩) •
            (K.cellLattice c) (v k.1) = 0 := by
        have h2 : ∑ ρ : {ρ // ρ ≠ j}, r''opt (some ρ) • (K.cellLattice c) (vopt (some ρ)) =
            ∑ k : {k // k ∈ supp}, r''opt (some ⟨k.1, hsupp_sub k.2⟩) •
              (K.cellLattice c) (v k.1) :=
          sum_subtype_subset supp {k | k ≠ j} hsupp_sub
            (fun ρ => r''opt (some ρ) • (K.cellLattice c) (vopt (some ρ))) (fun ρ hρ => by
              rw [hrc ρ hρ, zero_smul])
        rw [h2] at hsum_opt
        exact hsum_opt
      have hcu : (K.cellLattice c) (vopt none) = lam⁻¹ • p.1 := hcell_opt none
      rw [hcu, smul_smul] at h1
      have h3 : ∀ k : {k // k ∈ supp},
          (r''opt (some ⟨k.1, hsupp_sub k.2⟩) + r''opt none * lam⁻¹ * d k.1) •
            (K.cellLattice c) (v k.1) =
          r''opt (some ⟨k.1, hsupp_sub k.2⟩) • (K.cellLattice c) (v k.1) +
            (r''opt none * lam⁻¹) • (d k.1 • (K.cellLattice c) (v k.1)) := by
        intro k
        rw [add_smul, smul_smul]
      rw [Finset.sum_congr rfl (fun k _ => h3 k), Finset.sum_add_distrib,
        ← Finset.smul_sum, hpsum]
      rw [add_comm] at h1
      exact h1
    have hcoeff : ∀ k : {k // k ∈ supp},
        r''opt (some ⟨k.1, hsupp_sub k.2⟩) + r''opt none * lam⁻¹ * d k.1 = 0 := by
      have hsupp_ne : supp ≠ Set.univ := by
        intro h
        have hj' : j ∈ supp := h.symm ▸ Set.mem_univ j
        exact hjsupp hj'
      exact Fintype.linearIndependent_iff.1
        (circuit_x_linearIndependent_subtype B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
          hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique supp hsupp_ne)
        (fun k => r''opt (some ⟨k.1, hsupp_sub k.2⟩) + r''opt none * lam⁻¹ * d k.1) hrel0
    obtain ⟨l, hl⟩ : ∃ l : ℝ, r''opt none = l * (ε * (-lam)) :=
      ⟨r''opt none / (ε * (-lam)),
        (div_mul_cancel₀ _ (mul_ne_zero hε0 (neg_ne_zero.2 hlam.ne'))).symm⟩
    have hεl : l * ε = -(r''opt none * lam⁻¹) := by
      have h1 : (l * ε) * lam = -(r''opt none) := by
        have h2 : l * (ε * (-lam)) = -((l * ε) * lam) := by ring
        rw [h2] at hl
        linarith [hl]
      calc l * ε = ((l * ε) * lam) * lam⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hlam.ne', mul_one]
        _ = -(r''opt none) * lam⁻¹ := by rw [h1]
        _ = -(r''opt none * lam⁻¹) := by rw [neg_mul]
    have hpt : ∀ a, r''opt a = l * (ε * r0opt a) := by
      intro a
      cases a with
      | none =>
        show r''opt none = l * (ε * (-lam))
        exact hl
      | some ρ =>
        show r''opt (some ρ) = l * (ε * d ρ.1)
        by_cases hρ : ρ.1 ∈ supp
        · have hc : r''opt (some ρ) + r''opt none * lam⁻¹ * d ρ.1 = 0 :=
            hcoeff ⟨ρ.1, hρ⟩
          have h2 : l * (ε * d ρ.1) = -(r''opt none * lam⁻¹ * d ρ.1) := by
            rw [← mul_assoc, hεl]; ring
          rw [h2]
          linarith [hc]
        · have hd0 : d ρ.1 = 0 := by
            by_contra hd0; exact hρ hd0
          rw [hrc ρ hρ, hd0]
          simp
    have hlr : ∀ i, r'' i = l * r' i := by
      intro i
      obtain ⟨a, rfl⟩ := e.symm.surjective i
      rw [hri a]
      exact hpt a
    have hlpos : 0 < l := by
      have hsumw : (∑ i, r'' i * w'' i) =
          l * (ε * ((∑ ρ : {ρ // ρ ≠ j}, d ρ.1 * w ρ.1) - p.2)) := by
        calc (∑ i, r'' i * w'' i) = ∑ i, r'' i * w' i :=
              Finset.sum_congr rfl (fun i _ => by rw [(hvw i).2])
          _ = ∑ i, (l * r' i) * w' i :=
              Finset.sum_congr rfl (fun i _ => by rw [hlr i])
          _ = l * (∑ i, r' i * w' i) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun i _ => by ring)
          _ = l * (ε * ((∑ ρ : {ρ // ρ ≠ j}, d ρ.1 * w ρ.1) - p.2)) := by
              rw [hsumr']
      rw [hsumw] at hpos''
      exact (mul_pos_iff_of_pos_right hεS0).1 hpos''
    exact ⟨l, hlpos, hlr⟩
  have hsign : (∀ i, i.toPointedCone ≤ ζ → 0 ≤ r' i) ∨
      (∀ i, i.toPointedCone ≤ ζ → r' i ≤ 0) := by
    have hnone : ¬ (e.symm none).toPointedCone ≤ ζ := by
      intro hle
      have hpζ : p ∈ ζ := by
        have h1 : p ∈ (e.symm none).toPointedCone := by
          rw [hray_eq (e.symm none), Equiv.apply_symm_apply]
          exact PointedCone.subset_hull (Set.mem_singleton p)
        exact hle h1
      exact hp_notin_span (Submodule.subset_span hpζ)
    have hsome : ∀ ρ : {ρ // ρ ≠ j}, r' (e.symm (some ρ)) = ε * d ρ.1 := by
      intro ρ
      rw [hri (some ρ)]
    rcases hεsign with hsign0 | hsign0
    · refine Or.inl (fun i hi => ?_)
      obtain ⟨a, rfl⟩ := e.symm.surjective i
      cases a with
      | none => exact (hnone hi).elim
      | some ρ =>
        rw [hsome ρ]
        exact hsign0 ρ.1 ρ.2
    · refine Or.inr (fun i hi => ?_)
      obtain ⟨a, rfl⟩ := e.symm.surjective i
      cases a with
      | none => exact (hnone hi).elim
      | some ρ =>
        rw [hsome ρ]
        exact hsign0 ρ.1 ρ.2
  rw [ConeComplex.Cobordism.isCodefiniteInFan_iff]
  exact ⟨hζface, hζindep, hdepκ, hκsim,
    ⟨σ', ⟨hσ'min, hσ'face⟩, fun σ'' hσ'' => huniq σ'' hσ''⟩,
    σ', hσ'min, hσ'face, v', w', r', hv'mem, hprim', hsum', hne', hpos', hsupp', huniq',
    hsign⟩

end CircuitContext

/-- Circuit centers (Abramovich, Matsuki, Rashid, Definition 5.6, Lemmas 5.7 and 5.8).
`B` is a simplicial cobordism over `K`, `σ` a circuit in the fan over `c`, `vᵢ` the primitive
projected generators on the rays `ρᵢ`, `(vᵢ, wᵢ) ∈ ρᵢ`, and `Σ rᵢ vᵢ = 0` the nontrivial
relation normalised so that `Σ rᵢ wᵢ > 0`, `max |rᵢ| = 1` and unique up to a positive
scalar. Then `|rᵢ| = 1` exactly when the face omitting `ρᵢ` has `π`-multiplicity
`hσ = piTopMultiplicity (K.cellLattice c) σ`. The centers `Ctr₋` and `Ctr₊`, as lattice
sums over `rᵢ < 0` and `rᵢ > 0`, lie in the relative interior of `π(σ) = σ.map fst`, so the
midray points `Mid(σ, l±)` lie in the relative interior of `σ`. For the star subdivisions
`σ' = Mid(σ, l±)·σ`, every codimension-one face `ζ` of `σ` of maximal multiplicity, still a
cone of the subdivision, is codefinite with respect to the unique maximal cone of `σ'`
containing `ζ`: maximality and uniqueness are taken among the cones of the subdivision
contained in `σ` (`κ ≤ σ`), not in the whole subdivided fan. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center"]
theorem ConeComplex.Cobordism.circuit_center
    {K : ConeComplex.{u}} (B : K.Cobordism) (c : K.Cell)
    (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
    [Fintype (ToricRay σ)] [DecidableEq (ToricRay σ)]
    (hσ_mem : σ ∈ (B.fan c).cones)
    (hσ_simp : σ.IsSimplicial)
    (hσ_circuit : B.IsCircuit c σ)
    (hσ_dep : IsPiDependent σ)
    (v : ToricRay σ → (K.rays c → ℤ))
    (w : ToricRay σ → ℝ)
    (r : ToricRay σ → ℝ)
    (hv_mem : ∀ i : ToricRay σ, ((K.cellLattice c) (v i), w i) ∈ i.toPointedCone)
    (hv_prim : ∀ i : ToricRay σ, TauCeti.IsPrimitive (v i))
    (hr_sum : ∑ i : ToricRay σ, r i • (K.cellLattice c) (v i) = 0)
    (hr_ne : ∃ i : ToricRay σ, r i ≠ 0)
    (hr_pos : 0 < ∑ i : ToricRay σ, r i * w i)
    (hr_max : ∀ i : ToricRay σ, |r i| ≤ 1)
    (hr_max_one : ∃ i : ToricRay σ, |r i| = 1)
    (hr_unique : ∀ (v' : ToricRay σ → (K.rays c → ℤ)) (w' : ToricRay σ → ℝ)
      (r' : ToricRay σ → ℝ),
      (∀ i : ToricRay σ, ((K.cellLattice c) (v' i), w' i) ∈ i.toPointedCone) →
      (∀ i : ToricRay σ, TauCeti.IsPrimitive (v' i)) →
      (∑ i : ToricRay σ, r' i • (K.cellLattice c) (v' i) = 0) →
      (∃ i : ToricRay σ, r' i ≠ 0) →
      (0 < ∑ i : ToricRay σ, r' i * w' i) →
      ∃ l : ℝ, 0 < l ∧ ∀ i : ToricRay σ, r' i = l * r i) :
    (∀ i : ToricRay σ, |r i| = 1 ↔
      ∃ ζ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
        ζ.IsFaceOf σ ∧ ζ ≠ σ ∧ ¬ IsPiDependent ζ ∧
        ¬ (i.toPointedCone ≤ ζ) ∧
        (∀ j : ToricRay σ, j ≠ i → j.toPointedCone ≤ ζ) ∧
        Maximal (fun γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) => γ.IsFaceOf σ ∧ γ ≠ σ) ζ ∧
        piMultiplicity (K.cellLattice c) ζ = piTopMultiplicity (K.cellLattice c) σ)
    ∧
    (((K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).1 ∈
        intrinsicInterior ℝ
          ((σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :
            PointedCone ℝ (K.rays c → ℝ)) : Set (K.rays c → ℝ)))
      ∧ ((K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).2 ∈
        intrinsicInterior ℝ
          ((σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :
            PointedCone ℝ (K.rays c → ℝ)) : Set (K.rays c → ℝ))))
    ∧
    ((∃ p ∈ midray σ ((K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).1),
      p ∈ intrinsicInterior ℝ (σ : Set ((K.rays c → ℝ) × ℝ)))
      ∧ (∃ p ∈ midray σ ((K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).2),
        p ∈ intrinsicInterior ℝ (σ : Set ((K.rays c → ℝ) × ℝ))))
    ∧
    (∃ Φ' : TauCeti.Toric.Fan (K.heightLattice c),
      ∃ p : ((K.rays c → ℝ) × ℝ),
        p ∈ midray σ ((K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).1) ∧
        p ∈ intrinsicInterior ℝ (σ : Set ((K.rays c → ℝ) × ℝ)) ∧
        IsFanRationalStarSubdivision (B.fan c) Φ' σ p ∧
        ∀ ζ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
          ζ.IsFaceOf σ → ζ ≠ σ → ¬ IsPiDependent ζ →
          Maximal (fun γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) => γ.IsFaceOf σ ∧ γ ≠ σ) ζ →
          piMultiplicity (K.cellLattice c) ζ = piTopMultiplicity (K.cellLattice c) σ →
          ζ ∈ Φ'.cones →
          (∃! κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
            ∃ hκ : κ ∈ Φ'.cones,
            κ ≤ σ ∧
            Maximal (fun κ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
              κ' ∈ Φ'.cones ∧ κ' ≤ σ ∧ ζ.IsFaceOf κ') κ) ∧
          ∀ κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
            ∀ hκ : κ ∈ Φ'.cones,
            κ ≤ σ →
            Maximal (fun κ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
              κ' ∈ Φ'.cones ∧ κ' ≤ σ ∧ ζ.IsFaceOf κ') κ →
            ConeComplex.Cobordism.IsCodefiniteInFan c Φ' κ ζ hκ)
    ∧
    (∃ Φ' : TauCeti.Toric.Fan (K.heightLattice c),
      ∃ p : ((K.rays c → ℝ) × ℝ),
        p ∈ midray σ ((K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).2) ∧
        p ∈ intrinsicInterior ℝ (σ : Set ((K.rays c → ℝ) × ℝ)) ∧
        IsFanRationalStarSubdivision (B.fan c) Φ' σ p ∧
        ∀ ζ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
          ζ.IsFaceOf σ → ζ ≠ σ → ¬ IsPiDependent ζ →
          Maximal (fun γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) => γ.IsFaceOf σ ∧ γ ≠ σ) ζ →
          piMultiplicity (K.cellLattice c) ζ = piTopMultiplicity (K.cellLattice c) σ →
          ζ ∈ Φ'.cones →
          (∃! κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
            ∃ hκ : κ ∈ Φ'.cones,
            κ ≤ σ ∧
            Maximal (fun κ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
              κ' ∈ Φ'.cones ∧ κ' ≤ σ ∧ ζ.IsFaceOf κ') κ) ∧
          ∀ κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
            ∀ hκ : κ ∈ Φ'.cones,
            κ ≤ σ →
            Maximal (fun κ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
              κ' ∈ Φ'.cones ∧ κ' ≤ σ ∧ ζ.IsFaceOf κ') κ →
            ConeComplex.Cobordism.IsCodefiniteInFan c Φ' κ ζ hκ) := by
  classical
  choose gen hgen using fun i : ToricRay σ => exists_mem_toricRay_ne_zero i
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  haveI : Fintype (K.rays c) := Fintype.ofFinite _
  have hsal := circuit_salient B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
    hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  have hrj0 : ∀ j, r j ≠ 0 := fun j => circuit_r_ne_zero B c σ hσ_mem hσ_simp hσ_circuit
    hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique j
  have hr_max_one_c := hr_max_one
  obtain ⟨i1, hi1⟩ := hr_max_one_c
  have hrat_r : ∀ j, ∃ q : ℚ, r j = (q : ℝ) := by
    intro j
    obtain ⟨q, hq⟩ := circuit_ratio_rat B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique i1 j
    rcases abs_cases (r i1) with ⟨h2, -⟩ | ⟨h2, -⟩
    · have h3 : r i1 = 1 := h2.symm.trans hi1
      exact ⟨q, by rw [hq, h3]; simp⟩
    · have h3 : r i1 = -1 := by
        rw [hi1] at h2
        linarith [h2]
      exact ⟨-q, by rw [hq, h3]; simp⟩
  obtain ⟨hpos_ex, hneg_ex⟩ := circuit_exists_pos_neg B c σ hσ_mem hσ_simp hσ_circuit
    hσ_dep v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
  set cc1 : ToricRay σ → ℝ :=
    fun j => (if r j < 0 then (1 : ℝ) else 0) + (1 / 2) * r j with hcc1def
  set cc2 : ToricRay σ → ℝ :=
    fun j => (if 0 < r j then (1 : ℝ) else 0) - (1 / 2) * r j with hcc2def
  have hcc1 : ∀ j, 0 < cc1 j := by
    intro j
    have hle := hr_max j
    show 0 < (if r j < 0 then (1 : ℝ) else 0) + (1 / 2) * r j
    by_cases hj : r j < 0
    · simp only [hj, if_true]
      have h1 := (abs_le.1 hle).1
      linarith
    · simp only [hj, if_false, zero_add]
      have hpos : 0 < r j := lt_of_le_of_ne' (le_of_not_gt hj) (hrj0 j)
      linarith
  have hcc2 : ∀ j, 0 < cc2 j := by
    intro j
    have hle := hr_max j
    show 0 < (if 0 < r j then (1 : ℝ) else 0) - (1 / 2) * r j
    by_cases hj : 0 < r j
    · simp only [hj, if_true]
      have h1 := (abs_le.1 hle).2
      linarith
    · simp only [hj, if_false, zero_sub]
      have hneg : r j < 0 := lt_of_le_of_ne (le_of_not_gt hj) (hrj0 j)
      linarith
  have hcent1 : (K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).1 =
      ∑ j, (if r j < 0 then (1 : ℝ) else 0) • (K.cellLattice c) (v j) := by
    have h1 : (ConeComplex.Cobordism.circuitCenters c σ v r).1 =
        ∑ j, if r j < 0 then v j else 0 := by
      simpa using congrArg Prod.fst (ConeComplex.Cobordism.circuitCenters_def c σ v r)
    rw [h1, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : r j < 0 <;> simp [hj]
  have hcent2 : (K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).2 =
      ∑ j, (if 0 < r j then (1 : ℝ) else 0) • (K.cellLattice c) (v j) := by
    have h1 : (ConeComplex.Cobordism.circuitCenters c σ v r).2 =
        ∑ j, if 0 < r j then v j else 0 := by
      simpa using congrArg Prod.snd (ConeComplex.Cobordism.circuitCenters_def c σ v r)
    rw [h1, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : 0 < r j <;> simp [hj]
  have hsum1 : ∑ j, cc1 j • (K.cellLattice c) (v j) =
      (K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).1 := by
    rw [hcent1]
    have h2 : ∀ j, cc1 j • (K.cellLattice c) (v j) =
        (if r j < 0 then (1 : ℝ) else 0) • (K.cellLattice c) (v j) +
          ((1 / 2 : ℝ)) • (r j • (K.cellLattice c) (v j)) := by
      intro j
      show ((if r j < 0 then (1 : ℝ) else 0) + (1 / 2) * r j) •
          (K.cellLattice c) (v j) = _
      rw [add_smul]
      congr 1
      exact (smul_smul (1 / 2) (r j) _).symm
    rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_add_distrib, ← Finset.smul_sum,
      hr_sum, smul_zero, add_zero]
  have hsum2 : ∑ j, cc2 j • (K.cellLattice c) (v j) =
      (K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).2 := by
    rw [hcent2]
    have h2 : ∀ j, cc2 j • (K.cellLattice c) (v j) =
        (if 0 < r j then (1 : ℝ) else 0) • (K.cellLattice c) (v j) -
          ((1 / 2 : ℝ)) • (r j • (K.cellLattice c) (v j)) := by
      intro j
      show ((if 0 < r j then (1 : ℝ) else 0) - (1 / 2) * r j) •
          (K.cellLattice c) (v j) = _
      rw [sub_smul]
      congr 1
      exact (smul_smul (1 / 2) (r j) _).symm
    rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_sub_distrib, ← Finset.smul_sum,
      hr_sum, smul_zero, sub_zero]
  have hrat1 : ∀ j, ∃ q : ℚ, cc1 j = (q : ℝ) := by
    intro j
    obtain ⟨q, hq⟩ := hrat_r j
    refine ⟨(if r j < 0 then (1 : ℚ) else 0) + q / 2, ?_⟩
    show (if r j < 0 then (1 : ℝ) else 0) + (1 / 2) * r j = _
    by_cases hj : r j < 0
    · rw [if_pos hj, if_pos hj]
      push_cast
      rw [hq]; ring
    · rw [if_neg hj, if_neg hj]
      push_cast
      rw [hq]; ring
  have hrat2 : ∀ j, ∃ q : ℚ, cc2 j = (q : ℝ) := by
    intro j
    obtain ⟨q, hq⟩ := hrat_r j
    refine ⟨(if 0 < r j then (1 : ℚ) else 0) - q / 2, ?_⟩
    show (if 0 < r j then (1 : ℝ) else 0) - (1 / 2) * r j = _
    by_cases hj : 0 < r j
    · rw [if_pos hj, if_pos hj]
      push_cast
      rw [hq]; ring
    · rw [if_neg hj, if_neg hj]
      push_cast
      rw [hq]; ring
  have hz1 : (ConeComplex.Cobordism.circuitCenters c σ v r).1 ≠ 0 := by
    intro hz
    have hsum0 : ∑ j, cc1 j • (K.cellLattice c) (v j) = 0 := by
      rw [hsum1, hz]
      simp
    obtain ⟨l, hl⟩ := circuit_relation_eq_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique cc1 hsum0
    have hpos_ex_c := hpos_ex
    have hneg_ex_c := hneg_ex
    obtain ⟨jp, hjp⟩ := hpos_ex_c
    obtain ⟨jn, hjn⟩ := hneg_ex_c
    have hccjp : cc1 jp = (1 / 2) * r jp := by
      show (if r jp < 0 then (1 : ℝ) else 0) + (1 / 2) * r jp = (1 / 2) * r jp
      rw [if_neg (not_lt.2 hjp.le), zero_add]
    have hccjn : cc1 jn = 1 + (1 / 2) * r jn := by
      show (if r jn < 0 then (1 : ℝ) else 0) + (1 / 2) * r jn = 1 + (1 / 2) * r jn
      rw [if_pos hjn]
    have hlp : (1 / 2) * r jp = l * r jp := by rw [← hccjp]; exact hl jp
    have hln : 1 + (1 / 2) * r jn = l * r jn := by rw [← hccjn]; exact hl jn
    have hl2 : l = 1 / 2 := (mul_right_cancel₀ (hrj0 jp) hlp).symm
    rw [hl2] at hln
    linarith [hln]
  have hz2 : (ConeComplex.Cobordism.circuitCenters c σ v r).2 ≠ 0 := by
    intro hz
    have hsum0 : ∑ j, cc2 j • (K.cellLattice c) (v j) = 0 := by
      rw [hsum2, hz]
      simp
    obtain ⟨l, hl⟩ := circuit_relation_eq_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique cc2 hsum0
    have hpos_ex_c := hpos_ex
    have hneg_ex_c := hneg_ex
    obtain ⟨jp, hjp⟩ := hpos_ex_c
    obtain ⟨jn, hjn⟩ := hneg_ex_c
    have hccjp : cc2 jp = 1 - (1 / 2) * r jp := by
      show (if 0 < r jp then (1 : ℝ) else 0) - (1 / 2) * r jp = 1 - (1 / 2) * r jp
      rw [if_pos hjp]
    have hccjn : cc2 jn = -((1 / 2) * r jn) := by
      show (if 0 < r jn then (1 : ℝ) else 0) - (1 / 2) * r jn = -((1 / 2) * r jn)
      rw [if_neg (not_lt.2 hjn.le)]
      simp
    have hlp : 1 - (1 / 2) * r jp = l * r jp := by rw [← hccjp]; exact hl jp
    have hln : (-(1 / 2)) * r jn = l * r jn := by linarith [hl jn, hccjn]
    have hl2 : l = -(1 / 2) := (mul_right_cancel₀ (hrj0 jn) hln).symm
    rw [hl2] at hlp
    linarith [hlp]
  have hone1 : ∀ j0, |r j0| = 1 → ∀ i, i ≠ j0 → cc1 j0 * r i / r j0 - cc1 i ≤ 0 := by
    intro j0 hj0 i _
    have hrj01 : r j0 = 1 ∨ r j0 = -1 := by
      rcases abs_cases (r j0) with ⟨h2, -⟩ | ⟨h2, -⟩
      · exact Or.inl (h2.symm.trans hj0)
      · refine Or.inr ?_
        rw [hj0] at h2
        linarith [h2]
    have hkey : cc1 j0 * r i / r j0 - cc1 i =
        (if r j0 < 0 then (1 : ℝ) else 0) * (r i / r j0) -
          (if r i < 0 then (1 : ℝ) else 0) := by
      have e2 : ((1 / 2 : ℝ) * r j0) * r i / r j0 = (1 / 2) * r i := by
        rw [div_eq_iff (hrj0 j0)]; ring
      have e1 : ((if r j0 < 0 then (1 : ℝ) else 0) + (1 / 2) * r j0) * r i / r j0 =
          (if r j0 < 0 then (1 : ℝ) else 0) * (r i / r j0) + (1 / 2) * r i := by
        calc ((if r j0 < 0 then (1 : ℝ) else 0) + (1 / 2) * r j0) * r i / r j0
            = (if r j0 < 0 then (1 : ℝ) else 0) * r i / r j0 +
              ((1 / 2) * r j0) * r i / r j0 := by rw [add_mul, add_div]
          _ = (if r j0 < 0 then (1 : ℝ) else 0) * (r i / r j0) + (1 / 2) * r i := by
              rw [mul_div_assoc, e2]
      show ((if r j0 < 0 then (1 : ℝ) else 0) + (1 / 2) * r j0) * r i / r j0 -
          ((if r i < 0 then (1 : ℝ) else 0) + (1 / 2) * r i) = _
      rw [e1]; ring
    rw [hkey]
    have hle := hr_max i
    rcases hrj01 with h | h
    · rw [h, if_neg (show ¬((1 : ℝ) < 0) by norm_num), zero_mul, zero_sub]
      by_cases hi2 : r i < 0 <;> simp [hi2]
    · rw [h, if_pos (show (-1 : ℝ) < 0 by norm_num), one_mul]
      by_cases hi2 : r i < 0
      · rw [if_pos hi2]
        have h1 := (abs_le.1 hle).1
        linarith [h1]
      · rw [if_neg hi2]
        have h2 : 0 ≤ r i := le_of_not_gt hi2
        linarith [h2]
  have hone2 : ∀ j0, |r j0| = 1 → ∀ i, i ≠ j0 → cc2 j0 * r i / r j0 - cc2 i ≤ 0 := by
    intro j0 hj0 i _
    have hrj01 : r j0 = 1 ∨ r j0 = -1 := by
      rcases abs_cases (r j0) with ⟨h2, -⟩ | ⟨h2, -⟩
      · exact Or.inl (h2.symm.trans hj0)
      · refine Or.inr ?_
        rw [hj0] at h2
        linarith [h2]
    have hkey : cc2 j0 * r i / r j0 - cc2 i =
        (if 0 < r j0 then (1 : ℝ) else 0) * (r i / r j0) -
          (if 0 < r i then (1 : ℝ) else 0) := by
      have e2 : ((1 / 2 : ℝ) * r j0) * r i / r j0 = (1 / 2) * r i := by
        rw [div_eq_iff (hrj0 j0)]; ring
      have e1 : ((if 0 < r j0 then (1 : ℝ) else 0) - (1 / 2) * r j0) * r i / r j0 =
          (if 0 < r j0 then (1 : ℝ) else 0) * (r i / r j0) - (1 / 2) * r i := by
        calc ((if 0 < r j0 then (1 : ℝ) else 0) - (1 / 2) * r j0) * r i / r j0
            = (if 0 < r j0 then (1 : ℝ) else 0) * r i / r j0 -
              ((1 / 2) * r j0) * r i / r j0 := by rw [sub_mul, sub_div]
          _ = (if 0 < r j0 then (1 : ℝ) else 0) * (r i / r j0) - (1 / 2) * r i := by
              rw [mul_div_assoc, e2]
      show ((if 0 < r j0 then (1 : ℝ) else 0) - (1 / 2) * r j0) * r i / r j0 -
          ((if 0 < r i then (1 : ℝ) else 0) - (1 / 2) * r i) = _
      rw [e1]; ring
    rw [hkey]
    have hle := hr_max i
    rcases hrj01 with h | h
    · rw [h, if_pos (show (0 : ℝ) < 1 by norm_num), one_mul]
      by_cases hi2 : 0 < r i
      · rw [if_pos hi2]
        have h1 := (abs_le.1 hle).2
        linarith [h1]
      · rw [if_neg hi2]
        have h2 : r i ≤ 0 := le_of_not_gt hi2
        linarith [h2]
    · rw [h, if_neg (show ¬((0 : ℝ) < -1) by norm_num), zero_mul, zero_sub]
      by_cases hi2 : 0 < r i <;> simp [hi2]
  have hintr : ∀ (p : (K.rays c → ℝ) × ℝ) (b : ToricRay σ → ℝ), (∀ j, 0 < b j) →
      p = ∑ j, b j • ((K.cellLattice c) (v j), w j) →
      p ∈ intrinsicInterior ℝ (σ : Set ((K.rays c → ℝ) × ℝ)) := by
    intro p b hb hp
    obtain ⟨α, hαpos, hα⟩ := circuit_rayGen_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hgen
    have hσeq : σ = PointedCone.hull ℝ (Set.range gen) :=
      hull_range_rayGen_of_isSimplicial hσ_simp hsal hgen
    have hprep : p = ∑ j, (b j * α j) • gen j := by
      rw [hp]
      exact Finset.sum_congr rfl (fun j _ => by rw [hα j, smul_smul])
    haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
    haveI : Fintype (K.rays c) := Fintype.ofFinite _
    have h2 : (∑ j, (b j * α j) • gen j) ∈ intrinsicInterior ℝ
        ((PointedCone.hull ℝ (Set.range gen) : PointedCone ℝ _) :
          Set _) :=
      mem_intrinsicInterior_hull_of_pos gen (fun j => b j * α j)
        (fun j => mul_pos (hb j) (hαpos j))
    rw [← hprep] at h2
    exact hσeq.symm ▸ h2
  have part45 : ∀ (cc : ToricRay σ → ℝ) (z : K.rays c → ℤ),
      (∀ j, 0 < cc j) →
      (∑ j, cc j • (K.cellLattice c) (v j) = (K.cellLattice c) z) →
      (∀ j, ∃ q : ℚ, cc j = (q : ℝ)) →
      z ≠ 0 →
      (∀ j0, |r j0| = 1 → ∀ i, i ≠ j0 → cc j0 * r i / r j0 - cc i ≤ 0) →
      ∃ Φ' : TauCeti.Toric.Fan (K.heightLattice c), ∃ p : ((K.rays c → ℝ) × ℝ),
        p ∈ midray σ ((K.cellLattice c) z) ∧
        p ∈ intrinsicInterior ℝ (σ : Set ((K.rays c → ℝ) × ℝ)) ∧
        IsFanRationalStarSubdivision (B.fan c) Φ' σ p ∧
        ∀ ζ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
          ζ.IsFaceOf σ → ζ ≠ σ → ¬ IsPiDependent ζ →
          Maximal (fun γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) => γ.IsFaceOf σ ∧ γ ≠ σ) ζ →
          piMultiplicity (K.cellLattice c) ζ = piTopMultiplicity (K.cellLattice c) σ →
          ζ ∈ Φ'.cones →
          (∃! κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
            ∃ hκ : κ ∈ Φ'.cones,
            κ ≤ σ ∧
            Maximal (fun κ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
              κ' ∈ Φ'.cones ∧ κ' ≤ σ ∧ ζ.IsFaceOf κ') κ) ∧
          ∀ κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
            ∀ hκ : κ ∈ Φ'.cones,
            κ ≤ σ →
            Maximal (fun κ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
              κ' ∈ Φ'.cones ∧ κ' ≤ σ ∧ ζ.IsFaceOf κ') κ →
            ConeComplex.Cobordism.IsCodefiniteInFan c Φ' κ ζ hκ := by
    intro cc z hcc hcn hrat_cc hz0 hone
    obtain ⟨p, b, hb, hp, hpmid, hp1, ⟨nhat, kk, hkk, hnhat⟩⟩ :=
      circuit_exists_midpoint B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
        hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique ((K.cellLattice c) z) cc hcc hcn
        hrat_r hrat_cc ⟨z, rfl⟩
    have hinj : Function.Injective (K.cellLattice c) :=
      circuit_cellLattice_injective B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
        hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
    have hp1z : (K.cellLattice c) z ≠ 0 := (map_eq_zero_iff _ hinj).not.2 hz0
    have hp0 : p ≠ 0 := by
      intro hpz
      apply hp1z
      rw [← hp1, hpz]
      rfl
    have hnhat1 : (K.cellLattice c) nhat.1 = (kk : ℝ) • p.1 := congrArg Prod.fst hnhat
    have hnhat10 : nhat.1 ≠ 0 := by
      intro h0
      have h1 : (kk : ℝ) • p.1 = 0 := by
        rw [← hnhat1, h0]
        simp
      rcases smul_eq_zero.1 h1 with h | h
      · exact (Nat.cast_ne_zero.2 hkk) h
      · rw [hp1] at h
        exact hp1z h
    have hprim : ∃ u : K.rays c → ℤ, ∃ lam : ℝ, TauCeti.IsPrimitive u ∧ 0 < lam ∧
        p.1 = lam • (K.cellLattice c) u := by
      obtain ⟨d, u, hd, hu, hdu⟩ := TauCeti.exists_eq_zsmul_isPrimitive hnhat10
      refine ⟨u, (kk : ℝ)⁻¹ * (d : ℝ), hu,
        mul_pos (inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hkk))
          (by exact_mod_cast hd), ?_⟩
      have hcelld : (K.cellLattice c) nhat.1 = (d : ℝ) • (K.cellLattice c) u := by
        rw [hdu, map_zsmul, ← Int.cast_smul_eq_zsmul (R := ℝ)]
      calc p.1 = (kk : ℝ)⁻¹ • ((kk : ℝ) • p.1) := by
            rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hkk), one_smul]
        _ = (kk : ℝ)⁻¹ • ((d : ℝ) • (K.cellLattice c) u) := by rw [← hnhat1, hcelld]
        _ = ((kk : ℝ)⁻¹ * (d : ℝ)) • (K.cellLattice c) u := smul_smul _ _ _
    have hpσ : p ∈ intrinsicInterior ℝ (σ : Set ((K.rays c → ℝ) × ℝ)) := hintr p b hb hp
    obtain ⟨Φ', hstar, hclass⟩ := circuit_exists_fan B c σ hσ_mem hσ_simp hσ_circuit hσ_dep
      v w r hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique p hp0 b hb hp
      ⟨nhat, kk, hkk, hnhat⟩
    refine ⟨Φ', p, hpmid, hpσ, hstar, ?_⟩
    intro ζ hζface hζne hζndep hζmax hζmult _
    obtain ⟨j1, hj1abs, hζeq⟩ : ∃ j1, |r j1| = 1 ∧ ζ = faceOfRays σ {i | i ≠ j1} := by
      have hζeqS : ζ = faceOfRays σ {i | gen i ∈ ζ} :=
        circuit_face_eq_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
          hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hζface hgen
      obtain ⟨j1, hj1⟩ : ∃ j, j ∉ ({i | gen i ∈ ζ} : Set (ToricRay σ)) := by
        by_contra hcon
        push_neg at hcon
        apply hζne
        rw [hζeqS, Set.eq_univ_of_forall hcon, faceOfRays_univ hσ_simp hsal]
      have hSeq : ({i | gen i ∈ ζ} : Set (ToricRay σ)) = {i | i ≠ j1} := by
        apply Set.Subset.antisymm
        · intro i hi
          by_contra hi1
          have hij : i = j1 := by
            by_contra hne
            exact hi1 hne
          subst hij
          exact hj1 hi
        · intro i hi
          have hle1 : ζ ≤ faceOfRays σ {i | i ≠ j1} := by
            rw [hζeqS]
            refine pointedHull_le_of_subset (fun y hy => ?_)
            obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.mp hy
            have hkne : k ≠ j1 := fun hkj => hj1 (hkj ▸ hk)
            exact (toricRay_le_faceOfRays_iff hσ_simp hsal {i | i ≠ j1} k).2 hkne hyk
          have hP : (fun γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
              γ.IsFaceOf σ ∧ γ ≠ σ) (faceOfRays σ {i | i ≠ j1}) := by
            refine ⟨faceOfRays_isFaceOf hσ_simp hsal _, ?_⟩
            intro heq
            have hmem1 : gen j1 ∈ faceOfRays σ {i | i ≠ j1} :=
              (congrArg (fun C : PointedCone ℝ ((K.rays c → ℝ) × ℝ) => gen j1 ∈ C)
                heq.symm) ▸ j1.val.isFaceOf.le ((hgen j1).1)
            exact (rayGen_mem_faceOfRays_iff hσ_simp hsal {i | i ≠ j1} j1 hgen).1 hmem1 rfl
          have heq := hζmax.2 hP hle1
          exact heq ((rayGen_mem_faceOfRays_iff hσ_simp hsal {i | i ≠ j1} i hgen).2 hi)
      refine ⟨j1, ?_, by rw [hζeqS, hSeq]⟩
      refine (circuit_mult_criterion B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
        hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique j1).2
        ⟨ζ, hζface, hζne, hζndep, ?_, ?_, hζmax, hζmult⟩
      · intro hle
        apply hj1
        have h1 : j1.toPointedCone ≤ faceOfRays σ {i | gen i ∈ ζ} :=
          hle.trans hζeqS.le
        exact (toricRay_le_faceOfRays_iff hσ_simp hsal {i | gen i ∈ ζ} j1).1 h1
      · intro j2 hj2
        have hj2' : j2 ∈ ({i | gen i ∈ ζ} : Set (ToricRay σ)) := by
          rw [hSeq]
          exact hj2
        have h1 : j2.toPointedCone ≤ faceOfRays σ {i | gen i ∈ ζ} :=
          (toricRay_le_faceOfRays_iff hσ_simp hsal {i | gen i ∈ ζ} j2).2 hj2'
        exact h1.trans hζeqS.ge
    set κstar : PointedCone ℝ ((K.rays c → ℝ) × ℝ) :=
      ζ ⊔ PointedCone.hull ℝ {p} with hκstardef
    have hpσmem : p ∈ σ := by
      rw [hp]
      exact Submodule.sum_mem _ (fun j _ => σ.smul_mem (hb j).le
        (j.val.isFaceOf.le (hv_mem j)))
    have hκstarmem : κstar ∈ Φ'.cones := by
      obtain ⟨_, _, _, _, _, hcones⟩ := isFanRationalStarSubdivision_iff.1 hstar
      rw [hcones hp0]
      refine Set.mem_union_right _ ⟨σ, hσ_mem, le_rfl, ζ, hζface, ?_, ?_⟩
      · intro hle
        exact hζne (le_antisymm hζface.le hle)
      · rw [hκstardef]
    have hκstarleσ : κstar ≤ σ :=
      sup_le hζface.le (pointedHull_le_of_subset (Set.singleton_subset_iff.2 hpσmem))
    have hζκstar : ζ.IsFaceOf κstar := by
      set famj : Option {ρ // ρ ≠ j1} → ((K.rays c → ℝ) × ℝ) :=
        fun a => match a with | none => p | some ρ => gen ρ.1 with hfamjdef
      have hfamj_indep : LinearIndependent ℝ famj := by
        rw [Fintype.linearIndependent_iff]
        intro g hg k
        rw [Fintype.sum_option] at hg
        have hgnone : g none = 0 := by
          by_contra hne0
          have hsumζ : (∑ ρ : {ρ // ρ ≠ j1}, g (some ρ) • gen ρ.1) ∈
              Submodule.span ℝ
                (faceOfRays σ {i | i ≠ j1} : Set ((K.rays c → ℝ) × ℝ)) := by
            refine Submodule.sum_mem _ (fun ρ _ => ?_)
            refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
            exact (rayGen_mem_faceOfRays_iff hσ_simp hsal {i | i ≠ j1} ρ.1 hgen).2 ρ.2
          have hmem : g none • p ∈
              Submodule.span ℝ (faceOfRays σ {i | i ≠ j1} : Set ((K.rays c → ℝ) × ℝ)) := by
            have heq : g none • p =
                -(∑ ρ : {ρ // ρ ≠ j1}, g (some ρ) • gen ρ.1) :=
              eq_neg_of_add_eq_zero_left hg
            rw [heq]
            exact Submodule.neg_mem _ hsumζ
          have hpτ : p ∈ Submodule.span ℝ
              (faceOfRays σ {i | i ≠ j1} : Set ((K.rays c → ℝ) × ℝ)) := by
            have h := Submodule.smul_mem _ (g none)⁻¹ hmem
            rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at h
          exact circuit_p_notin_span_faceOfRays B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
            hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique p b hb hp j1
            {i | i ≠ j1} (by simp) hpτ
        cases k with
        | none => exact hgnone
        | some ρ =>
          have hsum0 : ∑ ρ' : {ρ // ρ ≠ j1}, g (some ρ') • gen ρ'.1 = 0 := by
            simpa [hgnone] using hg
          exact (Fintype.linearIndependent_iff.1
            ((linearIndependent_rayGen_of_isSimplicial hσ_simp hsal hgen).comp Subtype.val
              Subtype.val_injective) (fun ρ' => g (some ρ')) hsum0 ρ)
      have hκeq : κstar = PointedCone.hull ℝ (Set.range famj) := by
        have hrange : Set.range famj = gen '' {i | i ≠ j1} ∪ {p} := by
          ext y
          constructor
          · rintro ⟨a, rfl⟩
            cases a with
            | none => exact Or.inr rfl
            | some ρ => exact Or.inl ⟨ρ.1, ρ.2, rfl⟩
          · rintro (⟨ρ, hρ, rfl⟩ | rfl)
            · exact ⟨some ⟨ρ, hρ⟩, rfl⟩
            · exact ⟨none, rfl⟩
        calc κstar = faceOfRays σ {i | i ≠ j1} ⊔ PointedCone.hull ℝ {p} := by
              rw [hκstardef, hζeq]
          _ = PointedCone.hull ℝ (gen '' {i | i ≠ j1} ∪ {p}) := by
              rw [faceOfRays_eq_hull_image hsal hgen]
              exact hull_sup_hull _ _
          _ = PointedCone.hull ℝ (Set.range famj) := by rw [hrange]
      have hζeqj : ζ = PointedCone.hull ℝ (famj '' Set.range some) := by
        have himg : gen '' {i | i ≠ j1} = famj '' Set.range some := by
          ext y
          constructor
          · rintro ⟨ρ, hρ, rfl⟩
            exact ⟨some ⟨ρ, hρ⟩, ⟨⟨ρ, hρ⟩, rfl⟩, rfl⟩
          · rintro ⟨x, ⟨ρ, rfl⟩, rfl⟩
            exact ⟨ρ.1, ρ.2, rfl⟩
        have hζ'eq : ζ = PointedCone.hull ℝ (gen '' {i | i ≠ j1}) :=
          hζeq.trans (faceOfRays_eq_hull_image hsal hgen _)
        exact hζ'eq.trans (congrArg (PointedCone.hull ℝ) himg)
      exact Eq.mpr (congrArg (fun X => X.IsFaceOf κstar) hζeqj) (by
        rw [hκeq]
        exact PointedCone.isFaceOf_hull_image hfamj_indep rfl _)
    have hmemS : ∀ (S : Set (ToricRay σ)) (i : ToricRay σ),
        gen i ∈ faceOfRays σ S ⊔ PointedCone.hull ℝ {p} → i ∈ S := by
      intro S i hi
      by_contra hiS
      have hsup : faceOfRays σ S ⊔ PointedCone.hull ℝ {p} =
          PointedCone.hull ℝ (gen '' S ∪ {p}) := by
        rw [faceOfRays_eq_hull_image hsal hgen S]
        exact hull_sup_hull _ _
      rw [hsup] at hi
      obtain ⟨α, hαpos, hα⟩ := circuit_rayGen_smul B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
        hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique hgen
      have hpσrep : p = ∑ k, (b k * α k) • gen k := by
        rw [hp]
        exact Finset.sum_congr rfl (fun k _ => by rw [hα k, smul_smul])
      set famAll : Option (ToricRay σ) → ((K.rays c → ℝ) × ℝ) :=
        fun o => match o with | none => p | some k => gen k with hfamAlldef
      have himg : gen '' S ∪ {p} = famAll '' ({none} ∪ some '' S) := by
        ext y
        constructor
        · rintro (⟨k, hk, rfl⟩ | rfl)
          · exact ⟨some k, Or.inr ⟨k, hk, rfl⟩, rfl⟩
          · exact ⟨none, Or.inl rfl, rfl⟩
        · rintro ⟨o, ho, rfl⟩
          rcases ho with rfl | ⟨k, hk, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl ⟨k, hk, rfl⟩
      rw [himg] at hi
      obtain ⟨ξ, hξ0, hξnn, hξsum⟩ := exists_coords_of_mem_hull_image
        ({none} ∪ some '' S : Set (Option (ToricRay σ))) hi
      have hξsome : ∀ k, k ∉ S → ξ (some k) = 0 := by
        intro k hk
        apply hξ0
        intro hmem
        rcases hmem with h | h
        · simp at h
        · obtain ⟨k', hk', hkk⟩ := h
          simp only [Option.some.injEq] at hkk
          subst hkk
          exact hk hk'
      set η : ToricRay σ → ℝ :=
        fun k => ξ none * (b k * α k) + ξ (some k) with hηdef
      have hηsum : ∑ k, η k • gen k = gen i := by
        calc ∑ k, η k • gen k
            = ∑ k, (ξ (some k) • gen k + ξ none • ((b k * α k) • gen k)) := by
              apply Finset.sum_congr rfl
              intro k _
              show (ξ none * (b k * α k) + ξ (some k)) • gen k = _
              rw [add_smul, ← smul_smul, add_comm]
          _ = (∑ k, ξ (some k) • gen k) +
              ξ none • (∑ k, (b k * α k) • gen k) := by
              rw [Finset.sum_add_distrib, ← Finset.smul_sum]
          _ = (∑ k, ξ (some k) • gen k) + ξ none • p := by rw [← hpσrep]
          _ = ∑ o, ξ o • famAll o := by
              rw [Fintype.sum_option, add_comm]
          _ = gen i := hξsum
      have hδ : ∀ k, η k = if k = i then (1 : ℝ) else 0 := by
        have hsingle : (∑ k, (if k = i then (1 : ℝ) else 0) • gen k) = gen i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk
            rw [if_neg hk, zero_smul]
          · simp
        exact congrFun (coords_eq_of_linearIndependent
          (linearIndependent_rayGen_of_isSimplicial hσ_simp hsal hgen)
          (hηsum.trans hsingle.symm))
      have hξnone : 0 < ξ none := by
        have h1 : ξ none * (b i * α i) + ξ (some i) = (1 : ℝ) := by
          have h2 : ξ none * (b i * α i) + ξ (some i) =
              (if i = i then (1 : ℝ) else 0) := hδ i
          rw [h2, if_pos rfl]
        rw [hξsome i hiS, add_zero] at h1
        have hpos1 : 0 < ξ none * (b i * α i) := by rw [h1]; norm_num
        exact (mul_pos_iff_of_pos_right (mul_pos (hb i) (hαpos i))).1 hpos1
      by_cases hS : ∃ k, k ∈ S
      · obtain ⟨k0, hk0⟩ := hS
        have h1 : ξ none * (b k0 * α k0) + ξ (some k0) = 0 := by
          have h2 : ξ none * (b k0 * α k0) + ξ (some k0) =
              (if k0 = i then (1 : ℝ) else 0) := hδ k0
          rw [h2, if_neg (fun hki : k0 = i => hiS (hki ▸ hk0))]
        have hpos1 : 0 < ξ none * (b k0 * α k0) :=
          mul_pos hξnone (mul_pos (hb k0) (hαpos k0))
        have hnn := hξnn (some k0)
        linarith [h1, hpos1, hnn]
      · have hSempty : ∀ k, k ∉ S := fun k hk => hS ⟨k, hk⟩
        obtain ⟨kp, hkp⟩ := hpos_ex
        obtain ⟨kn, hkn⟩ := hneg_ex
        have hpk : kp ≠ kn := fun h => by rw [h] at hkp; linarith [hkp, hkn]
        obtain ⟨k1, hk1⟩ : ∃ k, k ≠ i := by
          by_cases hki : i = kp
          · exact ⟨kn, fun h => hpk (h.trans hki).symm⟩
          · exact ⟨kp, fun h => hki h.symm⟩
        have h1 : ξ none * (b k1 * α k1) + ξ (some k1) = 0 := by
          have h2 : ξ none * (b k1 * α k1) + ξ (some k1) =
              (if k1 = i then (1 : ℝ) else 0) := hδ k1
          rw [h2, if_neg hk1]
        rw [hξsome k1 (hSempty k1), add_zero] at h1
        exact (mul_pos hξnone (mul_pos (hb k1) (hαpos k1))).ne' h1
    have hSeq_of : ∀ (S : Set (ToricRay σ)), S ≠ Set.univ →
        {i | i ≠ j1} ⊆ S → S = {i | i ≠ j1} := by
      intro S hSne hsub
      apply Set.Subset.antisymm _ hsub
      intro i hiS
      by_contra hi1
      have hij : i = j1 := by
        by_contra hne
        exact hi1 hne
      apply hSne
      apply Set.eq_univ_of_forall
      intro k
      by_cases hk : k = j1
      · subst hk
        exact hij ▸ hiS
      · exact hsub hk
    have hle_all : ∀ κ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ), κ' ∈ Φ'.cones →
        κ' ≤ σ → ζ.IsFaceOf κ' → κ' ≤ κstar := by
      intro κ' hκ'mem hκ'leσ hζκ'
      obtain ⟨S, hSne, hκ'eq | hκ'eq⟩ := hclass κ' hκ'mem hκ'leσ
      · have hsub : {i | i ≠ j1} ⊆ S := by
          intro i hi
          have h1 : gen i ∈ ζ := by
            rw [hζeq]
            exact (rayGen_mem_faceOfRays_iff hσ_simp hsal {i | i ≠ j1} i hgen).2 hi
          have h2 : gen i ∈ κ' := hζκ'.le h1
          rw [hκ'eq] at h2
          exact (rayGen_mem_faceOfRays_iff hσ_simp hsal S i hgen).1 h2
        have hSeq : S = {i | i ≠ j1} := hSeq_of S hSne hsub
        rw [hκ'eq, hSeq, ← hζeq]
        exact le_sup_left
      · have hsub : {i | i ≠ j1} ⊆ S := by
          intro i hi
          have h1 : gen i ∈ ζ := by
            rw [hζeq]
            exact (rayGen_mem_faceOfRays_iff hσ_simp hsal {i | i ≠ j1} i hgen).2 hi
          have h2 : gen i ∈ κ' := hζκ'.le h1
          rw [hκ'eq] at h2
          exact hmemS S i h2
        have hSeq : S = {i | i ≠ j1} := hSeq_of S hSne hsub
        rw [hκ'eq, hSeq, ← hζeq, hκstardef]
    have hκstar_max : Maximal (fun κ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
        κ' ∈ Φ'.cones ∧ κ' ≤ σ ∧ ζ.IsFaceOf κ') κstar := by
      refine ⟨⟨hκstarmem, hκstarleσ, hζκstar⟩, ?_⟩
      intro κ' hκ' _
      exact hle_all κ' hκ'.1 hκ'.2.1 hκ'.2.2
    refine ⟨⟨κstar, ⟨hκstarmem, hκstarleσ, hκstar_max⟩, ?_⟩, ?_⟩
    · intro κ' ⟨hκ'mem, hκ'leσ, hκ'max⟩
      have hle1 : κ' ≤ κstar := hle_all κ' hκ'mem hκ'leσ hκ'max.1.2.2
      have hle2 : κstar ≤ κ' := hκ'max.2 ⟨hκstarmem, hκstarleσ, hζκstar⟩ hle1
      exact le_antisymm hle1 hle2
    · intro κ hκ hκle hκmax
      have hle1 : κ ≤ κstar := hle_all κ hκ hκle hκmax.1.2.2
      have hle2 : κstar ≤ κ := hκmax.2 ⟨hκstarmem, hκstarleσ, hζκstar⟩ hle1
      have hκeq : κ = κstar := le_antisymm hle1 hle2
      subst hκeq
      have hκeq2 : κstar = faceOfRays σ {i | i ≠ j1} ⊔ PointedCone.hull ℝ {p} := by
        rw [hκstardef, hζeq]
      revert hκ
      rw [hκeq2, hζeq]
      intro hκ
      exact circuit_isCodefiniteInFan_center B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
        hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique Φ' p b hb hp
        ((K.cellLattice c) z) cc hcc hcn hp1 j1 hj1abs (hone j1 hj1abs) hprim hκ
  refine ⟨fun i => (circuit_mult_criterion B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique i),
    circuit_centers_mem_intrinsicInterior B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r
      hv_mem hv_prim hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique,
    ⟨?_, ?_⟩, part45 cc1 _ hcc1 hsum1 hrat1 hz1 hone1,
    part45 cc2 _ hcc2 hsum2 hrat2 hz2 hone2⟩
  · obtain ⟨p, b, hb, hp, hpmid, -, -⟩ :=
      circuit_exists_midpoint B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
        hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
        ((K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).1) cc1 hcc1 hsum1
        hrat_r hrat1 ⟨(ConeComplex.Cobordism.circuitCenters c σ v r).1, rfl⟩
    exact ⟨p, hpmid, hintr p b hb hp⟩
  · obtain ⟨p, b, hb, hp, hpmid, -, -⟩ :=
      circuit_exists_midpoint B c σ hσ_mem hσ_simp hσ_circuit hσ_dep v w r hv_mem hv_prim
        hr_sum hr_ne hr_pos hr_max hr_max_one hr_unique
        ((K.cellLattice c) (ConeComplex.Cobordism.circuitCenters c σ v r).2) cc2 hcc2 hsum2
        hrat_r hrat2 ⟨(ConeComplex.Cobordism.circuitCenters c σ v r).2, rfl⟩
    exact ⟨p, hpmid, hintr p b hb hp⟩

end HodgeAtoms
