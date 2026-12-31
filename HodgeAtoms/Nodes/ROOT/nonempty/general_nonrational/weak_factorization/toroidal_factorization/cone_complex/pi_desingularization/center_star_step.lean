module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.one_star_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.one_sided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity.index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_boundary_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_center_extend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_center_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_fan_rule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cell_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_minimal_cell_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.omitted_face_multiplicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.piece_count
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.profile_of_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.api
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import Mathlib.Tactic.Linarith

/-!
# The star step at the center of a circuit

Let a cone of a simplicial cobordism contain an independent face which is not on one side of its
circuit. Star subdividing the cobordism at the center of the circuit on a suitable side, every
piece of every cone has at most the profile of the cone, and at most one piece reaches it
(Abramovich, Matsuki, Rashid, arXiv:math/9803126v2, Proposition 5.9).
-/

public section

namespace HodgeAtoms

universe u

open TauCeti.Toric

/-- One of a relation and its negative satisfies the side condition of the circuit center. -/
theorem exists_circuit_side {ι : Type*} {r : ι → ℝ} (hr0 : ∀ k, r k ≠ 0) {R : ℝ}
    (h3 : ∀ t t' : ι, ∃ k, k ≠ t ∧ k ≠ t') :
    ∃ r' : ι → ℝ, ((∀ k, r' k = r k) ∨ ∀ k, r' k = -r k) ∧
      ((∀ k, r' k ≠ R) ∨
        (∃ k, r' k = -R) ∧ (∃ k, r' k = R) ∧ ∀ t, ∃ k, k ≠ t ∧ 0 < r' k) := by
  by_cases h1 : ∃ k, r k = R
  swap
  · exact ⟨r, Or.inl fun _ => rfl, Or.inl fun k hk => h1 ⟨k, hk⟩⟩
  by_cases h2 : ∃ k, r k = -R
  swap
  · exact ⟨fun k => -r k, Or.inr fun _ => rfl, Or.inl fun k hk => h2 ⟨k, by linarith⟩⟩
  by_cases h : ∀ t, ∃ k, k ≠ t ∧ 0 < r k
  · exact ⟨r, Or.inl fun _ => rfl, Or.inr ⟨h2, h1, h⟩⟩
  push Not at h
  obtain ⟨t₀, ht₀⟩ := h
  refine ⟨fun k => -r k, Or.inr fun _ => rfl, Or.inr ⟨h1.imp fun k hk => congrArg Neg.neg hk,
    h2.imp fun k hk => (congrArg Neg.neg hk).trans (neg_neg R), fun t => ?_⟩⟩
  obtain ⟨k, hk, hk'⟩ := h3 t₀ t
  exact ⟨k, hk', neg_pos.2 (lt_of_le_of_ne (ht₀ k hk) (hr0 k))⟩

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B C : K.Cobordism}

/-- Every cone of a star subdivision lies in a cone of the fan. -/
theorem exists_le_of_mem_star {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {Φ Φ' : Fan i} {τ : PointedCone ℝ V} {v : V}
    (hsub : IsFanRationalStarSubdivision Φ Φ' τ v) (hv0 : v ≠ 0) {x : PointedCone ℝ V}
    (hx : x ∈ Φ'.cones) : ∃ y ∈ Φ.cones, x ≤ y := by
  obtain ⟨-, hvτ, -, -, -, hcones⟩ := isFanRationalStarSubdivision_iff.1 hsub
  rw [hcones hv0] at hx
  rcases hx with ⟨hx, -⟩ | ⟨y, hy, hτy, γ, hγ, -, rfl⟩
  · exact ⟨x, hx, le_rfl⟩
  · exact ⟨y, hy, sup_le hγ.le (Submodule.span_le.2 (Set.singleton_subset_iff.2 (hτy hvτ)))⟩

/-- The rule of the circuit center star over one cell, from the data of the center over the minimal
cell of the circuit. -/
theorem center_star_cell_rule {c₀ c : K.Cell} (h : K.rays c₀ ⊆ K.rays c) {ι : Type*}
    [Fintype ι] {δ₀ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)} {g₀ : ι → (K.rays c₀ → ℝ) × ℝ}
    {n₀ : ι → K.rays c₀ → ℤ} {β₀ r₀ : ι → ℝ} (hg₀ : LinearIndependent ℝ g₀)
    (hδg : δ₀ = PointedCone.hull ℝ (Set.range g₀)) (hn₀ : ∀ k, TauCeti.IsPrimitive (n₀ k))
    (hβ₀ : ∀ k, 0 < β₀ k) (hgn₀ : ∀ k, K.cellLattice c₀ (n₀ k) = β₀ k • (g₀ k).1)
    (hr : ∑ k, r₀ k • K.cellLattice c₀ (n₀ k) = 0) (hr0 : ∀ k, r₀ k ≠ 0) {R : ℝ}
    (hR0 : 0 < R) (hR : ∀ k, |r₀ k| ≤ R) (hRe : ∃ k, |r₀ k| = R)
    (hside : (∀ k, r₀ k ≠ R) ∨
      (∃ k, r₀ k = -R) ∧ (∃ k, r₀ k = R) ∧ ∀ t, ∃ k, k ≠ t ∧ 0 < r₀ k)
    {v₀ : (K.rays c₀ → ℝ) × ℝ} {x₀ : K.rays c₀ → ℤ} {b e : ℝ} (hx₀ : TauCeti.IsPrimitive x₀)
    (hb : 0 < b) (hxv : K.cellLattice c₀ x₀ = b • v₀.1) (he : 1 ≤ e)
    (hxa : K.cellLattice c₀ x₀ = ∑ k, (if r₀ k < 0 then e⁻¹ else 0) • K.cellLattice c₀ (n₀ k))
    (hv0 : v₀ ≠ 0)
    (hsub : IsFanRationalStarSubdivision (B.fan c) (C.fan c)
      (δ₀.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id))
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v₀))
    {η : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hη : η ∈ (B.fan c).cones) :
    (δ₀.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤ η →
      η ∉ (C.fan c).cones) ∧
    (∀ x (hx : Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x),
      conePiProfile (K.cellLattice c) x (C.isSimplicial c x hx.1.1) ≤
          conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη) ∧
        (conePiProfile (K.cellLattice c) x (C.isSimplicial c x hx.1.1) =
            conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη) →
          x = η ∨ ∃ F ∈ (B.fan c).cones, F ≤ x ∧ ¬ IsPiDependent F ∧
            piMultiplicity (K.cellLattice c) F = piTopMultiplicity (K.cellLattice c) x ∧
            IsOneSided x F ∧ ∀ G ∈ (B.fan c).cones, G ≤ x → G ≤ F)) ∧
    ∀ x (hx : Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x),
      ∀ x' (hx' : Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x'),
      conePiProfile (K.cellLattice c) x (C.isSimplicial c x hx.1.1) =
        conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη) →
      conePiProfile (K.cellLattice c) x' (C.isSimplicial c x' hx'.1.1) =
        conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη) → x = x' := by
  classical
  have hj := extendByZero_injective h
  have hv : (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ) v₀ ≠ 0 := fun h0 =>
    hv0 (prodMap_id_injective hj (h0.trans (map_zero _).symm))
  by_cases hle : δ₀.map
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤ η
  swap
  · refine ⟨fun h' => absurd h' hle, fun x hx => ?_, fun x hx x' hx' _ _ => ?_⟩
    · have hxη := piece_eq_self_of_not_le hη hv hsub hle hx
      subst hxη
      exact ⟨le_rfl, fun _ => Or.inl rfl⟩
    · exact (piece_eq_self_of_not_le hη hv hsub hle hx).trans
        (piece_eq_self_of_not_le hη hv hsub hle hx').symm
  have hτmem := (isFanRationalStarSubdivision_iff.1 hsub).1
  have hτη := isFaceOf_of_le hτmem hη hle
  obtain ⟨m, g, hg, hηg⟩ := exists_generators hη
  obtain ⟨n, β, hn, hβ, hgn⟩ := exists_primitive_of_generators hη hg hηg
  obtain ⟨J, hJ, hcomm⟩ := exists_extend_lattice h
  have hi : IsIntegralLattice (K.cellLattice c) := linkMult_isIntegralLattice_cellLattice c
  obtain ⟨r, hr', hrne, hR', hRe', hside', hxa', hmem⟩ := exists_extend_circuit_relation hi hj hJ
    hcomm hg₀ hn₀ hβ₀ hgn₀ hg hn hβ hgn (by rw [← hδg, ← hηg]; exact hτη) hr hr0 hR0 hR hRe hside
    hxa
  rw [← hδg] at hmem
  obtain ⟨h1, h2, h3⟩ := conePiProfile_center_star_pieces hi hg hηg hn hβ hgn hr' hrne hR' hRe'
    hside' (hJ _ hx₀) hb (v := (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
      LinearMap.id v₀) (by rw [hcomm, hxv, map_smul]; rfl) he hxa' hη hτη hmem hv hsub
    (B.isSimplicial c η hη) (C.isSimplicial c)
  refine ⟨fun _ => h1, fun x hx => ⟨(h2 x hx).1, fun h => Or.inr ?_⟩, h3⟩
  obtain ⟨F, hF, hFx, hFi, hFm, hFs, hmax⟩ := (h2 x hx).2 h
  exact ⟨F, (B.fan c).mem_of_isFaceOf hη hF, hFx, hFi, hFm, hFs, fun G hG hGx =>
    hmax G (isFaceOf_of_le hG hη (hGx.trans hx.1.2)) hGx⟩

/-- The circuit of a dependent cone over its minimal cell, with the relation of its generators. The
independent face which is not on one side gives a positive and a negative coefficient, and there is
a third generator. -/
theorem exists_minimal_circuit_data (z : B.CellCone)
    {F : PointedCone ℝ ((K.rays z.cell → ℝ) × ℝ)} (hFi : ¬ IsPiDependent F)
    (hFo : ¬ IsOneSided z.cone F) :
    ∃ (y : B.CellCone) (h : K.rays y.cell ⊆ K.rays z.cell) (ι : Type) (_ : Fintype ι)
      (g : ι → (K.rays y.cell → ℝ) × ℝ) (n : ι → K.rays y.cell → ℤ) (β r : ι → ℝ),
      y.IsFullySupported ∧ K.faceLE y.cell z.cell ∧
      y.cone.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤
        z.cone ∧
      ¬ IsOneSided (y.cone.map
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)) F ∧
      IsPiDependent y.cone ∧ LinearIndependent ℝ g ∧ y.cone = PointedCone.hull ℝ (Set.range g) ∧
      (∀ k, TauCeti.IsPrimitive (n k)) ∧ (∀ k, 0 < β k) ∧
      (∀ k, K.cellLattice y.cell (n k) = β k • (g k).1) ∧
      ∑ k, r k • K.cellLattice y.cell (n k) = 0 ∧ (∀ k, r k ≠ 0) ∧ (∃ k, r k < 0) ∧
      (∃ k, 0 < r k) ∧ ∀ t t' : ι, ∃ k, k ≠ t ∧ k ≠ t' := by
  classical
  obtain ⟨m, g, s, hg, hηg, hs, ⟨k₁, hk₁, hs₁⟩, k₂, hk₂, hs₂⟩ := exists_of_not_isOneSided hFo
  obtain ⟨n, β, hn, hβ, hgn⟩ := exists_primitive_of_generators z.mem hg hηg
  let S : Set (Fin m) := {k | s k ≠ 0}
  set δ := PointedCone.hull ℝ (g '' S) with hδ
  have hδη : δ.IsFaceOf z.cone := PointedCone.isFaceOf_hull_image hg hηg S
  have hδmem : δ ∈ (B.fan z.cell).cones := (B.fan z.cell).mem_of_isFaceOf z.mem hδη
  have hfst : ∑ k, s k • (g k).1 = 0 := by
    have h1 := congrArg Prod.fst hs
    rwa [Prod.fst_sum] at h1
  have hδdep : IsPiDependent δ := by
    refine isPiDependent_omit_of_relation hg hβ hgn (r := fun k => s k * (β k)⁻¹) ?_ ?_ ?_
    · rw [← hfst]
      exact Finset.sum_congr rfl fun k _ => by
        rw [hgn k, smul_smul, mul_assoc, inv_mul_cancel₀ (hβ k).ne', mul_one]
    · intro h
      exact mul_ne_zero hs₁.ne (inv_pos.2 (hβ k₁)).ne' (congrFun h k₁)
    · intro k hk h
      exact hk (by simp only [h, zero_mul])
  have hδone : ¬ IsOneSided δ F := by
    intro h
    have h1 : LinearIndependent ℝ fun k : S => g k := hg.comp _ Subtype.val_injective
    have h2 : ∑ k : S, s k • g k = (0, 1) := by
      rw [← hs]
      exact Fintype.sum_of_injective (Subtype.val : S → Fin m) Subtype.val_injective _ _
        (fun k hk => by
          rw [not_not.1 fun h : s k ≠ 0 => hk ⟨⟨k, h⟩, rfl⟩, zero_smul]) fun _ => rfl
    rcases h.sign h1 (hδ.trans (congrArg _ (Set.image_eq_range _ _))) h2 with h3 | h3
    · exact (h3 ⟨k₁, hs₁.ne⟩ hk₁).not_gt hs₁
    · exact (h3 ⟨k₂, hs₂.ne'⟩ hk₂).not_gt hs₂
  obtain ⟨y, ⟨hy, hyfull⟩, -⟩ :=
    (⟨z.cell, δ, hδmem⟩ : B.CellCone).existsUnique_isFaceRestriction_isFullySupported
  obtain ⟨hface, h, hδy⟩ := CellCone.isFaceRestriction_iff_eq_map.1 hy
  replace hδy : δ = y.cone.map
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) := hδy
  have hj := prodMap_id_injective (extendByZero_injective h)
  -- the generators over the minimal cell
  have hex : ∀ k : S, ∃ w ∈ y.cone, (Function.ExtendByZero.linearMap ℝ ℝ
      (Set.inclusion h)).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) w = g k := fun k =>
    PointedCone.mem_map.1 (hδy ▸ PointedCone.subset_hull ⟨k, k.2, rfl⟩)
  choose g₀ hg₀mem hg₀ using hex
  have hli₀ : LinearIndependent ℝ g₀ := by
    refine LinearIndependent.of_comp ((Function.ExtendByZero.linearMap ℝ ℝ
      (Set.inclusion h)).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ?_
    have h1 : LinearIndependent ℝ fun k : S => g k := hg.comp _ Subtype.val_injective
    convert h1 using 1
    exact funext hg₀
  have hy₀ : y.cone = PointedCone.hull ℝ (Set.range g₀) := by
    refine le_antisymm (fun w hw => ?_) (Submodule.span_le.2 ?_)
    · have h1 : (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          (LinearMap.id : ℝ →ₗ[ℝ] ℝ) w ∈ PointedCone.hull ℝ (g '' S) :=
        hδy.ge (PointedCone.mem_map.2 ⟨w, hw, rfl⟩)
      obtain ⟨c, hc0, hc, hcw⟩ := PointedCone.mem_hull_image_iff_sum.1 h1
      have h2 : w = ∑ k : S, c k • g₀ k := by
        apply hj
        rw [← hcw, map_sum]
        simp only [map_smul, hg₀]
        exact (Fintype.sum_of_injective (Subtype.val : S → Fin m) Subtype.val_injective _ _
          (fun k hk => by
            rw [hc0 k fun h => hk ⟨⟨k, h⟩, rfl⟩, zero_smul]) fun _ => rfl).symm
      rw [h2]
      exact Submodule.sum_mem _ fun k _ =>
        PointedCone.smul_mem _ (hc k) (PointedCone.subset_hull ⟨k, rfl⟩)
    · rintro _ ⟨k, rfl⟩
      exact hg₀mem k
  obtain ⟨n₀, β₀, hn₀, hβ₀, hgn₀⟩ := exists_primitive_of_generators y.mem hli₀ hy₀
  have hydep : IsPiDependent y.cone :=
    (isPiDependent_map_iff (extendByZero_injective h) _).1 (hδy ▸ hδdep)
  have hsum₀ : ∑ k : S, s k • (g₀ k).1 = 0 := by
    apply extendByZero_injective h
    rw [map_zero, map_sum, ← hfst]
    simp only [map_smul]
    have h1 : ∀ k : S, Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h) (g₀ k).1 = (g k).1 :=
      fun k => congrArg Prod.fst (hg₀ k)
    simp only [h1]
    exact Fintype.sum_of_injective (Subtype.val : S → Fin m) Subtype.val_injective _ _
      (fun k hk => by
        rw [not_not.1 fun h : s k ≠ 0 => hk ⟨⟨k, h⟩, rfl⟩, zero_smul]) fun _ => rfl
  refine ⟨y, h, S, inferInstance, g₀, n₀, β₀, fun k => s k * (β₀ k)⁻¹, hyfull, hface,
    hδy ▸ hδη.le, hδy ▸ hδone, hydep, hli₀, hy₀, hn₀, hβ₀, hgn₀, ?_, fun k => mul_ne_zero k.2 (inv_pos.2 (hβ₀ k)).ne',
    ⟨⟨k₁, hs₁.ne⟩, mul_neg_of_neg_of_pos hs₁ (inv_pos.2 (hβ₀ _))⟩,
    ⟨⟨k₂, hs₂.ne'⟩, mul_pos hs₂ (inv_pos.2 (hβ₀ _))⟩, fun t t' => ?_⟩
  · rw [← hsum₀]
    exact Finset.sum_congr rfl fun k _ => by
      rw [hgn₀ k, smul_smul, mul_assoc, inv_mul_cancel₀ (hβ₀ k).ne', mul_one]
  · by_contra hcon
    push Not at hcon
    refine hFi ?_
    -- otherwise the circuit lies in the independent face
    have hne : k₁ ≠ k₂ := fun h => (h ▸ hs₁).not_gt hs₂
    have hall : ∀ k : S, g k ∈ F := by
      have hcase : ∀ k : S, k.1 = k₁ ∨ k.1 = k₂ := by
        intro k
        have e1 := hcon ⟨k₁, hs₁.ne⟩
        have e2 := hcon ⟨k₂, hs₂.ne'⟩
        have e3 := hcon k
        by_contra hk
        push Not at hk
        by_cases a1 : (⟨k₁, hs₁.ne⟩ : S) = t
        · by_cases a2 : (⟨k₂, hs₂.ne'⟩ : S) = t
          · exact hne (congrArg Subtype.val (a1.trans a2.symm))
          · by_cases a3 : k = t
            · exact hk.1 (congrArg Subtype.val (a3.trans a1.symm))
            · exact hk.2 (congrArg Subtype.val ((e3 a3).trans (e2 a2).symm))
        · by_cases a3 : k = t
          · by_cases a2 : (⟨k₂, hs₂.ne'⟩ : S) = t
            · exact hk.2 (congrArg Subtype.val (a3.trans a2.symm))
            · exact hne (congrArg Subtype.val ((e1 a1).trans (e2 a2).symm))
          · exact hk.1 (congrArg Subtype.val ((e3 a3).trans (e1 a1).symm))
      intro k
      rcases hcase k with hk | hk
      · rw [hk]; exact hk₁
      · rw [hk]; exact hk₂
    have hδF : δ ≤ F := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, hk, rfl⟩
      exact hall ⟨k, hk⟩
    rw [isPiDependent_iff] at hδdep ⊢
    exact fun h => hδdep (h.mono hδF)

/-- The star step at the center of the circuit of a cone with an independent face not on one side. -/
@[blueprint "circuit_center_star_step"]
theorem exists_center_star_step (z : B.CellCone)
    {F : PointedCone ℝ ((K.rays z.cell → ℝ) × ℝ)} (hFi : ¬ IsPiDependent F)
    (hFo : ¬ IsOneSided z.cone F) :
    ∃ C : K.Cobordism, B.IsOneStarStep C ∧
      (∀ c, fanBoundaryCones (C.fan c) (0, -1) = fanBoundaryCones (B.fan c) (0, -1) ∧
        fanBoundaryCones (C.fan c) (0, 1) = fanBoundaryCones (B.fan c) (0, 1)) ∧
      (B.IsProjective → C.IsProjective) ∧
      (∀ c, ∀ x ∈ (C.fan c).cones, ∃ y ∈ (B.fan c).cones, x ≤ y) ∧
      (∀ c, ∀ x ∈ (B.fan c).cones, ¬ IsPiDependent x → x ∈ (C.fan c).cones) ∧
      z.cone ∉ (C.fan z.cell).cones ∧
      (∀ (a : K.Cell) (T : PointedCone ℝ ((K.rays a → ℝ) × ℝ)) (ha : K.rays a ⊆ K.rays z.cell),
        F = T.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion ha)).prodMap LinearMap.id) →
        ∀ (c : K.Cell) (hc : K.rays a ⊆ K.rays c), ∀ η ∈ (B.fan c).cones,
          IsOneSided η (T.map
            ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hc)).prodMap LinearMap.id)) →
          η ∈ (C.fan c).cones) ∧
      ∀ c, ∀ η, ∀ hη : η ∈ (B.fan c).cones,
        (∀ x (hx : Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x),
          conePiProfile (K.cellLattice c) x (C.isSimplicial c x hx.1.1) ≤
              conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη) ∧
            (conePiProfile (K.cellLattice c) x (C.isSimplicial c x hx.1.1) =
                conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη) →
              x = η ∨ ∃ F ∈ (B.fan c).cones, F ≤ x ∧ ¬ IsPiDependent F ∧
                piMultiplicity (K.cellLattice c) F = piTopMultiplicity (K.cellLattice c) x ∧
                IsOneSided x F ∧ ∀ G ∈ (B.fan c).cones, G ≤ x → G ≤ F)) ∧
        ∀ x (hx : Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x),
          ∀ x' (hx' : Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x'),
          conePiProfile (K.cellLattice c) x (C.isSimplicial c x hx.1.1) =
            conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη) →
          conePiProfile (K.cellLattice c) x' (C.isSimplicial c x' hx'.1.1) =
            conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη) → x = x' := by
  classical
  obtain ⟨y, hyz, ι, _, g, n, β, ρ, hyfull, hface, hyle, hyone, hydep, hg, hyg, hn, hβ, hgn, hρ, hρ0,
    ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, h3⟩ := exists_minimal_circuit_data z hFi hFo
  have hsubset := (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.1
  -- the largest coefficient and the side
  have hne : Nonempty ι := ⟨k₁⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun k => |ρ k|
  have hR0 : 0 < |ρ k₀| := abs_pos.2 (hρ0 k₀)
  obtain ⟨r, hrρ, hside⟩ := exists_circuit_side hρ0 (R := |ρ k₀|) h3
  have habs : ∀ k, |r k| = |ρ k| := fun k => by
    rcases hrρ with h | h
    · rw [h k]
    · rw [h k, abs_neg]
  have hr : ∑ k, r k • K.cellLattice y.cell (n k) = 0 := by
    rcases hrρ with h | h
    · simpa only [h] using hρ
    · simp only [h, neg_smul, Finset.sum_neg_distrib, hρ, neg_zero]
  have hr0 : ∀ k, r k ≠ 0 := fun k => abs_ne_zero.1 (by rw [habs k]; exact abs_ne_zero.2 (hρ0 k))
  have hneg : ∃ k, r k < 0 := by
    rcases hrρ with h | h
    · exact ⟨k₁, by rw [h]; exact hk₁⟩
    · exact ⟨k₂, by rw [h]; exact neg_lt_zero.2 hk₂⟩
  have hpos : ∃ k, 0 < r k := by
    rcases hrρ with h | h
    · exact ⟨k₂, by rw [h]; exact hk₂⟩
    · exact ⟨k₁, by rw [h]; exact neg_pos.2 hk₁⟩
  obtain ⟨v, x, b, e, a, hx, hb, hxv, he, hxa, hva, ha, hvr⟩ :=
    exists_circuit_center hg hβ hgn hr hr0 hneg hpos
  have hi : IsIntegralLattice (K.cellLattice y.cell) := linkMult_isIntegralLattice_cellLattice _
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hxv
    exact hx.ne_zero (hi.injective ((hxv.trans (smul_zero b)).trans (map_zero _).symm))
  have hvy : v ∈ y.cone := by
    rw [hva, hyg]
    exact Submodule.sum_mem _ fun k _ =>
      PointedCone.smul_mem _ (ha k).le (PointedCone.subset_hull ⟨k, rfl⟩)
  obtain ⟨C, hstep, hbd, -, hproj, B', hB', hCB'⟩ := exists_isOneStarStep y.mem hvy
    (fun τ hτ hne => by rw [hva]; exact not_mem_of_pos_coeff hyg ha hτ hne) hv0 hvr
    (fun r => by
      obtain ⟨w, hw, hwr⟩ := CellCone.isFullySupported_iff.1 hyfull r
      exact ⟨w, hw, lt_of_le_of_ne (gen_nonneg_aux B y.cell y.cone y.mem w hw r) hwr.symm⟩)
    (Or.inl hydep)
    ⟨fun h => not_isPiDependent_of_mem_fanBoundaryCones rfl (by norm_num) h hydep,
      fun h => not_isPiDependent_of_mem_fanBoundaryCones rfl (by norm_num) h hydep⟩
  obtain ⟨-, hstar, hsame⟩ := isRationalStarSubdivisionAt_iff.1 hB'
  have hsub : ∀ c (h : K.rays y.cell ⊆ K.rays c), K.faceLE y.cell c →
      IsFanRationalStarSubdivision (B.fan c) (C.fan c)
        (y.cone.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id))
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v) :=
    fun c h hc => by rw [hCB' c]; exact hstar c h hc
  have hvc : ∀ c (h : K.rays y.cell ⊆ K.rays c), (Function.ExtendByZero.linearMap ℝ ℝ
      (Set.inclusion h)).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) v ≠ 0 := fun c h h0 =>
    hv0 (prodMap_id_injective (extendByZero_injective h) (h0.trans (map_zero _).symm))
  have hrule := fun c (h : K.rays y.cell ⊆ K.rays c) hc η (hη : η ∈ (B.fan c).cones) =>
    center_star_cell_rule h hg hyg hn hβ hgn hr hr0 hR0 (fun k => (habs k).le.trans (hk₀ k))
      ⟨k₀, habs k₀⟩ hside hx hb hxv he hxa hv0 (hsub c h hc) hη
  refine ⟨C, hstep, hbd, hproj, fun c x hx => ?_, fun c x hx hxi => ?_,
    (hrule _ hyz hface _ z.mem).1 hyle, fun a T ha hFT c hac η hη hone => ?_, fun c η hη => ?_⟩
  · by_cases hc : K.faceLE y.cell c
    · exact exists_le_of_mem_star (hsub c (hsubset c _ hc) hc) (hvc c _) hx
    · rw [hCB' c, hsame c hc] at hx
      exact ⟨x, hx, le_rfl⟩
  · by_cases hc : K.faceLE y.cell c
    · have h := hsubset c _ hc
      obtain ⟨-, -, -, -, -, hcones⟩ := isFanRationalStarSubdivision_iff.1 (hsub c h hc)
      rw [hcones (hvc c h)]
      refine Or.inl ⟨hx, fun hle => hxi ?_⟩
      have h1 := (isPiDependent_map_iff (extendByZero_injective h) y.cone).2 hydep
      rw [isPiDependent_iff] at h1 ⊢
      exact fun h => h1 (h.mono hle)
    · rw [hCB' c, hsame c hc]; exact hx
  · -- a cone in which the face is on one side does not contain the circuit
    by_cases hc : K.faceLE y.cell c
    · have h := hsubset c _ hc
      obtain ⟨hmem, -, -, -, -, hcones⟩ := isFanRationalStarSubdivision_iff.1 (hsub c h hc)
      rw [hcones (hvc c h)]
      refine Or.inl ⟨hη, fun hle => hyone ?_⟩
      obtain ⟨m, g', hg', hηg'⟩ := exists_generators hη
      have h1 := hone.of_isFaceOf hg' hηg' (isFaceOf_of_le hmem hη hle)
      rw [isOneSided_map_left_iff (extendByZero_injective h)] at h1
      rw [isOneSided_map_left_iff (extendByZero_injective hyz), hFT]
      exact h1.mono (comap_extend_le ha hyz hac h T)
    · rw [hCB' c, hsame c hc]; exact hη
  · by_cases hc : K.faceLE y.cell c
    · exact (hrule c (hsubset c _ hc) hc η hη).2
    · have hfan : C.fan c = B.fan c := (hCB' c).trans (hsame c hc)
      have hself : ∀ x, Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x → x = η := by
        intro x hx
        rw [hfan] at hx
        exact le_antisymm hx.1.2 (hx.2 ⟨hη, le_rfl⟩ hx.1.2)
      refine ⟨fun x hx => ?_, fun x hx x' hx' _ _ => (hself x hx).trans (hself x' hx').symm⟩
      have := hself x hx
      subst this
      exact ⟨le_rfl, fun _ => Or.inl rfl⟩

end ConeComplex.Cobordism

end HodgeAtoms
