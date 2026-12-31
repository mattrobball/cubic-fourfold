module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.one_star_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.one_sided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.center_star_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity.index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_boundary_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_center_extend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_center_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_fan_rule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cell_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.piece_count
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.api

/-!
# The star step at a minimal singular cone

Star subdivide a cobordism at a minimal singular independent cone, over a lattice point of its open
parallelepiped. Every cone containing it which is independent, or in which it is on one side of the
circuit, has only pieces of at most its profile, and at most one piece reaches it (Abramovich,
Matsuki, Rashid, arXiv:math/9803126v2, Proposition 5.5).
-/

public section

namespace HodgeAtoms

universe u

open TauCeti.Toric

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B C : K.Cobordism}

/-- The rule of the star at a minimal singular cone over one cell. -/
theorem face_star_cell_rule {c₀ c : K.Cell} (h : K.rays c₀ ⊆ K.rays c) {ι : Type*}
    [Fintype ι] {τ₀ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)} {g₀ : ι → (K.rays c₀ → ℝ) × ℝ}
    {n₀ : ι → K.rays c₀ → ℤ} {β₀ a₀ : ι → ℝ} (hg₀ : LinearIndependent ℝ g₀)
    (hτg : τ₀ = PointedCone.hull ℝ (Set.range g₀)) (hn₀ : ∀ k, TauCeti.IsPrimitive (n₀ k))
    (hβ₀ : ∀ k, 0 < β₀ k) (hgn₀ : ∀ k, K.cellLattice c₀ (n₀ k) = β₀ k • (g₀ k).1)
    {v₀ : (K.rays c₀ → ℝ) × ℝ} {x₀ : K.rays c₀ → ℤ} (hx₀ : TauCeti.IsPrimitive x₀)
    (hxv : K.cellLattice c₀ x₀ = v₀.1)
    (hxa : K.cellLattice c₀ x₀ = ∑ k, a₀ k • K.cellLattice c₀ (n₀ k))
    (ha0 : ∀ k, 0 < a₀ k) (ha1 : ∀ k, a₀ k < 1) (hv0 : v₀ ≠ 0)
    (hsub : IsFanRationalStarSubdivision (B.fan c) (C.fan c)
      (τ₀.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id))
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v₀))
    {η : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hη : η ∈ (B.fan c).cones)
    (hside : τ₀.map
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤ η →
      ¬ IsPiDependent η ∨ IsOneSided η (τ₀.map
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id))) :
    (∀ x (hx : Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x),
      conePiProfile (K.cellLattice c) x (C.isSimplicial c x hx.1.1) ≤
          conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη)) ∧
    (∀ x (hx : Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x),
      ∀ x' (hx' : Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x'),
      conePiProfile (K.cellLattice c) x (C.isSimplicial c x hx.1.1) =
        conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη) →
      conePiProfile (K.cellLattice c) x' (C.isSimplicial c x' hx'.1.1) =
        conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη) → x = x') ∧
    (τ₀.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤ η →
      (¬ IsPiDependent η ∨ ∃ F ∈ (B.fan c).cones, F ≤ η ∧ ¬ IsPiDependent F ∧
        τ₀.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤ F ∧
        piMultiplicity (K.cellLattice c) F = piTopMultiplicity (K.cellLattice c) η) →
      ∀ x (hx : Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x),
        conePiProfile (K.cellLattice c) x (C.isSimplicial c x hx.1.1) <
          conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη)) := by
  classical
  have hj := extendByZero_injective h
  have hv : (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ) v₀ ≠ 0 := fun h0 =>
    hv0 (prodMap_id_injective hj (h0.trans (map_zero _).symm))
  by_cases hle : τ₀.map
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤ η
  swap
  · refine ⟨fun x hx => ?_, fun x hx x' hx' _ _ => ?_, fun h' => absurd h' hle⟩
    · have hxη := piece_eq_self_of_not_le hη hv hsub hle hx
      subst hxη
      exact le_rfl
    · exact (piece_eq_self_of_not_le hη hv hsub hle hx).trans
        (piece_eq_self_of_not_le hη hv hsub hle hx').symm
  have hτmem := (isFanRationalStarSubdivision_iff.1 hsub).1
  have hτη := isFaceOf_of_le hτmem hη hle
  obtain ⟨m, g, hg, hηg⟩ := exists_generators hη
  obtain ⟨n, β, hn, hβ, hgn⟩ := exists_primitive_of_generators hη hg hηg
  obtain ⟨J, hJ, hcomm⟩ := exists_extend_lattice h
  have hi : IsIntegralLattice (K.cellLattice c) := linkMult_isIntegralLattice_cellLattice c
  obtain ⟨a, hxa', ha0', ha1', hmem⟩ := exists_extend_lattice_coeff hi hj hJ
    hcomm hg₀ hn₀ hβ₀ hgn₀ hg hn hβ hgn (by rw [← hτg, ← hηg]; exact hτη) hxa ha0 ha1
  rw [← hτg] at hmem
  obtain ⟨h1, h2, h3⟩ := conePiProfile_face_star_pieces hi hg hηg hn hβ hgn (hJ _ hx₀) one_pos
    (v := (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
      LinearMap.id v₀) (by rw [hcomm, hxv, one_smul]; rfl) hxa' ha0' ha1' hmem hη hτη hv hsub
    (hside hle) (B.isSimplicial c η hη) (C.isSimplicial c)
  exact ⟨h1, h2, fun _ h => h3 (h.imp id fun ⟨F, hF, hFη, hFi, hτF, hm⟩ =>
    ⟨F, isFaceOf_of_le hF hη hFη, hFi, hτF, hm⟩)⟩

/-- The star step at a minimal singular independent cone which is not a boundary cone. -/
@[blueprint "minimal_singular_star_step"]
theorem exists_face_star_step (y : B.CellCone) (hyfull : y.IsFullySupported)
    (hyi : ¬ IsPiDependent y.cone) (hymult : 1 < piMultiplicity (K.cellLattice y.cell) y.cone)
    (hmin : ∀ σ : PointedCone ℝ ((K.rays y.cell → ℝ) × ℝ), σ.IsFaceOf y.cone → σ ≠ y.cone →
      ¬ 1 < piMultiplicity (K.cellLattice y.cell) σ)
    (hbnd : y.cone ∉ fanBoundaryCones (B.fan y.cell) (0, -1) ∧
      y.cone ∉ fanBoundaryCones (B.fan y.cell) (0, 1)) :
    ∃ C : K.Cobordism, B.IsOneStarStep C ∧
      (∀ c, fanBoundaryCones (C.fan c) (0, -1) = fanBoundaryCones (B.fan c) (0, -1) ∧
        fanBoundaryCones (C.fan c) (0, 1) = fanBoundaryCones (B.fan c) (0, 1)) ∧
      (∀ (c : K.Cell) (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        σ ∈ (B.fan c).cones → K.IsPiNonsingularCone c σ → σ ∈ (C.fan c).cones) ∧
      (B.IsProjective → C.IsProjective) ∧
      (∀ c, ∀ x ∈ (C.fan c).cones, ∃ y ∈ (B.fan c).cones, x ≤ y) ∧
      ∀ c, ∀ η, ∀ hη : η ∈ (B.fan c).cones,
        (∀ h : K.rays y.cell ⊆ K.rays c, K.faceLE y.cell c → y.cone.map
            ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤ η →
          ¬ IsPiDependent η ∨ IsOneSided η (y.cone.map
            ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id))) →
        (∀ x (hx : Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x),
          conePiProfile (K.cellLattice c) x (C.isSimplicial c x hx.1.1) ≤
              conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη)) ∧
        (∀ x (hx : Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x),
          ∀ x' (hx' : Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x'),
          conePiProfile (K.cellLattice c) x (C.isSimplicial c x hx.1.1) =
            conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη) →
          conePiProfile (K.cellLattice c) x' (C.isSimplicial c x' hx'.1.1) =
            conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη) → x = x') ∧
        ∀ h : K.rays y.cell ⊆ K.rays c, K.faceLE y.cell c → y.cone.map
            ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤ η →
          (¬ IsPiDependent η ∨ ∃ F ∈ (B.fan c).cones, F ≤ η ∧ ¬ IsPiDependent F ∧ y.cone.map
              ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤ F ∧
            piMultiplicity (K.cellLattice c) F = piTopMultiplicity (K.cellLattice c) η) →
          ∀ x (hx : Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x),
            conePiProfile (K.cellLattice c) x (C.isSimplicial c x hx.1.1) <
              conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη) := by
  classical
  have hsubset := (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.1
  obtain ⟨m, g, n, β, a, x, v, hg, hyg, hn, hβ, hgn, hx, hxv, hxa, ha0, ha1, hva, hv0, hvr⟩ :=
    exists_singular_center y.mem hyi hymult hmin
  have ha : ∀ k, 0 < a k * β k := fun k => mul_pos (ha0 k) (hβ k)
  have hvy : v ∈ y.cone := by
    rw [hva, hyg]
    exact Submodule.sum_mem _ fun k _ =>
      PointedCone.smul_mem _ (ha k).le (PointedCone.subset_hull ⟨k, rfl⟩)
  obtain ⟨C, hstep, hbd, hkeep, hproj, B', hB', hCB'⟩ := exists_isOneStarStep y.mem hvy
    (fun τ hτ hne => by rw [hva]; exact not_mem_of_pos_coeff hyg ha hτ hne) hv0 hvr
    (fun r => by
      obtain ⟨w, hw, hwr⟩ := CellCone.isFullySupported_iff.1 hyfull r
      exact ⟨w, hw, lt_of_le_of_ne (gen_nonneg_aux B y.cell y.cone y.mem w hw r) hwr.symm⟩)
    (Or.inr hymult) hbnd
  obtain ⟨-, hstar, hsame⟩ := isRationalStarSubdivisionAt_iff.1 hB'
  have hsub : ∀ c (h : K.rays y.cell ⊆ K.rays c), K.faceLE y.cell c →
      IsFanRationalStarSubdivision (B.fan c) (C.fan c)
        (y.cone.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id))
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v) :=
    fun c h hc => by rw [hCB' c]; exact hstar c h hc
  have hvc : ∀ c (h : K.rays y.cell ⊆ K.rays c), (Function.ExtendByZero.linearMap ℝ ℝ
      (Set.inclusion h)).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) v ≠ 0 := fun c h h0 =>
    hv0 (prodMap_id_injective (extendByZero_injective h) (h0.trans (map_zero _).symm))
  refine ⟨C, hstep, hbd, hkeep, hproj, fun c x hx => ?_, fun c η hη hside => ?_⟩
  · by_cases hc : K.faceLE y.cell c
    · exact exists_le_of_mem_star (hsub c (hsubset c _ hc) hc) (hvc c _) hx
    · rw [hCB' c, hsame c hc] at hx
      exact ⟨x, hx, le_rfl⟩
  · by_cases hc : K.faceLE y.cell c
    · obtain ⟨h1, h2, h3⟩ := face_star_cell_rule (hsubset c _ hc) hg hyg hn hβ hgn hx hxv hxa ha0
        ha1 hv0 (hsub c _ hc) hη (hside (hsubset c _ hc) hc)
      exact ⟨h1, h2, fun _ _ => h3⟩
    · have hfan : C.fan c = B.fan c := (hCB' c).trans (hsame c hc)
      have hself : ∀ x, Maximal (fun γ => γ ∈ (C.fan c).cones ∧ γ ≤ η) x → x = η := by
        intro x hx
        rw [hfan] at hx
        exact le_antisymm hx.1.2 (hx.2 ⟨hη, le_rfl⟩ hx.1.2)
      refine ⟨fun x hx => ?_, fun x hx x' hx' _ _ => (hself x hx).trans (hself x' hx').symm,
        fun _ h => absurd h hc⟩
      have := hself x hx
      subst this
      exact le_rfl

end ConeComplex.Cobordism

end HodgeAtoms
