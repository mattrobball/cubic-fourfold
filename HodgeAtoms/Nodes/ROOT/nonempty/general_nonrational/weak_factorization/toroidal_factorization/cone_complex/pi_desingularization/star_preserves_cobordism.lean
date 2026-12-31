module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_fan_support_simplicial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_face_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_boundary_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_boundary_unchanged
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_preserves_projective

/-!
# Star subdivision preserves cobordisms

The rational star subdivision of a simplicial cobordism at a nonzero rational vector in the
relative interior of a cone in its minimal supporting cell is again a simplicial cobordism with
the same support, retains every cone containing no copy of the center, preserves the boundary
fans when the center lies in neither boundary, and preserves projectivity.
-/

public section

namespace HodgeAtoms

universe u

/-- The rational star subdivision of a simplicial cobordism at a nonzero rational vector `v` in
the relative interior of a cone `δ` in its minimal supporting cell `c₀` is again a simplicial
cobordism with the same support, retains every cone containing no copy of `δ`, preserves both
boundary fans when `δ` lies in neither boundary, and preserves projectivity.
`B'` is the family of subdivided fans, `B.IsRationalStarSubdivisionAt B' c₀ δ v`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_preserves_cobordism"]
theorem ConeComplex.Cobordism.star_preserves_cobordism {K : ConeComplex.{u}} {B : K.Cobordism}
    {B' : ∀ c : K.Cell, TauCeti.Toric.Fan (K.heightLattice c)}
    {c₀ : K.Cell} {δ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    {v : (K.rays c₀ → ℝ) × ℝ}
    (hsub : B.IsRationalStarSubdivisionAt B' c₀ δ v)
    (hδ : δ ∈ (B.fan c₀).cones)
    (hv_mem : v ∈ δ)
    (hv_rel : ∀ τ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ), τ.IsFaceOf δ → τ ≠ δ → v ∉ τ)
    (hv_ne : v ≠ 0) :
    (∃ C : K.Cobordism, ∀ c, C.fan c = B' c) ∧
      (∀ c, ∀ σ ∈ (B' c).cones, σ.IsSimplicial) ∧
      (∀ c, (B' c).support = (B.fan c).support) ∧
      (∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c →
        ∀ σ ∈ (B.fan c).cones,
          ¬ ((δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)) ≤ σ) →
          σ ∈ (B' c).cones) ∧
      (∀ (c : K.Cell), ¬ K.faceLE c₀ c → B' c = B.fan c) ∧
      ((δ ∉ fanBoundaryCones (B.fan c₀) (0, -1) ∧
          δ ∉ fanBoundaryCones (B.fan c₀) (0, 1)) →
        ∀ c, fanBoundaryCones (B' c) (0, -1) = fanBoundaryCones (B.fan c) (0, -1) ∧
          fanBoundaryCones (B' c) (0, 1) = fanBoundaryCones (B.fan c) (0, 1)) ∧
      (B.IsProjective → ∃ C : K.Cobordism, (∀ c, C.fan c = B' c) ∧ C.IsProjective) := by
  obtain ⟨hmin, hcof, hunch⟩ :=
    ConeComplex.Cobordism.isRationalStarSubdivisionAt_iff.mp hsub
  have hsubset : ∀ {c : K.Cell}, K.faceLE c₀ c → K.rays c₀ ⊆ K.rays c :=
    fun hc => (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.1 _ _ hc
  have hvc_ne : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c),
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) v ≠ 0 := by
    intro c h hv0
    apply hv_ne
    have h1 : (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)) v.1 = 0 := by
      simpa using congrArg Prod.fst hv0
    have h2 : v.2 = 0 := by simpa using congrArg Prod.snd hv0
    refine Prod.ext ?_ h2
    funext r
    have hr := congrFun h1 (Set.inclusion h r)
    simp only [Function.ExtendByZero.linearMap_apply] at hr
    rw [(Set.inclusion_injective h).extend_apply v.1 0 r] at hr
    simpa using hr
  have hfan : ∀ c, (B' c).support = (B.fan c).support ∧
      ∀ κ ∈ (B' c).cones, κ.IsSimplicial := by
    intro c
    by_cases hc : K.faceLE c₀ c
    · exact starFan_support_simplicial (hcof c (hsubset hc) hc) (hvc_ne c (hsubset hc))
        (B.isSimplicial c)
    · rw [hunch c hc]
      exact ⟨rfl, B.isSimplicial c⟩
  have hretain : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c →
      ∀ σ ∈ (B.fan c).cones,
        ¬ ((δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id)) ≤ σ) →
        σ ∈ (B' c).cones := by
    intro c h hc σ hσ hle
    have hcones := (isFanRationalStarSubdivision_iff.mp (hcof c h hc)).2.2.2.2.2
      (hvc_ne c h)
    rw [hcones]
    exact Or.inl ⟨hσ, hle⟩
  obtain ⟨hblowface, hubface, ⟨L, hL⟩, ⟨U, hU⟩⟩ :=
    ConeComplex.Cobordism.star_boundary_structure hsub hδ hv_mem hv_rel hv_ne
  have hfacecompat :=
    ConeComplex.Cobordism.star_face_compat hsub hδ hv_mem hv_rel hv_ne
  obtain ⟨C, hC⟩ : ∃ C : K.Cobordism, ∀ c, C.fan c = B' c :=
    ⟨{ fan := B'
       isSimplicial := fun c => (hfan c).2
       image_support := by
         intro c
         rw [(hfan c).1]
         exact B.image_support c
       fiber_segment := by
         intro c w hw
         rw [(hfan c).1]
         exact B.fiber_segment c w hw
       face_compat := hfacecompat
       lower_mem_of_isFaceOf := hblowface
       upper_mem_of_isFaceOf := hubface
       lower := L
       lower_cones := hL
       upper := U
       upper_cones := hU }, fun c => rfl⟩
  refine ⟨⟨C, hC⟩, fun c => (hfan c).2, fun c => (hfan c).1, hretain, hunch,
    fun hb => ConeComplex.Cobordism.star_boundary_unchanged hsub hδ hv_mem hv_rel hv_ne hb,
    fun hp => ⟨C, hC,
      ConeComplex.Cobordism.star_preserves_projective hsub hδ hv_mem hv_rel hv_ne C hC hp⟩⟩

end HodgeAtoms
