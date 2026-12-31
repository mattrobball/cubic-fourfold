module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_face_compat

/-!
# Uniqueness of the local subdivision fan on overlapping charts

Two chart-local subdivision models for the same proper morphism at closed points of the same cell
must carry the same fan whenever their chart neighborhoods meet that cell at a closed point.
-/

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- If two chart-local subdivision models for a proper morphism `f : W₁ ⟶ W₂` at closed points of
the same cell `c` overlap at a closed point `x` of `c`, then their subdivision fans coincide. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_fan_eq_on_overlap"]
theorem localSubdivisionFan_eq_on_overlap {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    {U₂ : W₂.left.Opens}
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (f : W₁ ⟶ W₂) [IsProper f.left]
    (c : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Cell)
    [Fintype ((ConeComplex.mk _ hK).rays c)]
    {p₁ p₂ : W₂.left} (_hp₁ : IsClosed ({p₁} : Set W₂.left)) (_hp₂ : IsClosed ({p₂} : Set W₂.left))
    (_hp₁c : p₁ ∈ toroidalBoundaryComplex.carrier c)
    (_hp₂c : p₂ ∈ toroidalBoundaryComplex.carrier c)
    {Φ₁ Φ₂ : TauCeti.Toric.Fan ((ConeComplex.mk _ hK).cellLattice c)}
    (M₁ : LocalSubdivisionChart W₂ W₁ U₂ hK c p₁ Φ₁ f)
    (M₂ : LocalSubdivisionChart W₂ W₁ U₂ hK c p₂ Φ₂ f)
    {x : W₂.left} (_hx : IsClosed ({x} : Set W₂.left))
    (_hxc : x ∈ toroidalBoundaryComplex.carrier c)
    (_hx₁ : x ∈ M₁.η.chart.V) (_hx₂ : x ∈ M₂.η.chart.V) :
    Φ₁ = Φ₂ := by
  -- Recenter `M₂` from `p₂` to the overlap point `x ∈ M₂.η.chart.V`, then apply face compatibility
  -- with `d = c`.
  let M₂' : LocalSubdivisionChart W₂ W₁ U₂ hK c x Φ₂ f :=
    { η :=
        { chart :=
            { V := M₂.η.chart.V
              p_mem_V := _hx₂
              X := M₂.η.chart.X
              eta := M₂.η.chart.eta
              eta_over_base := M₂.η.chart.eta_over_base
              eta_etale := M₂.η.chart.eta_etale }
          torus_preimage := M₂.η.torus_preimage }
      m := M₂.m
      dim_eq := M₂.dim_eq
      e := M₂.e
      torus_iff := M₂.torus_iff
      coord_iff := M₂.coord_iff
      isSubdivision := M₂.isSubdivision
      pullback_iso := M₂.pullback_iso }
  have hcc : (ConeComplex.mk _ hK).faceLE c c :=
    (toroidalBoundaryComplex.faceLE_iff c c).mpr subset_closure
  have hcones := localSubdivisionFan_face_compat hK f c c Set.Subset.rfl hcc
    _hp₁ _hx _hp₁c _hxc M₁ M₂' _hx₁
  have hid : LinearMap.funLeft ℝ ℝ
      (Set.inclusion (Set.Subset.rfl : (ConeComplex.mk _ hK).rays c ⊆ (ConeComplex.mk _ hK).rays c)) =
      LinearMap.id := by
    ext v r
    rfl
  apply TauCeti.Toric.Fan.ext
  rw [hcones]
  ext σ
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro hσ
    refine ⟨σ, ⟨hσ, fun _ _ r hr => (hr r.2).elim⟩, ?_⟩
    rw [hid]
    ext v
    simp
  · rintro ⟨τ, ⟨hτ, -⟩, rfl⟩
    have hmap : τ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion Set.Subset.rfl)) = τ := by
      rw [hid]
      ext v
      simp
    rwa [hmap]

end HodgeAtoms
