module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api

public section

open AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The rank of a finite locally free sheaf on a smooth projective complex variety, when it is
known to be constant `r` on every point, is `r`: `bundleRank` is the unique such constant,
and the variety is nonempty (it is integral). -/
theorem bundleRank_eq_of_forall_rank_eq (F : SmoothProjectiveComplexVariety)
    (E : FiniteLocallyFreeSheaf F.scheme) (r : ℕ) (hr : ∀ x, E.rank x = r) :
    QRR.bundleRank F E = r := by
  have hun : ∀ r', FiniteLocallyFreeSheaf.isConstantRank F.scheme r' E → r' = r := by
    intro r' hr'
    have hN : Nonempty F.scheme := inferInstance
    obtain ⟨x⟩ := hN
    have hx' := (FiniteLocallyFreeSheaf.isConstantRank_iff E r').mp hr' x
    exact hx'.symm.trans (hr x)
  rw [QRR.bundleRank_def]
  exact hun _ (QRR.exists_isConstantRank F E).choose_spec

/-- The trivial line `𝒪_X` (the free sheaf on one element `PUnit`) on a smooth projective
complex variety has `bundleRank` equal to `1`. This identifies the rank factor in the equivariant
normal Chern polynomial of `O_X` (weight `-1`) in the fixed-locus twisted restriction. -/
theorem bundleRank_free_punit (F : SmoothProjectiveComplexVariety) :
    QRR.bundleRank F (FiniteLocallyFreeSheaf.free F.scheme PUnit) = 1 := by
  have h := bundleRank_eq_of_forall_rank_eq F _ (Nat.card PUnit)
    (fun x => FiniteLocallyFreeSheaf.rank_free_apply PUnit x)
  rwa [Nat.card_unique] at h

/-- For an invertible sheaf `L` on a smooth projective complex variety, the finite locally free
sheaf attached to `L` has `bundleRank` equal to `1`. This identifies the rank factor in the
equivariant normal Chern polynomial of the exceptional-divisor line `O_{X̃}(-D)` in the
fixed-locus twisted restriction. -/
theorem bundleRank_toFiniteLocallyFree (F : SmoothProjectiveComplexVariety)
    (L : InvertibleSheaf F.scheme) :
    QRR.bundleRank F ((InvertibleSheaf.toFiniteLocallyFree F.scheme).obj L) = 1 :=
  bundleRank_eq_of_forall_rank_eq F _ 1
    (fun x => InvertibleSheaf.rank_toFiniteLocallyFree_apply L x)

end HodgeAtoms
