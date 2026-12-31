module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass_congr

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The `k`-valued Grothendieck Chern classes `c_0, …, c_r ∈ H^*(Y(ℂ); k)` of the topological
complex vector bundle on `Y(ℂ)` associated to a finite locally free `O_Y`-module `E₀` of constant
rank `r`. Defined by choosing any atlas of frames for `E₀`; by `algebraicBundleChernClass_eq`,
the result does not depend on the choice of atlas. -/
@[blueprint "algebraic_bundle_chern_class"]
def algebraicBundleChernClass
    (Y : Over (Spec ↧ℂ)) (r : ℕ)
    (E₀ : FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (k : Type) [CommRing k] :
    Fin (Module.finrank ℂ (Fin r → ℂ) + 1) → OrdinaryCohomologyRing (ComplexPoint Y) k :=
  masterNormalChernClass (ComplexPoint Y) (Fin r → ℂ)
    (topologicalVectorBundleOnPoints Y r E₀
      (exists_topologicalVectorBundleOnPointsAtlas Y r E₀).some).Fiber k

/-- For any atlas of frames `a` for `E₀`, `algebraicBundleChernClass Y r E₀ k` agrees with the
Grothendieck Chern classes of `topologicalVectorBundleOnPoints Y r E₀ a`. -/
theorem algebraicBundleChernClass_eq
    (Y : Over (Spec ↧ℂ)) (r : ℕ)
    (E₀ : FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (a : TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj)
    (k : Type) [CommRing k] :
    algebraicBundleChernClass Y r E₀ k =
      masterNormalChernClass (ComplexPoint Y) (Fin r → ℂ)
        (topologicalVectorBundleOnPoints Y r E₀ a).Fiber k := by
  obtain ⟨φ, hφ⟩ := topologicalVectorBundleOnPoints_atlas_iso Y r E₀
    (exists_topologicalVectorBundleOnPointsAtlas Y r E₀).some a
  exact masterNormalChernClass_congr (ComplexPoint Y) (Fin r → ℂ) _ _ φ hφ k

end HodgeAtoms
