module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import TauCeti.Geometry.Manifold.DeRham.Map
public import Mathlib.Geometry.Manifold.Instances.Real
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.coefficient_naturality
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_pullback_natural
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition

public section

open AlgebraicGeometry CategoryTheory TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms.SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- A smooth self-map of a smooth cubic fourfold whose derivative commutes with multiplication by
`i` preserves the Hodge pieces of cohomology. -/
@[blueprint "nl_hodge_pullback"]
theorem hodge_mpullback (f : F.Points → F.Points)
    (hf : ContMDiff 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) ∞ f)
    (hI : ∀ (p : F.Points) (u : Fin 4 → ℂ),
      (show (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) from
          mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) f p) (Complex.I • u) =
        Complex.I • (show (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) from
          mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) f p) u)
    (r s : ℕ)
    (z : (TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r + s))
    (hz : z ∈ (deRhamClass (E := Fin 4 → ℂ) F.Points).2 r s) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨f, hf.continuous⟩) (r + s)).hom z ∈
      (deRhamClass (E := Fin 4 → ℂ) F.Points).2 r s := by
  have hJ : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) F.Points)
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) F.Points) f := by
    refine isPseudoholomorphic_iff.2 fun p => ?_
    have hJv (q : F.Points) (a : Fin 4 → ℂ) :
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) F.Points) q a =
          Complex.I • a :=
      congrArg (fun T : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) => T a)
        (SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold
          (E := Fin 4 → ℂ) (M := F.Points) q)
    refine isPseudoholomorphicAt_of_hasMFDerivAt
      (hf.mdifferentiable (by simp) p).hasMFDerivAt fun w => ?_
    exact (congrArg (mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) f p) (hJv p w)).trans
      ((hI p w).trans (hJv (f p) _).symm)
  rw [deRhamClass_snd_eq_map_hodgePiece] at hz ⊢
  obtain ⟨c, hc, rfl⟩ := hz
  obtain ⟨φ, hφ, rfl⟩ := (complexDeRhamCohomology.mem_hodgePiece_iff _ rfl c).1 hc
  have hclosed : SmoothForm.mpullback f hf (φ : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ (r + s)) ∈
      complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points (r + s) := by
    rw [mem_complexClosedForms, SmoothForm.mextDerivₗ_mpullback,
      (mem_complexClosedForms _ _).1 φ.2, map_zero]
  refine Submodule.mem_map.2 ⟨complexDeRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) (r + s) ⟨_, hclosed⟩,
    (complexDeRhamCohomology.mem_hodgePiece_iff _ rfl _).2 ⟨⟨_, hclosed⟩,
      hφ.mpullback hf hJ, rfl⟩, ?_⟩
  exact complexDeRhamComparison_pullback 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) F.Points F.Points f hf
    (r + s) φ ⟨_, hclosed⟩ rfl

/-- The complex class of the pullback of a closed real four-form is the pullback of its class. -/
theorem complexClass_mpullback (f : F.Points → F.Points)
    (hf : ContMDiff 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) ∞ f)
    (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
    F.complexClass (TauCeti.closedForms.mpullback f hf 4 b) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨f, hf.continuous⟩) 4).hom (F.complexClass b) := by
  have hc (β : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
      F.complexClass β =
        coefficientMap (algebraMap ℝ ℂ) (TopCat.of F.Points) 4 (F.realClass 4 β) :=
    (F.complexClass_def β).trans (F.coefficientMap_realClass 4 β).symm
  rw [hc, hc, singularCohomologyMap_coefficientMap, ← SmoothCubicEquation.realClass_mpullback f hf]

end HodgeAtoms.SmoothCubicEquation
