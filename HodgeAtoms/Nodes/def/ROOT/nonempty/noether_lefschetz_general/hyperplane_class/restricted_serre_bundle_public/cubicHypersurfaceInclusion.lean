module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.AnalyticSheaf
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Analytification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold

/-!
# The restricted Serre bundle `O_{P^5}(1)|_X` on a smooth cubic fourfold
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The canonical morphism `i : Proj(R/(F)) → Proj(R) = P^5_C` induced by the graded
quotient map `R → R/(F)`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.inclusion"]
def cubicHypersurfaceInclusion
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) := by
  let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {F}) := by
    apply Ideal.homogeneous_span 𝒜 {F}
    intro x hx
    rcases hx with rfl
    exact ⟨3, hhom⟩
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {F})
  letI : GradedRing ℬ :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
  let f : 𝒜 →+*ᵍ ℬ :=
    { toRingHom := q.toRingHom
      map_mem := fun {i x} hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hx }
  have hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f := by
    show (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi y hy
    obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 (Ideal.span {F})).1 hy
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx)
  exact Proj.map f hf

/-- The restricted Serre bundle `L_alg = i^* O_{P^5}(1)` on the cubic hypersurface
`X = Proj(R/(F))`: the pullback along the canonical morphism `i` of the degree `+1`
local-fraction sheaf on `Proj(R)`, which is the sheaf associated to `R(1)`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle"]
def restrictedSerreBundle
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (_hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left.Modules :=
  (Scheme.Modules.pullback (cubicHypersurfaceInclusion F hF hhom)).obj
    (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1)







end HodgeAtoms
