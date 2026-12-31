module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.canonical_sheaf.euler_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.canonical_sheaf.conormal_determinant
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- For a smooth cubic hypersurface in complex projective five-space, the top exterior power
of its cotangent sheaf is the twist by minus three. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.canonical_sheaf"]
theorem canonical_sheaf
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ A 3)
    (hX : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let H_F := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let X : Scheme := H_F.left
    let i : X ⟶ Proj A := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    let O_X : ℤ → X.Modules := fun k =>
      (Scheme.Modules.pullback i).obj (Proj.twistingSheaf A k)
    let Ω_X : X.Modules :=
      (letI : X.Over (Spec (CommRingCat.of ℂ)) := ⟨H_F.hom⟩; X.relativeDifferentials ℂ)
    Nonempty ((SheafOfModules.exteriorPower X.sheaf 4).obj Ω_X ≅ O_X (-3)) := by
  exact cubicConormalDeterminant F hF hhom hX
    (cubicAmbientCotangentDeterminant F hF hhom hX)

end HodgeAtoms
