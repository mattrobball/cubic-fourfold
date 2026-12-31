module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_bidual

import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import StacksFrontier.Algebra.Homology.InternalHomComplex
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)



/-- The dual of a degree-zero bundle is represented by the single complex
of its sheaf dual, via the derived single-dual comparison. -/
theorem bigJFixed_single_transpose {Y : StackInGroupoids.{0}}
    (T : DifferentialStackModules Y)
    (hT : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[Y]) T) :
    let L := DerivedCategory.singleFunctor (DifferentialStackModules Y) 0
    Nonempty (complexDual (L.obj T) ≅ L.obj T.dual) := by
  intro L
  let : MonoidalClosed D[Y] := derivedSheafMonoidalClosedData Ret[Y]
  have : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  have : T.IsLocallyFree := hT.1
  have : T.IsFinitePresentation := hT.2
  have hTdual : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[Y])
      ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit T
  have hTf := isFiniteLocallyFree_flat Ret[Y] T hT
  have hDf := isFiniteLocallyFree_flat Ret[Y] _ hTdual
  have : IsIso (ringedSiteDerivedSingleDual Ret[Y] T hTf hDf) :=
    ringedSiteDerivedSingleDual_isIso Ret[Y] T hT hTf hDf
  exact ⟨(asIso (ringedSiteDerivedSingleDual Ret[Y] T hTf hDf)).symm⟩

end HodgeAtoms.Stack
