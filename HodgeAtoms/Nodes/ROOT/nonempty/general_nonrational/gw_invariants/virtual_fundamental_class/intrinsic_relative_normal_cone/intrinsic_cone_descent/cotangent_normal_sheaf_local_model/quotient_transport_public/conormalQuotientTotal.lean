module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.conormalTranslationQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u







universe v

set_option backward.isDefEq.respectTransparency false in
def conormalQuotientTotal {U : Scheme.{schemeLevel}} {E H : QuasicoherentSheaf U} (d : E ⟶ H) :
    let A := relativeSpecSymmetricAlgebraAddGrp U
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice (A.obj (op H)).X (A.obj (op E)).X).CoGrothendieck := by
  dsimp only [conormalTranslationQuotient, quotientStackOver, StackOver.ofSlice]
  exact sliceExtensionTotalComparison _











end HodgeAtoms.Stack

