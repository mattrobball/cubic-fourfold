module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Compare the trivial torsor at a test point in coordinates with the iterated
pullback of the universal trivial point in the absolute quotient stack. -/
def trivialQuotientFibreCoordinates {U : Scheme.{u}} (G P : Over U)
    [GrpObj G] [ModObj G P] [Smooth G.hom]
    {C T : Over U} (e : C ⟶ P) (x : T ⟶ C) :
    let Q := quotientSlice G P
    let X := sliceExtension Q
    let ξ := SliceExtension.mk (F := Q) P.hom (trivialQuotientStackObj G P)
    (inclFibre (F := Q) T.left T.hom).obj
        (trivialQuotientStackObjAt G P T (x ≫ e)) ≅
      (X.map x.left.op.toLoc).toFunctor.obj
        ((X.map e.left.op.toLoc).toFunctor.obj ξ) := by
  intro Q X ξ
  exact (inclFibre (F := Q) T.left T.hom).mapIso
      (trivialQuotientStackObjAtIsoPullback G P T (x ≫ e)) ≪≫
    eqToIso (pullObj_mk (F := Q) (w₁ := P.hom) (x ≫ e) (trivialQuotientStackObj G P)) ≪≫
    (Cat.Hom.toNatIso (X.mapComp e.left.op.toLoc x.left.op.toLoc)).app ξ

end HodgeAtoms.Stack
