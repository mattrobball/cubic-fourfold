module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionTrivialization.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.sections

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Cones CategoricalPullback
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry MonObj

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

variable {X : Scheme.{0}}

/-- Reading the point represented by a section recovers that section over its original base map. -/
lemma secOfY_yOver (S : ConeQuotientSetup X) {T : Scheme.{0}} {g : T ⟶ X}
    {x : S.Q.obj ⟨op (Over.mk g)⟩} {Y : Over T}
    [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    {b : Scheme.{0}} (u : b ⟶ T)
    (p : x.obj.torsor.sheaf.obj.obj (op ((sliceEquivFwd g).obj (Over.mk u)))) :
    HEq (S.secOfY hTorY eY (S.yOver hTorY eY u p).left) p := by
  have recover (y : b ⟶ Y.left) (w : b ⟶ T) (hw : y ≫ Y.hom = w)
      (v : Over.mk w ⟶ Y) (hv : y = v.left) :
      HEq (S.secOfY hTorY eY y)
        (eY.hom.hom.hom.app (op (Over.mk w))
          ((hTorY.toTorsorSectionEquiv (op (Over.mk w))).symm v)) := by
    subst w
    have he : (Over.homMk y rfl : Over.mk (y ≫ Y.hom) ⟶ Y) = v :=
      Over.OverMorphism.ext hv
    dsimp only [secOfY, secOfYU]
    rw [he]
    exact cast_heq _ _
  let v : Over.mk u ⟶ Y := S.yOver hTorY eY u p
  refine (recover v.left u (Over.w v) v rfl).trans ?_
  let a := cast (S.transportTorsorToOver_sheaf_obj g x.obj.torsor (Over.mk u)).symm p
  have cancel : eY.hom.hom.hom.app (op (Over.mk u))
      (eY.inv.hom.hom.app (op (Over.mk u)) a) = a :=
    congrArg (fun k => k.hom.hom.app (op (Over.mk u)) a) eY.inv_hom_id
  dsimp only [v, yOver]
  rw [Equiv.symm_apply_apply, cancel]
  exact cast_heq _ p

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
