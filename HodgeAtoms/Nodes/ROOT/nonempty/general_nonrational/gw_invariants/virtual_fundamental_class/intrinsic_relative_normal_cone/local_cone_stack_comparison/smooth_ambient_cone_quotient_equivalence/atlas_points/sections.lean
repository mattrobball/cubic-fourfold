module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionTrivialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionTrivialization.api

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

/-- Section of the transported torsor over `Over.mk (y ≫ Y.hom)` attached to `y : b ⟶ Y.left`. -/
def secOfYU (S : ConeQuotientSetup X) {T : Scheme.{0}} {g : T ⟶ X}
    {x : S.Q.obj ⟨op (Over.mk g)⟩} {Y : Over T}
    [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    {b : Scheme.{0}} (y : b ⟶ Y.left) :
    (S.transportTorsorToOver g x.obj.torsor).sheaf.obj.obj (op (Over.mk (y ≫ Y.hom))) :=
  eY.hom.hom.hom.app (op (Over.mk (y ≫ Y.hom)))
    ((hTorY.toTorsorSectionEquiv (op (Over.mk (y ≫ Y.hom)))).symm (Over.homMk y rfl))

/-- The corresponding section on the iterated slice. -/
def secOfY (S : ConeQuotientSetup X) {T : Scheme.{0}} {g : T ⟶ X}
    {x : S.Q.obj ⟨op (Over.mk g)⟩} {Y : Over T}
    [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    {b : Scheme.{0}} (y : b ⟶ Y.left) :
    x.obj.torsor.sheaf.obj.obj (op ((sliceEquivFwd g).obj (Over.mk (y ≫ Y.hom)))) :=
  cast (S.transportTorsorToOver_sheaf_obj g x.obj.torsor (Over.mk (y ≫ Y.hom)))
    (secOfYU S hTorY eY y)

/-- The cone arrow obtained by lifting the torsor section defined by a point of Y. -/
def coneOfY (S : ConeQuotientSetup X) {T : Scheme.{0}} {g : T ⟶ X}
    {x : S.Q.obj ⟨op (Over.mk g)⟩} {Y : Over T}
    [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    (lift : ∀ (W : Over (Over.mk g)), x.obj.torsor.sheaf.obj.obj (op W) → (yoneda.obj S.H).obj (op W.left))
    {b : Scheme.{0}} (y : b ⟶ Y.left) : Over.mk ((y ≫ Y.hom) ≫ g) ⟶ S.H :=
  lift _ (secOfY S hTorY eY y)

/-- The map to Y corresponding to a section on the iterated slice. -/
def yOver (S : ConeQuotientSetup X) {T : Scheme.{0}} {g : T ⟶ X}
    {x : S.Q.obj ⟨op (Over.mk g)⟩} {Y : Over T}
    [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    {b : Scheme.{0}} (u : b ⟶ T)
    (p : x.obj.torsor.sheaf.obj.obj (op ((sliceEquivFwd g).obj (Over.mk u)))) : Over.mk u ⟶ Y :=
  hTorY.toTorsorSectionEquiv (op (Over.mk u))
    (eY.inv.hom.hom.app (op (Over.mk u)) (cast (S.transportTorsorToOver_sheaf_obj g x.obj.torsor (Over.mk u)).symm p))

/-- The lifted arrow has the prescribed image in the quotient target. -/
lemma coneOfY_jB (S : ConeQuotientSetup X) {T : Scheme.{0}} {g : T ⟶ X}
    {x : S.Q.obj ⟨op (Over.mk g)⟩} {Y : Over T}
    [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    (lift : ∀ (W : Over (Over.mk g)), x.obj.torsor.sheaf.obj.obj (op W) → (yoneda.obj S.H).obj (op W.left))
    (hfac : ∀ (W : Over (Over.mk g)) (p : x.obj.torsor.sheaf.obj.obj (op W)), S.jB W.left (lift W p) = x.obj.toB W p)
    {b : Scheme.{0}} (y : b ⟶ Y.left) :
    S.jB ((sliceEquivFwd g).obj (Over.mk (y ≫ Y.hom))).left (coneOfY S hTorY eY lift y) =
      x.obj.toB ((sliceEquivFwd g).obj (Over.mk (y ≫ Y.hom))) (secOfY S hTorY eY y) := by
  delta coneOfY
  exact hfac _ _

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
