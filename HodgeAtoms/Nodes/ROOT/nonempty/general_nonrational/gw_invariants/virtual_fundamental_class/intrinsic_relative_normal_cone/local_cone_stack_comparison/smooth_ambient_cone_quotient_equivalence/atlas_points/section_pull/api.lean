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

/-- Restricting a point section along a morphism of test schemes matches restriction of the
associated section in the original torsor along the slice functor. -/
lemma secOfY_naturality (S : ConeQuotientSetup X) {T : Scheme.{0}} {g : T ⟶ X}
    {x : S.Q.obj ⟨op (Over.mk g)⟩} {Y : Over T}
    [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    {b b' : Scheme.{0}} (f : b' ⟶ b) (y : b ⟶ Y.left) :
    let u : Over.mk ((f ≫ y) ≫ Y.hom) ⟶ Over.mk (y ≫ Y.hom) :=
      Over.homMk f (by simp [Category.assoc])
    secOfY S hTorY eY (f ≫ y) =
      x.obj.torsor.sheaf.obj.map ((sliceEquivFwd g).map u).op (secOfY S hTorY eY y) := by
  let u : Over.mk ((f ≫ y) ≫ Y.hom) ⟶ Over.mk (y ≫ Y.hom) :=
    Over.homMk f (by simp [Category.assoc])
  have hsecU : secOfYU S hTorY eY (f ≫ y) =
      (S.transportTorsorToOver g x.obj.torsor).sheaf.obj.map u.op (secOfYU S hTorY eY y) := by
    dsimp only [secOfYU]
    have h1 : (Over.homMk (f ≫ y) rfl : Over.mk ((f ≫ y) ≫ Y.hom) ⟶ Y) =
        u.op.unop ≫ (Over.homMk y rfl : Over.mk (y ≫ Y.hom) ⟶ Y) := by ext1; rfl
    rw [h1, ← GrothendieckTopology.IsTorsor.toTorsorSectionEquiv_symm_map hTorY u.op]
    exact NatTrans.naturality_apply eY.hom.hom.hom u.op _
  show secOfY S hTorY eY (f ≫ y) =
    x.obj.torsor.sheaf.obj.map ((sliceEquivFwd g).map u).op (secOfY S hTorY eY y)
  dsimp only [secOfY]
  rw [hsecU]
  exact S.transportTorsorToOver_sheaf_map g x.obj.torsor u (secOfYU S hTorY eY y)

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
