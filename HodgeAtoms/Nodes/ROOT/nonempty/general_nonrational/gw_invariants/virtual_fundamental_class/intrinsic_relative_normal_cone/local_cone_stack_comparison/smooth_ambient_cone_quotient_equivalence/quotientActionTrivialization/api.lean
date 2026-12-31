module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionTrivialization
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionTrivialization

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

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- Sections of the transported torsor over `W` are sections of the original torsor over
the corresponding slice test. -/
lemma transportTorsorToOver_sheaf_obj {T : Scheme.{0}} (g : T ⟶ X)
    (P : Sheaf.Torsor ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over (Over.mk g))).obj
      (S.A.over (Over.mk g)))) (W : Over T) :
    (S.transportTorsorToOver g P).sheaf.obj.obj (op W) =
      P.sheaf.obj.obj (op ((sliceEquivFwd g).obj W)) := by
  rfl

/-- Restriction of sections along a map into the transported torsor agrees with restriction
in the original torsor along the slice functor. -/
lemma transportTorsorToOver_sheaf_map {T : Scheme.{0}} (g : T ⟶ X)
    (P : Sheaf.Torsor ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over (Over.mk g))).obj
      (S.A.over (Over.mk g)))) {W₁ W₂ : Over T} (u : W₂ ⟶ W₁)
    (a : (S.transportTorsorToOver g P).sheaf.obj.obj (op W₁)) :
    cast (S.transportTorsorToOver_sheaf_obj g P W₂)
        ((S.transportTorsorToOver g P).sheaf.obj.map u.op a) =
      P.sheaf.obj.map ((sliceEquivFwd g).map u).op
        (cast (S.transportTorsorToOver_sheaf_obj g P W₁) a) := by
  rfl

/-- The pullback of `S.EGrp` along `g` is affine over the base. -/
lemma pullbackEGrp_isAffineHom {T : Scheme.{0}} (g : T ⟶ X) :
    IsAffineHom (S.pullbackEGrp g).X.hom := by
  have := S.isAffineE
  change IsAffineHom ((Over.pullback g).obj S.E).hom
  infer_instance

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
