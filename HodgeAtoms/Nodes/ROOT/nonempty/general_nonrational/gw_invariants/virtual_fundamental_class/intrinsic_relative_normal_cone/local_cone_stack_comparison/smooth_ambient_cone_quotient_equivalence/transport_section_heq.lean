module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionTrivialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionTrivialization.api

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

/-- Two sections over `Over.mk u` and `Over.mk v` which become equal after transporting them
through the same isomorphism to a transported torsor, with `u = v`, have equal underlying
morphisms. -/
lemma eq_of_transport_section_heq (S : ConeQuotientSetup X) {T : Scheme.{0}} {g : T ⟶ X}
    {x : S.Q.obj ⟨op (Over.mk g)⟩} {Y : Over T}
    [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    {b : Scheme.{0}} {u v : b ⟶ T} (hu : u = v)
    (y : Over.mk u ⟶ Y) (z : Over.mk v ⟶ Y)
    (h : HEq
      (cast (S.transportTorsorToOver_sheaf_obj g x.obj.torsor (Over.mk u))
        (eY.hom.hom.hom.app (op (Over.mk u)) ((hTorY.toTorsorSectionEquiv (op (Over.mk
    u))).symm y)))
      (cast (S.transportTorsorToOver_sheaf_obj g x.obj.torsor (Over.mk v))
        (eY.hom.hom.hom.app (op (Over.mk v)) ((hTorY.toTorsorSectionEquiv (op (Over.mk
    v))).symm z)))) :
    y.left = z.left := by
  subst v
  apply congrArg Over.Hom.left
  apply (hTorY.toTorsorSectionEquiv (op (Over.mk u))).symm.injective
  have hEq :
      eY.hom.hom.hom.app (op (Over.mk u))
          ((hTorY.toTorsorSectionEquiv (op (Over.mk u))).symm y) =
        eY.hom.hom.hom.app (op (Over.mk u))
          ((hTorY.toTorsorSectionEquiv (op (Over.mk u))).symm z) :=
    eq_of_heq ((cast_heq _ _).symm.trans (h.trans (cast_heq _ _)))
  have hcongr := congrArg (eY.inv.hom.hom.app (op (Over.mk u))) hEq
  have h1i := congrArg (fun k => k.hom.hom.app (op (Over.mk u))
    ((hTorY.toTorsorSectionEquiv (op (Over.mk u))).symm y)) eY.hom_inv_id
  have h2i := congrArg (fun k => k.hom.hom.app (op (Over.mk u))
    ((hTorY.toTorsorSectionEquiv (op (Over.mk u))).symm z)) eY.hom_inv_id
  exact h1i.symm.trans (hcongr.trans h2i)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient

end
