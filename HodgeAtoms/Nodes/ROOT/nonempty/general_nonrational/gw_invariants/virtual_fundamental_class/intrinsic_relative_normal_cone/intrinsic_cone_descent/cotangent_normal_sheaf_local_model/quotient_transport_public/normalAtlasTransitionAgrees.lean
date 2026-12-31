module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u







universe v






/-- The atlas component of a quotient transition carries the distinguished
section by the very same torsor unit as the transition on all torsors. -/
def normalAtlasTransitionAgrees {U' U : Scheme.{0}}
    {A' C' : Over U'} {A C : Over U} [GrpObj A'] [ModObj A' C'] [IsAffineHom A'.hom]
    [GrpObj A] [ModObj A C] [IsAffineHom A.hom]
    {h : U' ⟶ U} {a : A'.left ⟶ A.left} {c : C'.left ⟶ C.left}
    {g : (quotientStackOver A' C').X.toSchPseudofunctor ⟶
      (quotientStackOver A C).X.toSchPseudofunctor}
    (P : (quotientStackOver A' C').X.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice A' C').CoGrothendieck)
    (Q : (quotientStackOver A C).X.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice A C).CoGrothendieck)
    (push : NormalQuotientPushforward h a c P (Pseudofunctor.CoGrothendieck.map g ⋙ Q))
    (atlas' : (schemeStack C'.left).toSchPseudofunctor ⟶
      (quotientStackOver A' C').X.toSchPseudofunctor)
    (atlas : (schemeStack C.left).toSchPseudofunctor ⟶
      (quotientStackOver A C).X.toSchPseudofunctor)
    (atlasCell : atlas' ≫ g ≅ HodgeAtoms.schemeStackMap c ≫ atlas)
    (T : Over U') (x : T ⟶ C')
    (sectionMap : T ⟶ (P.obj ⟨T.left, (atlas'.app ⟨op T.left⟩).toFunctor.obj ⟨⟨x.left⟩⟩⟩).fiber.E)
    (targetSection : ∀ (t : Over U) (y : t ⟶ C),
      t ⟶ (Q.obj ⟨t.left, (atlas.app ⟨op t.left⟩).toFunctor.obj ⟨⟨y.left⟩⟩⟩).fiber.E)
    (hc : c ≫ C.hom = C'.hom ≫ h) : Prop :=
  let t : Over U := Over.mk (T.hom ≫ h)
  let y : t ⟶ C := Over.homMk (x.left ≫ c)
    ((Category.assoc _ _ _).trans <| (congrArg (x.left ≫ ·) hc).trans <|
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) (Over.w x)))
  let z : (quotientStackOver A' C').X.toSchPseudofunctor.CoGrothendieck :=
    ⟨T.left, (atlas'.app ⟨op T.left⟩).toFunctor.obj ⟨⟨x.left⟩⟩⟩
  let cell := (Pseudofunctor.StrongTrans.isoApp atlasCell ⟨op T.left⟩).hom.toNatTrans.app ⟨⟨x.left⟩⟩
  let incl := Pseudofunctor.CoGrothendieck.ι (quotientStackOver A C).X.toSchPseudofunctor T.left
  sectionMap.left ≫ push.unit z ≫
      (normalQuotientCarrierMap (Q.map (incl.map cell))).left =
    (targetSection t y).left






end HodgeAtoms.Stack

