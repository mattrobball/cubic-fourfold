module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientCarrierMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.specialize
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.conormal_atlas_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
public section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack


open Bicategory

set_option backward.isDefEq.respectTransparency false in
theorem normalFibreTransition_over {X N Z Y : StackInGroupoids.{0}} {U V : Scheme.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v : (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : V ⟶ U) (cell : v ≅ HodgeAtoms.schemeStackMap h ≫ u)
    {p : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {q : Y.toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor}
    (a : Z.toSchPseudofunctor ⟶ (twoFibreProductStack π u).toSchPseudofunctor)
    (b : Y.toSchPseudofunctor ⟶ (twoFibreProductStack π v).toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (ha : a ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π u ≅ p)
    (hb : b ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π v ≅ q)
    (e : b ≫ normalFibreRestriction (X := X) (N := N) (U := U) (W := V) π u v h cell.symm ≅ g ≫ a) :
    Nonempty (g ≫ p ≅ q ≫ schemeStackMap h) := by
  let R := normalFibreRestriction (X := X) (N := N) (U := U) (W := V) π u v h cell.symm
  let r := TauCeti.Stack.twoFiberProduct.snd.{1,0} π u
  let s := TauCeti.Stack.twoFiberProduct.snd.{1,0} π v
  have er : R ≫ r ≅ s ≫ schemeStackMap h :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _
  exact ⟨whiskerLeftIso g ha.symm ≪≫ (α_ g a r).symm ≪≫ whiskerRightIso e.symm r ≪≫
    α_ b R r ≪≫ whiskerLeftIso b er ≪≫ (α_ b s _).symm ≪≫ whiskerRightIso hb _⟩

theorem sliceBase_chartMap {U V T : Scheme.{0}}
    {F : LocallyDiscrete (Over V)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {G : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (h : V ⟶ U) (x : (totalProj F).Fiber T) (y : (totalProj G).Fiber T)
    (e : SliceExtension.g y = SliceExtension.g x ≫ h) :
    y.1.base.hom = eqToHom (y.2.trans x.2.symm) ≫ x.1.base.hom ≫ h := by
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  change x.base.left = T at hx
  change y.base.left = T at hy
  subst T
  rcases x with ⟨X,xx⟩
  rcases y with ⟨Y,yy⟩
  rcases X with ⟨X,_,_⟩
  rcases Y with ⟨Y,_,_⟩
  change Y = X at hy
  subst Y
  erw [eqToHom_refl, Category.id_comp]
  exact e

set_option backward.isDefEq.respectTransparency false in
theorem conormalQuotient_overChart {U V : Scheme.{0}}
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H') (h : V ⟶ U)
    (g : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (e : g ≫ (conormalTranslationQuotient d).toBase ≅
      (conormalTranslationQuotient d').toBase ≫ schemeStackMap h) :
    let P := conormalQuotientTotal d'
    let Q := Pseudofunctor.CoGrothendieck.map g ⋙ conormalQuotientTotal d
    ∀ x, (Q.obj x).base.hom = eqToHom
      (((Pseudofunctor.CoGrothendieck.map g).obj x).fiber.2.trans x.fiber.2.symm) ≫
        (P.obj x).base.hom ≫ h := by
  intro P Q x
  exact sliceBase_chartMap h x.fiber ((Pseudofunctor.CoGrothendieck.map g).obj x).fiber
    (Discrete.eq_of_hom ((e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber))

end HodgeAtoms.Stack
