module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.true_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_lift_fibre_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift

public section

open CategoryTheory Bicategory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Given two maps from a scheme to the charts and an explicit coherence 2-cell between the two composites to `S`,
the specified lift `h_{A'U} ⟶ X ×_S h_T` has algebraic-space-representable 2-fibre products
with every map `t' : h_T' ⟶ X ×_S h_T`. -/
@[blueprint "def.stack_layer.users.relative_duality.atlas_chart_lift_space_rep"]
theorem atlas_chart_lift_space_rep
    {X S : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X S)
    (V : SmoothAtlas S.toSchPseudofunctor)
    (A : SmoothAtlas (twoFibreProductStack p V.map).toSchPseudofunctor)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) S)
    {A'U : Scheme.{u}} (a : A'U ⟶ A.U) (b : A'U ⟶ T)
    (θ₀ : (ofPresheafHom (yoneda.map a) ≫
          (A.map ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map)) ≫ p ≅
        ofPresheafHom (yoneda.map b) ≫ t) :
    ∀ (T' : Scheme.{u})
      (t' : (schemeStack T').toSchPseudofunctor ⟶
        (twoFibreProductStack p t).toSchPseudofunctor),
      Nonempty (SpaceRep
          (twoFibreProductLift p t
            (ofPresheafHom (yoneda.map a) ≫
              (A.map ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map))
            (ofPresheafHom (yoneda.map b)) θ₀)
          t') := by
  intro T' t'
  -- Monotonicity in the property: a representation with any property is one with the
  -- always-true property.
  have hmono : ∀ {Q : BaseHomProperty.{u}} {F' G' : SchPseudofunctor.{u}}
      (f' : F'.StrongTrans G'), IsRepresentableWith Q f' →
      IsRepresentableWith (fun _ _ _ => True) f' := by
    intro Q F' G' f' h
    obtain ⟨hF', hG', hR⟩ := h
    exact ⟨hF', hG', fun T'' t'' => ⟨(hR T'' t'').choose, trivial⟩⟩
  -- The scheme map `a` gives a representable morphism of scheme stacks.
  have : ((⊤ : MorphismProperty Scheme.{u}).pullbacks).IsStableUnderBaseChange :=
    inferInstance
  have hha := hmono _ (schemeMap_isRepresentableWith a
    (MorphismProperty.pullbacks_mk
      (P := (⊤ : MorphismProperty Scheme.{u}))
      (IsPullback.of_id_fst (f := a)) trivial))
  -- The first projection of `X ×_S h_{V.U}` to `X` is representable (the other leg `V.map` is,
  -- by the smooth atlas `V`), and the atlas map `A.map` is representable; hence the chart map
  -- `A₀ : h_{A'U} ⟶ X` is representable by algebraic spaces.
  have hfst := hmono _ (twoFibreProductFst_isRepresentableWith p V.map V.isSmooth)
  have hA₀ : IsRepresentableWith (fun _ _ _ => True)
      (ofPresheafHom (yoneda.map a) ≫
        (A.map ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map)) :=
    hmono _ (isRepresentableWith_of_iso
      (α_ (ofPresheafHom (yoneda.map a)) A.map
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map))
      (show IsRepresentableWith (fun _ _ _ => True)
          ((ofPresheafHom (yoneda.map a) ≫ A.map) ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map) from
        IsRepresentableWith.true_comp _ _
          (IsRepresentableWith.true_comp _ _ (hmono _ hha) (hmono _ A.isSmooth)) hfst))
  -- The 2-fibre product of the lift `L` with the test `t'` is represented by an algebraic
  -- space (the fibre construction, from the representability of the chart map).
  exact atlas_chart_lift_fibre_data p V t
    (ofPresheafHom (yoneda.map a) ≫
      (A.map ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map))
    (ofPresheafHom (yoneda.map b)) θ₀ hA₀ T' t'

end HodgeAtoms.Stack
