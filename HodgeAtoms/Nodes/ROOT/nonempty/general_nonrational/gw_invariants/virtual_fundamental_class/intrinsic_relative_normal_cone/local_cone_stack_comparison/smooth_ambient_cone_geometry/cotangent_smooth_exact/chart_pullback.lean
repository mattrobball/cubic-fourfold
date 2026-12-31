module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_restrict
import HodgeAtoms.Nodes.Concepts.two_fibre_product_change_of_base_cartesian

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A chart `x` of `P ×_S V` and a square over `q : P' ⟶ P` give a map to `P' ×_S V` whose cell is the
pasted cell of the square. -/
@[blueprint "cotangent_smooth_exact_lifted_chart"]
theorem exists_liftedChart {S P P' V Q T : SchPseudofunctor.{u}}
    (p : P ⟶ S) (p' : P' ⟶ S) (q : P' ⟶ P) (v : V ⟶ S) (η : p' ≅ q ≫ p)
    (x : Q ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p v) (r : Q ⟶ P) (s : Q ⟶ V)
    (er : x ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v ≅ r) (es : x ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v ≅ s)
    (c : r ≫ p ≅ s ≫ v)
    (hcQ : whiskerRightIso er.symm p ≪≫ α_ x _ p ≪≫ whiskerLeftIso x (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p v) ≪≫
      (α_ x _ v).symm ≪≫ whiskerRightIso es v = c)
    (u : T ⟶ P') (z : T ⟶ Q) (ω : u ≫ q ≅ z ≫ r) :
    ∃ (x' : T ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p' v) (er' : x' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' v ≅ u)
      (es' : x' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p' v ≅ z ≫ s),
      whiskerRightIso er'.symm p' ≪≫ α_ x' _ p' ≪≫ whiskerLeftIso x' (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p' v) ≪≫
      (α_ x' _ v).symm ≪≫ whiskerRightIso es' v =
      whiskerLeftIso u η ≪≫ (α_ u q p).symm ≪≫ whiskerRightIso ω p ≪≫
      α_ z r p ≪≫ whiskerLeftIso z c ≪≫ (α_ z s v).symm ≪≫ whiskerRightIso (Iso.refl (z ≫ s)).symm v ∧
      Nonempty ((x' ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p' v) ≫
        TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} v p
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v p') (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v p' ≫ q)
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} v p' ≪≫ whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v p') η ≪≫
            (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v p') q p).symm) ≅
        z ≫ x ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p v) := by
  refine ⟨TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p' v u (z ≫ s)
      (whiskerLeftIso u η ≪≫ (α_ u q p).symm ≪≫ whiskerRightIso ω p ≪≫
      α_ z r p ≪≫ whiskerLeftIso z c ≪≫ (α_ z s v).symm ≪≫ whiskerRightIso (Iso.refl (z ≫ s)).symm v),
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p' v _ _ _, TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} p' v _ _ _, ?_, ?_⟩
  · exact liftChartCell_eq _ _ _ _ (TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u} p' v _ _ _)
  · exact nonempty_chartPullback_iso p p' q v η x r s er es _ u (z ≫ s) _ _ z (Iso.refl _) ω c _ hcQ
      (liftChartCell_eq _ _ _ _ (TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u} p' v _ _ _)) rfl

/-- The map to `P' ×_S V` over a scheme pullback of an étale chart of `P ×_S V` is étale. -/
@[blueprint "cotangent_smooth_exact_lifted_chart_etale"]
theorem isRepresentableWith_etale_of_liftedChart {S V : StackInGroupoids.{u}}
    {P P' Q T : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack P) S) (p' : StackInGroupoids.Hom (schemeStack P') S)
    (q : P' ⟶ P) (v : StackInGroupoids.Hom V S)
    (η : Iso (C := ((schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)) p'
      (schemeStackMap q ≫ p))
    (x : (schemeStack Q).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p v)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
    {r : Q ⟶ P} {a : T ⟶ P'} {z : T ⟶ Q} (hpb : IsPullback a z q r)
    (er : Iso (C := ((schemeStack Q).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor))
      (x ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v) (schemeStackMap r))
    (x' : (schemeStack T).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p' v)
    (er' : Iso (C := ((schemeStack T).toSchPseudofunctor ⟶ (schemeStack P').toSchPseudofunctor))
      (x' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' v) (schemeStackMap a))
    (e : Iso ((x' ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p' v) ≫
        TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} v p
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v p') (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v p' ≫ schemeStackMap q)
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} v p' ≪≫ whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v p') η ≪≫
            (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v p') (schemeStackMap q) p).symm))
        (schemeStackMap z ≫ x ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p v)) :
    IsRepresentableWith (HoldsViaSome @Etale) x' := by
  have h₁ := fun a => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} p v a
  have h₂ := fun a => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} p' v a
  exact @isRepresentableWith_etale_of_swapped
    (twoFibreProductStack p v) (twoFibreProductStack p' v)
    (twoFibreProductStack v p) (twoFibreProductStack v p') _ _ _ _
    (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p v) (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p' v)
    h₁ h₂ _ _ _ _
    (twoFibreProduct_changeOfBase_isTwoCartesian v p' p (schemeStackMap q) η) x hx x' _ _ _ hpb
    (α_ x _ _ ≪≫ whiskerLeftIso x (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} p v) ≪≫ er)
    (α_ x' _ _ ≪≫ whiskerLeftIso x' (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} p' v) ≪≫ er') e

end HodgeAtoms.Stack
