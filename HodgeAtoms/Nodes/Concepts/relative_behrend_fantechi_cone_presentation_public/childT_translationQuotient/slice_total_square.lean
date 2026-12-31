module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.pullback_square
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.affine_module_torsor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

/-!
# The pullback of a stack over a stack to a chart, from the slice over the point of the chart

Let `t : U ⟶ X` be a map from a scheme to a stack and `x` its point over `U`. A stack over `X` whose
total category is that of a pseudofunctor `Q` on the total category of `X` pulls back along `t` to
the stack over `U` whose total category is that of the restriction of `Q` to the slice over `x`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option backward.isDefEq.respectTransparency false

universe w w'

namespace HodgeAtoms.Stack

/-- The object of the total category of a scheme `U` given by the identity of `U` is terminal. -/
theorem nonempty_isTerminal_schemeStack_id (U : Scheme.{0}) :
    Nonempty (IsTerminal (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)) :=
  ⟨IsTerminal.ofUniqueHom (fun z => ⟨z.fiber.down.as, ⟨(Category.comp_id _).symm⟩⟩)
    (fun z m => Pseudofunctor.CoGrothendieck.Hom.ext _ _
      ((Category.comp_id _).symm.trans m.fiber.eq.symm) (Discrete.hom_eq (X := z.fiber.down)))⟩

/-- Let `t : U ⟶ X` be a map from a scheme to a stack with point `x` over `U`, and let `Amb ⟶ X` be a
stack whose total category is that of a pseudofunctor `Q` on the total category of `X`. If the total
category of a stack `P` on schemes over `U` is equivalent, over `Over U`, to that of the restriction
of `Q` to the slice over `x`, then the stack over `U` given by `P` is the pullback of `Amb` along
`t`. -/
theorem exists_fiberwiseEquiv_twoFibreProduct_of_slice {X Amb : StackInGroupoids.{0}}
    {U : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack U) X)
    (proj : StackInGroupoids.Hom Amb X)
    (Q : LocallyDiscrete (X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (cP : Amb.toSchPseudofunctor.CoGrothendieck ⥤ Q.CoGrothendieck) [cP.IsEquivalence]
    (eQ : cP ⋙ Pseudofunctor.CoGrothendieck.forget Q ≅ Pseudofunctor.CoGrothendieck.map proj)
    (P : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{0, 1}) (hG : ∀ V : (Over U)ᵒᵖ, IsGroupoid (P.obj ⟨V⟩))
    (hS : P.IsStack (Scheme.fppfTopology.over U))
    (c : P.CoGrothendieck ⥤ ((Over.forget (⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩⟩ :
      X.toSchPseudofunctor.CoGrothendieck)).op.toPseudofunctor.comp Q).CoGrothendieck)
    [c.IsEquivalence]
    (e : c ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙
      Over.post (X := (⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩⟩ :
        X.toSchPseudofunctor.CoGrothendieck))
        (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) ≅
          Pseudofunctor.CoGrothendieck.forget P) :
    ∃ f : StackOver.Hom (StackOver.ofSlice P hG hS)
        ⟨twoFibreProductStack proj t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} proj t⟩,
      f.left.IsFiberwiseEquiv := by
  let z₀ : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
  let x : X.toSchPseudofunctor.CoGrothendieck := ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩⟩
  obtain ⟨hz₀⟩ := nonempty_isTerminal_schemeStack_id U
  let H := Over.post (X := x) (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
  have hH : H.IsEquivalence := totalCategory_overPost_isEquivalence X x
  let T := Over.post (X := z₀) (Pseudofunctor.CoGrothendieck.map t)
  have hTH : (T ⋙ H).IsEquivalence := totalCategory_overPost_isEquivalence (schemeStack U) z₀
  have hT : T.IsEquivalence := Functor.isEquivalence_of_comp_right T H
  let cY : (schemeStack U).toSchPseudofunctor.CoGrothendieck ⥤ Over x :=
    (Over.equivalenceOfIsTerminal hz₀).inverse ⋙ T
  have hcY : cY.IsEquivalence := inferInstance
  have hC := sliceExtensionTotalComparison_isEquivalence P
  let cF : (sliceExtension P).CoGrothendieck ⥤
      ((Over.forget x).op.toPseudofunctor.comp Q).CoGrothendieck :=
    sliceExtensionTotalComparison P ⋙ c
  have hcF : cF.IsEquivalence := inferInstance
  let et : Pseudofunctor.CoGrothendieck.map t ≅ cY ⋙ Over.forget x :=
    NatIso.ofComponents (fun z => Iso.refl _)
      (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)
  have hg : ∀ {V : Scheme.{0}} (a : (totalProj P).Fiber V),
      eqToHom a.2 ≫ SliceExtension.g a = a.1.base.hom := by
    rintro V ⟨A, rfl⟩
    exact Category.id_comp _
  have hfrom : ∀ z, (hz₀.from z).base = z.fiber.down.as := fun z =>
    (Category.comp_id _).symm.trans (hz₀.from z).fiber.eq.symm
  let eT : Pseudofunctor.CoGrothendieck.map (StackOver.ofSlice P hG hS).toBase ⋙ cY ⋙ H ≅
      sliceExtensionTotalComparison P ⋙ Pseudofunctor.CoGrothendieck.forget P :=
    NatIso.ofComponents (fun y => (Over.isoMk (eqToIso y.fiber.2) 
      ((congrArg (eqToHom y.fiber.2 ≫ ·) (hfrom _)).trans (hg y.fiber))).symm) (fun {y y'} m => by
        apply Over.OverMorphism.ext
        have h : _ = _ := (sliceExtensionTotalComparisonProjection P).inv.naturality m
        exact h)
  let ep : Pseudofunctor.CoGrothendieck.map (StackOver.ofSlice P hG hS).toBase ⋙ cY ≅
      cF ⋙ Pseudofunctor.CoGrothendieck.forget _ :=
    Functor.fullyFaithfulCancelRight H
      (eT ≪≫ Functor.isoWhiskerLeft (sliceExtensionTotalComparison P) e.symm)
  obtain ⟨ε, full, ess⟩ := exists_coGrothendieckPrecomp_square (Over.forget x) Q
  obtain ⟨k, ⟨sq⟩⟩ := exists_twoCartesianSquareAt_of_equivalences
    (F := sliceExtension P) (P := Amb.toSchPseudofunctor) (H := X.toSchPseudofunctor)
    (Y := (schemeStack U).toSchPseudofunctor)
    (fun _ => Amb.isGroupoid _) (fun _ => X.isGroupoid _) (fun _ => (schemeStack U).isGroupoid _)
    proj (StackOver.ofSlice P hG hS).toBase t cF cP cY eQ.symm et ep ε full ess
  have hsq : IsTwoCartesian (A := (StackOver.ofSlice P hG hS).X) k
      (StackOver.ofSlice P hG hS).toBase proj t :=
    ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩
  obtain ⟨cell, hcell⟩ := hsq.exists_lift_isEquivalence
  exact ⟨StackOver.Hom.mk' (TauCeti.Stack.twoFiberProduct.lift.{1, 0} proj t k
    (StackOver.ofSlice P hG hS).toBase cell) (fun _ _ => rfl),
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T => hcell (op T)⟩

end HodgeAtoms.Stack
