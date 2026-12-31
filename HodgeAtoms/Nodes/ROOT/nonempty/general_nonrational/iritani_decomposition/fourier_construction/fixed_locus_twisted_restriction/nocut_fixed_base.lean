module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_retract
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_descent
public import HodgeAtoms.Nodes.def.stack_layer.group_scheme_action_product_map.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.change_base
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_change
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open scoped MonObj
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- The original fixing comparison on the prestable base implies the required
compatibility for the evaluated cells of the fixed retract. -/
theorem bigJFixed_nocut_fixed_base {S : Scheme.{0}} {G T : Grp (Over S)}
    (F X : FppfSliceStack S) (i : StackOver.Hom (OnBase F) (OnBase X))
    (act : DmStackGroupAction (G := T.X) (OnBase X).X (OnBase X).toBase)
    {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
    (fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X,(OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp aX))
    (θX : Cell((groupSchemeActionProduct T.X (OnBase X)).X,(OnBase X).X;aX,act.smul))

    (ρ : G.X ⟶ T.X) {U B : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom U (OnBase F).X)
    (s : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct G.X (OnBase F)).X)
    (u : Cell((OnBase F).X,(OnBase F).X;s.vcomp (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)),
      𝟙 (OnBase F).X.toSchPseudofunctor))
    (g : StackInGroupoids.Hom (OnBase X).X B)
    (c : Cell((groupSchemeActionProduct T.X (OnBase X)).X,B;
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)).vcomp g, act.smul.vcomp g)) :
    let k := groupSchemeActionProductChangeGroup ρ (OnBase F)
    let m := (groupSchemeActionProductMap T.X i).left
    let h := k.vcomp m
    let r := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    let b₀ := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      (groupSchemeActionProductMap_projections T.X i).2.symm
    let z₀ := fix ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m θX
    let b := changeGroupProjectionCell ρ F X i
    let z := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      (congrArg (fun f => f.vcomp i.left) (trivialDmStackGroupAction_smul_eq_proj G F).symm) ≪≫
        changeGroupActionCell ρ F X i fix θX
    (∀ V (x : U.toSchPseudofunctor.obj V),
      let y := (k.app V).toFunctor.obj ((s.app V).toFunctor.obj ((q.app V).toFunctor.obj x))
      (g.app V).toFunctor.map (cellAt b₀.inv V y) =
        cellAt c.hom V ((m.app V).toFunctor.obj y) ≫ (g.app V).toFunctor.map (cellAt z₀.inv V y)) →
    let v := (Bicategory.associator (B := SchPseudofunctor.{0}) s r i.left).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) u i.left ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i.left
    let l := s.vcomp h
    let ep := Bicategory.associator (B := SchPseudofunctor.{0}) s h (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s b.symm ≪≫ v
    let ea := Bicategory.associator (B := SchPseudofunctor.{0}) s h act.smul ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s z.symm ≪≫ v
    let j := q.vcomp l
    let jp := Bicategory.associator (B := SchPseudofunctor.{0}) q l (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q ep ≪≫ @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor) (G := (OnBase X).X.toSchPseudofunctor)) (q.vcomp i.left)
    let ja := Bicategory.associator (B := SchPseudofunctor.{0}) q l act.smul ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q ea ≪≫ @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor) (G := (OnBase X).X.toSchPseudofunctor)) (q.vcomp i.left)
    (Pseudofunctor.StrongTrans.associator j (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) g).inv ≫ jp.hom ▷ g =
      j ◁ c.hom ≫ (Pseudofunctor.StrongTrans.associator j act.smul g).inv ≫ ja.hom ▷ g := by
  dsimp only
  intro hc
  exact @bigJFixed_section_base (OnBase F).X.toSchPseudofunctor U.toSchPseudofunctor (OnBase X).X.toSchPseudofunctor
    (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor (groupSchemeActionProduct T.X (OnBase X)).X.toSchPseudofunctor B.toSchPseudofunctor q s
    ((groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp (groupSchemeActionProductMap T.X i).left)
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) act.smul
    ((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left) i.left
    (changeGroupProjectionCell ρ F X i)
    (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      (congrArg (fun f => f.vcomp i.left) (trivialDmStackGroupAction_smul_eq_proj G F).symm) ≪≫
        changeGroupActionCell ρ F X i fix θX)
    ((Bicategory.associator (B := SchPseudofunctor.{0}) s (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) i.left).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) u i.left ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i.left)
    g c (bigJFixed_fixed_change (T := T) (G := G) F X i act fix θX ρ q s g c hc)
end HodgeAtoms.Stack
