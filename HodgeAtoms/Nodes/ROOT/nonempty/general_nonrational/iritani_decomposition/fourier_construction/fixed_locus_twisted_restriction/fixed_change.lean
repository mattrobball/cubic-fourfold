module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_retract
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_descent
public import HodgeAtoms.Nodes.def.stack_layer.group_scheme_action_product_map.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.change_base
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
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

private theorem changeProjection {F X TF GF TX B : (LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1})}
    (k : GF ⟶ TF) (m : TF ⟶ TX) (p a₀ a : TX ⟶ X) (i : F ⟶ X)
    (r : TF ⟶ F) (l l' : GF ⟶ F) (hl : k.vcomp r = l) (hl' : l' = l)
    (b : @Iso _ Pseudofunctor.StrongTrans.homCategory (r.vcomp i) (m.vcomp p)) (fix : @Iso _ Pseudofunctor.StrongTrans.homCategory (r.vcomp i) (m.vcomp a₀)) (θ : a₀ ≅ a)
    (g : X ⟶ B) (c : @Iso _ Pseudofunctor.StrongTrans.homCategory (p.vcomp g) (a.vcomp g))
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : GF.obj V) :
    let w := (k.app V).toFunctor.obj y
    let z := fix ≪≫ Bicategory.whiskerLeftIso m θ
    ∀ (b₁ : @Iso _ Pseudofunctor.StrongTrans.homCategory (l.vcomp i) ((k.vcomp m).vcomp p)) (z₁ : @Iso _ Pseudofunctor.StrongTrans.homCategory (l.vcomp i) ((k.vcomp m).vcomp a)),
    let b' : @Iso _ Pseudofunctor.StrongTrans.homCategory (l.vcomp i) ((k.vcomp m).vcomp p) := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (congrArg (fun t => t.vcomp i) hl.symm) ≪≫ restrictCell (𝔇 := LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}) k m b
    let z' : @Iso _ Pseudofunctor.StrongTrans.homCategory (l.vcomp i) ((k.vcomp m).vcomp a) := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (congrArg (fun t => t.vcomp i) hl'.symm) ≪≫
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (congrArg (fun t => t.vcomp i) (hl'.trans hl.symm)) ≪≫ restrictCellThen (𝔇 := LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}) k m fix θ
    b₁ = b' → z₁ = z' →
    (g.app V).toFunctor.map (cellAt b.inv V w) =
      cellAt c.hom V ((m.app V).toFunctor.obj w) ≫ (g.app V).toFunctor.map (cellAt z.inv V w) →
    (g.app V).toFunctor.map (cellAt b₁.inv V y) =
      cellAt c.hom V (((k.vcomp m).app V).toFunctor.obj y) ≫ (g.app V).toFunctor.map (cellAt z₁.inv V y) := by
  intro w z b₁ z₁ b₂ z₂ hb hz
  subst b₁ z₁
  exact bigJFixed_change_base k m p a₀ a i r l l' hl hl' b fix θ g c V y

/-- The original fixing comparison on the prestable base implies the required
compatibility for the evaluated cells of the fixed retract. -/
theorem bigJFixed_fixed_change {S : Scheme.{0}} {G T : Grp (Over S)}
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
    (g : StackInGroupoids.Hom (OnBase X).X B)
    (c : Cell((groupSchemeActionProduct T.X (OnBase X)).X,B;
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)).vcomp g, act.smul.vcomp g)) :
    let k := groupSchemeActionProductChangeGroup ρ (OnBase F)
    let m := (groupSchemeActionProductMap T.X i).left
    let h := k.vcomp m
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
    ∀ V (x : U.toSchPseudofunctor.obj V),
      let y := (s.app V).toFunctor.obj ((q.app V).toFunctor.obj x)
      (g.app V).toFunctor.map (cellAt b.inv V y) =
        cellAt c.hom V ((h.app V).toFunctor.obj y) ≫ (g.app V).toFunctor.map (cellAt z.inv V y) := by
  intro k m h b₀ z₀ b z hc V x
  exact @changeProjection (OnBase F).X.toSchPseudofunctor (OnBase X).X.toSchPseudofunctor
    (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor
    (groupSchemeActionProduct T.X (OnBase X)).X.toSchPseudofunctor B.toSchPseudofunctor (groupSchemeActionProductChangeGroup ρ (OnBase F)) (groupSchemeActionProductMap T.X i).left (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) aX act.smul i.left
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)) (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) (trivialDmStackGroupAction G F).smul
    (groupSchemeActionProductChangeGroup_snd ρ (OnBase F)) (trivialDmStackGroupAction_smul_eq_proj G F)
    (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (groupSchemeActionProductMap_projections T.X i).2.symm) fix θX g c V ((s.app V).toFunctor.obj ((q.app V).toFunctor.obj x)) b z rfl rfl (hc V x)

end HodgeAtoms.Stack
