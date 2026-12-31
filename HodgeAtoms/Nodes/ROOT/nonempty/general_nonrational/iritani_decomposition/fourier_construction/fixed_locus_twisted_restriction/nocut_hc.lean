module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_retract
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_descent
public import HodgeAtoms.Nodes.def.stack_layer.group_scheme_action_product_map.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.change_base
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_fixed_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_unit_path
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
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

/-- The fixed retract is compatible with the prestable presentation on a
strictly fixed family, by uniqueness of the normalized fixing cell. -/
theorem bigJFixed_nocut_hc {S : Scheme.{0}} {G T : Grp (Over S)}
    (F X : FppfSliceStack S) (i : StackOver.Hom (OnBase F) (OnBase X))
    (act : DmStackGroupAction (G := T.X) (OnBase X).X (OnBase X).toBase)
    {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
    (fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X,(OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp aX))
    (θX : Cell((groupSchemeActionProduct T.X (OnBase X)).X,(OnBase X).X;aX,act.smul))

    (ρ : G.X ⟶ T.X) {U : StackOver S} {B : StackInGroupoids.{0}}
    (q : StackOver.Hom U (OnBase F))
    (s : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct G.X (OnBase F)).X)
    (u : Cell((OnBase F).X,(OnBase F).X;s.vcomp (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)),
      𝟙 (OnBase F).X.toSchPseudofunctor))
    {g p : StackInGroupoids.Hom (OnBase X).X B}
    (ψ : Cell((OnBase X).X,B;g,p))
    (hi : act.smul.vcomp p = (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)).vcomp p)
    (hDM : IsDeligneMumford (OnBase X).X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase X))
    (hT : IsSplitTorusOver T)
    (hu : ∀ (V : Scheme.{0}) (y : (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩),
      y.fst.down.as = y.fst.down.as ≫ T.X.hom ≫ (MonObj.one (X := T.X)).left →
        ∃ e, cellAt (fix ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
          (groupSchemeActionProductMap T.X i).left θX).hom ⟨op V⟩ y = eqToHom e)
    (hs : ((groupSchemeActionProductMap T.X q).left.vcomp (groupSchemeActionProductMap T.X i).left).vcomp act.smul =
          ((groupSchemeActionProductMap T.X q).left.vcomp (groupSchemeActionProductMap T.X i).left).vcomp
            (groupSchemeActionProjectionPseudofunctor T.X (OnBase X))) :
    let c : Cell((groupSchemeActionProduct T.X (OnBase X)).X,B;
        (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)).vcomp g, act.smul.vcomp g) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) ψ ≪≫
      eqToIso hi.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) act.smul ψ.symm
    let k := groupSchemeActionProductChangeGroup ρ (OnBase F)
    let m := (groupSchemeActionProductMap T.X i).left
    let h := k.vcomp m
    let r := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    let b := changeGroupProjectionCell ρ F X i
    let z := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      (congrArg (fun f => f.vcomp i.left) (trivialDmStackGroupAction_smul_eq_proj G F).symm) ≪≫
        changeGroupActionCell ρ F X i fix θX
    let v := (Bicategory.associator (B := SchPseudofunctor.{0}) s r i.left).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) u i.left ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i.left
    let l := s.vcomp h
    let ep := Bicategory.associator (B := SchPseudofunctor.{0}) s h (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s b.symm ≪≫ v
    let ea := Bicategory.associator (B := SchPseudofunctor.{0}) s h act.smul ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s z.symm ≪≫ v
    let j := q.left.vcomp l
    let jp := Bicategory.associator (B := SchPseudofunctor.{0}) q.left l (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q.left ep ≪≫ @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory (F := U.X.toSchPseudofunctor) (G := (OnBase X).X.toSchPseudofunctor)) (q.left.vcomp i.left)
    let ja := Bicategory.associator (B := SchPseudofunctor.{0}) q.left l act.smul ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q.left ea ≪≫ @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory (F := U.X.toSchPseudofunctor) (G := (OnBase X).X.toSchPseudofunctor)) (q.left.vcomp i.left)
    (Pseudofunctor.StrongTrans.associator j (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) g).inv ≫ jp.hom ▷ g =
      j ◁ c.hom ≫ (Pseudofunctor.StrongTrans.associator j act.smul g).inv ≫ ja.hom ▷ g := by
  intro c
  have h := bigJFixed_nocut_unit_path (G := G) (T := T) (OnBase F) (OnBase X) i act.smul
    (groupSchemeActionProductMap T.X i).left (groupSchemeActionProductMap_projections T.X i).2
    fix θX ρ q s u ψ hi hDM hSep hT hu hs
  dsimp only at h
  have result := bigJFixed_nocut_fixed_base (G := G) (T := T) (U := U.X) (B := B) (aX := aX) F X i act fix θX ρ q.left s u g c
  refine result ?_
  dsimp only [StackOver.toOver, stackInGroupoidsCategory] at h ⊢
  with_reducible_and_instances exact h

end HodgeAtoms.Stack
