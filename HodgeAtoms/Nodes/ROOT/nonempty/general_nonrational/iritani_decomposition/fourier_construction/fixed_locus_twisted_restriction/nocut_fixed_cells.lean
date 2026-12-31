module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_cells_retract
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_descent
import HodgeAtoms.Nodes.def.stack_layer.group_scheme_action_product_map.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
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

variable {S : Scheme.{0}} {T : Grp (Over S)}
    (F X : FppfSliceStack S) (i : StackOver.Hom (OnBase F) (OnBase X))
    (act : DmStackGroupAction (G := T.X) (OnBase X).X (OnBase X).toBase)
    {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
    (fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X,(OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp aX))
    (θX : Cell((groupSchemeActionProduct T.X (OnBase X)).X,(OnBase X).X;aX,act.smul))
    (hX : IsDeligneMumford (OnBase X).X) (hF : IsDeligneMumford (OnBase F).X)
    (hTX : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase X)).X)
    (K : D[(OnBase X).X])
    (δ : (dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) hX hTX).obj K ≅
      (dmStackDerivedPullback act.smul hX hTX).obj K)

set_option cleanup.letToHave false in
/-- The ordered absolute fixed splitting with the action and projection
cells expressed in terms of the original fixed trivialization. -/
theorem bigJFixed_nocut_fixed_cells :
    let G := splitTorusOver S (ULift.{0} (Fin 1))
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
    let M := (dmStackDerivedPullback i.left hX hF).obj K
    ∀ (ρ : G.X ⟶ T.X)
      (e : EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
        ((dmStackDerivedPullback i.left hX hF).obj K) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)),
    @IsChangeGroupDescent S G T ρ F X i act aX fix θX hX hF hTX hTF K
      δ
      e.descentIso →
    ∀ (W : SplitTorusWeightSummandsObjData 1 F hF M e)
      {N : D[(OnBase F).X]} (_β : N ≅ W.summand 1) (t : Over.mk (𝟙 S) ⟶ G.X),
    (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) - 1)) →
    ∀ {U : StackInGroupoids.{0}} (hU : IsDeligneMumford U) (q : StackInGroupoids.Hom U (OnBase F).X),
    let L := dmStackDerivedPullback q hF hU
    let V := (dmStackDerivedPullback (q.vcomp i.left) hX hU).obj K
    let cmp := (dmDerivedPullbackCompIso i.left q hX hF hU).app K
    let r := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    let h := (groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp (groupSchemeActionProductMap T.X i).left
    let b := changeGroupProjectionCell (G := G) (T := T) ρ F X i
    let y := changeGroupActionCell (G := G) (T := T) ρ F X i fix θX
    ∃ (s : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct G.X (OnBase F)).X)
      (u : Cell((OnBase F).X,(OnBase F).X;s.vcomp r,𝟙 (OnBase F).X.toSchPseudofunctor)),
    s.vcomp (actFst (G := G.X) (OnBase F).toBase) = (OnBase F).toBase.vcomp (schemeStackMap t.left) ∧
    let z := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor)
      (G := (OnBase X).X.toSchPseudofunctor)) _ _
      (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k i.left)
        (trivialDmStackGroupAction_smul_eq_proj G F).symm) ≪≫ y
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
    j.vcomp (actFst (G := T.X) (OnBase X).toBase) =
      (q.vcomp (OnBase F).toBase).vcomp (schemeStackMap (t.left ≫ ρ.left)) ∧
    let θ := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct T.X (OnBase X)).X) (S := (OnBase X).X) (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) j (q.vcomp i.left) jp hTX hX hU
    let θ₂ := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct T.X (OnBase X)).X) (S := (OnBase X).X) act.smul j (q.vcomp i.left) ja hTX hX hU
    let d := (θ.inv.app K ≫ (dmStackDerivedPullback j hTX hU).map δ.hom ≫ θ₂.hom.app K) - 𝟙 _
    ∃ P : Retract (L.obj N) V,
      P.r ≫ P.i = cmp.hom ≫ L.map (derivedWeightProjector 1 F hF M e 1) ≫ cmp.inv ∧
      P.i ≫ d = 0 ∧ d ≫ P.r = 0 ∧ IsIso (d + P.r ≫ P.i) := by
  intro G hTF hGG M ρ e hd
  let h := (groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp (groupSchemeActionProductMap T.X i).left
  have hf : h.vcomp (actFst (G := T.X) (OnBase X).toBase) =
      (actFst (G := G.X) (OnBase F).toBase).vcomp (schemeStackMap ρ.left) := by
    have hm : (groupSchemeActionProductMap T.X i).left.vcomp (actFst (G := T.X) (OnBase X).toBase) =
        actFst (G := T.X) (OnBase F).toBase := groupSchemeActionProductMap_left_fst T.X i
    exact (Category.assoc (obj := StackInGroupoids.{0})
      (groupSchemeActionProductChangeGroup ρ (OnBase F)) (groupSchemeActionProductMap T.X i).left
        (actFst (G := T.X) (OnBase X).toBase)).trans
      ((congrArg (Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProductChangeGroup ρ (OnBase F))) hm).trans
        (groupSchemeActionProductChangeGroup_fst ρ (OnBase F)))
  have he := (isChangeGroupDescent_iff (G := G) (T := T) (aX := aX)
    ρ F X i act fix θX hX hF hTX hTF K).mp hd
  exact bigJFixed_restricted_cells_retract (T := T.X) F (X := (OnBase X).X)
    (TX := (groupSchemeActionProduct T.X (OnBase X)).X) i.left
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) act.smul
    (actFst (G := T.X) (OnBase X).toBase) hX hF hTX K δ ρ h hf _ _ e he
end HodgeAtoms.Stack
