module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projection_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translate_sub
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
import HodgeAtoms.Nodes.def.stack_layer.group_scheme_action_product_map.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_difference
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_action_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_point_actions
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack



attribute [local instance] smallEtaleHasDerivedCategory
set_option autoImplicit false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A) (G := StackInGroupoids.toSchPseudofunctor B)) a b

local notation "Tor" S:max r:max => splitTorusOver S (ULift.{0} (Fin r))

open CategoryTheory.Limits
attribute [local irreducible] TauCeti.Stack.twoFiberProduct.fst TauCeti.Stack.twoFiberProduct.snd
attribute [local irreducible] instCategoryDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false in
/-- For a fixed inclusion the prescribed cells realize every character
projector on the test stack, with both group and stack components fixed. -/
theorem bigJFixed_fixed_projectors {S : Scheme.{0}} {T : Grp (Over S)}
  (ρ : (Tor S 1).X ⟶ T.X) (F X : FppfSliceStack S)
    (i : StackOver.Hom (OnBase F) (OnBase X))
  (act : DmStackGroupAction (G := T.X) (OnBase X).X (OnBase X).toBase)
  {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
  (fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
    (groupSchemeActionProductMap T.X i).left.vcomp aX))
  (θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X; aX, act.smul))
  (hX : IsDeligneMumford (OnBase X).X) (hF : IsDeligneMumford (OnBase F).X)
  (hTX : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase X)).X)
  (hTTX : IsDeligneMumford (tripDom (G := T.X) (OnBase X).toBase)) :
    let G := Tor S 1
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X := groupSchemeActionProjectionPseudofunctor T.X (OnBase X)
    let a : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X := act.smul
    let i₀ : StackInGroupoids.Hom (OnBase F).X (OnBase X).X := i.left
    let H := dmStackDerivedPullback i₀ hX hF
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
    let r := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    let h := (groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp (groupSchemeActionProductMap T.X i).left
    let b := changeGroupProjectionCell (G := G) (T := T) ρ F X i
    let y := changeGroupActionCell (G := G) (T := T) ρ F X i fix θ
    ∀ (t : Over.mk (𝟙 S) ⟶ G.X) (s : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct G.X (OnBase F)).X)
      (u : Cell((OnBase F).X,(OnBase F).X;s.vcomp r,𝟙 (OnBase F).X.toSchPseudofunctor)),
    s.vcomp (actFst (G := G.X) (OnBase F).toBase) = (OnBase F).toBase.vcomp (schemeStackMap t.left) →
    (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) - 1)) →
    let z := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor)
      (G := (OnBase X).X.toSchPseudofunctor)) _ _
      (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k i₀)
        (trivialDmStackGroupAction_smul_eq_proj G F).symm) ≪≫ y
    let v := (Bicategory.associator (B := SchPseudofunctor.{0}) s r i₀).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) u i₀ ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i₀
    let l := s.vcomp h
    let ep := Bicategory.associator (B := SchPseudofunctor.{0}) s h p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s b.symm ≪≫ v
    let ea := Bicategory.associator (B := SchPseudofunctor.{0}) s h a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s z.symm ≪≫ v
    ∀ {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
      (w : StackInGroupoids.Hom Q (OnBase F).X) (τ : StackInGroupoids.Hom Q (OnBase X).X)
      (c : Cell(Q,(OnBase X).X;w.vcomp i₀,τ)),
    let j : StackInGroupoids.Hom Q (groupSchemeActionProduct T.X (OnBase X)).X := w.vcomp l
    let α : Cell(Q,(groupSchemeActionProduct T.X (OnBase X)).X;j,w.vcomp l) := Iso.refl _
    let jp := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α p ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w l p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ep ≪≫ c
    let ja := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α a ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w l a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ea ≪≫ c
    let g := w.vcomp ((OnBase F).toBase.vcomp (schemeStackMap t.left))
    j.vcomp (actFst (G := T.X) (OnBase X).toBase) =
      τ.vcomp ((OnBase X).toBase.vcomp (schemeStackMap (t.left ≫ ρ.left))) ∧
    ∀ (K : DerivedCategory (DifferentialStackModules (OnBase X).X))
      (d : EquivariantActionGroupoidDescent S T.X hX act K hTX
        (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _)),
    ∀ (e : EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
        (H.obj K) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)),
    IsChangeGroupDescent ρ F X i act fix θ hX hF hTX hTF K d.descentIso e.descentIso →
    ∀ (χ : TauCeti.SplitTorus.characterGroup (Fin 1)) (W : SplitTorusWeightSummandsObjData 1 F hF (H.obj K) e),
    let cmp := (dmEtaleDerivedTriangleComparison i₀ w τ c hF hX hQ).app K
    let δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K := d.descentIso
    let H₁ := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct T.X (OnBase X)).X)
      (S := (OnBase X).X) (T := Q) p j τ jp hTX hX hQ
    let H₂ := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct T.X (OnBase X)).X)
      (S := (OnBase X).X) (T := Q) a j τ ja hTX hX hQ
    let L := dmStackDerivedPullback (X := (groupSchemeActionProduct T.X (OnBase X)).X) (X' := Q) j hTX hQ
    let A := (H₁.symm.app K ≪≫ L.mapIso δ ≪≫ H₂.app K).hom
    bigJFixed_spectral_retract
      (A - derivedUnitAction (Z := Q) (dmMonomialEndo g χ) ((dmStackDerivedPullback τ hX hQ).obj K))
      (((W.split χ).map (dmStackDerivedPullback w hF hQ)).trans cmp.retract) := by
  intro G p a i₀ H hTF hGG r h b y t s u fst ht z v l ep ea Q hQ w τ c j α jp ja g
  constructor
  · have hfst := changeGroup_productMap_fst (G := G.X) (T := T.X) ρ (Y := OnBase F) (X := OnBase X) i
    have assoc {A B C D : StackInGroupoids.{0}} (x : StackInGroupoids.Hom A B)
        (y : StackInGroupoids.Hom B C) (w : StackInGroupoids.Hom C D) :
        (x.vcomp y).vcomp w = x.vcomp (y.vcomp w) :=
      Category.assoc (obj := StackInGroupoids.{0}) x y w
    have hi : i₀.vcomp (OnBase X).toBase = (OnBase F).toBase := i.w
    have hc := hom_schemeStack_eq_of_iso (X := Q) (S := S)
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c (OnBase X).toBase)
    change (w.vcomp i₀).vcomp (OnBase X).toBase = τ.vcomp (OnBase X).toBase at hc
    rw [assoc, hi] at hc
    dsimp only [j,l,h]
    rw [assoc, assoc, hfst, ← assoc s, fst, schemeStackMap_comp_eq, assoc, ← assoc w, hc, assoc]
  · intro K d e he χ W
    exact bigJFixed_fixed_point_actions F i₀ p a hX hF hTX h b y t s u fst ht hQ w τ c
      K d.descentIso e ((isChangeGroupDescent_iff ..).mp he) χ W

end HodgeAtoms.Stack
