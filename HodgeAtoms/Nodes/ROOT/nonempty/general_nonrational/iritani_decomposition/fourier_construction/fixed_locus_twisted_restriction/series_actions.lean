module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_projectors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_projector
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Sheaf

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

open CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

universe u


local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local irreducible] instCategoryDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "π[" x "," y "]" => TauCeti.Stack.twoFiberProduct.fst.{1,0} x y
local notation "ρ[" x "," y "]" => TauCeti.Stack.twoFiberProduct.snd.{1,0} x y
local notation "U[" x "," y "," m "]" => (⟨twoFibreProductStack x y, (π[x,y]).vcomp (StackOver.toBase m)⟩ : StackOver _)
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
local notation "Base" S:arg => (⟨schemeStack S, 𝟙 (St (schemeStack S))⟩ : StackOver S)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A) (G := StackInGroupoids.toSchPseudofunctor B)) a b

local notation "Tor" S:max r:max => splitTorusOver S (ULift.{0} (Fin r))
variable {S : Scheme.{0}} (T : Grp (Over S))
    {X : FppfSliceStack S}
    (a : DmStackGroupAction (G := T.X) (OnBase X).X (OnBase X).toBase)
    (hM : IsDeligneMumford (OnBase X).X)
    (hGM : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase X)).X)
    (hW : IsDeligneMumford (tripDom (G := T.X) (OnBase X).toBase))

/-- At a single fixing section each of the three actions realizes
its own character projectors, independently of the other splittings. -/
theorem bigJFixed_series_actions
    {N V K₀ : DerivedCategory (DifferentialStackModules (OnBase X).X)}
    (dN : EquivariantActionGroupoidDescent S T.X hM a N
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (dE : EquivariantActionGroupoidDescent S T.X hM a V
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (dK : EquivariantActionGroupoidDescent S T.X hM a K₀
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
  (ρ : (Tor S 1).X ⟶ T.X) (F : FppfSliceStack S)
    (i : StackOver.Hom (OnBase F) (OnBase X))
  {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
  (fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
    (groupSchemeActionProductMap T.X i).left.vcomp aX))
  (θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X; aX, a.smul))
    (hF : IsDeligneMumford (OnBase F).X)
    (hc : HasChangeGroupCells ρ i a fix θ) :
    let G := Tor S 1
    let p₁ : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X := groupSchemeActionProjectionPseudofunctor T.X (OnBase X)
    let a₁ : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X := a.smul
    let i₀ : StackInGroupoids.Hom (OnBase F).X (OnBase X).X := i.left
    let H := dmStackDerivedPullback i₀ hM hF
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
    let r := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    let h := (groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp (groupSchemeActionProductMap T.X i).left
    let b₁ := changeGroupProjectionCell (G := G) (T := T) ρ F X i
    let y₁ := changeGroupActionCell (G := G) (T := T) ρ F X i fix θ
    let Res := fun N : DerivedCategory (DifferentialStackModules (OnBase X).X) =>
      EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
        (H.obj N) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)
    ∀ (e₁ : Res N),
      IsChangeGroupDescent ρ F X i a fix θ hM hF hGM hTF N dN.descentIso e₁.descentIso →
    ∃ (e₂ : Res V) (e₃ : Res K₀),
      IsChangeGroupDescent ρ F X i a fix θ hM hF hGM hTF V dE.descentIso e₂.descentIso ∧
      IsChangeGroupDescent ρ F X i a fix θ hM hF hGM hTF K₀ dK.descentIso e₃.descentIso ∧
    ∀ (z₁ : Over.mk (𝟙 S) ⟶ G.X) (s : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct G.X (OnBase F)).X)
      (u : Cell((OnBase F).X,(OnBase F).X;s.vcomp r,𝟙 (OnBase F).X.toSchPseudofunctor)),
    s.vcomp (actFst (G := G.X) (OnBase F).toBase) = (OnBase F).toBase.vcomp (schemeStackMap z₁.left) →
    (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map z₁.left.op) (splitTorusMonomial S χ) - 1)) →
    let z := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor)
      (G := (OnBase X).X.toSchPseudofunctor)) _ _
      (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k i₀)
        (trivialDmStackGroupAction_smul_eq_proj G F).symm) ≪≫ y₁
    let v := (Bicategory.associator (B := SchPseudofunctor.{0}) s r i₀).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) u i₀ ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i₀
    let l := s.vcomp h
    let ep := Bicategory.associator (B := SchPseudofunctor.{0}) s h p₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s b₁.symm ≪≫ v
    let ea := Bicategory.associator (B := SchPseudofunctor.{0}) s h a₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s z.symm ≪≫ v
    ∀ {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
      (w₁ : StackInGroupoids.Hom Q (OnBase F).X) (τ : StackInGroupoids.Hom Q (OnBase X).X)
      (c₁ : Cell(Q,(OnBase X).X;w₁.vcomp i₀,τ)),
    let j : StackInGroupoids.Hom Q (groupSchemeActionProduct T.X (OnBase X)).X := w₁.vcomp l
    let α : Cell(Q,(groupSchemeActionProduct T.X (OnBase X)).X;j,w₁.vcomp l) := Iso.refl _
    let jp := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α p₁ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w₁ l p₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w₁ ep ≪≫ c₁
    let ja := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α a₁ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w₁ l a₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w₁ ea ≪≫ c₁
    let g₁ := w₁.vcomp ((OnBase F).toBase.vcomp (schemeStackMap z₁.left))
    j.vcomp (actFst (G := T.X) (OnBase X).toBase) =
      τ.vcomp ((OnBase X).toBase.vcomp (schemeStackMap (z₁.left ≫ ρ.left))) ∧
    let H₀ := dmStackDerivedPullback τ hM hQ
    let L := dmStackDerivedPullback j hGM hQ
    let δ := dK.descentIso
    let ep' := dmEtaleDerivedTriangleComparison p₁ j τ jp hGM hM hQ
    let ea' := dmEtaleDerivedTriangleComparison a.smul j τ ja hGM hM hQ
    let u₀ := ep'.inv.app N ≫ L.map dN.descentIso.hom ≫ ea'.hom.app N
    let v₀ := ep'.inv.app V ≫ L.map dE.descentIso.hom ≫ ea'.hom.app V
    let k := ep'.inv.app K₀ ≫ L.map δ.hom ≫ ea'.hom.app K₀
    (∀ (χ : TauCeti.SplitTorus.characterGroup (Fin 1))
      (W₁ : SplitTorusWeightSummandsObjData 1 F hF (H.obj N) e₁),
      let cmp := (dmEtaleDerivedTriangleComparison i₀ w₁ τ c₁ hF hM hQ).app N
      bigJFixed_spectral_retract (u₀ - derivedUnitAction (Z := Q) (dmMonomialEndo g₁ χ) (H₀.obj N))
        (((W₁.split χ).map (dmStackDerivedPullback w₁ hF hQ)).trans cmp.retract)) ∧
    (∀ (χ : TauCeti.SplitTorus.characterGroup (Fin 1))
      (W₂ : SplitTorusWeightSummandsObjData 1 F hF (H.obj V) e₂),
      let cmp := (dmEtaleDerivedTriangleComparison i₀ w₁ τ c₁ hF hM hQ).app V
      bigJFixed_spectral_retract (v₀ - derivedUnitAction (Z := Q) (dmMonomialEndo g₁ χ) (H₀.obj V))
        (((W₂.split χ).map (dmStackDerivedPullback w₁ hF hQ)).trans cmp.retract)) ∧
    (∀ (χ : TauCeti.SplitTorus.characterGroup (Fin 1))
      (W₃ : SplitTorusWeightSummandsObjData 1 F hF (H.obj K₀) e₃),
      let cmp := (dmEtaleDerivedTriangleComparison i₀ w₁ τ c₁ hF hM hQ).app K₀
      bigJFixed_spectral_retract (k - derivedUnitAction (Z := Q) (dmMonomialEndo g₁ χ) (H₀.obj K₀))
        (((W₃.split χ).map (dmStackDerivedPullback w₁ hF hQ)).trans cmp.retract)) := by
  intro G p₁ a₁ i₀ H hTF hGG r h b₁ y₁ Res e₁ he₁
  obtain ⟨e₂,he₂⟩ := HasChangeGroupCells.exists_descent hM hF hGM hTF V hc hW hGG dE
  obtain ⟨e₃,he₃⟩ := HasChangeGroupCells.exists_descent hM hF hGM hTF K₀ hc hW hGG dK
  refine ⟨e₂,e₃,he₂,he₃,?_⟩
  intro z₁ s u fst hz z v l ep ea Q hQ w₁ τ c₁ j α jp ja g₁
  have hh := bigJFixed_fixed_projectors ρ F X i a fix θ hM hF hGM hW
    z₁ s u fst hz hQ w₁ τ c₁
  refine ⟨hh.1, ?_⟩
  intro H₀ L δ ep' ea' u₀ v₀ k
  exact ⟨hh.2 N dN e₁ he₁,hh.2 V dE e₂ he₂,hh.2 K₀ dK e₃ he₃⟩

end HodgeAtoms.Stack
