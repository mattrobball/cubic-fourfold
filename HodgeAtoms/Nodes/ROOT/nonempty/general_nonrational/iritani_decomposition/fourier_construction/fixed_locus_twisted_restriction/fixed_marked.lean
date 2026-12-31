module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_direct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_all
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_section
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

set_option backward.isDefEq.respectTransparency false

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
/-- On a coherent fixed inclusion use the given absolute splitting and
one choice of changed relative and cotangent descents for all weights.
All three actions are evaluated on the prescribed section. -/
theorem bigJFixed_fixed_marked
    {S Y : Scheme.{0}} (T : Grp (Over S)) [Flat T.X.hom]
    {X : FppfSliceStack S} {B C : StackInGroupoids.{0}}
    {g p : StackInGroupoids.Hom (OnBase X).X B} {q : StackInGroupoids.Hom C B}
    {ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (OnBase X).X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) g p}
    {a : DmStackGroupAction (G := T.X) (OnBase X).X (OnBase X).toBase}
    {hi : a.smul.vcomp p = (pr[T.X,(OnBase X)]).vcomp p}
    (K : TwoFiberProductActionPackage (M := (OnBase X)) g p q ψ a hi)
    {y : Y ⟶ S} [Smooth y] {baseDim : ℤ}
    {lift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom (twoFibreProductStack g q) (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := twoFibreProductStack g q) y baseDim (OnBase X) g q π[g,q] ρ[g,q]
      (twoFibreProductComm g q) lift)
    {b : DmStackGroupAction (G := T.X) B D.b}
    (t : DmStackGroupAction (G := T.X) C D.h)
    (ht : t.smul = pr[T.X,⟨C,D.h⟩])
    {actY : DmStackGroupAction (G := T.X) (schemeStack Y) (schemeStackMap y)}
    (mF : EquivariantDmStackMorphism (twoFibreProductStack g q) (schemeStack Y)
      ((π[g,q]).vcomp (OnBase X).toBase) (schemeStackMap y) D.F K.action actY)
    (hGM : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase X)).X)
    (hb : b.smul = pr[T.X,⟨B,D.b⟩])
    (hf : (OnBase X).toBase = g.vcomp D.b)
    {actS : DmStackGroupAction (G := T.X) (Base S).X (Base S).toBase}
    {m : EquivariantDmStackMorphism (OnBase X).X (Base S).X (OnBase X).toBase (Base S).toBase (OnBase X).toBase a actS}
    (hs : actS.smul = pr[T.X,Base S])
    (hS : IsAlgebraicStack (schemeStack S))
    (hV : IsAlgebraicStack (groupSchemeActionProduct T.X (Base S)).X)
    (E : EquivariantPerfectObstructionTheory (X := (OnBase X)) (Y := Base S) m D.hM hS hGM hV inferInstance)
    (B' : RelativeDmCotangentPresentation m.onProduct)
    (U : StackCotangentTransitivityForComposite g D.b D.hM D.hB hS D.pot.presentation
      (hf ▸ E.underlying.presentation))
    (A : StableMapAbsoluteObstructionTheory g D.b (OnBase X).toBase hf D.hM D.hB hS D.pot E.underlying.presentation U)
    (ha' : E.underlying.presentation.base = schemeStackSmoothAtlas S)
    (e₀ : E.E ≅ A.homotopyFiber.fiber)
    (hr₀ : HEq E.underlying.morphism (e₀.hom ≫ A.morphism))
    (dE : EquivariantActionGroupoidDescent S T.X D.hM a (DerivedCategory.Q.obj D.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) E.linearization.hTriple (smallEtaleHasDerivedCategory _))
    (src : IsMarkedPostcompositionSource T hGM E.linearization.hTriple D K.projection mF dE)
    (hi₀ : IsEquivariantDerivedHom D.hM a E.sourceDescent dE (e₀.hom ≫ A.homotopyFiber.inclusion))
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
    let H := dmStackDerivedPullback i₀ D.hM hF
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
    let r := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    let h := (groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp (groupSchemeActionProductMap T.X i).left
    let b₁ := changeGroupProjectionCell (G := G) (T := T) ρ F X i
    let y₁ := changeGroupActionCell (G := G) (T := T) ρ F X i fix θ
    let V := DerivedCategory.Q.obj D.pot.resolution
    let K₀ := E.underlying.presentation.cotangentObject D.hM hS
    let dK := (dmCotangentActionDescent (X := (OnBase X)) (Y := Base S) (actX := a) (actY := actS)
      (f := (OnBase X).toBase) m D.hM hS hGM hV E.underlying.presentation B' inferInstance E.linearization.hTriple)
    let Res := fun N : DerivedCategory (DifferentialStackModules (OnBase X).X) =>
      EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
        (H.obj N) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)
    ∀ (e₁ : Res E.E),
      IsChangeGroupDescent ρ F X i a fix θ D.hM hF hGM hTF E.E E.sourceDescent.descentIso e₁.descentIso →
    ∃ (e₂ : Res V) (e₃ : Res K₀),
      IsChangeGroupDescent ρ F X i a fix θ D.hM hF hGM hTF V dE.descentIso e₂.descentIso ∧
      IsChangeGroupDescent ρ F X i a fix θ D.hM hF hGM hTF K₀ dK.descentIso e₃.descentIso ∧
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
    let R := fun (j : St Q ⟶ St (groupSchemeActionProduct T.X (OnBase X)).X)
        (jp : j ≫ p₁ ≅ τ) (ja : j ≫ a.smul ≅ τ) =>
      let f := τ ≫ g
      let c := (ρ_ f).symm
      ∀ (η : f ≅ f),
      let p₀ : St (groupSchemeActionProduct T.X (OnBase X)).X ⟶ St (OnBase X).X := pr[T.X,(OnBase X)]
      let w : p₀ ≫ g ≅ a.smul ≫ g := whiskerLeftIso (B := SchPseudofunctor.{0}) p₀ ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) a.smul ψ.symm
      bigJFixed_domain_loop g p₀ a.smul w j τ jp ja f (𝟙 _) c η →
      let L := dmStackDerivedPullback j hGM hQ
      let δ := dK.descentIso
      let ep' := dmEtaleDerivedTriangleComparison p₀ j τ jp hGM D.hM hQ
      let ea' := dmEtaleDerivedTriangleComparison a.smul j τ ja hGM D.hM hQ
      let d := ea'.inv.app K₀ ≫ L.map δ.inv ≫ ep'.hom.app K₀
      BigJFixedMarkedOutput D.hM D.hB hS hQ D.b g τ η D.pot.presentation
        E.underlying.morphism D.pot.morphism (e₀.hom ≫ A.homotopyFiber.inclusion)
        U.transitivity (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧') d F hF i₀ w₁ c₁ g₁ e₁ e₂ e₃
    R j jp ja := by
  intro G p₁ a₁ i₀ H hTF hGG r h b₁ y₁ V K₀ dK Res e₁ he₁
  refine (bigJFixed_weight_direct (X := X) T a D.hM hGM E.linearization.hTriple
    E.sourceDescent dE dK ρ F i fix θ hF hc e₁ he₁).elim fun e₂ h₂ => ?_
  refine h₂.elim fun e₃ he => ⟨e₂,e₃,he.1,he.2.1,?_⟩
  intro z₁ s u fst hz z v l ep ea Q hQ w₁ τ c₁ j α jp ja g₁
  have hh := he.2.2 z₁ s u fst hz hQ w₁ τ c₁
  refine ⟨hh.1,?_⟩
  intro R
  refine hh.2 R ?_
  intro j' jp' ja' hj' test
  refine fun η hη => ?_
  exact bigJFixed_marked_section (M := OnBase X) (Q := Q) T K D t ht mF hGM hb hf hs hS hV E B'
    U A ha' e₀ hr₀ dE src hi₀ hQ j' τ jp' ja' (z₁ ≫ ρ) hj' η hη F hF i₀ w₁ c₁ g₁ e₁ e₂ e₃ test

end HodgeAtoms.Stack
