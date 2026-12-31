module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_retract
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

variable {S : Scheme.{0}}  (F : FppfSliceStack S)
    {X TX : StackInGroupoids.{0}} (i : StackInGroupoids.Hom (OnBase F).X X)
    (p a : StackInGroupoids.Hom TX X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford (OnBase F).X)
    (hTX : IsDeligneMumford TX)
set_option cleanup.letToHave false in
/-- The prescribed section and fixing cells give the character projector
after any further restriction. The splitting may be chosen in advance. -/
theorem bigJFixed_fixed_point_actions :
    let G := splitTorusOver S (ULift.{0} (Fin 1))
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
    let r := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    ∀ (h : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase F)).X TX)
      (b : Cell((groupSchemeActionProduct G.X (OnBase F)).X,X;r.vcomp i,h.vcomp p))
      (y : Cell((groupSchemeActionProduct G.X (OnBase F)).X,X;
        (trivialDmStackGroupAction G F).smul.vcomp i,h.vcomp a)),
    ∀ (t : Over.mk (𝟙 S) ⟶ G.X) (s : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct G.X (OnBase F)).X)
      (u : Cell((OnBase F).X,(OnBase F).X;s.vcomp r,𝟙 (OnBase F).X.toSchPseudofunctor)),
    s.vcomp (actFst (G := G.X) (OnBase F).toBase) = (OnBase F).toBase.vcomp (schemeStackMap t.left) →
    (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) - 1)) →
    let z := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) _ _
      (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k i)
        (trivialDmStackGroupAction_smul_eq_proj G F).symm) ≪≫ y
    let v := (Bicategory.associator (B := SchPseudofunctor.{0}) s r i).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) u i ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i
    let l := s.vcomp h
    let ep := Bicategory.associator (B := SchPseudofunctor.{0}) s h p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s b.symm ≪≫ v
    let ea := Bicategory.associator (B := SchPseudofunctor.{0}) s h a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s z.symm ≪≫ v
    ∀ {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
      (w : StackInGroupoids.Hom Q (OnBase F).X) (τ : StackInGroupoids.Hom Q X)
      (c : Cell(Q,X;w.vcomp i,τ)),
    let j := w.vcomp l
    let α : Cell(Q,TX;j,w.vcomp l) := Iso.refl _
    let jp := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α p ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w l p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ep ≪≫ c
    let ja := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α a ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w l a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ea ≪≫ c
    let g := w.vcomp ((OnBase F).toBase.vcomp (schemeStackMap t.left))
    ∀ (K : D[X]) (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
      (e : EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
        ((dmStackDerivedPullback i hX hF).obj K) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)),
    e.descentIso = fixedObstructionDescentIso i h p a r (trivialDmStackGroupAction G F).smul
      b y hX hF hTX hTF K δ →
    ∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1),
    ∀ W : SplitTorusWeightSummandsObjData 1 F hF ((dmStackDerivedPullback i hX hF).obj K) e,
    let cmp := (dmEtaleDerivedTriangleComparison i w τ c hF hX hQ).app K
    let d := (dmEtaleDerivedTriangleComparison p j τ jp hTX hX hQ).inv.app K ≫
      (dmStackDerivedPullback j hTX hQ).map δ.hom ≫
      (dmEtaleDerivedTriangleComparison a j τ ja hTX hX hQ).hom.app K
    bigJFixed_spectral_retract
      (d - derivedUnitAction (Z := Q) (dmMonomialEndo g χ) ((dmStackDerivedPullback τ hX hQ).obj K))
      (((W.split χ).map (dmStackDerivedPullback w hF hQ)).trans cmp.retract) := by
  intro G hTF hGG r h b y t s u fst ht z v l ep ea Q hQ w τ c j α jp ja g K δ e hd χ W
  refine bigJFixed_character_restrict hX hTX hF hQ p a l i ep ea w j τ c α jp ja rfl rfl K δ
    ((OnBase F).toBase.vcomp (schemeStackMap t.left)) g rfl χ (W.split χ) ?_
  obtain ⟨hi,hr,hu,_⟩ := bigJFixed_arm_character_sep F i p a hX hF hTX K δ h b y e hd t s u fst ht χ
  exact bigJFixed_character_retract _ _ _ (W.split_r_i χ) ⟨hi,hr,hu⟩

end HodgeAtoms.Stack
