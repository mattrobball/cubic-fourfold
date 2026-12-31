module

public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence
public import HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

/-- Exactness of the moving dual sequence for every equivariant
two-term bundle model of a given descent on the trivial action. -/
def bigJFixedMovingPresentation
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (D : SmoothProjectiveComplexVariety) {Y : Over (Spec (CommRingCat.of ℂ))} (i : D.over ⟶ Y)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (f : StackInGroupoids.Hom (OnBase F).X (schemeStack Y.left))
    (K : DerivedCategory (DifferentialStackModules (OnBase F).X)) :
    let S := Spec (CommRingCat.of ℂ)
    let Z := OnBase F
    let G := splitTorusOver S (ULift.{0} (Fin 1))
    let actF := trivialDmStackGroupAction G F
    let hGZ := groupSchemeActionProduct_isDeligneMumford G Z hF.1
    let hGGZ := groupSchemeActionTriple_isDeligneMumford G Z hF.1
    EquivariantActionGroupoidDescent S G.X hF.1 actF K
      hGZ (smallEtaleHasDerivedCategory _) hGGZ (smallEtaleHasDerivedCategory _) → Prop :=
  fun desc =>
    let S := Spec (CommRingCat.of ℂ)
    let Z := OnBase F
    let T := T(ℂ,1)
    let G := splitTorusOver S (ULift.{0} (Fin 1))
    let B := trivialCoherentAction (yonedaGrp.obj T) F.val
    let actF := trivialDmStackGroupAction G F
    let hGZ := groupSchemeActionProduct_isDeligneMumford G Z hF.1
    let hGGZ := groupSchemeActionTriple_isDeligneMumford G Z hF.1
          ∀ (d : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F B (𝟙 _) d)
            (P : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
              (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1 actF hGZ hGGZ
              K desc),
            (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (P.complex.X l)) →
            ∀ (N₁ : MovingWeightBundlePresentation 1 F hF.1 (P.complex.X (-1))
                (P.quasicoherent (-1)) (P.lin (-1)))
              (N₀ : MovingWeightBundlePresentation 1 F hF.1 (P.complex.X 0)
                (P.quasicoherent 0) (P.lin 0)),
            let p := (trivialActionQuotientProjection T F d hd).left
            let Fc := trivialEquivariantDMStack F hF 1
            let L : StackOver S := ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩
            ∃ (w : StackOver.Hom L Z), w.left.IsFiberwiseEquiv ∧
              (∀ (U : Scheme.{0}) (k : U ⟶ D.scheme),
                (((w.left.vcomp f).app ⟨Opposite.op U⟩).toFunctor.obj ⟨⟨k⟩⟩).down.as = k ≫ i.left) ∧
              ∃ (C : Wt → StackFiniteLocallyFreeModule Z.X),
                (∀ j, Nonempty (((stackFiniteLocallyFree_pullback w.left (C j)).pullback
                  ⟨D.scheme, ⟨⟨𝟙 D.scheme⟩⟩⟩).obj ≅ (V j).obj)) ∧
                bigJFixedMovingSequence Fc p ((Finset.univ : Finset Wt).sort (· ≤ ·)) C
                  (fun j => (V j).rank (genericPoint D.scheme)) (fun j => (j : ℤ) • χ)
                  (movingWeightBundle Fc p N₀.characters N₀.bundle)
                  (movingWeightBundle Fc p N₁.characters N₁.bundle)
                  (N₀.characters.attach.map N₀.rank).sum (N₁.characters.attach.map N₁.rank).sum

/-- A property of descents holds for all restrictions along the
prescribed coherent action and projection squares. -/
def bigJFixedMovingData {k : Type} [Field k] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : FppfSliceStack (Spec (CommRingCat.of k)))
    (hX : IsDeligneMumford (OnBase X).X)
    (A_coh : CoherentGroupPresheafAction (yonedaGrp.obj (T(k,r))) X.val)
    (actStrict : StrictSliceGroupAction (T(k,r)) X.val)
    (act : DmStackGroupAction (G := (T(k,r)).X) (OnBase X).X (OnBase X).toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (T(k,r)).X (OnBase X)).X)
    (α : (trivialCoherentAction (yonedaGrp.obj (T(k,r))) F.val).action ⟶ A_coh.action)
    {K : DerivedCategory (DifferentialStackModules (OnBase X).X)}
    (δ : (dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor (T(k,r)).X (OnBase X))
        hX hTX).obj K ≅ (dmStackDerivedPullback act.smul hX hTX).obj K)
    (pred : ∀ K' : DerivedCategory (DifferentialStackModules (OnBase F).X),
      let S := Spec (CommRingCat.of k)
      let G := splitTorusOver S (ULift.{0} (Fin r))
      EquivariantActionGroupoidDescent S G.X hF.1 (trivialDmStackGroupAction G F) K'
        (groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF.1) (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF.1) (smallEtaleHasDerivedCategory _) → Prop) : Prop :=
      let pasteBefore {P₁ P₂ P₃ Q₁ Q₂ : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
          (c : P₁ ⟶ P₂) (j : P₂ ⟶ P₃) (i : Q₁ ⟶ Q₂)
          (pF : P₁ ⟶ Q₁) (pTZ : P₂ ⟶ Q₁) (pM : P₃ ⟶ Q₂)
          (hc : c ≫ pTZ = pF) (hj : j ≫ pM = pTZ ≫ i) :
          (pF ≫ i : P₁ ⟶ Q₂) ≅ (c ≫ j) ≫ pM :=
        eqToIso (congrArg (· ≫ i) hc.symm) ≪≫ (α_ c pTZ i) ≪≫
          Bicategory.whiskerLeftIso c (eqToIso hj.symm) ≪≫ (α_ c j pM).symm
      let pasteAfter {P₁ P₂ P₃ Q₁ Q₂ : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
          (c : P₁ ⟶ P₂) (j : P₂ ⟶ P₃) (i : Q₁ ⟶ Q₂)
          (aF pF : P₁ ⟶ Q₁) (pTZ : P₂ ⟶ Q₁) (aCoh aM : P₃ ⟶ Q₂)
          (haF : aF = pF) (hc : c ≫ pTZ = pF)
          (fixCoh : (pTZ ≫ i : P₂ ⟶ Q₂) ≅ j ≫ aCoh) (θ : aCoh ≅ aM) :
          (aF ≫ i : P₁ ⟶ Q₂) ≅ (c ≫ j) ≫ aM :=
        eqToIso (congrArg (· ≫ i) (haF.trans hc.symm)) ≪≫ (α_ c pTZ i) ≪≫
          Bicategory.whiskerLeftIso c fixCoh ≪≫ (α_ c j aCoh).symm ≪≫
          Bicategory.whiskerLeftIso (c ≫ j) θ
      let S := Spec (CommRingCat.of k)
      let Z := OnBase F
      let M' := OnBase X
      let T := T(k,r)
      let G := splitTorusOver S (ULift.{0} (Fin r))
      let B := trivialCoherentAction (yonedaGrp.obj T) F.val
      let inc := coherentActionUnderlyingMap T F B X A_coh α
      let e := coherentActionUnderlyingMapComparison T F B X A_coh α
      let vertical := coherentActionUnderlyingMapComparison_vertical T F B X A_coh α
      let c : (groupSchemeActionProduct G.X Z).X.toSchPseudofunctor ⟶
          (groupSchemeActionProduct T.X Z).X.toSchPseudofunctor :=
        groupSchemeActionProductChangeGroup (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom.hom.hom Z
      let j : (groupSchemeActionProduct T.X Z).X.toSchPseudofunctor ⟶
          (groupSchemeActionProduct T.X M').X.toSchPseudofunctor :=
        (groupSchemeActionProductMap T.X inc).left
      let h : StackInGroupoids.Hom (groupSchemeActionProduct G.X Z).X (groupSchemeActionProduct T.X M').X :=
        c ≫ j
      let proj : (groupSchemeActionProduct T.X M').X.toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor :=
        groupSchemeActionProjectionPseudofunctor T.X M'
      let projTZ : (groupSchemeActionProduct T.X Z).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor :=
        groupSchemeActionProjectionPseudofunctor T.X Z
      let projF : (groupSchemeActionProduct G.X Z).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor :=
        groupSchemeActionProjectionPseudofunctor G.X Z
      let actF := trivialDmStackGroupAction G F
      let hGZ := groupSchemeActionProduct_isDeligneMumford G Z hF.1
      let hGGZ := groupSchemeActionTriple_isDeligneMumford G Z hF.1
      let hc : c ≫ projTZ = projF :=
        groupSchemeActionProductChangeGroup_snd
          (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom.hom.hom Z
      let hj : j ≫ proj = projTZ ≫ inc.left :=
        (groupSchemeActionProductMap_projections T.X inc).2
      let before := pasteBefore c j inc.left projF projTZ proj hc hj
      let uCell : projTZ ≅ (coherentActionMorphism B).left :=
        trivialCoherentActionUnitCell T F
      let mCell : ((coherentActionMorphism B).left ≫ inc.left :
          (groupSchemeActionProduct T.X Z).X.toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor) ≅
          j ≫ (coherentActionMorphism A_coh).left :=
        coherentActionMorphismCell B A_coh α inc e vertical
      let fixCoh : (projTZ ≫ inc.left :
          (groupSchemeActionProduct T.X Z).X.toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor) ≅
          j ≫ (coherentActionMorphism A_coh).left :=
        Bicategory.whiskerRightIso uCell inc.left ≪≫ mCell
      ∀ θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M').X.toSchPseudofunctor)
          (G := M'.X.toSchPseudofunctor))
        (coherentActionMorphism A_coh).left act.smul,
        IsStrictCoherentActionComparison A_coh actStrict act.smul θ →
        let after := pasteAfter c j inc.left actF.smul projF projTZ
          (coherentActionMorphism A_coh).left act.smul
          (trivialDmStackGroupAction_smul_eq_proj G F) hc fixCoh θ
        ∀ desc : EquivariantActionGroupoidDescent S G.X hF.1 actF
            ((dmStackDerivedPullback inc.left hX hF.1).obj K)
            hGZ (smallEtaleHasDerivedCategory _) hGGZ (smallEtaleHasDerivedCategory _),
          desc.descentIso =
            fixedObstructionDescentIso inc.left h proj act.smul projF actF.smul before after
              hX hF.1 hTX hGZ K δ →
          pred ((dmStackDerivedPullback inc.left hX hF.1).obj K) desc

end HodgeAtoms
