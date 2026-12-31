module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_comparison_square.global_comparison
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_comparison_square.assembly
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf CategoryTheory.Limits
attribute [local instance] smallEtaleHasDerivedCategory MarkedConeSlice.hFl MarkedConeSlice.hAb _root_.Child1

variable {S : Scheme.{0}} {X : StackOver S} (Z W : MarkedConeSlice X)

set_option quotPrecheck false
local notation "Y(" Z ")" => (StackOver.ofSlice (MarkedConeSlice.F Z)
    (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z)).X
local notation "O(" Z ")" => (@StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T)) (MarkedConeSlice.site Z))
local notation "C(" Z ")" => AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck
local notation "J(" Z ")" => ((AsSmall.down : C(Z) ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T))
    (MarkedConeSlice.site Z)))
local notation "u(" Z ")" => (sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ C(Z)))

local notation "ev(" Z ")" =>
  (show InducedCategory (AlgebraicSpaceEtaleObject (sliceExtension (MarkedConeSlice.F Z)))
    (fun A : SchemeChartEtaleObjectData (sliceExtension (MarkedConeSlice.F Z)) => A.object) ⥤
      (sliceExtension (MarkedConeSlice.F Z)).CoGrothendieck from
    { obj := (schemeChartToBigFlatPrefunctor (sliceExtension (MarkedConeSlice.F Z))).obj
      map := (schemeChartToBigFlatPrefunctor (sliceExtension (MarkedConeSlice.F Z))).map
      map_id := (schemeChartToBigFlatFunctorial (MarkedConeSlice.F Z)).1
      map_comp := (schemeChartToBigFlatFunctorial (MarkedConeSlice.F Z)).2 })
local notation "Charts(" Z ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject (Y(Z)).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (Y(Z)).toSchPseudofunctor => A.object)

attribute [local instance] CategoryTheory.uliftCategory

local notation "p(" Z ")" =>
  inducedFunctor (fun A : SchemeChartEtaleObjectData (Y(Z)).toSchPseudofunctor => A.object)
local notation "v(" Z "," h ")" =>
  bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
    (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) h
local notation "q(" Z ")" => (ev(Z) ⋙ u(Z))
local notation "sets(" J ")" => sheafCompose J (forget CommRingCat.{1})


local notation "rep(" J "," B ")" => (presheafToSheaf J (Type 1)).obj (yoneda.obj B)
local notation "δ(" J "," U ")" =>
  (((sheafificationAdjunction J (Type 1)).unit.app (yoneda.obj U)).app (op U) (𝟙 U))

attribute [local irreducible] sliceExtensionTotalComparison sliceExtension
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option backward.isDefEq.respectTransparency false in
/-- The two composites of derived pullback comparisons agree on the normalized chart slices. -/
theorem markedChartDerivedCube (hZ : IsDeligneMumford Y(Z)) (hW : IsDeligneMumford Y(W))
    (r : Bicategory.Equivalence (Y(W)).toSchPseudofunctor (Y(Z)).toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) r.hom)
    (R : C(W) ⥤ C(Z)) [R.IsContinuous J(W) J(Z)]
    [(R.sheafPushforwardContinuous (Type 1) J(W) J(Z)).IsEquivalence]
    (j : u(W) ⋙ R ≅ Pseudofunctor.CoGrothendieck.map r.hom ⋙ u(Z))
    (φ : Sheaf.RingedToposMorphism O(Z) O(W))
    (e : φ.geometric.L ≅ R.sheafPushforwardContinuous (Type 1) J(W) J(Z)) :
  let F := etalePostcompFunctor (X := Y(Z)) (Y := Y(W)) r.hom hg
  let G := Pseudofunctor.CoGrothendieck.map r.hom
  let f := inducedEtaleRingedToposMorphism r.hom hZ hW
  let P := p(W) ⋙ F
  let Q := ev(W) ⋙ G ⋙ u(Z)
  let K := sectionPairFunctor r.hom hZ hW
  let JZ := etaleTopology (Y(Z)).toSchPseudofunctor
  let dZ := (bigFlatToSmallEtaleRingedTopos_spec Z.F Z.hF Z.hStk Z.site hZ).choose
  let dW := (bigFlatToSmallEtaleRingedTopos_spec W.F W.hF W.hStk W.site hW).choose
  ∀ (s : Sheaf.RingedToposMorphism.Iso (f.comp v(W,hW)) ((v(Z,hZ)).comp φ))
    (p₀ : ∀ A, (K.obj (F.obj A)).obj.obj (op A))
    (L : Charts(W) ⥤ Charts(Z))
    (m : (v(Z,hZ)).geometric.R ⋙ sheafToPresheaf JZ (Type 1) ⋙
      (Functor.whiskeringLeft _ _ _).obj P.op ≅
      sheafToPresheaf J(Z) (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj Q.op)
    (n : φ.geometric.R ⋙ sheafToPresheaf J(Z) (Type 1) ⋙
      (Functor.whiskeringLeft _ _ _).obj Q.op ≅
      sheafToPresheaf J(W) (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q(W).op),
    (∀ A, etalePostcompSectionPairToHom hZ hW r.hom hg (p₀ A) = 𝟙 (F.obj A)) →
    L ⋙ p(Z) = P → L ⋙ q(Z) = Q →
    (∀ A : Charts(W), ∃ c : (F.obj A.object).V ≅ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj A.U,
      HEq c A.chart ∧ L.obj A = ⟨F.obj A.object,A.U,c⟩) →
    (∀ M N (a : M ⟶ (v(Z,hZ)).geometric.R.obj N) x z z', HEq z z' →
        HEq ((m.hom.app N).app x (a.hom.app (P.op.obj x) z))
          ((dZ.hom.app N).app (L.op.obj x) (a.hom.app (p(Z).op.obj (L.op.obj x)) z'))) →
    (∀ M N (l : φ.geometric.L.obj M ⟶ N) x z,
        (n.hom.app N).app x ((φ.geometric.adj.homEquiv M N l).hom.app (Q.op.obj x) z) =
          l.hom.app (q(W).op.obj x) ((e.inv.app M).hom.app (q(W).op.obj x)
            (M.obj.map (j.hom.app (ev(W).obj x.unop)).op z))) →
    (∀ M (A : Charts(W)) (t : K.obj (P.obj A) ⟶ (v(W,hW)).geometric.R.obj M),
      (dW.hom.app M).app (op A) (t.hom.app (op A.object) (p₀ A.object)) =
        (n.hom.app M).app (op A) ((m.hom.app (φ.geometric.R.obj M)).app (op A)
          ((s.toGeometricIso.beta.hom.app M).hom.app (op (P.obj A)) t))) →
  let JW := etaleTopology (Y(W)).toSchPseudofunctor
  ∀ [F.IsContinuous JW JZ] (ε : f.geometric.L ≅ F.sheafPushforwardContinuous (Type 1) JW JZ),
    (∀ (M : Sheaf JZ (Type 1)) (A : AlgebraicSpaceEtaleObject (Y(W)).toSchPseudofunctor)
      (x : M.obj.obj (op (F.obj A))),
      (ε.inv.app M).hom.app (op A) x =
        ((f.geometric.adj.unit.app M).hom.app (op (F.obj A)) x).hom.app (op A) (p₀ A)) →
    ∀ (A : Charts(Z)) (B : Charts(W)) (a : F.obj B.object ≅ A.object)
      (τ : Q.obj B ≅ q(Z).obj A),
    (∀ (D : Charts(Z)) (c : (F.obj B.object).V ≅ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj B.U),
      HEq c B.chart → D = ⟨F.obj B.object,B.U,c⟩ →
      ∃ b : D ⟶ A, HEq b.hom a.hom ∧ HEq (q(Z).map b) τ.hom) →

    let R₁ := structureSheafCommRing (Y(Z)).toSchPseudofunctor
    let R₂ := structureSheafCommRing (Y(W)).toSchPseudofunctor
    let U := A.object
    let U' := B.object
    let V := q(Z).obj A
    let V' := q(W).obj B
    let b := (j.app (ev(W).obj B)).trans τ
    ∀ [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R₁.over U)))]
      [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (O(Z).over V)))]
      [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R₂.over U')))]
      [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (O(W).over V')))]
    (r₁ : RingedToposMorphism R₁ (R₁.over U)) (r₂ : RingedToposMorphism R₂ (R₂.over U'))
    (l₁ : RingedToposMorphism O(Z) (O(Z).over V)) (l₂ : RingedToposMorphism O(W) (O(W).over V'))
    (er₁ : r₁.geometric.L ≅ JZ.overPullback (Type 1) U)
    (er₂ : r₂.geometric.L ≅ JW.overPullback (Type 1) U')
    (el₁ : l₁.geometric.L ≅ J(Z).overPullback (Type 1) V)
    (el₂ : l₂.geometric.L ≅ J(W).overPullback (Type 1) V')
    (ρ : modulePullback R₁ (R₁.over U) r₁ ≅ SheafOfModules.overFunctor (ringCatSheaf R₁) U)
    (hn : isNormalizedSliceRestriction.{1} (J := JZ) R₁ U r₁ er₁ ρ)
    (w : RingedToposMorphism (R₁.over U) (O(Z).over V))
    (w' : RingedToposMorphism (R₂.over U') (O(W).over V'))
    (h : RingedToposMorphism (R₁.over U) (R₂.over U'))
    (g₁ : RingedToposMorphism (O(Z).over V) (O(W).over V'))
    (c : RingedToposMorphism.Iso (r₁.comp w) ((v(Z,hZ)).comp l₁))
    (c' : RingedToposMorphism.Iso (r₂.comp w') ((v(W,hW)).comp l₂))
    (iE : RingedToposMorphism.Iso (f.comp r₂) (r₁.comp h))
    (iF : RingedToposMorphism.Iso (φ.comp l₂) (l₁.comp g₁))
    (B₁ : Over U) (P₀ : ((v(Z,hZ)).geometric.L.obj rep(JZ,U)).obj.obj (op V))
    (hP : (geometricChartComparison p(Z) q(Z) (v(Z,hZ)).geometric dZ A).hom.app (op V) P₀ =
      δ(J(Z),V))
    (hp : ∀ Y₀ : Over V, ∃ (p : ((v(Z,hZ)).geometric.L.obj rep(JZ,B₁.left)).obj.obj (op Y₀.left))
        (q : (w.geometric.L.obj rep(JZ.over U,B₁)).obj.obj (op Y₀)),
      ((v(Z,hZ)).geometric.L.map ((presheafToSheaf JZ (Type 1)).map (yoneda.map B₁.hom))).hom.app (op Y₀.left) p =
        ((v(Z,hZ)).geometric.L.obj rep(JZ,U)).obj.map Y₀.hom.op P₀ ∧
      ChartPointsMatch U V R₁ O(Z) (v(Z,hZ)) r₁ l₁ w c er₁ el₁ (B := B₁) (W := Y₀) p q)
    (B₂ : Over U') (P₂ : ((v(W,hW)).geometric.L.obj rep(JW,U')).obj.obj (op V'))
    (hP' : (geometricChartComparison p(W) q(W) (v(W,hW)).geometric dW B).hom.app (op V') P₂ =
      δ(J(W),V'))
    (hp' : ∀ Y₀ : Over V', ∃ (p : ((v(W,hW)).geometric.L.obj rep(JW,B₂.left)).obj.obj (op Y₀.left))
        (q : (w'.geometric.L.obj rep(JW.over U',B₂)).obj.obj (op Y₀)),
      ((v(W,hW)).geometric.L.map ((presheafToSheaf JW (Type 1)).map (yoneda.map B₂.hom))).hom.app (op Y₀.left) p =
        ((v(W,hW)).geometric.L.obj rep(JW,U')).obj.map Y₀.hom.op P₂ ∧
      ChartPointsMatch U' V' R₂ O(W) (v(W,hW)) r₂ l₂ w' c' er₂ el₂ (B := B₂) (W := Y₀) p q),
    let H := Over.post (X := U') F ⋙ Over.map a.hom
    let L₁ := Over.post (X := V') R ⋙ Over.map b.hom
    ∀ [H.IsContinuous (JW.over U') (JZ.over U)] [L₁.IsContinuous (J(W).over V') (J(Z).over V)]
      (α : h.geometric.L ≅ H.sheafPushforwardContinuous (Type 1) (JW.over U') (JZ.over U))
      (β : g₁.geometric.L ≅ L₁.sheafPushforwardContinuous (Type 1) (J(W).over V') (J(Z).over V)),
    (∀ X, iE.toGeometricIso.alpha.hom.app X ≫ α.hom.app (r₁.geometric.L.obj X) ≫
        (H.sheafPushforwardContinuous (Type 1) (JW.over U') (JZ.over U)).map (er₁.hom.app X) =
      er₂.hom.app (f.geometric.L.obj X) ≫ (JW.overPullback (Type 1) U').map (ε.hom.app X)) →
    (∀ X, iF.toGeometricIso.alpha.hom.app X ≫ β.hom.app (l₁.geometric.L.obj X) ≫
        (L₁.sheafPushforwardContinuous (Type 1) (J(W).over V') (J(Z).over V)).map (el₁.hom.app X) =
      el₂.hom.app (φ.geometric.L.obj X) ≫ (J(W).overPullback (Type 1) V').map (e.hom.app X)) →
    ∃ esq : RingedToposMorphism.Iso (w.comp g₁) (h.comp w'),
    ∀ X : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R₁)),
    (ringedToposTotalLeftPullback _ _ g₁).map
      ((ringedToposDerivedPullbackSquareIso r₁ l₁ (v(Z,hZ)) w c).inv.app X) ≫
    (ringedToposDerivedPullbackSquareIso φ g₁ l₁ l₂ iF).hom.app
      ((ringedToposTotalLeftPullback _ _ (v(Z,hZ))).obj X) ≫
    (ringedToposTotalLeftPullback _ _ l₂).map
      ((ringedToposDerivedPullbackSquareIso f φ (v(Z,hZ)) (v(W,hW)) s).hom.app X) =
    (ringedToposDerivedPullbackSquareIso w w' h g₁ esq).inv.app
      ((ringedToposTotalLeftPullback _ _ r₁).obj X) ≫
    (ringedToposTotalLeftPullback _ _ w').map
      ((ringedToposDerivedPullbackSquareIso f h r₁ r₂ iE).hom.app X) ≫
    (ringedToposDerivedPullbackSquareIso r₂ l₂ (v(W,hW)) w' c').inv.app
      ((ringedToposTotalLeftPullback _ _ f).obj X) := by

  intro F G f P Q K JZ dZ dW s p₀ LL mm nn h₀ hp hQ hLL hm hN hs JW hF ε hε A B a τ ha
    R₁ R₂ U U' V V' b _ _ _ _ r₁ r₂ l₁ l₂ er₁ er₂ el₁ el₂ ρ hn w w' h g₁ c c' iE iF
    B₁ P₀ hP hp₁ B₂ P₂ hP' hp₂ H L₁ _ _ α β hi hj
  have hk := markedChartGlobalComparison Z W hZ hW r hg R j φ e s p₀ LL mm nn h₀ hp hQ hLL hm hN hs
    ε hε A B a τ ha P₀ P₂ hP hP'
  exact markedSliceDerivedComparison (R := R₁) (R' := R₂) (T := O(Z)) (T' := O(W))
    (U := U) (U' := U') (V := V) (V' := V') v(Z,hZ) v(W,hW) f φ s
    r₁ r₂ l₁ l₂ er₁ er₂ el₁ el₂ ρ hn w w' h g₁ c c' iE iF B₁ P₀ hp₁ B₂ P₂ hp₂
    F a R b ε e hk α β hi hj

end HodgeAtoms.Stack
