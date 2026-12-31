module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_comparison_square.global_point
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_comparison_square.etale
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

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
set_option backward.isDefEq.respectTransparency false in
/-- The comparison square takes the chosen étale chart point to the
reindexed flat chart point. -/
theorem markedChartGlobalComparison (hZ : IsDeligneMumford Y(Z)) (hW : IsDeligneMumford Y(W))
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
    ∀ (x : ((v(Z,hZ)).geometric.L.obj rep(JZ,A.object)).obj.obj (op (q(Z).obj A)))
      (y : ((v(W,hW)).geometric.L.obj rep(JW,B.object)).obj.obj (op (q(W).obj B))),
    (geometricChartComparison p(Z) q(Z) (v(Z,hZ)).geometric dZ A).hom.app (op (q(Z).obj A)) x =
      δ(J(Z),q(Z).obj A) →
    (geometricChartComparison p(W) q(W) (v(W,hW)).geometric dW B).hom.app (op (q(W).obj B)) y =
      δ(J(W),q(W).obj B) →
    ∃ k : rep(JW,B.object) ⟶ f.geometric.L.obj rep(JZ,A.object),
      k.hom.app (op B.object) δ(JW,B.object) =
        (ε.inv.app rep(JZ,A.object)).hom.app (op B.object)
          ((rep(JZ,A.object)).obj.map a.hom.op δ(JZ,A.object)) ∧
      (s.toGeometricIso.alpha.hom.app rep(JZ,A.object)).hom.app (op (q(W).obj B))
        (((v(W,hW)).geometric.L.map k).hom.app (op (q(W).obj B)) y) =
      (e.inv.app ((v(Z,hZ)).geometric.L.obj rep(JZ,A.object))).hom.app (op (q(W).obj B))
        (((v(Z,hZ)).geometric.L.obj rep(JZ,A.object)).obj.map
          ((j.app (ev(W).obj B)).trans τ).hom.op x) := by
  dsimp only
  intro s p₀ L m n h₀ hp hQ hL hm hN hs hF ε hε A B a τ ha x y hx hy
  obtain ⟨c,hc,hD⟩ := hL B
  obtain ⟨b,hb,ht⟩ := ha (L.obj B) c hc hD
  let F := etalePostcompFunctor (X := Y(Z)) (Y := Y(W)) r.hom hg
  let Q := ev(W) ⋙ Pseudofunctor.CoGrothendieck.map r.hom ⋙ u(Z)
  let f := inducedEtaleRingedToposMorphism r.hom hZ hW
  let JZ := etaleTopology (Y(Z)).toSchPseudofunctor
  let JW := etaleTopology (Y(W)).toSchPseudofunctor
  let dZ := (bigFlatToSmallEtaleRingedTopos_spec Z.F Z.hF Z.hStk Z.site hZ).choose
  let dW := (bigFlatToSmallEtaleRingedTopos_spec W.F W.hF W.hStk W.site hW).choose
  refine markedChartGlobalPoint (J := JZ) (J' := JW) (K := J(Z)) (K' := J(W)) p(Z) q(Z) (v(Z,hZ)).geometric dZ A x hx
    p(W) q(W) (v(W,hW)).geometric dW B y hy f.geometric φ.geometric s.toGeometricIso
    F ε L Q hp hQ m n hm b a.hom τ.hom hb ht R e (j.hom.app (ev(W).obj B))
    (fun M N l z => hN M N l (op B) z) ?_
  let X₀ := rep(JZ,A.object)
  let z := X₀.obj.map a.hom.op δ(JZ,A.object)
  let N := (v(W,hW)).geometric.L.obj (f.geometric.L.obj X₀)
  have ht' := markedGlobalEtaleTranspose hZ hW r hg p₀ h₀ ε hε X₀
    ((v(W,hW)).geometric.R.obj N) ((v(W,hW)).geometric.adj.unit.app (f.geometric.L.obj X₀))
    B.object z
  exact (congrArg ((dW.hom.app N).app (op B)) ht').trans (hs N B _)
end HodgeAtoms.Stack
