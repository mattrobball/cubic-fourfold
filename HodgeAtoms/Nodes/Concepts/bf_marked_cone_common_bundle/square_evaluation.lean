module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_reindex
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_dense
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_evaluation
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.direct_comp
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.direct_section
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.etale_transpose
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.reindex_transpose
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ringed_chart_square
import TauCeti.CategoryTheory.ConcreteCategory.Basic
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_normalizations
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

set_option backward.isDefEq.respectTransparency false in
/-- The change of marked presentation commutes with the chosen comparison
from the big flat site to the small étale site as a ringed morphism, with its action on sections determined by the identity pairs. -/
theorem markedChartSquareEvaluation (hZ : IsDeligneMumford Y(Z)) (hW : IsDeligneMumford Y(W))
    (r : Bicategory.Equivalence (Y(W)).toSchPseudofunctor (Y(Z)).toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) r.hom)
    (R : C(W) ⥤ C(Z)) [R.IsContinuous J(W) J(Z)]
    [(R.sheafPushforwardContinuous (Type 1) J(W) J(Z)).IsEquivalence]
    (j : u(W) ⋙ R ≅ Pseudofunctor.CoGrothendieck.map r.hom ⋙ u(Z))
    (φ : Sheaf.RingedToposMorphism O(Z) O(W))
    (e : φ.geometric.L ≅ R.sheafPushforwardContinuous (Type 1) J(W) J(Z))
    (a : R.op ⋙ O(Z).obj ≅ O(W).obj)
    (ha : ∀ V z, φ.structureMap.hom.app V z =
        a.hom.app V ((e.hom.app ((sets(J(Z))).obj O(Z))).hom.app V z))
    (hj : ∀ x, ∃ h : O(Z).obj.obj (op ((Pseudofunctor.CoGrothendieck.map r.hom ⋙ u(Z)).obj x)) =
        O(W).obj.obj (op (u(W).obj x)),
      O(Z).obj.map (j.hom.app x).op ≫ a.hom.app (op (u(W).obj x)) = eqToHom h) :
  let F := etalePostcompFunctor (X := Y(Z)) (Y := Y(W)) r.hom hg
  let G := Pseudofunctor.CoGrothendieck.map r.hom
  let f := inducedEtaleRingedToposMorphism r.hom hZ hW
  let P := p(W) ⋙ F
  let Q := ev(W) ⋙ G ⋙ u(Z)
  let K := sectionPairFunctor r.hom hZ hW
  let JZ := etaleTopology (Y(Z)).toSchPseudofunctor
  let dZ := (bigFlatToSmallEtaleRingedTopos_spec Z.F Z.hF Z.hStk Z.site hZ).choose
  let dW := (bigFlatToSmallEtaleRingedTopos_spec W.F W.hF W.hStk W.site hW).choose
  ∃ (s : Sheaf.RingedToposMorphism.Iso (f.comp v(W,hW)) ((v(Z,hZ)).comp φ))
    (p₀ : ∀ A, (K.obj (F.obj A)).obj.obj (op A))
    (L : Charts(W) ⥤ Charts(Z))
    (m : (v(Z,hZ)).geometric.R ⋙ sheafToPresheaf JZ (Type 1) ⋙
      (Functor.whiskeringLeft _ _ _).obj P.op ≅
      sheafToPresheaf J(Z) (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj Q.op)
    (n : φ.geometric.R ⋙ sheafToPresheaf J(Z) (Type 1) ⋙
      (Functor.whiskeringLeft _ _ _).obj Q.op ≅
      sheafToPresheaf J(W) (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q(W).op),
    (∀ A, etalePostcompSectionPairToHom hZ hW r.hom hg (p₀ A) = 𝟙 (F.obj A)) ∧
    L ⋙ p(Z) = P ∧ L ⋙ q(Z) = Q ∧
    (∀ A : Charts(W), ∃ c : (F.obj A.object).V ≅ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj A.U,
      HEq c A.chart ∧ L.obj A = ⟨F.obj A.object,A.U,c⟩) ∧
    (∀ M N (a : M ⟶ (v(Z,hZ)).geometric.R.obj N) x z z', HEq z z' →
        HEq ((m.hom.app N).app x (a.hom.app (P.op.obj x) z))
          ((dZ.hom.app N).app (L.op.obj x) (a.hom.app (p(Z).op.obj (L.op.obj x)) z'))) ∧
    (∀ M N (l : φ.geometric.L.obj M ⟶ N) x z,
        (n.hom.app N).app x ((φ.geometric.adj.homEquiv M N l).hom.app (Q.op.obj x) z) =
          l.hom.app (q(W).op.obj x) ((e.inv.app M).hom.app (q(W).op.obj x)
            (M.obj.map (j.hom.app (ev(W).obj x.unop)).op z))) ∧
    ∀ M (A : Charts(W)) (t : K.obj (P.obj A) ⟶ (v(W,hW)).geometric.R.obj M),
      (dW.hom.app M).app (op A) (t.hom.app (op A.object) (p₀ A.object)) =
        (n.hom.app M).app (op A) ((m.hom.app (φ.geometric.R.obj M)).app (op A)
          ((s.toGeometricIso.beta.hom.app M).hom.app (op (P.obj A)) t)) := by
  intro F G f P Q K JZ dZ dW
  have : F.IsEquivalence := markedEtaleEquivalence (X := Y(Z)) (Y := Y(W)) r hg
  have : P.IsCoverDense (etaleTopology (Y(Z)).toSchPseudofunctor) :=
    markedChartDense hZ hW r hg
  obtain ⟨c,hc,L,ho,hp,hq⟩ := markedChartReindex Z W r.hom hg
  have hQ : L ⋙ q(Z) = Q := congrArg (fun t => t ⋙ u(Z)) hq
  obtain ⟨sZ,_⟩ := markedFlatStructureChosen Z.F Z.hF Z.hStk Z.site hZ
  obtain ⟨sW,_⟩ := markedFlatStructureChosen W.F W.hF W.hStk W.site hW
  obtain ⟨dF,p₀,h₀,hF,sF⟩ := markedEtalePointTranspose hZ hW r hg
  obtain ⟨l,hl⟩ := markedDirectWhisker f.geometric F (𝟭 _) dF p(W)
  obtain ⟨m,hm⟩ := markedDirectSection (v(Z,hZ)).geometric p(Z) q(Z) dZ L hp hQ
  obtain ⟨n,hN,hn⟩ := markedReindexPointTranspose φ R e a ha Q q(W)
    (CategoryTheory.Functor.isoWhiskerLeft ev(W) j) (fun x => hj (ev(W).obj x))
  obtain ⟨d,hd₀,hd⟩ := markedChartDirectComp f v(W,hW) P p(W) q(W) l dW
  obtain ⟨b,hb₀,hb⟩ := markedChartDirectComp v(Z,hZ) φ P Q q(W) m n
  suffices ∃ s : Sheaf.RingedToposMorphism.Iso (f.comp v(W,hW)) ((v(Z,hZ)).comp φ),
      ∀ M, CategoryTheory.Functor.whiskerLeft P.op (s.toGeometricIso.beta.hom.app M).hom ≫
        b.hom.app M = d.hom.app M by
    obtain ⟨s,hs⟩ := this
    refine ⟨s,p₀,L,m,n,h₀,hp,hQ,fun A => ⟨c A,hc A,ho A⟩,hm,hN,?_⟩
    intro M A t
    have ht := hs M
    rw [hd₀, hb₀] at ht
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app ht.symm (op A)) t
    change (dW.hom.app M).app (op A) ((l.hom.app _).app (op A) t) = _ at hv
    erw [hl,hF] at hv
    exact hv
  apply markedRingedChartSquare _ _ P q(W) d b
  intro x z
  let A := x.unop
  let B := L.obj A
  obtain ⟨s,t,hz,ht,hev⟩ := markedChartEvaluation (X := Y(Z)) (Y := Y(W))
    r.hom hg A (c A) (hc A) B (ho A) z
  obtain ⟨w,hw⟩ := sW A
  obtain ⟨v,hv⟩ := sZ B
  let Z₀ := (sets(etaleTopology (Y(Z)).toSchPseudofunctor)).obj
    (structureSheafCommRing (Y(Z)).toSchPseudofunctor)
  let Z₁ := (sets(J(Z))).obj O(Z)
  let γ := (v(Z,hZ)).geometric.adj.homEquiv Z₀ Z₁ ((sets(J(Z))).map (v(Z,hZ)).structureMap)
  let η := toSheafify (etaleTopology (Y(Z)).toSchPseudofunctor)
    (structurePresheaf (Y(Z)).toSchPseudofunctor)
  have hmid := hm Z₀ Z₁ γ x z (η.app (op B.object) t) ht.symm
  refine eq_of_heq ((heq_of_eq (hd x z)).trans (HEq.trans ?_
    (hmid.symm.trans ((hn x _).symm.trans (heq_of_eq (hb x z).symm)))))
  · erw [hl,hz,sF A.object s]
    exact ((TauCeti.eqToHom_apply_heq w _).symm.trans (heq_of_eq (hw s))).trans
      (hev.symm.trans ((heq_of_eq (hv t).symm).trans (TauCeti.eqToHom_apply_heq v _)))

end HodgeAtoms.Stack
