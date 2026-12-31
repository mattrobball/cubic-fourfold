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
from the big flat site to the small étale site as a ringed morphism. -/
theorem markedRingedSquare (hZ : IsDeligneMumford Y(Z)) (hW : IsDeligneMumford Y(W))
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
    Nonempty (Sheaf.RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism r.hom hZ hW).comp v(W,hW))
      ((v(Z,hZ)).comp φ)) := by
  let F := etalePostcompFunctor (X := Y(Z)) (Y := Y(W)) r.hom hg
  let G := Pseudofunctor.CoGrothendieck.map r.hom
  let f := inducedEtaleRingedToposMorphism r.hom hZ hW
  let P := p(W) ⋙ F
  let Q := ev(W) ⋙ G ⋙ u(Z)
  have : F.IsEquivalence := markedEtaleEquivalence (X := Y(Z)) (Y := Y(W)) r hg
  have : P.IsCoverDense (etaleTopology (Y(Z)).toSchPseudofunctor) :=
    markedChartDense hZ hW r hg
  obtain ⟨c,hc,L,ho,hp,hq⟩ := markedChartReindex Z W r.hom hg
  have hQ : L ⋙ q(Z) = Q := congrArg (fun t => t ⋙ u(Z)) hq
  obtain ⟨dZ,sZ,_⟩ := markedFlatStructure Z.F Z.hF Z.hStk Z.site hZ
  obtain ⟨dW,sW,_⟩ := markedFlatStructure W.F W.hF W.hStk W.site hW
  obtain ⟨dF,sF⟩ := markedEtaleTranspose hZ hW r hg
  obtain ⟨l,hl⟩ := markedDirectWhisker f.geometric F (𝟭 _) dF p(W)
  obtain ⟨m,hm⟩ := markedDirectSection (v(Z,hZ)).geometric p(Z) q(Z) dZ L hp hQ
  obtain ⟨n,hn⟩ := markedReindexTranspose φ R e a ha Q q(W)
    (CategoryTheory.Functor.isoWhiskerLeft ev(W) j) (fun x => hj (ev(W).obj x))
  obtain ⟨d,_,hd⟩ := markedChartDirectComp f v(W,hW) P p(W) q(W) l dW
  obtain ⟨b,_,hb⟩ := markedChartDirectComp v(Z,hZ) φ P Q q(W) m n
  suffices ∃ s : Sheaf.RingedToposMorphism.Iso (f.comp v(W,hW)) ((v(Z,hZ)).comp φ),
      ∀ M, CategoryTheory.Functor.whiskerLeft P.op (s.toGeometricIso.beta.hom.app M).hom ≫
        b.hom.app M = d.hom.app M from ⟨this.choose⟩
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
