module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPointSlice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientPointModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientScalarModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardPointComparison {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U)
    {E H : QuasicoherentSheaf U} (d : E ⟶ H)
    {p : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (B : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U)
      (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase p)
    (sm : conormalQuotientScalarModel d B) :
    let O := site.structureSheafAsSmall.{0,1,1}.over q
    let J := ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology).over q
    let Fl := SheafOfModules.{1} (ringCatSheaf O)
    let real := flatSlice_vectorModuleRealization F site q
    let toFlat : QuasicoherentSheaf U ⥤ Fl := sameScheme ▸ real.choose_spec.choose
    let dual := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Fl)).map (toFlat.map d).op)
    let ad := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj dual
    let K := abelianQuotientStack J ad.left ad.right ad.hom
    let Z := (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck
    let tests := normalSheafChartTests F q sameScheme
    ∀ (G : Z ⥤ K.CoGrothendieck) (g : conormalQuotientPointModel d ad tests G)
      (L : StructureSheafLinearPicardStack J O K) (l : QuotientScalarWitness O dual.hom L),
      letI := conormalTranslationGrpObjAdapter H
      letI := conormalTranslationAction d
      letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
        ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
      isChartFlatDualPointIdentification F site q sameScheme H
        (fun V x => g.groupPoints.hom.app (op V) (ULift.up x)) →
      isChartFlatDualPointIdentification F site q sameScheme E
        (fun V x => g.conePoints.hom.app (op V) (ULift.up x)) →
      ∀ (z : Z) (r : Γ(z.base, ⊤)) (s : O.obj.obj (op (G.obj z).base)),
      HEq (real.choose.hom.app (op (G.obj z).base) s).down
        (((g.base.inv.app z).left ≫ eqToHom (sm.testScheme z)).appTop r) →
      let w : Z := ⟨z.base, (B.m z.base r).obj z.fiber⟩
      let y := G.obj z
      ∃ c : G.obj w ≅ (⟨y.base, (L.scalar y.base s).obj y.fiber⟩ : K.CoGrothendieck),
        tests.map c.hom.base ≫ g.base.inv.app z = g.base.inv.app w ≫ eqToHom (sm.overTest z r) ∧
        normalQuotientUnitOnSections g z w (sm.unit z r) c.inv (fun W t =>
          ((l.chi y.base s).inv.app y.fiber).toIso.hom.hom.hom.app (op W)
            ((y.fiber.torsor.toMap ((abelianSheafToGrpSheaf _).map
              (_root_.SheafOfModules.sliceSMul dual.left y.base s))).hom.app (op W) t)) := by
  intro O J Fl real toFlat dual ad K Z tests G g L l hg hc z r s hs w y
  have : tests.IsEquivalence := (normalSheafChartTests_site F site q sameScheme).1
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  have : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  refine normalScalarUnitComparison g sm z r
    (_root_.SheafOfModules.sliceSMul dual.left y.base s)
    (_root_.SheafOfModules.sliceSMul dual.right y.base s)
    (l.comm y.base s) ?_ ?_ ((L.scalar y.base s).obj y.fiber) ((l.chi y.base s).app y.fiber)
  · intro W v a ha
    exact chartPointSliceScalar F site q sameScheme H _ hg y.base W v s _ a hs ha
  · intro W v a ha
    exact chartPointSliceScalar F site q sameScheme E _ hc y.base W v s _ a hs ha

end HodgeAtoms.Stack.CotangentLocal
