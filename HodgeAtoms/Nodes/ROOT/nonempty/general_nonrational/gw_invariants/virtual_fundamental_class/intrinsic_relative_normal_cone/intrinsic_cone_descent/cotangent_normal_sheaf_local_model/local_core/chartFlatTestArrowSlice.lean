module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.recoverChartSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatTestArrow
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- On the big flat site of a slice stack the map of two open tests
is compatible with the comparisons on representables. -/
theorem chartFlatTestArrow_ofSlice {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (u u' : RelativeConeEmbeddingChart p) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let A := inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object)
    let Z := normalSheafChartEtaleObject u
    let Z' := normalSheafChartEtaleObject u'
    ∀ (v : Sheaf.RingedToposMorphism R O)
      (d₀ : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op)
      (a : Z'.object ⟶ Z.object)
      {B : Over Z.object} {B' : Over Z'.object} (k : (Over.map a).obj B' ⟶ B)
      (V V' : Scheme.{0}) (iV : B.left.V ≅ AlgSpace.ofScheme.obj V)
      (iV' : B'.left.V ≅ AlgSpace.ofScheme.obj V'),
    let ZW : SchemeChartEtaleObjectData X := ⟨B.left, V, iV⟩
    let ZW' : SchemeChartEtaleObjectData X := ⟨B'.left, V', iV'⟩
    let g := qb.map (X := Z') (Y := Z) (InducedCategory.homMk a)
    let T : Over (qb.obj Z) := Over.mk (qb.map (X := ZW) (Y := Z) (InducedCategory.homMk B.hom))
    let T' : Over (qb.obj Z') := Over.mk (qb.map (X := ZW') (Y := Z') (InducedCategory.homMk B'.hom))
    ∃ l : (Over.map g).obj T' ⟶ T,
      v.geometric.L.map ((presheafToSheaf J (Type 1)).map (yoneda.map k.left)) ≫
        chartAbsoluteRepresentableMap A qb v.geometric d₀ ZW =
        chartAbsoluteRepresentableMap A qb v.geometric d₀ ZW' ≫
          (presheafToSheaf K (Type 1)).map (yoneda.map l.left) := by
  intro X J R O K qb A Z Z' v d₀ a B B' k V V' iV iV'
  exact chartFlatTestArrow (K := K) qb v.geometric d₀ Z Z' a k V V' iV iV'

end HodgeAtoms.Stack.CotangentLocal
