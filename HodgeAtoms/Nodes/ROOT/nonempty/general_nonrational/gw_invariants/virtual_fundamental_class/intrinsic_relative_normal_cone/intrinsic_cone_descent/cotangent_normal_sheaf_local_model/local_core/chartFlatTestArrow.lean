module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.equiv_restrict.arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.recoverChartSections
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A morphism of tests over a change of chart lifts to the comparison
site and preserves the absolute representable comparisons. -/
theorem chartFlatTestArrow {X : SchPseudofunctor.{0}}
    {C : Type 1} [SmallCategory C] {K : GrothendieckTopology C}
    [HasWeakSheafify K (Type 1)] :
    let J := etaleTopology X
    let A := inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object)
    ∀ (qb : InducedCategory _ (fun a : SchemeChartEtaleObjectData X => a.object) ⥤ C)
      (v : GeometricMorphism J K)
      (d₀ : v.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op)
      (Z Z' : SchemeChartEtaleObjectData X) (a : Z'.object ⟶ Z.object)
      {B : Over Z.object} {B' : Over Z'.object} (k : (Over.map a).obj B' ⟶ B)
      (V V' : Scheme.{0}) (iV : B.left.V ≅ AlgSpace.ofScheme.obj V)
      (iV' : B'.left.V ≅ AlgSpace.ofScheme.obj V'),
    let ZW : SchemeChartEtaleObjectData X := ⟨B.left, V, iV⟩
    let ZW' : SchemeChartEtaleObjectData X := ⟨B'.left, V', iV'⟩
    let g := qb.map (X := Z') (Y := Z) (InducedCategory.homMk a)
    let i := InducedCategory.homMk (F := SchemeChartEtaleObjectData.object) (X := ZW) (Y := Z) B.hom
    let i' := InducedCategory.homMk (F := SchemeChartEtaleObjectData.object) (X := ZW') (Y := Z') B'.hom
    ∃ l : (Over.map g).obj (Over.mk (qb.map i')) ⟶ Over.mk (qb.map i),
      v.L.map ((presheafToSheaf J (Type 1)).map (yoneda.map k.left)) ≫
        chartAbsoluteRepresentableMap A qb v d₀ ZW =
        chartAbsoluteRepresentableMap A qb v d₀ ZW' ≫
          (presheafToSheaf K (Type 1)).map (yoneda.map l.left) := by
  intro J A qb v d₀ Z Z' a B B' k V V' iV iV' ZW ZW' g i i'
  let j := InducedCategory.homMk (F := SchemeChartEtaleObjectData.object) (X := ZW') (Y := ZW) k.left
  let l : (Over.map g).obj (Over.mk (qb.map i')) ⟶ Over.mk (qb.map i) :=
    Over.homMk (qb.map j) (by
      change qb.map j ≫ qb.map i = qb.map i' ≫ qb.map (X := Z') (Y := Z) (InducedCategory.homMk a)
      rw [← qb.map_comp, ← qb.map_comp]
      exact congrArg qb.map (InducedCategory.hom_ext k.w))
  exact ⟨l, chartAbsoluteRepresentableMap_natural A qb v d₀ j⟩
end HodgeAtoms.Stack.CotangentLocal
