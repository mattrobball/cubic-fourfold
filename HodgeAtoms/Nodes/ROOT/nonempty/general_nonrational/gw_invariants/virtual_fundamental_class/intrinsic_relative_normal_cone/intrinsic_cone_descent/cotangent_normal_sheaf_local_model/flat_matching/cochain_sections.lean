module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.square_test.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_sections.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

open CategoryTheory.Sheaf
open scoped AlgebraicGeometry
attribute [local instance] _root_.Child1
theorem chartCochain_sections
    {CB : Type (u+1)} [SmallCategory CB] {JB : GrothendieckTopology CB}
    [JB.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    {A B : Sheaf JB CommRingCat.{u+1}} (β : A ⟶ B)
    (N : SheafOfModules.{u+1} (ringCatSheaf B)) :
    let g := ringedToposMorphismOfRingMap β
    let R := Sheaf.moduleDirectImage g
    let flatB := SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose JB (forget AddCommGrpCat.{u+1})
    let flatC := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose JB (forget AddCommGrpCat.{u+1})
    let u₀ : R ⋙ flatB ≅ flatC := eqToIso (by rfl)
    ∀ {L : SheafOfModules.{u+1} (ringCatSheaf A)}
      (t : L ⟶ R.obj N) (Z : CB) (x : L.val.obj (op Z)),
      (show N.val.obj (op Z) from (u₀.hom.app N).hom.app (op Z) (t.val.app (op Z) x)) =
        (t.val.app (op Z)).hom x := by
  intro g R flatB flatC u₀ L t Z x
  rfl
end HodgeAtoms.Stack
