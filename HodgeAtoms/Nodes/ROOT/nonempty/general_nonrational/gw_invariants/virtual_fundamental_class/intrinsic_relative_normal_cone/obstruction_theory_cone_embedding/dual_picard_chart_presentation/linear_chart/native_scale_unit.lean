module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_objects

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
variable {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π pX}
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {h : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget F).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf S)).obj)}
    {L : StructureSheafLinearPicardStack J ⟨_, h⟩ P}
    {E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck}
    {M : Z.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck}
    (ca : IntrinsicConeActionComparisonMaps A L E M)
set_option quotPrecheck false
set_option hygiene false in
local notation "RR" => (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf S)).obj
set_option hygiene false in
local notation "NT" => totalStackComparison P
set_option hygiene false in
local notation "NQ" => Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
  (scalarProdSnd RR F) (totalStackProj P))
set_option hygiene false in
local notation "NA" => Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)
set_option hygiene false in
local notation "sec(" b ")" => Pseudofunctor.CoGrothendieck.map (scalarSection (R := RR) (P := P) b)
set_option hygiene false in
local notation "val(" a ")" => (RR).map ((NT).map (a).projection.hom).base.base.op (a).point.fiber.fst.1.as
set_option hygiene false in
local notation "cmp(" a ")" => (chartNativeScaleData L a).choose

open Pseudofunctor.CoGrothendieck (map ι)
open MonoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- At the constant section one the flattened unit cancels the scalar-one constraint. -/
theorem chartNativeUnitAtOne {i j : (totalStack P).CoGrothendieck}
    (a : ScalarActionComparisonAt NQ NA i j)
    (g : i ⟶ j) (f : a.point ⟶ (sec(true)).obj i)
    (hp : (NQ).map f = a.projection.inv)
    (ha : g ≫ a.action.hom ≫ (NA).map f = scalarEta L i) :
    let x := (NT).obj i
    let scaled (r : (RR).obj (op i.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base r).obj x.fiber⟩
    ∃ h : val(a) = 1, (NT).map g ≫ cmp(a).hom ≫ eqToHom (congrArg scaled h) ≫
      (ι P x.base).map ((L.scalarOne x.base).hom.app x.fiber) = 𝟙 x := by
  intro x scaled
  refine chartNativeUnitAt L a true g f hp (scalarEta L i) ha 1 rfl
    ((ι P x.base).map ((L.scalarOne x.base).hom.app x.fiber)) rfl ?_
  rw [eqToHom_refl, Category.id_comp, normalNativeUnitMap, ← Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The unit clause becomes the unit equation of the comparison in the total Picard category. -/
theorem chartNativeUnitClause (hu : intrinsicConeScalarUnitZeroComparison ca)
    (z : Z.toSchPseudofunctor.CoGrothendieck) :
    let a := intrinsicConeActionCompareAt ca z.base 1 z.fiber
    let n := M.functor ⋙ totalStackComparison P
    let x := n.obj z
    let scaled (r : (RR).obj (op x.base.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base r).obj x.fiber⟩
    ∃ h : val(a) = 1,
      n.map ((ι Z.toSchPseudofunctor z.base).map ((A.unitIso z.base).hom.app z.fiber)) ≫
        cmp(a).hom ≫ eqToHom (congrArg scaled h) ≫
          (ι P x.base).map ((L.scalarOne x.base).hom.app x.fiber) = 𝟙 x := by
  rw [intrinsicConeActionCompareAt_eq]
  intro a n x scaled
  refine (hu.unit.out z.base z.fiber).elim fun f hf => ?_
  have hp := hf.1
  rw [sectionSigma_apply] at hp
  erw [Category.comp_id] at hp
  refine chartNativeUnitAtOne a
    (M.functor.map ((ι Z.toSchPseudofunctor z.base).map ((A.unitIso z.base).hom.app z.fiber)))
    f.hom hp ?_
  convert hf.2 using 2 <;> rfl

end HodgeAtoms.Stack
