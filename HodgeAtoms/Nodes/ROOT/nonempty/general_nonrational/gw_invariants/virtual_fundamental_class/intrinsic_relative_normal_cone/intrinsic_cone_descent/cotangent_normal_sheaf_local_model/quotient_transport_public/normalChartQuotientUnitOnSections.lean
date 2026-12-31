module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u







universe v










/-- The extension-of-structure-group unit for a chart change, expressed via the
point models on the two sites and the specified change of tests. -/
def normalChartQuotientUnitOnSections {U' U : Scheme.{schemeLevel}}
    {A' C' : Over U'} {A C : Over U} [GrpObj A'] [ModObj A' C'] [GrpObj A] [ModObj A C]
    {δ' : A' ⟶ C'} {δ : A ⟶ C}
    {D' D : Type*} [Category* D'] [Category* D]
    {J' : GrothendieckTopology D'} {J : GrothendieckTopology D}
    {B₀' B₁' : Sheaf J' AddCommGrpCat.{max schemeLevel sheafLevel}} {d' : B₀' ⟶ B₁'}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K' K : Type*} [Category* K'] [Category* K]
    {tests' : D' ⥤ Over U'} {tests : D ⥤ Over U}
    {geom' : K' ⥤ (quotientSlice A' C').CoGrothendieck}
    {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard' : K' ⥤ (abelianQuotientStack J' B₀' B₁' d').CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (P' : NormalQuotientPointModel δ' d' tests' geom' picard')
    (P : NormalQuotientPointModel δ d tests geom picard)
    (z : K') (w : K) (unit : (geom'.obj z).fiber.E.left ⟶ (geom.obj w).fiber.E.left)
    {pushed : (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (cell : pushed ⟶ picard.obj w)
    (changeTest : Over (picard'.obj z).base ⥤ Over pushed.base)
    {Section : Over (picard'.obj z).base → Type (max schemeLevel sheafLevel)}
    (extend : ∀ W : Over (picard'.obj z).base,
      (picard'.obj z).fiber.torsor.sheaf.obj.obj (op W) → Section W) : Prop :=
  ∀ (W : Over (picard'.obj z).base)
    (e : (Over.post tests' ⋙ Over.map (P'.base.inv.app z)).obj W ⟶
      Over.mk (geom'.obj z).fiber.π),
    let W₀ := changeTest.obj W
    let W₁ := (Over.map cell.base).obj W₀
    ∃ (ν : pushed.fiber.torsor.sheaf.obj.obj (op W₀))
      (e' : (Over.post tests ⋙ Over.map (P.base.inv.app w)).obj W₁ ⟶
        Over.mk (geom.obj w).fiber.π),
      HEq ν (extend W ((P'.sections z).hom.app (op W) (ULift.up e))) ∧
      HEq e'.left.left (e.left.left ≫ unit) ∧
      (P.sections w).hom.app (op W₁) (ULift.up e') =
        cell.fiber.toIso.hom.hom.hom.app (op W₀) ν


end HodgeAtoms.Stack

