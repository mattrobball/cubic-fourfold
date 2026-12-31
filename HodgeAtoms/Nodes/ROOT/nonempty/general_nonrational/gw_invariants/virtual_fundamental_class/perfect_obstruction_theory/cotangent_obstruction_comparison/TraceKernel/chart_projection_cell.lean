module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_chart_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "Der" X:max => DerivedCategory (DifferentialStackModules X)


/-- Reassociate a chart point before projecting it to the base. -/
theorem traceKernel_chart_projection_cell
    {M T U W A P X : StackInGroupoids.{0}}
    (π : St U ⟶ St M) (g : St T ⟶ St M)
    (v : St A ⟶ St W) (m : St W ⟶ St U) (r : St W ⟶ St M)
    (l : St P ⟶ St U) (t : St P ⟶ St T) (μ : l ≫ π ≅ t ≫ g)
    (x : St A ⟶ St X) (y : St X ⟶ St P) (a : St A ⟶ St T)
    (b : St X ⟶ St T) (eb : y ≫ t ≅ b) (ec : x ≫ b ≅ a)
    (e : m ≫ π ≅ r) (p : v ≫ r ≅ a ≫ g)
    (h : v ≫ m ≅ x ≫ y ≫ l) :
    let θ₀ := (α_ y l π) ≪≫ Bicategory.whiskerLeftIso y μ ≪≫ (α_ y t g).symm
    let f := (α_ x (y ≫ l) π) ≪≫ Bicategory.whiskerLeftIso x θ₀ ≪≫
      (α_ x (y ≫ t) g).symm ≪≫ Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso x eb ≪≫ ec) g
    Bicategory.whiskerRightIso h π ≪≫ f = (α_ v m π) ≪≫ Bicategory.whiskerLeftIso v e ≪≫ p →
    let R := x ≫ y
    let θ := (α_ R l π) ≪≫ Bicategory.whiskerLeftIso R μ ≪≫ (α_ R t g).symm
    let et := (ec.symm ≪≫ Bicategory.whiskerLeftIso x eb.symm) ≪≫ (α_ x y t).symm
    Bicategory.whiskerRightIso (h ≪≫ (α_ x y l).symm) π ≪≫ θ ≪≫
      (Bicategory.whiskerRightIso et g).symm =
      (α_ v m π) ≪≫ Bicategory.whiskerLeftIso v e ≪≫ p := by
  intro θ₀ f H R θ et
  rw [← H]
  apply Iso.ext
  dsimp only [θ₀, f, R, θ, et, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso]
  bicategory

end HodgeAtoms.Stack
