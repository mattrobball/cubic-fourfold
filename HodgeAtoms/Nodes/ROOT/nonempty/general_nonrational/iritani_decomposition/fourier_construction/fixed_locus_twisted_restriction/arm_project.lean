module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_dual
public import StacksFrontier.CategoryTheory.Triangulated.Elementary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Project the evaluation on the right arm through the normalization retract.
The compatibility of the arrows is only required on the fixed summand. -/
theorem bigJFixed_armProject {Q : StackInGroupoids.{0}}
    {U V Y₀ Y₁ Y₂ A B K J H G : D[Q]} (P : Retract Y₀ U) (R : Retract (Y₁ ⊞ Y₂) V)
    (a : U ⟶ V) (ha : a ≫ R.r ≫ R.i = P.r ≫ P.i ≫ a)
    (v : V ⟶ A) (w₂ : Y₂ ⟶ B) (z : A ⟶ B)
    (hv : R.r ≫ biprod.snd ≫ w₂ = v ≫ z)
    (k : J ⟶ K) (p : K ⟶ complexDual A) (p₀ : J ⟶ complexDual B)
    (hk : p₀ ≫ complexDualMap z = k ≫ p)
    (Θ : G ≅ complexDual Y₀) (ψ : complexDual U ⟶ H) (ψ₀ : G ⟶ H)
    (hψ : Θ.inv ≫ ψ₀ = complexDualMap P.r ≫ ψ) :
    (p₀ ≫ complexDualMap w₂ ≫ complexDualMap ((P.i ≫ a ≫ R.r) ≫ biprod.snd) ≫ Θ.inv) ≫ ψ₀ =
      k ≫ p ≫ complexDualMap (a ≫ v) ≫ ψ := by
  have e : P.r ≫ ((P.i ≫ a ≫ R.r) ≫ biprod.snd) ≫ w₂ = (a ≫ v) ≫ z := by
    have hr : P.r ≫ P.i ≫ a ≫ R.r = a ≫ R.r := by
      have eq := congrArg (· ≫ R.r) ha.symm
      simpa only [Category.assoc, R.retract, Category.comp_id] using eq
    have hh := congrArg (· ≫ biprod.snd ≫ w₂) hr
    simpa only [Category.assoc, hv] using hh
  have he := congrArg (fun f => complexDualMap f) e
  rw [complexDualMap_comp, complexDualMap_comp _ w₂, complexDualMap_comp (a ≫ v) z] at he
  simp only [Category.assoc] at he ⊢
  have step := congrArg (fun f => p₀ ≫ f ≫ ψ) he
  simp only [Category.assoc] at step
  rw [hψ, step, ← Category.assoc p₀, hk]
  simp only [Category.assoc]

end HodgeAtoms.Stack
