module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_lift_domain_iso

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (forget map ι)

namespace HodgeAtoms.Stack

variable {C : Type 1} [Category.{0} C] {R : Cᵒᵖ ⥤ CommRingCat.{1}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 2}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1, 2}}

set_option quotPrecheck false

local notation "dom(" E ")" => (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
  (scalarProdSnd R X) (totalStackProj E)).CoGrothendieck
local notation "pr(" E ")" => map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
  (scalarProdSnd R X) (totalStackProj E))
local notation "tot(" m ")" => map (totalStackMorphism m)
local notation "scal(" m ")" => map (scalarDomainMorphism (R := R) m)

set_option backward.isDefEq.respectTransparency false in
/-- The two ways of writing the acted-on object of the image of a scalar point, joined by named
natural families of arrows which are identities. -/
theorem exists_pointFamily (μ : P ⟶ Q) :
    ∃ (σ : ∀ y : dom(P), pr(Q).obj ((scal(μ)).obj y) ⟶ (tot(μ)).obj (pr(P).obj y))
      (σ' : ∀ y : dom(P), (tot(μ)).obj (pr(P).obj y) ⟶ pr(Q).obj ((scal(μ)).obj y)),
      (∀ y, σ y = 𝟙 ((tot(μ)).obj (pr(P).obj y))) ∧
      (∀ y, σ' y = 𝟙 ((tot(μ)).obj (pr(P).obj y))) ∧
      (∀ y, σ y ≫ σ' y = 𝟙 _) ∧ (∀ y, σ' y ≫ σ y = 𝟙 _) ∧
      ∀ {y z : dom(P)} (k : y ⟶ z),
        pr(Q).map ((scal(μ)).map k) ≫ σ z = σ y ≫ (tot(μ)).map (pr(P).map k) :=
  ⟨fun y => 𝟙 ((tot(μ)).obj (pr(P).obj y)), fun y => 𝟙 ((tot(μ)).obj (pr(P).obj y)),
    fun _ => rfl, fun _ => rfl,
    fun y => Category.comp_id (𝟙 ((tot(μ)).obj (pr(P).obj y))),
    fun y => Category.comp_id (𝟙 ((tot(μ)).obj (pr(P).obj y))),
    fun k => (Category.comp_id _).trans ((nativeLift_map_snd μ k).trans (Category.id_comp _).symm)⟩

set_option backward.isDefEq.respectTransparency false in
/-- In front of a composite, the named family of identities may be inserted. -/
theorem pointFamily_comp (μ : P ⟶ Q)
    {σ : ∀ y : dom(P), pr(Q).obj ((scal(μ)).obj y) ⟶ (tot(μ)).obj (pr(P).obj y)}
    (hσ : ∀ y, σ y = 𝟙 ((tot(μ)).obj (pr(P).obj y))) {u : dom(P)}
    {o₁ o₂ : (totalStack Q).CoGrothendieck} {m : pr(Q).obj ((scal(μ)).obj u) ⟶ o₂}
    (g : (tot(μ)).obj (pr(P).obj u) ⟶ o₁) (f : o₁ ⟶ o₂) (h : m = g ≫ f) : m = σ u ≫ g ≫ f :=
  h.trans ((congrArg (· ≫ g ≫ f) (hσ u)).trans (Category.id_comp _)).symm

end HodgeAtoms.Stack
