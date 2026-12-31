module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_trace
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- Naturality of trace duality in a cotangent coefficient, including
the biduality maps on both coefficients. -/
theorem bigJFixed_target_trace
    {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B]
    [MonoidalClosed A] [MonoidalClosed B] {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R)
    [L.OplaxMonoidal] {X Y H : A} (tr : R.obj H ⟶ 𝟙_ B) (f : X ⟶ Y) :
    let D := fun V : A => (ihom V).obj (𝟙_ A)
    let d := (MonoidalClosed.pre f).app (𝟙_ A)
    let t := fun V : A => R.map (TauCeti.doubleDualMap V ▷ H) ≫
      traceDualityMorphism adj (traceEvalPair (D V) H) tr
    R.map (f ▷ H) ≫ t Y = t X ≫ (MonoidalClosed.pre (R.map d)).app (𝟙_ B) := by
  intro D d t
  have he := traceDualityMorphism_natural adj (traceEvalPair (D X) H) (traceEvalPair (D Y) H)
    tr ((MonoidalClosed.pre d).app (𝟙_ A) ▷ H) d (by
      dsimp only [D,d]
      simp only [traceEvalPair_eq, BraidedCategory.braiding_naturality_left_assoc,
        BraidedCategory.braiding_naturality_right_assoc,
        associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
        ← comp_whiskerRight_assoc]
      simp only [← comp_whiskerRight_assoc, comp_whiskerRight,
        MonoidalClosed.id_tensor_pre_app_comp_ev])
  dsimp only [t]
  rw [← Category.assoc, ← R.map_comp, ← comp_whiskerRight, TauCeti.doubleDualMap_naturality,
    comp_whiskerRight, R.map_comp, Category.assoc, Category.assoc, ← he]

end HodgeAtoms.Stack
