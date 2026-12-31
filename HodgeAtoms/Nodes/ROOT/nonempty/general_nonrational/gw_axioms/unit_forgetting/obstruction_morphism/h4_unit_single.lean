module

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.derived_structure_sheaf_pushforward_unit.api
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_unit_dualizable
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.MorphismProperty.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X

set_option backward.isDefEq.respectTransparency false in
/-- The structure-sheaf test for the derived unit implies the same test on a
finite locally free sheaf placed in any single degree. -/
theorem contractionUnit_single_isIso
    {X Y : StackInGroupoids.{u}} (ρ : StackInGroupoids.Hom X Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : Mod[Y]) (hV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ring[Y])) V)
    (n : ℤ) :
    let adj := (derivedPullbackDirectImageAdjunction (Ring[Y]) (Ring[X])
      (inducedEtaleRingedToposMorphism ρ hY hX)).derivedAdj
    IsIso (adj.unit.app ((DerivedCategory.singleFunctor (Mod[Y]) 0).obj
        (SheafOfModules.unit (ringCatSheaf (Ring[Y]))))) →
      IsIso (adj.unit.app ((DerivedCategory.singleFunctor (Mod[Y]) n).obj V)) := by
  intro adj hu
  let φ := inducedEtaleRingedToposMorphism ρ hY hX
  let L := ringedToposTotalLeftPullback (Ring[Y]) (Ring[X]) φ
  let : L.Braided := pullback_symmetric_monoidal (Ring[Y]) (Ring[X]) φ
  let K : CochainComplex (Mod[Y]) ℤ :=
    (HomologicalComplex.single (Mod[Y]) (ComplexShape.up ℤ) n).obj V
  have hz : ∀ i, i < n ∨ n < i → IsZero (K.X i) := by
    intro i hi
    exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n V i (by omega)
  have hf : ∀ i, n ≤ i → i ≤ n →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ring[Y])) (K.X i) := by
    intro i hi hj
    have hi_eq : i = n := le_antisymm hj hi
    subst i
    have he : K.X n = V := HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) n V
    rw [he]
    exact hV
  let hp := derivedQExactPairingOfBoundedFiniteLocallyFree (Ring[Y]) K n n hz hf
  let D := DerivedCategory.Q.obj ((sheafCochainDual (Ring[Y])).obj (Opposite.op K))
  let : ExactPairing (DerivedCategory.Q.obj K) D :=
    BraidedCategory.exactPairing_swap D (DerivedCategory.Q.obj K)
  exact isIso_unit_of_dualizable (F := L) adj (DerivedCategory.Q.obj K) D
    ((NatTrans.isIso_app_iff_of_iso adj.unit (etaleDerivedTensorUnitIso Y)).mpr hu)

end HodgeAtoms.Stack
