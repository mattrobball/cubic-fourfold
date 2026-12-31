module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
import HodgeAtoms.Nodes.Concepts.fixed_full_obstruction_weight_zero_morphism
import HodgeAtoms.Nodes.Concepts.homology_comp_truncGE
public import HodgeAtoms.Nodes.Concepts.fixed_weight_virtual_class
import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift_evaluation
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedEquivariantStack
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_weight_zero_morphism
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import TauCeti.Algebra.Homology.Single.Kernel

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))

/-- The spectrum of a field is a smooth algebraic stack of dimension zero over itself. -/
@[blueprint "field_base_smooth_stack_of_dimension_zero"]
theorem fieldBase_smoothAlgebraicStackOfDimension (k : Type) [Field k] :
    SmoothAlgebraicStackOfDimension (Base k) 0 := by
  have hid : schemeStackMap (𝟙 (Spec (CommRingCat.of k))) =
      𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor :=
    strongTrans_ofPresheaf_ext (P := yoneda.obj (Spec (CommRingCat.of k))) _ _
      fun _ φ => Category.comp_id φ.down.as
  rw [← hid]
  have h₀ : SmoothOfRelativeDimension 0 (𝟙 (Spec (CommRingCat.of k))) := inferInstance
  exact ⟨(schemeStack_isDeligneMumford _).isAlgebraicStack,
    schemeStack_smoothOver _ (SmoothOfRelativeDimension.smooth 0 _),
    smoothSchemeStack_hasDimensionAt (d := 0) _ h₀⟩

namespace EquivariantFixedComponentData

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The structure morphism of the component, as a morphism over the field. -/
@[no_expose] def fixedStructureMap : StackOver.Hom D.fixedStack (Base k) :=
  StackOver.Hom.mk' D.fixedStack.toBase (fun _ _ => rfl)

/-- The square formed by the inclusion of the component and the identity of the base. -/
@[no_expose] def fixedSquare : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := D.fixedStack.X.toSchPseudofunctor)
      (G := (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor))
    (Pseudofunctor.StrongTrans.vcomp D.fixedInclusion.left D.space.toStackOver.toBase)
    (Pseudofunctor.StrongTrans.vcomp D.fixedStructureMap.left
      (Pseudofunctor.StrongTrans.id (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor)) :=
  eqToIso (by exact Over.w D.fixedInclusion) ≪≫
    (ρ_ (show D.fixedStack.X.toSchPseudofunctor ⟶ (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor
      from D.fixedStructureMap.left)).symm




end EquivariantFixedComponentData

end HodgeAtoms
