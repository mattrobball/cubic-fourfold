module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.sheaf_tensor_free
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open scoped ZeroObject
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

/-- For a map of Deligne–Mumford stacks, maps from the tensor unit to the
module direct image identify naturally with global sections of the module. -/
theorem sectionsOfPullbackNatural {X Y : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) :
    let F := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hY)
    ∃ e : ∀ (N : DifferentialStackModules Y),
        ((𝟙_ (DifferentialStackModules X) ⟶ F.obj N) ≃ N.sections),
      ∀ (N M : DifferentialStackModules Y) (u : N ⟶ M) t,
        SheafOfModules.sectionsMap u (e N t) = e M (t ≫ F.map u) := by
  intro F
  let P := dmModulePullback p hX hY
  let adj : P ⊣ F := dmModulePullbackAdj p hX hY
  have hP : Nonempty (P.Monoidal) := by
    dsimp only [P]
    rw [dmModulePullback_def]
    exact ⟨Sheaf.modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism p hX hY)⟩
  let _ : P.Monoidal := hP.some
  let i := Functor.Monoidal.εIso P
  refine ⟨fun N => ((adj.homEquiv _ N).symm.trans i.symm.homFromEquiv).trans
    (SheafOfModules.unitHomEquiv N), ?_⟩
  intro N M u t
  apply (SheafOfModules.unitHomEquiv M).symm.injective
  rw [← SheafOfModules.unitHomEquiv_symm_comp]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Iso.homFromEquiv_apply,
    adj.homEquiv_naturality_right_symm, Category.assoc]

/-- The canonical map from the tensor product with the direct image of the
unit to the direct image of a pullback is natural in the module. -/
theorem affineModuleProjectionNatural {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (P : C ⥤ D) (F : D ⥤ C)
    [F.LaxMonoidal] (adj : P ⊣ F) {B Z : C} (u : B ⟶ Z) :
    let A := F.obj (𝟙_ D)
    let m := fun H : C => (A ◁ adj.unit.app H) ≫
      Functor.LaxMonoidal.μ F (𝟙_ D) (P.obj H) ≫ F.map (λ_ (P.obj H)).hom
    A ◁ u ≫ m Z = m B ≫ F.map (P.map u) := by
  dsimp only
  have h : u ≫ adj.unit.app Z = adj.unit.app B ≫ F.map (P.map u) := adj.unit.naturality u
  rw [← whiskerLeft_comp_assoc, h]
  simp only [whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp, leftUnitor_naturality]

end HodgeAtoms
