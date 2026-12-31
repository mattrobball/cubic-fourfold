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

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.spanning
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.filtered_stage
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.sheaf_tensor_free
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Criterion

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
/-- Let A be a filtered union of left duals of modules satisfying Q on a finite type complex Deligne–Mumford stack. If tensoring the inclusions with Z preserves injectivity then every global section of A tensor Z is induced by a morphism B to Z and a global section of A tensor B for some B satisfying Q. -/
theorem factorThroughDualStage    {X : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsDeligneMumford X.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (Q : DifferentialStackModules X.X → Prop)
    {I : Type 1} [SmallCategory I] [IsFiltered I]
    {D : I ⥤ DifferentialStackModules X.X} {c : Cocone D}
    (hc : IsColimit c) (hd : ∀ i, ∃ B, Q B ∧ Nonempty (ExactPairing (D.obj i) B))
    (Z : DifferentialStackModules X.X) (hm : ∀ i, Mono (c.ι.app i ▷ Z))
    (x : 𝟙_ (DifferentialStackModules X.X) ⟶ c.pt ⊗ Z) :
    ∃ B, Q B ∧ ∃ (u : B ⟶ Z) (t : 𝟙_ (DifferentialStackModules X.X) ⟶ c.pt ⊗ B),
      t ≫ c.pt ◁ u = x := by
  have := etaleSite_hasBinaryProducts _ hX
  have := etaleSite_hasPullbacks X.X.toSchPseudofunctor
  let L := 𝟙_ (DifferentialStackModules X.X)
  have : L.IsFiniteType :=
    SheafOfModules.isFiniteType_unit (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
  have : PreservesColimitsOfShape I (tensorRight Z) := by
    let b : tensorLeft Z ≅ tensorRight Z :=
      NatIso.ofComponents (fun W => BraidedCategory.braiding Z W)
        (fun {U V} f => BraidedCategory.braiding_naturality_right Z f)
    exact preservesColimitsOfShape_of_natIso b
  obtain ⟨i, y, hy⟩ := filteredStageOfFiniteType hX hft (B := L)
    (isColimitOfPreserves (tensorRight Z) hc) hm x
  obtain ⟨B,hB,⟨pair⟩⟩ := hd i
  let V := D.obj i
  let v : L ⟶ V ⊗ Z := y
  let g := (tensorLeftHomEquiv L V B Z).symm v
  let u := (ρ_ B).inv ≫ g
  let t := tensorLeftHomEquiv L V B B (ρ_ B).hom
  refine ⟨B,hB,u,t ≫ c.ι.app i ▷ B,?_⟩
  have hv : t ≫ V ◁ u = v := by
    unfold t u
    rw [← tensorLeftHomEquiv_naturality, Iso.hom_inv_id_assoc]
    exact Equiv.apply_symm_apply _ _
  calc
    _ = t ≫ (c.ι.app i ▷ B ≫ c.pt ◁ u) := Category.assoc _ _ _
    _ = t ≫ (V ◁ u ≫ c.ι.app i ▷ Z) := congrArg (t ≫ ·)
      (MonoidalCategory.whisker_exchange (c.ι.app i) u).symm
    _ = (t ≫ V ◁ u) ≫ c.ι.app i ▷ Z := (Category.assoc _ _ _).symm
    _ = v ≫ c.ι.app i ▷ Z := congrArg (· ≫ c.ι.app i ▷ Z) hv
    _ = x := hy

end HodgeAtoms
