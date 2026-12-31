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
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.finite
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.finite_affine_chart_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.ModuleFilteredColimitSections
import StacksFrontier.Topology.Sheaves.Cohomology.LocallyConcentratedFormality
import TauCeti.CategoryTheory.Sites.Over.Basic

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.support
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.tests
import TauCeti.CategoryTheory.Sites.Sieves.Basic
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.compact
public noncomputable section

open Stacks.Sheaves.LocalGeneration TauCeti.AlgebraicGeometry.Spaces

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

open CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
/-- On a finite type complex Deligne–Mumford stack, a map from a module of finite type to a filtered colimit whose structure maps are monomorphisms factors through a stage. -/
theorem filteredStageOfFiniteType    {X : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsDeligneMumford X.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {B : DifferentialStackModules X.X} [B.IsFiniteType]
    {I : Type 1} [SmallCategory I] [IsFiltered I]
    {D : I ⥤ DifferentialStackModules X.X} {c : Cocone D}
    (hc : IsColimit c) (hm : ∀ i, Mono (c.ι.app i)) (f : B ⟶ c.pt) :
    ∃ (j : I) (g : B ⟶ D.obj j), g ≫ c.ι.app j = f := by
  classical
  let R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)
  let F := D.obj
  let p : ∐ F ⟶ c.pt := Sigma.desc c.ι.app
  have hp (i : I) : Sigma.ι F i ≫ p = c.ι.app i := Sigma.ι_desc _ _
  have : Epi p := ⟨fun {Z} u v h => hc.hom_ext fun i => by
    rw [← hp, Category.assoc, h, ← Category.assoc, hp]⟩
  let q := Limits.pullback.fst f p
  let r := Limits.pullback.snd f p
  obtain ⟨K,hK,U,hcov,h⟩ := finiteAffineLiftCover hX hft q
  choose n x hx using h
  have H (z : Σ k, Fin (n k)) := finiteSupport_of_quasiCompact_section
    (R := R) F _ (quasiCompact_affineEtaleChart hX (U z.1))
    (r.val.app (op (U z.1).object) (x z.1 z.2))
  choose s hs using H
  let t := Finset.univ.biUnion s
  obtain ⟨j,hj⟩ := Stacks.Filtered.exists_hom_of_finite (I := I) (fun i : ↥t => i.val)
  let π := cokernel.π (c.ι.app j)
  let e : ∐ F ⟶ ∐ F := ∑ i ∈ t, Sigma.π F i ≫ Sigma.ι F i
  have he : e ≫ p ≫ π = 0 := by
    unfold e
    rw [Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Category.assoc, ← Category.assoc (Sigma.ι F i), hp,
      ← c.w (hj ⟨i,hi⟩).some, Category.assoc]
    simp [π]
  have hz : f ≫ π = 0 := by
    apply Stacks.SheafOfModules.hom_ext_of_coversTop (R := R) hcov
    intro k
    apply hom_ext_of_locallySpans (R := R) _ (hx k)
    intro l
    let V := op (U k).object
    have hq : q ≫ f ≫ π = r ≫ p ≫ π := by
      rw [← Category.assoc, ← Category.assoc, show q ≫ f = r ≫ p from Limits.pullback.condition]
    have hfix : e.val.app V (r.val.app V (x k l)) = r.val.app V (x k l) :=
      hs ⟨k,l⟩ t (Finset.subset_biUnion_of_mem s (Finset.mem_univ _))
    change (q ≫ f ≫ π).val.app V (x k l) = 0
    rw [hq]
    change (p ≫ π).val.app V (r.val.app V (x k l)) = 0
    rw [← hfix]
    change (e ≫ p ≫ π).val.app V (r.val.app V (x k l)) = 0
    rw [he]
    rfl
  have := hm j
  exact ⟨j, Abelian.monoLift _ f hz, Abelian.monoLift_comp _ f hz⟩

end HodgeAtoms
