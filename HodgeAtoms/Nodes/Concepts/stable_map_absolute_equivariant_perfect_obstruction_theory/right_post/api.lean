module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.cotangentMap_isIso_of_inverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence_public.ringedToposTotalLeftPullback_coherence

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_post
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

universe w


/-- Identity-site changes of base compose as the underlying ring maps do. -/
theorem cotangentIdentityChange_comp
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {A B D R : Sheaf J CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    (s : A ⟶ R) (t : B ⟶ R) (u : D ⟶ R) (a : A ⟶ B) (b : B ⟶ D) (c : A ⟶ D)
    (ha : a ≫ t = s) (hb : b ≫ u = t) (hc : c ≫ u = s) (e : a ≫ b = c) :
    cotangentIdentityChange s t a ha ≫ cotangentIdentityChange t u b hb =
      cotangentIdentityChange s u c hc := by
  let g := RingedToposMorphism.id R
  let i := RingedToposMorphism.inverseImageIdentityComparison J
  let j : (ringedInverseImage g.geometric).obj A ⟶ A := i.hom.app A
  have ht : (ringedInverseImage g.geometric).map s ≫ g.structureMap = (j ≫ a) ≫ t := by
    rw [Category.assoc, ha]
    exact i.hom.naturality s
  have hu : (ringedInverseImage g.geometric).map s ≫ g.structureMap = (j ≫ c) ≫ u := by
    rw [Category.assoc, hc]
    exact i.hom.naturality s
  have law := ringedToposCotangentMap_postcomp s t u g (j ≫ a) b (j ≫ c) ht hb hu
    ((Category.assoc j a b).trans (congrArg (fun k => j ≫ k) e))
  have hI := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := R) g
  letI := hI.choose
  letI := hI.choose_spec
  let m := (totalPullbackIdentityComparison.{w} R).inv.app
    (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} s))
  exact (Category.assoc m (ringedToposCotangentMap s t g (j ≫ a) ht)
    (cotangentIdentityChange t u b hb)).trans (congrArg (fun k => m ≫ k) law)

end HodgeAtoms.Stack
