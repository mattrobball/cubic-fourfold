module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.cotangentMap_isIso_of_inverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence_public.ringedToposTotalLeftPullback_coherence

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_post.api
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

universe w


/-- Composition of cotangent maps when the second site morphism is the identity. -/
theorem ringedToposCotangentMap_postcomp
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {A R : Sheaf J CommRingCat.{w}} {A' A'' S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (s : A ⟶ R) (s' : A' ⟶ S) (s'' : A'' ⟶ S)
    (p : RingedToposMorphism R S)
    (a : (ringedInverseImage p.geometric).obj A ⟶ A') (k : A' ⟶ A'')
    (c : (ringedInverseImage p.geometric).obj A ⟶ A'')
    (ha : (ringedInverseImage p.geometric).map s ≫ p.structureMap = a ≫ s')
    (hk : k ≫ s'' = s')
    (hc : (ringedInverseImage p.geometric).map s ≫ p.structureMap = c ≫ s'')
    (e : a ≫ k = c) :
    ringedToposCotangentMap s s' p a ha ≫ cotangentIdentityChange s' s'' k hk =
      ringedToposCotangentMap s s'' p c hc := by
  subst c
  let g := RingedToposMorphism.id S
  let i := RingedToposMorphism.inverseImageIdentityComparison K
  let d : (ringedInverseImage g.geometric).obj A' ⟶ A'' := i.hom.app A' ≫ k
  have hd : (ringedInverseImage g.geometric).map s' ≫ g.structureMap = d ≫ s'' := by
    change (ringedInverseImage (GeometricMorphism.id K)).map s' ≫ i.hom.app S =
      (i.hom.app A' ≫ k) ≫ s''
    rw [Category.assoc, hk]
    exact i.hom.naturality s'
  have hI := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := S) (S := S) g
  letI := hI.choose
  letI := hI.choose_spec
  have eq := (towerIdentityChange_realization s' s'' k hk hd).trans
    (towerIdentityTransfer s' s'' d hd)
  refine (congrArg (fun m => ringedToposCotangentMap s s' p a ha ≫ m) eq).trans ?_
  exact towerTransfer_postcompose s p s' s'' a (a ≫ k) ha hc _
    (towerIdentitySimplicial s p s' s'' a k ha hc hd)

end HodgeAtoms.Stack
