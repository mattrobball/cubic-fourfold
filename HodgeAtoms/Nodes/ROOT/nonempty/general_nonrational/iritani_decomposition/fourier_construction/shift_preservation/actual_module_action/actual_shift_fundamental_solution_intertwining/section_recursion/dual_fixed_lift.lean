module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_epi
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value.zero.nonsep.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_invariance
import TauCeti.AlgebraicGeometry.Morphisms.Separated
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory.Limits
/-- A fixed family whose reduction lies in a component with moving conormal
factors through that component, even over a nonreduced base. -/
theorem seidelDualFixedLift (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left] (A : Y.over ⟶ Y.over)
    (ca : i.left ≫ A.left = 𝟙 _ ≫ i.left) (cb : i.left ≫ 𝟙 _ = 𝟙 _ ≫ i.left)
    (hd : Epi (conormalSquareMap ca - conormalSquareMap cb))
    {Z Z₀ : Scheme.{0}} (red : Z₀ ⟶ Z) [Surjective red] (y : Z ⟶ Y.scheme)
    (hy : y ≫ A.left = y) (l : Z₀ ⟶ F.scheme) (hl : red ≫ y = l ≫ i.left) :
    ∃ u : Z ⟶ F.scheme, u ≫ i.left = y := by
  let a := A.left
  let j := equalizer.ι a (𝟙 Y.scheme)
  have hj : IsClosedImmersion j := isClosedImmersion_equalizer_ι Y.structureMap
    (by exact (Over.w A).trans (Category.id_comp _).symm)
  let k := equalizer.lift i.left (show i.left ≫ a = i.left ≫ 𝟙 Y.scheme from ca.trans cb.symm)
  have hk : k ≫ j = i.left := equalizer.lift_ι _ _
  have hkj : IsClosedImmersion (k ≫ j) := hk.symm ▸ ‹IsClosedImmersion i.left›
  have hkc : IsClosedImmersion k := IsClosedImmersion.of_comp_isClosedImmersion k j
  have hn : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.structureMap
  have hnY : IsLocallyNoetherian Y.over.left := hn
  have hq : IsLocallyNoetherian (equalizer a (𝟙 Y.scheme)) := LocallyOfFiniteType.isLocallyNoetherian j
  have hko : IsOpenImmersion k := bigJFixed_conormal_open k
    (bigJFixed_conormal_vanish (hk.trans (Category.id_comp _).symm) ca cb
      (equalizer.condition a (𝟙 Y.scheme)) hd)
  let b := equalizer.lift y (show y ≫ a = y ≫ 𝟙 Y.scheme from hy.trans (Category.comp_id y).symm)
  have hb : b ≫ j = y := equalizer.lift_ι _ _
  have he : red ≫ b = l ≫ k := by rw [← cancel_mono j, Category.assoc, hb, hl, Category.assoc, hk]
  have hbk : Set.range b ⊆ Set.range k := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := red.surjective z
    exact ⟨l x, congrArg (fun f : Z₀ ⟶ _ => f x) he.symm⟩
  refine ⟨IsOpenImmersion.lift k b hbk, ?_⟩
  rw [← hk, ← Category.assoc, IsOpenImmersion.lift_fac, hb]

end HodgeAtoms
