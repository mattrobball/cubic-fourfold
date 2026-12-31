module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.bundlePullbackMap
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.ProjectionTwoArrow

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The total space of a pulled-back bundle maps to the total space of the bundle: the map lies
over the given morphism, carries the universal section to the universal section, and makes a
2-Cartesian square with the two projections. The universal sections are the ones chosen in the two
total space packages, so the map is unique. -/
theorem exists_bundleTotalMap_of_pullback
    {X X' : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (g : StackInGroupoids.Hom X' X) {r : ℕ} (M : StackFiniteLocallyFreeModule X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r M)
    (W : AlgebraicVectorBundleTotalSpaceZeroSection X' hX' r
      (stackFiniteLocallyFree_pullback g M)) :
    ∃ gV : StackInGroupoids.Hom W.total V.total,
      gV.vcomp V.proj = W.proj.vcomp g ∧
      IsTwoCartesian gV W.proj V.proj g ∧
      ∀ y : W.total.toSchPseudofunctor.CoGrothendieck,
        HEq (V.universal.1 (Opposite.op ((Pseudofunctor.CoGrothendieck.map gV).obj y)))
          (W.universal.1 (Opposite.op y)) := by
  obtain ⟨u, hcart, hcomp, hsec⟩ :=
    exists_bundleTotal_map_universal hX hX' M (stackFiniteLocallyFree_pullback g M)
      V W g (Iso.refl _)
  refine ⟨u, hcomp, hcart, fun y => ?_⟩
  obtain ⟨h, hh⟩ := hsec y
  simp only [Iso.refl_hom, NatTrans.id_app] at hh
  let F := M.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let z : F.obj (Opposite.op ((Pseudofunctor.CoGrothendieck.map g).obj
      ((Pseudofunctor.CoGrothendieck.map W.proj).obj y))) := W.universal.1 (Opposite.op y)
  have hh' : V.universal.1 (Opposite.op ((Pseudofunctor.CoGrothendieck.map u).obj y)) =
      F.map (eqToHom h).op z := hh
  change HEq (V.universal.1 (Opposite.op ((Pseudofunctor.CoGrothendieck.map u).obj y))) z
  rw [hh']
  exact Stacks.AlgebraicGeometry.Stack.map_eqToHom_heq h z

end HodgeAtoms.Stack
