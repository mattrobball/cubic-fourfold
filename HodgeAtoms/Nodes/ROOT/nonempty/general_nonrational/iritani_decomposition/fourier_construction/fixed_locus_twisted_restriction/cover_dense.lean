module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A representable smooth surjection with DM source gives covering
objects in the big flat site of the target. -/
theorem bigJFixed_cover_dense {S : Scheme.{u}} {A : StackOver S} {B : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom B A.X) (hB : IsDeligneMumford B)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) j)
    (hu : IsRepresentableWith (HoldsViaSome @Surjective) j) :
    (inducedFunctor (Pseudofunctor.CoGrothendieck.map j).obj).IsCoverDense
      ((Pseudofunctor.CoGrothendieck.forget A.X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology) := by
  obtain ⟨U, p, hp, hp'⟩ := hB.exists_etale_atlas
  let D : SmoothAtlas A.X.toSchPseudofunctor := ⟨U, p.vcomp j,
    compositionRepresentableEtaleSmooth p j hp hs, compositionRepresentableSurjective p j hp hp' hu⟩
  apply Functor.isCoverDense_of_generate_singleton_functor_π_mem
  intro y
  obtain ⟨E, e, s, w, he, he'⟩ := StacksBridge.atlasLift_exists (𝒳 := A) D y.fiber
  let x : B.toSchPseudofunctor.CoGrothendieck :=
    ⟨E, (p.app ⟨op E⟩).toFunctor.obj ⟨⟨s⟩⟩⟩
  let a : (Pseudofunctor.CoGrothendieck.map j).obj x ⟶ y := ⟨e, w.hom⟩
  refine ⟨x, a, Precoverage.generate_mem_toGrothendieck ?_⟩
  rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
    Presieve.map_singleton]
  exact Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage e)

end HodgeAtoms
