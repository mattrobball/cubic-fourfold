module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.pullback_shift_single
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- On an arbitrary DM test stack, derived restriction of the node
cotangent complex is ordinary restriction of its minus-first homology,
placed in degree minus one. -/
theorem bigJFixed_smoothing_pull {C M : StackOver S} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π)
    (E : RelativeDmCotangentPresentation (A.inc.left.vcomp A.family.left))
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (z : StackInGroupoids.Hom Q A.nodes.X) :
    let K := E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack
    let L := (DerivedCategory.homologyFunctor _ (-1)).obj K
    Nonempty ((dmStackDerivedPullback z A.nodesDM.1 hQ).obj K ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        ((dmModulePullback z A.nodesDM.1 hQ).obj L))⟦(1 : ℤ)⟧) := by
  intro K L
  have h := bigJFixed_smoothing_degree A E
  have : K.IsGE (-1) := h.1
  have : K.IsLE (-1) := h.2
  let D := DifferentialStackModules A.nodes.X
  let H := DerivedCategory.homologyFunctor D (-1)
  let J := DerivedCategory.singleFunctor D (-1)
  obtain ⟨N,⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K (-1)
  let a : L ≅ N := H.mapIso e ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso D (-1)).app N
  let b := (dmStackDerivedPullback z A.nodesDM.1 hQ).mapIso (e ≪≫ J.mapIso a.symm)
  let c := (dmStackDerivedPullback_single_iso z A.nodesDM.1 hQ L
    (bigJFixed_smoothing_sheaf A E) (-1)).some
  let d := ((DerivedCategory.singleFunctors (DifferentialStackModules Q)).shiftIso
    1 (-1) 0 (by decide)).app (dmModulePullbackObj A.nodesDM.1 hQ z L)
  rw [dmModulePullback_def]
  exact ⟨b ≪≫ c ≪≫ d.symm⟩

end HodgeAtoms.Stack
