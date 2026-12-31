module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- A sheaf of modules on a site with local frames of constant finite size is finite locally
free. -/
theorem isFiniteLocallyFree_of_localFrames {C : Type (u + 1)} [Category.{u + 1} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u + 1}}
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u + 1}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {A : SheafOfModules.{u + 1} R} (r : ℕ) (q : A.LocalGeneratorsData.{u + 1})
    (hq : q.IsLocallyFreeData) (hr : ∀ i, Nonempty ((q.generators i).I ≃ Fin r)) :
    SheafOfModules.isFiniteLocallyFree R A := by
  have hfin : ∀ i, Finite (q.generators i).I := fun i => Finite.of_equiv _ (hr i).some.symm
  have hgen : ∀ i, (q.generators i).IsFiniteType := fun i => { finite := hfin i }
  have : q.IsFiniteType := { isFiniteType := hgen }
  exact ⟨q.isLocallyFree, q.isFinitePresentation⟩

/-- A sheaf of modules of constant rank on a stack is finite locally free. -/
theorem isFiniteLocallyFree_of_etaleModuleHasRank {X : StackInGroupoids.{u}}
    (A : DifferentialStackModules X) (r : ℕ)
    (h : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison X).inv).obj A) r) :
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) A := by
  obtain ⟨q₀, hq₀, hr₀⟩ := h.exists_frames
  obtain ⟨q, hq, hr⟩ := rankData_of_restrictScalars_cancel (structureSheafComparison X) A r q₀ hq₀
    hr₀
  exact isFiniteLocallyFree_of_localFrames r q hq hr

end HodgeAtoms
