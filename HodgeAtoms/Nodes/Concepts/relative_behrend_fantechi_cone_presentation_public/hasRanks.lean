module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.globalTwoTermPresentation.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

universe u

/-- Locally free generators data of constant rank for a module restricted along the
inverse of a ring isomorphism transport back to the module itself, along the cancel
isomorphism for restriction of scalars. -/
theorem rankData_of_restrictScalars_cancel {C : Type (u + 1)} [Category.{u + 1} C]
    {J : GrothendieckTopology C} {R₁ R₂ : Sheaf J RingCat.{u + 1}}
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u + 1}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (e : R₁ ≅ R₂) (A₀ : SheafOfModules.{u + 1} R₁) (r : ℕ)
    (q : ((SheafOfModules.restrictScalars e.inv).obj A₀).LocalGeneratorsData.{u + 1})
    (hq : q.IsLocallyFreeData)
    (hrk : ∀ i, Nonempty ((q.generators i).I ≃ Fin r)) :
    ∃ q' : A₀.LocalGeneratorsData.{u + 1}, q'.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q'.generators i).I ≃ Fin r) := by
  obtain ⟨q₁', hq₁'lf, hq₁'rk⟩ := transport_rank_scalars e _ r q hq hrk
  obtain ⟨e₁, -⟩ := sheafOfModules_restrictScalars_cancel_iso e A₀
  refine ⟨q₁'.ofIso e₁, ⟨fun i => ?_⟩, fun i => hq₁'rk i⟩
  show IsIso (((q₁'.generators i).ofEpi
    ((SheafOfModules.overFunctor R₁ (q₁'.X i)).mapIso e₁).hom).π)
  rw [SheafOfModules.GeneratingSections.ofEpi_π]
  exact IsIso.comp_isIso' (hq₁'lf.isIso i) inferInstance

/-- The constant-rank locally free generators data of the two terms of the resolution
of a relative perfect obstruction theory, for the global two-term presentation given
by the resolution itself. -/
theorem hasRanks_rankData {X B : StackOver S} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (h : E.ConeHypotheses hX hB p r₁ r₀) :
    (∃ q : (globalTwoTermPresentationOfResolution hX hB p E).neg.LocalGeneratorsData.{1},
      q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin r₁)) ∧
    (∃ q : (globalTwoTermPresentationOfResolution hX hB p E).zero.LocalGeneratorsData.{1},
      q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin r₀)) := by
  obtain ⟨q₁, hq₁lf, hq₁rk⟩ := h.ranks.1.exists_frames
  obtain ⟨q₀, hq₀lf, hq₀rk⟩ := h.ranks.2.exists_frames
  have key₁ : ∃ q : (E.resolution.X (-1)).LocalGeneratorsData.{1},
      q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin r₁) :=
    rankData_of_restrictScalars_cancel (structureSheafComparison X.toOver.left)
      (E.resolution.X (-1)) r₁ q₁ hq₁lf hq₁rk
  have key₀ : ∃ q : (E.resolution.X 0).LocalGeneratorsData.{1},
      q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin r₀) :=
    rankData_of_restrictScalars_cancel (structureSheafComparison X.toOver.left)
      (E.resolution.X 0) r₀ q₀ hq₀lf hq₀rk
  rw [globalTwoTermPresentationOfResolution_neg_eq,
    globalTwoTermPresentationOfResolution_zero_eq]
  exact ⟨key₁, key₀⟩

end HodgeAtoms.Stack
