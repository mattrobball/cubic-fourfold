module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.OpenImmersion

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Étaleness of a morphism of schemes is local at the source: if a family of open
immersions of schemes is jointly surjective on points and every composite with `f` is
étale, then `f` is étale. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_induced_etale_locality"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_locality
    {M Y : Scheme.{u}} (f : M ⟶ Y)
    {K : Type u} (Uk : K → Scheme.{u}) (e : ∀ k, Uk k ⟶ M)
    (he : ∀ k, IsOpenImmersion (e k))
    (hsurj : ∀ x : M.carrier, ∃ k, ∃ y : (Uk k).carrier, (e k).base y = x)
    (h : ∀ k, Etale (e k ≫ f)) :
    Etale f := by
  haveI : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have hmem : Presieve.ofArrows Uk e ∈ Scheme.zariskiPrecoverage M := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun k => he k⟩
    obtain ⟨k, y, hy⟩ := hsurj x
    exact ⟨k, y, hy⟩
  refine MorphismProperty.IsLocalAtSource.of_forall_comp hmem (fun {U} {g} hg => ?_)
  cases hg with
  | mk k => exact h k

end HodgeAtoms.Stack
