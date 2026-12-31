module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_family_over_test

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_total
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_normalize
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_present
import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection.api
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Scheme.Modules
open scoped Bicategory Pseudofunctor.StrongTrans MonObj MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- For the evaluation map of a stable-map quotient stack to the scheme
quotient stack, the comparison of total presentations exists, with the
base of each comparison component an equality map in base-base form. -/
theorem contactFrame_prefix_e
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint X.over)) :
    let lifted : ModObj (T).X X.over := Mod.scalarRestriction contactTorusTransport.hom.hom X.over
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack X T hT (n+1) β (𝟙 T)
    let Z := schemeActionEquivariantChowStack T X.over (𝟙 T)
    let evQ := stackActionQuotientMap T X₀.stack Z.stack X₀.action Z.action
      (stableMapChowEvaluation X T hT (n+1) β (𝟙 T) (Fin.last n))
    let H := stackActionQuotientSlicePresentation T X₀.stack X₀.action
    let W := sliceExtensionTotalComparison H.1 ⋙ H.2.val.functor
    let HZ := stackActionQuotientSlicePresentation T Z.stack Z.action
    let WZ := sliceExtensionTotalComparison HZ.1 ⋙ HZ.2.val.functor
    let F := Pseudofunctor.CoGrothendieck.map evQ.left
    let α := stableMapChowEvaluation X T hT (n+1) β (𝟙 T) (Fin.last n)
    ∃ e : F ⋙ WZ ≅ W ⋙ stackActionQuotientTotalMap T α,
      ∀ w, ∃ h, (e.hom.app w).base.base = eqToHom h := by
  intro lifted hT X₀ Z evQ H W HZ WZ F α
  obtain ⟨e, he⟩ := exists_quotientMap_comparison T X₀.stack Z.stack X₀.action Z.action α
  have he' : ∀ w, ∃ h, (e.hom.app w).base.base = eqToHom h := by
    intro w
    obtain ⟨h, hh⟩ := he w
    refine ⟨h, ?_⟩
    rw [stackActionQuotientProjection_map_base,
      Pseudofunctor.CoGrothendieck.forget_map] at hh
    exact hh
  exact ⟨e, he'⟩

end HodgeAtoms
