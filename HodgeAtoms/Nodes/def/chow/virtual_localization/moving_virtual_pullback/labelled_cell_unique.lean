module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.trivial_action_eval_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.split_torus_comm
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_bundle
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.equivariantInclusion
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_id_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme_total
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.helpers
public import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open CategoryTheory.Limits
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The vertical endomorphism of an object of the quotient slice presentation induced by an
automorphism of its torsor. -/
abbrev verticalBase (B : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (β : QuotientStackHom B.fiber B.fiber) : B ⟶ B :=
  { base := 𝟙 B.base
    fiber := β ≫ (QuotientStack.pullbackIdIso B.base).inv.app B.fiber }

/-- `verticalBase` written at the explicit object `⟨U, q⟩`. -/
abbrev verticalBaseAt {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (β : q ⟶ q) :
    (⟨U, q⟩ : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) ⟶
      (⟨U, q⟩ : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) :=
  verticalBase G ⟨U, q⟩ β

/-- `verticalBaseAt` is the action of the inclusion functor `ι` of the CoGrothendieck
construction, and therefore preserves composition. -/
theorem verticalBaseAt_comp {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (β₁ β₂ : q ⟶ q) :
    verticalBaseAt G q β₁ ≫ verticalBaseAt G q β₂ =
      verticalBaseAt G q (β₁ ≫ β₂) := by
  have e1 : verticalBaseAt G q β₁ =
      (Pseudofunctor.CoGrothendieck.ι (quotientSlice G.X (Over.mk (𝟙 S))) U).map β₁ := rfl
  have e2 : verticalBaseAt G q β₂ =
      (Pseudofunctor.CoGrothendieck.ι (quotientSlice G.X (Over.mk (𝟙 S))) U).map β₂ := rfl
  have e3 : verticalBaseAt G q (β₁ ≫ β₂) =
      (Pseudofunctor.CoGrothendieck.ι (quotientSlice G.X (Over.mk (𝟙 S))) U).map (β₁ ≫ β₂) := rfl
  rw [e1, e2, e3]
  exact ((Pseudofunctor.CoGrothendieck.ι (quotientSlice G.X (Over.mk (𝟙 S))) U).map_comp β₁ β₂).symm

/-- On a vertical base morphism, the total space of the torsor is acted on by the underlying
torsor automorphism. -/
theorem torsorTotalSpace_verticalBase
    (B : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (β : QuotientStackHom B.fiber B.fiber) :
    (torsorTotalSpace G).map (verticalBase G B β) =
      ({ hom := β.u, isModHom := β.equivariant } :
        (torsorTotalSpace G).obj B ⟶ (torsorTotalSpace G).obj B) := by
  apply Mod.Hom.ext
  rw [torsorTotalSpace_map_hom]
  change (β ≫ (QuotientStack.pullbackIdIso B.base).inv.app B.fiber).u ≫
    pullback.fst B.fiber.π (𝟙 B.base) = β.u
  have hinv : (QuotientStack.pullbackIdIso B.base).inv.app B.fiber =
      Groupoid.inv (QuotientStack.pullbackIdHom B.fiber) := rfl
  rw [hinv]
  change β.u ≫ (CategoryTheory.Groupoid.inv (QuotientStack.pullbackIdHom B.fiber)).u ≫
    (QuotientStack.pullbackIdHom B.fiber).u = β.u
  change β.u ≫ CategoryTheory.inv (QuotientStack.pullbackIdHom B.fiber).u ≫
    (QuotientStack.pullbackIdHom B.fiber).u = β.u
  have hinvu : CategoryTheory.inv (QuotientStack.pullbackIdHom B.fiber).u ≫
      (QuotientStack.pullbackIdHom B.fiber).u = 𝟙 B.fiber.E :=
    IsIso.inv_hom_id (QuotientStack.pullbackIdHom B.fiber).u
  rw [hinvu, Category.comp_id]

/-- The total-space version of `torsorTotalSpace_verticalBase` at `⟨U, q⟩`. -/
theorem torsorTotalSpace_verticalBaseAt {U : Over S}
    (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U) (β : q ⟶ q) :
    (torsorTotalSpace G).map (verticalBaseAt G q β) =
      ({ hom := β.u, isModHom := β.equivariant } :
        (torsorTotalSpace G).obj (⟨U, q⟩ : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) ⟶
          (torsorTotalSpace G).obj (⟨U, q⟩ : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)) :=
  torsorTotalSpace_verticalBase G ⟨U, q⟩ β

end HodgeAtoms.Stack
