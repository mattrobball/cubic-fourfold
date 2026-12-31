module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.has_comparison
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.from_labelled.api
public import HodgeAtoms.Nodes.Concepts.is_strict_coherent_action_comparison.api
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.marked_translation.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.label.api
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_group_action
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.label_cells
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.laws.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option quotPrecheck false
local notation "J" G:max => (yonedaGrp.obj G).singleObjSection.toFunctor
local notation "F[" G "," B "]" => (J G).toPseudofunctor.comp B

variable {S : Scheme.{u}} (T : Grp (Over S)) (Y : Over S)
    (A : TargetPresheafAction Y.hom (yonedaGrp.obj T)) (n : ℕ)
    (P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (hP : ∀ (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject Y.hom U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A n U g).obj X))

local notation "Bₘ" => (restrictMarkedMapCoherentAction A n P hP).action
local notation "Jₘ" => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "Fₘ" => (Jₘ).toPseudofunctor.comp Bₘ
local notation "Lₘ" => labelledTotalInclusion Bₘ Jₘ

local notation "σₘ" => (fun (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) =>
  (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ markedMapPostcompAct A n U g)
    (fun ξ => hP U g ξ.obj ξ.property) : (Fₘ).obj ⟨op U⟩ ⥤ (Fₘ).obj ⟨op U⟩))

/-- On the unit section the strict postcomposition action has a strict-to-coherent comparison, and
with it every equivariant map from a stack with trivial action has coherent cells along every change
of groups. -/
theorem markedLabelStrictComparison
    (hG : ∀ U, IsGroupoid ((Fₘ).obj ⟨U⟩))
    (hS : (Fₘ).IsStack (Scheme.fppfTopology.over S))
    (s : StrictSliceGroupAction T Fₘ)
    (hs : ∀ U, s.fiberAction U = (restrictMarkedMapStrictSliceAction T Y A n P hP).fiberAction U) :
    ∃ θ, IsStrictCoherentActionComparison (X := ⟨Fₘ, hG, hS⟩) ⟨Bₘ, rfl⟩ s
        (sliceExtensionDmStackGroupAction hG hS s).smul θ ∧
      ∀ (G : Grp (Over S)) (ρ : G.X ⟶ T.X) (_ : IsMonHom ρ) (F : FppfSliceStack S)
        (α : (trivialCoherentAction (yonedaGrp.obj T) F.val).action ⟶ Bₘ),
        HasChangeGroupCells ρ
          (coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) F.val)
            ⟨Fₘ, hG, hS⟩ ⟨Bₘ, rfl⟩ α)
          (sliceExtensionDmStackGroupAction hG hS s)
          (coherentFixingCell T F ⟨Fₘ, hG, hS⟩ ⟨Bₘ, rfl⟩ α) θ := by
  let H (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) :=
    ((s.fiberAction_V U ▸ (s.fiberAction U).ρ g).asHom).toFunctor
  have e (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) : H U g = σₘ U g := by
    have aux (a : Action Cat.{u,u+1} ((yonedaGrp.obj T).obj (op U)))
        (ha : a = (restrictMarkedMapStrictSliceAction T Y A n P hP).fiberAction U)
        (hv : a.V = (Fₘ).obj ⟨op U⟩) :
        ((hv ▸ a.ρ g).asHom).toFunctor = σₘ U g := by
      subst a
      rfl
    exact aux _ (hs U) (s.fiberAction_V U)
  refine exists_strictComparison_cells (B := Bₘ) hG hS s
    (fun x g => markedLabelTranslation T Y A n P hP x g (H x.base g) (e x.base g)) ?_ ?_ ?_ ?_
  · intro x y f g k hg
    have p := congrArg (fun K => K.obj y.fiber) (s.act_pull f.base k)
    rw [hg] at p
    exact markedLabelTranslation_natural T Y A n P hP f hg
      (H x.base g) (e x.base g) (H y.base k) (e y.base k) p.symm
  · intro x g
    obtain ⟨f, hi, hb, hh, ht⟩ :=
      markedLabelTranslation_cancel T Y A n P hP x g (H x.base g) (e x.base g)
    exact ⟨f, hi, hb, (isStrictUnitImage_iff s x g f).mpr hh, ht⟩
  · intro x h
    exact markedLabelTranslation_one T Y A n P hP x (H x.base 1) (e x.base 1) h
  · intro x g k h
    exact markedLabelTranslation_mul T Y A n P hP x g k (H x.base g) (H x.base k)
      (H x.base (g * k)) (e x.base g) (e x.base k) (e x.base (g * k)) h

/-- On any invariant full slice of marked maps, the strict postcomposition action has a
strict-to-coherent comparison, and with it every equivariant map from a stack with trivial action has
coherent cells along every change of groups. -/
theorem restrictMarkedMap_strictCoherentComparison
    (hG : ∀ U, IsGroupoid (P.fullsubcategory.obj ⟨U⟩))
    (hS : P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)) :
    HasStrictCoherentComparison ⟨P.fullsubcategory, hG, hS⟩ (restrictMarkedMapCoherentAction A n P hP)
      (restrictMarkedMapStrictSliceAction T Y A n P hP)
      (sliceExtensionDmStackGroupAction hG hS (restrictMarkedMapStrictSliceAction T Y A n P hP)) := by
  have aux (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1})
      (B₀ : CoherentGroupPresheafAction (yonedaGrp.obj T) F) (hB : B₀.action = Bₘ)
      (s : StrictSliceGroupAction T F)
      (hs : ∀ U, s.fiberAction U = (restrictMarkedMapStrictSliceAction T Y A n P hP).fiberAction U)
      (g : ∀ U, IsGroupoid (F.obj ⟨U⟩)) (w : F.IsStack (Scheme.fppfTopology.over S)) :
      HasStrictCoherentComparison ⟨F, g, w⟩ B₀ s (sliceExtensionDmStackGroupAction g w s) := by
    obtain ⟨B₁, p⟩ := B₀
    obtain rfl : B₁ = Bₘ := hB
    subst p
    exact (hasStrictCoherentComparison_iff _ _ _ _).mpr (markedLabelStrictComparison T Y A n P hP g w s hs)
  exact aux P.fullsubcategory (restrictMarkedMapCoherentAction A n P hP) rfl
    (restrictMarkedMapStrictSliceAction T Y A n P hP) (fun _ => rfl) hG hS

end HodgeAtoms
