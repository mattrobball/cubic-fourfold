module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_counit_app_isIso_of_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.OverTerminal
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.Quasicoherence
import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorFree
import StacksFrontier.AlgebraicGeometry.Spaces.InverseImageLocalPresentations
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category

/-!
# Presented sheaves of modules and their sections over a terminal object

Let `R` be a sheaf of rings on a site with a terminal object `T`. If every module over `R(T)` is
the module of sections over `T` of its associated sheaf, then maps out of a presented sheaf of
modules are the same as linear maps on sections over `T`.
-/

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe v

variable {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}

section Terminal

variable (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
  [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [IsIso (associatedSheafAdjunction R hT).unit]

include hT

/-- Maps out of a presented sheaf of modules are the linear maps on sections over the terminal
object, when associated sheaves have the expected sections there. -/
private theorem sections_bijective_of_unit_isIso {P : SheafOfModules.{v} R}
    (hP : Nonempty P.Presentation) (K : SheafOfModules.{v} R) :
    Function.Bijective (fun t : P ⟶ K => (SheafOfModules.evaluation R (op T)).map t) := by
  let adj := associatedSheafAdjunction R hT
  have hc : IsIso (adj.counit.app P) :=
    associatedSheafAdjunction_counit_app_isIso_of_presentation R hT hP
  refine ⟨fun t t' h => ?_, fun s => ?_⟩
  · have h' : (SheafOfModules.evaluation R (op T)).map t =
        (SheafOfModules.evaluation R (op T)).map t' := h
    refine (cancel_epi (adj.counit.app P)).mp ?_
    exact (adj.counit_naturality t).symm.trans ((congrArg (fun x =>
      (associatedSheafFunctor R hT).map x ≫ adj.counit.app K) h').trans (adj.counit_naturality t'))
  · refine ⟨inv (adj.counit.app P) ≫ (associatedSheafFunctor R hT).map s ≫ adj.counit.app K, ?_⟩
    have h1 : adj.unit.app ((SheafOfModules.evaluation R (op T)).obj P) =
        inv ((SheafOfModules.evaluation R (op T)).map (adj.counit.app P)) :=
      IsIso.eq_inv_of_inv_hom_id (adj.right_triangle_components P)
    change (SheafOfModules.evaluation R (op T)).map _ = s
    rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, ← h1]
    have h2 := adj.unit_naturality s
    rw [reassoc_of% h2]
    exact (congrArg (s ≫ ·) (adj.right_triangle_components K)).trans (Category.comp_id s)

/-- Every module over the sections of the ring sheaf at the terminal object is the module of
sections of a sheaf. -/
private theorem exists_sections_iso_of_unit_isIso (Q : ModuleCat.{v} (R.obj.obj (op T))) :
    ∃ K : SheafOfModules.{v} R,
      Nonempty ((SheafOfModules.evaluation R (op T)).obj K ≅ Q) :=
  ⟨(associatedSheafFunctor R hT).obj Q, ⟨(asIso ((associatedSheafAdjunction R hT).unit.app Q)).symm⟩⟩

end Terminal

section Transfer

variable {R S : Sheaf J RingCat.{v}} (i : S ≅ R) {T : C} (hT : IsTerminal T)
  [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasSheafify (J.over T) AddCommGrpCat.{v}]
  [(J.over T).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [IsIso (associatedSheafAdjunction (S.over T) Over.mkIdTerminal).unit]

include i hT

/-- Maps out of a presented sheaf of modules are the linear maps on sections over the terminal
object `T`, when associated sheaves on the slice over `T`, for an isomorphic sheaf of rings, have
the expected sections over `T`. -/
@[blueprint "presented_sheaf_maps_are_section_maps"]
theorem presentedSheaf_sections_bijective {P : SheafOfModules.{v} R}
    (hP : Nonempty P.Presentation) (K : SheafOfModules.{v} R) :
    Function.Bijective (fun t : P ⟶ K => (SheafOfModules.evaluation R (op T)).map t) := by
  let E := sheafRestrictEquiv i
  let F := SheafOfModules.overFunctor.{v} S T
  have hF : F.IsEquivalence := Stacks.SheafOfModules.isEquivalence_overFunctor S hT
  have hP' : Nonempty (F.obj (E.functor.obj P)).Presentation := by
    obtain ⟨p⟩ := hP
    have := Stacks.SheafOfModules.overFunctor_preservesColimits.{v, v, v, 0} S T
    exact ⟨(Stacks.SheafOfModules.presentationRestrictScalars i p).map F
      (Stacks.Root.SheafOfModules.overFunctorUnitIso S T).symm⟩
  have hb := sections_bijective_of_unit_isIso (S.over T) Over.mkIdTerminal hP'
    (F.obj (E.functor.obj K))
  refine ⟨fun t t' h => ?_, fun s => ?_⟩
  · refine E.functor.map_injective (F.map_injective (hb.1 ?_))
    ext m
    exact ConcreteCategory.congr_hom h m
  · obtain ⟨t', ht'⟩ := hb.2 ((ModuleCat.restrictScalars (i.hom.hom.app (op T)).hom).map s)
    obtain ⟨t₁, rfl⟩ := F.map_surjective t'
    obtain ⟨t, rfl⟩ := E.functor.map_surjective t₁
    refine ⟨t, ?_⟩
    ext m
    exact ConcreteCategory.congr_hom ht' m

/-- Every module over the sections of the ring sheaf over the terminal object `T` is the module
of sections over `T` of a sheaf of modules. -/
@[blueprint "sheaf_with_given_terminal_sections"]
theorem exists_sheaf_with_terminal_sections (Q : ModuleCat.{v} (R.obj.obj (op T))) :
    ∃ K : SheafOfModules.{v} R,
      Nonempty ((SheafOfModules.evaluation R (op T)).obj K ≅ Q) := by
  let E := sheafRestrictEquiv i
  let F := SheafOfModules.overFunctor.{v} S T
  have hF : F.IsEquivalence := Stacks.SheafOfModules.isEquivalence_overFunctor S hT
  let e : S.obj.obj (op T) ≃+* R.obj.obj (op T) :=
    (((sheafToPresheaf J RingCat.{v}).mapIso i).app (op T)).ringCatIsoToRingEquiv
  let ρ := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  obtain ⟨K', ⟨j⟩⟩ := exists_sections_iso_of_unit_isIso (S.over T) Over.mkIdTerminal
    (ρ.functor.obj Q)
  let K := E.inverse.obj (F.objPreimage K')
  let k : F.obj (E.functor.obj K) ≅ K' :=
    F.mapIso (E.counitIso.app _) ≪≫ F.objObjPreimageIso K'
  exact ⟨K, ⟨ρ.functor.preimageIso
    ((SheafOfModules.evaluation (S.over T) (op (Over.mk (𝟙 T)))).mapIso k ≪≫ j)⟩⟩

end Transfer

end HodgeAtoms.Stack
