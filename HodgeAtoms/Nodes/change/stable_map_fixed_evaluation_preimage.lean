module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.«def».stack_layer.slice_stack_map_to_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.bicategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
set_option quotPrecheck false in
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))

variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S))
  (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
  (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
  {r : ℕ} (ρ : GTor(r) ⟶ T)

local notation "X" => stableMapEquivariantChowStack Y T hT n β ρ

/-- The slice restriction of the marked stable-map evaluation, after forgetting
the equivariant labels, is the actual evaluation of every family. -/
theorem stableMapMarkedEvaluationSlice_existsUnique (j : Fin n) :
    ∃! e : (X).stack.val ⟶ Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over),
      ∀ (U : Over S) (x : (X).stack.val.obj ⟨op U⟩),
        (((e.app ⟨op U⟩).toFunctor.obj x).down.as : U ⟶ Y.over) =
          degreeEvaluationOver Y n β U j x := by
  refine ⟨stableMapSliceMarkedEvaluation Y n β j, stableMapSliceMarkedEvaluation_obj Y n β j,
    fun e he => strongTrans_ofPresheaf_ext.{1} _ _ fun a x => ?_⟩
  exact (he a.as.unop x).trans (stableMapSliceMarkedEvaluation_obj Y n β j a.as.unop x).symm

/-- Extend the actual marking evaluations to stacks over the base with
represented target. -/
@[blueprint "stable_map_marked_evaluation_over"]
def stableMapMarkedEvaluationOver (j : Fin n) :
    StackOver.Hom (X).toStackOver (Rep(Y.over)) :=
  let e : (X).stack.val ⟶ Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over) :=
    stableMapSliceMarkedEvaluation Y n β j
  (sliceStackMapToScheme e).val

/-- Presentations of the reparametrized fixed stack for the stable-map action restricted along
the given homomorphism from a split torus. -/
abbrev StableMapFixedPresentation :=
  let h : IsSplitTorusOver (GTor(r)) :=
    ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  letI := (torusReparametrizations_isFiltered h).1
  ReparametrizedHomotopyFixedData (X).stack (X).action

/-- The fixed end in one represented homological degree. Pull back the marked
evaluation on the reparametrized fixed stable-map stack along the inclusion of
the fixed target component. Retain both evaluation into the fixed target and
the map forgetting the fixing into the original stable-map stack. -/
@[blueprint "stable_map_fixed_evaluation_preimage"]
def stableMapFixedEvaluationPreimage (j : Fin n) (F : Over S)
    (i : StackOver.Hom (Rep(F)) (Rep(Y.over)))
    (presentation : StableMapFixedPresentation Y T hT n β ρ) :
    Σ L : StackOver S, StackOver.Hom L (X).toStackOver × StackOver.Hom L (Rep(F)) := by
  let h : IsSplitTorusOver (GTor(r)) :=
    ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  letI := (torusReparametrizations_isFiltered h).1
  let R : ReparametrizedHomotopyFixedData (X).stack (X).action := presentation
  let e := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ R.toOriginalOver
    (stableMapMarkedEvaluationOver Y T hT n β ρ j)
  exact ⟨StackOver.twoFibreProduct e i,
    @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
      (StackOver.twoFibreProductFst e i) R.toOriginalOver, StackOver.twoFibreProductSnd e i⟩

end HodgeAtoms
