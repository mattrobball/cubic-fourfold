module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)

/-- The mixed map of a coherent endomorphism fixes the structure map to the quotient scheme. -/
theorem mixedSwap_projection {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (X : FppfSliceStack SpecC) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (t : A.action ⟶ A.action) :
    let q := stackActionQuotientForget T X A
    let r := stackActionMixedQuotientMapAlong T X A a.classifying X A t
    let b := (StackOver.twoFibreProductSnd q a.classifying).left
    r.left.vcomp b = b := by
  intro q r b
  obtain ⟨e, he⟩ := stackActionMixedQuotientMapAlong_snd T X A a.classifying X A t
  apply hom_schemeStack_eq_of_iso (X := (a.mixed q).X) (S := a.pair.quotient.left)
  apply strongTransIsoSchemeStackOfObjEq
  intro U x
  exact Discrete.eq_of_hom ((e.app ⟨op U⟩).toNatTrans.app x)

/-- Reindexing on a slice after precomposition over the base is again over the base. -/
theorem mixedSwap_reindex_base {B : Scheme.{0}} {M : StackInGroupoids.{0}}
    {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (b : StackInGroupoids.Hom M (schemeStack B))
    (r : StackInGroupoids.Hom M M)
    (Φ : M.toSchPseudofunctor ⟶ sliceExtension F) (R : F ⟶ F)
    (hb : r.vcomp b = b) (hΦ : Nonempty ((Φ ≫ sliceToBase F) ≅ b)) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.toSchPseudofunctor) (G := (schemeStack B).toSchPseudofunctor))
      (((r.vcomp Φ).vcomp (sliceExtensionMap R)).vcomp (sliceToBase F)) b) := by
  obtain ⟨e⟩ := hΦ
  have e' : Φ.vcomp (sliceToBase F) = b := hom_schemeStack_eq_of_iso (X := M) (S := B) e
  refine ⟨strongTransIsoSchemeStackOfObjEq ?_⟩
  intro U x
  have eq := congrArg (fun k : StackInGroupoids.Hom M (schemeStack B) =>
    ((k.app ⟨op U⟩).toFunctor.obj x).down.as)
    ((congrArg (fun k => r.vcomp k) e').trans hb)
  exact (sliceExtensionMap_app_g R U (((r.vcomp Φ).app ⟨op U⟩).toFunctor.obj x)).trans eq

end HodgeAtoms
