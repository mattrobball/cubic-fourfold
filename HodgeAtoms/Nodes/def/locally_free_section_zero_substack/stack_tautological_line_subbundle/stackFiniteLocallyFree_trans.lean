module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans_naturality

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section CartesianConstructor


/-- The test-point transition isomorphism `f.base^* (M.pullback y) ≅ M.pullback y'` derived from
a `StackFiniteLocallyFreeModule Z` via its carrier and slice pullback comparisons `pullbackIso`. -/
def stackFiniteLocallyFree_trans {Z : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Z)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    (FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y) ≅ M.pullback y' :=
  let isoP : ((Scheme.Modules.pullback f.base).obj (M.pullback y).obj).val ≅
      (M.pullback y').obj.val :=
    PresheafOfModules.isoMk
      (fun V => stackFiniteLocallyFree_transApp M f V.unop)
      (fun {_ _} g => stackFiniteLocallyFree_trans_naturality M f g)
  let isoS : (Scheme.Modules.pullback f.base).obj (M.pullback y).obj ≅ (M.pullback y').obj :=
    { hom := ⟨isoP.hom⟩
      inv := ⟨isoP.inv⟩
      hom_inv_id := SheafOfModules.hom_ext isoP.hom_inv_id
      inv_hom_id := SheafOfModules.hom_ext isoP.inv_hom_id }
  ObjectProperty.isoMk _
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)) ≪≫ isoS)

end CartesianConstructor

end HodgeAtoms.Stack
