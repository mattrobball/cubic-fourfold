module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact.finite_scheme_base_change_quasi_compact

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "finite_isom_diagonal_qcqs"]
theorem qcqsDiagonal_of_finiteIsom (X : StackInGroupoids.{u})
    (h : ∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) X),
      ∃ R : SpaceRep a b, MorphismProperty.presheaf @IsFinite R.isomToBase) :
    dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X := by
  let P : MorphismProperty SchemePresheaf.{u} := MorphismProperty.presheaf @IsFinite
  have : P.IsStableUnderBaseChange := MorphismProperty.relative_isStableUnderBaseChange _
  have represent {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T)
      (hq : MorphismProperty.presheaf @IsFinite q) :
      ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)) := by
    let i := 𝟙 (yoneda.obj T)
    have : IsIso (hq.rep.fst i) := (hq.rep.isPullback i).isIso_fst_of_isIso
    refine ⟨_, asIso (hq.rep.fst i), ?_⟩
    have eq : hq.rep.fst i ≫ q = yoneda.map (hq.rep.snd i) :=
      (hq.rep.isPullback i).w.trans (Category.comp_id _)
    rw [asIso_hom, eq, Functor.preimage_map]
    exact hq.property_snd i
  intro T a b
  obtain ⟨R, hr⟩ := h T a b
  let q := R.isomToBase
  refine ⟨R, finiteSchemeBaseChange_quasiCompact q (represent q hr), ?_⟩
  have hd : P.diagonal q := by
    obtain ⟨U, e, hf⟩ := represent q hr
    let f := yoneda.preimage (e.hom ≫ q)
    have : IsFinite f := hf
    have he : e.hom ≫ q = yoneda.map f := (yoneda.map_preimage _).symm
    rw [← P.diagonal.cancel_left_of_respectsIso e.hom, he, MorphismProperty.diagonal_iff]
    have eq : pullback.diagonal (yoneda.map f) =
        yoneda.map (pullback.diagonal f) ≫ (PreservesPullback.iso yoneda f f).hom := by
      apply pullback.hom_ext
      · rw [pullback.diagonal_fst, Category.assoc, PreservesPullback.iso_hom_fst,
          ← Functor.map_comp, pullback.diagonal_fst, yoneda.map_id]
      · rw [pullback.diagonal_snd, Category.assoc, PreservesPullback.iso_hom_snd,
          ← Functor.map_comp, pullback.diagonal_snd, yoneda.map_id]
    rw [eq, P.cancel_right_of_respectsIso]
    exact MorphismProperty.relative_map (P := @IsFinite) (F := yoneda)
      (show IsFinite (pullback.diagonal f) by infer_instance)
  intro V _ s
  exact finiteSchemeBaseChange_quasiCompact _ (represent _ (P.pullback_snd _ s hd))

end HodgeAtoms.Stack
