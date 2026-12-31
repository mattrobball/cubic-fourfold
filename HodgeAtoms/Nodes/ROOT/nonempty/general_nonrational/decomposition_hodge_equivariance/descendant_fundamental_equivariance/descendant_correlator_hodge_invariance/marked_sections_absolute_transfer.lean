module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.stack_section_cotangent_is_invertible_on_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.stack_module_isInvertible_of_scheme_chart_restrictions

/-! # Invertibility of the cotangent module along a section, through another form of the base -/

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The invertibility of the cotangent module along a section of `π : C ⟶ S` can be checked on
transports of `π` and `σ` to a pseudofunctor equal to the one of `S`. -/
@[blueprint "marked_sections_absolute_transfer"]
theorem stackSectionCotangent_isInvertible_of_eq_base
    {S C : StackInGroupoids.{0}} (hS : IsDeligneMumford S) (hC : IsDeligneMumford C)
    (π : StackInGroupoids.Hom C S) (σ : StackInGroupoids.Hom S C)
    (hsec : let σ' : S.toSchPseudofunctor ⟶ C.toSchPseudofunctor := σ
      let π' : C.toSchPseudofunctor ⟶ S.toSchPseudofunctor := π
      Nonempty (σ' ≫ π' ≅ 𝟙 S.toSchPseudofunctor))
    (G : SchPseudofunctor.{0}) (h : S.toSchPseudofunctor = G)
    (π₀ : C.toSchPseudofunctor ⟶ G) (σ₀ : G ⟶ C.toSchPseudofunctor) (hπ : HEq π₀ π)
    (hσ : HEq σ₀ σ)
    (hfam : IsRepresentableWith (fun _ _ _ => True) π₀)
    (hsmooth : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
      (R : SpaceRep π₀ t) (a : EtalePresentation R.space),
      let q : a.U ⟶ T := yoneda.preimage (a.a ≫ R.toBase)
      ∃ U : a.U.Opens,
        (∀ x : a.U,
          let W := Spec (a.U.residueField x)
          let z := (R.equiv (op W)).obj
            ⟨⟨a.a.app (op W) (a.U.fromSpecResidueField x)⟩⟩
          Nonempty (z.fst ≅ (σ₀.app ⟨op W⟩).toFunctor.obj
            ((t.app ⟨op W⟩).toFunctor.obj z.snd)) →
          x ∈ U) ∧
        SmoothOfRelativeDimension 1 (U.ι ≫ q)) :
    TauCeti.SheafOfModules.IsInvertible.{1, 1, 1} (stackSectionCotangentModule hS hC π σ) := by
  subst h
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hσ
  exact module_isInvertible_of_scheme_chart_restrictions hS _ (fun c =>
    HodgeAtoms.stackSectionCotangent_isInvertible_onChart hS hC π₀ σ₀ hsec hfam hsmooth c)

end HodgeAtoms.Stack
