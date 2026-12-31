module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- When `f` is an equivalence on every fibre, the space representing its base change along a
scheme `T` is `T` itself. -/
private theorem spaceRep_toBase_isIso {F G : SchPseudofunctor.{u}} (f : F.StrongTrans G)
    (hf : ∀ b : Scheme.{u}ᵒᵖ, (f.app ⟨b⟩).toFunctor.IsEquivalence) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G) (R : SpaceRep f t) :
    IsIso R.toBase := by
  have hb : ∀ b, IsIso (R.toBase.app b) := fun b => by
    have := hf b
    have := R.isEquivalence b
    have h1 : (CategoryTheory.Limits.CategoricalPullback.π₂
        (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).IsEquivalence :=
      CategoryTheory.Limits.CategoricalPullback.isEquivalence_π₂ _ _
    let Q := R.equiv b ⋙ CategoryTheory.Limits.CategoricalPullback.π₂
      (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
    have hQ : Q.IsEquivalence := inferInstance
    rw [CategoryTheory.isIso_iff_bijective]
    constructor
    · intro x y hxy
      have heq : Q.obj ⟨⟨x⟩⟩ = Q.obj ⟨⟨y⟩⟩ :=
        congrArg (fun z => (⟨⟨z⟩⟩ :
          ULift.{u + 1} (Discrete ((CategoryTheory.yoneda.obj T).obj b)))) hxy
      exact Discrete.eq_of_hom (Q.preimage (eqToHom heq))
    · intro y
      refine ⟨(Q.objPreimage ⟨⟨y⟩⟩).down.as, ?_⟩
      exact hom_eq (CategoryTheory.yoneda.obj T) (Q.objObjPreimageIso ⟨⟨y⟩⟩).hom
  exact NatIso.isIso_of_isIso_app _

/-- A strong transformation that is an equivalence on every fibre is representable by algebraic
spaces, with every property of scheme morphisms that identities have. -/
@[blueprint "fibre_equivalence_representable_with"]
theorem isRepresentableWith_holdsViaSome_of_app_isEquivalence {F G : SchPseudofunctor.{u}}
    (hF : ∀ T : Scheme.{u}, IsGroupoid (F.obj ⟨op T⟩))
    (hG : ∀ T : Scheme.{u}, IsGroupoid (G.obj ⟨op T⟩))
    (f : F.StrongTrans G)
    (hf : ∀ b : Scheme.{u}ᵒᵖ, (f.app ⟨b⟩).toFunctor.IsEquivalence)
    (Pr : MorphismProperty Scheme.{u}) (hPr : ∀ T : Scheme.{u}, Pr (𝟙 T)) :
    IsRepresentableWith (HoldsViaSome Pr) f := by
  refine ⟨hF, hG, fun T t => ?_⟩
  obtain ⟨R, -⟩ := exists_spaceRep_isProperHom f hf t
  have hIso : IsIso R.toBase := spaceRep_toBase_isIso f hf t R
  exact ⟨R, ⟨T, (asIso R.toBase).inv, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩,
    by simpa using hPr T⟩

end HodgeAtoms.Stack
