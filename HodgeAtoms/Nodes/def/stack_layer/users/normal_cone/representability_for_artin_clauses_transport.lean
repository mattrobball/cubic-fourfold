module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.Stack.transport

/-! # Representability of maps from schemes is invariant under equivalence of the target

For pseudofunctors `F G` on all schemes (TauCeti's `SchPseudofunctor`, any universe `u`, no
base), an equivalence `e : F ≃ G` and a morphism `a : h_U ⟶ F` from the stack of a scheme `U`,
representability of `a` by algebraic spaces (with no condition, with smooth projections, or with
surjective projections) is equivalent to the same for `a ≫ e`.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The components of an equivalence of pseudofunctors on schemes are equivalences of
categories. -/
private lemma equivalence_app_isEquivalence {F G : SchPseudofunctor.{u}}
    (e : Bicategory.Equivalence F G) (b : Scheme.{u}ᵒᵖ) :
    (e.hom.app ⟨b⟩).toFunctor.IsEquivalence := by
  have η := Iso.mk (e.unit.hom.as.app ⟨b⟩) (e.unit.inv.as.app ⟨b⟩)
    (congrArg (fun z => z.as.app ⟨b⟩) e.unit.hom_inv_id)
    (congrArg (fun z => z.as.app ⟨b⟩) e.unit.inv_hom_id)
  have ε := Iso.mk (e.counit.hom.as.app ⟨b⟩) (e.counit.inv.as.app ⟨b⟩)
    (congrArg (fun z => z.as.app ⟨b⟩) e.counit.hom_inv_id)
    (congrArg (fun z => z.as.app ⟨b⟩) e.counit.inv_hom_id)
  apply Functor.IsEquivalence.mk' (e.inv.app ⟨b⟩).toFunctor
  · simpa using CategoryTheory.Cat.Hom.toNatIso η
  · simpa using CategoryTheory.Cat.Hom.toNatIso ε

/-- The components of the inverse of an equivalence of pseudofunctors on schemes are
equivalences of categories. -/
private lemma equivalence_inv_app_isEquivalence {F G : SchPseudofunctor.{u}}
    (e : Bicategory.Equivalence F G) (b : Scheme.{u}ᵒᵖ) :
    (e.inv.app ⟨b⟩).toFunctor.IsEquivalence := by
  have η := Iso.mk (e.counit.inv.as.app ⟨b⟩) (e.counit.hom.as.app ⟨b⟩)
    (congrArg (fun z => z.as.app ⟨b⟩) e.counit.inv_hom_id)
    (congrArg (fun z => z.as.app ⟨b⟩) e.counit.hom_inv_id)
  have ε := Iso.mk (e.unit.inv.as.app ⟨b⟩) (e.unit.hom.as.app ⟨b⟩)
    (congrArg (fun z => z.as.app ⟨b⟩) e.unit.inv_hom_id)
    (congrArg (fun z => z.as.app ⟨b⟩) e.unit.hom_inv_id)
  apply Functor.IsEquivalence.mk' (e.hom.app ⟨b⟩).toFunctor
  · simpa using CategoryTheory.Cat.Hom.toNatIso η
  · simpa using CategoryTheory.Cat.Hom.toNatIso ε

/-- Representability with an arbitrary base-hom property `P` is invariant under
postcomposition with the hom component of a bicategorical equivalence, for a
strong transformation `δ : W ⟶ F` from an arbitrary pseudofunctor on schemes.
Transport a representing pullback along the equivalence and its inverse;
its projection to the test scheme stays the same. -/
@[blueprint "def.stack_layer.users.normal_cone.representability_for_artin_clauses_transport.vcomp_equivalence_hom"]
theorem isRepresentableWith_vcomp_equivalence_hom_iff (P : BaseHomProperty.{u})
    {F G W : SchPseudofunctor.{u}} (e : Bicategory.Equivalence F G)
    (δ : W ⟶ F) :
    IsRepresentableWith P δ ↔
      IsRepresentableWith P (Pseudofunctor.StrongTrans.vcomp δ e.hom) := by
  have he := equivalence_app_isEquivalence e
  have hei := equivalence_inv_app_isEquivalence e
  constructor
  · rintro ⟨hA, hF, hR⟩
    refine ⟨hA, fun T => ?_, fun T t => ?_⟩
    · have := hei (op T)
      exact @isGroupoid_of_reflects_iso (G.obj ⟨op T⟩) (F.obj ⟨op T⟩)
        inferInstance inferInstance (e.inv.app ⟨op T⟩).toFunctor inferInstance (hF T)
    · obtain ⟨R, hP⟩ := hR T (t ≫ e.inv)
      have hk : ∀ b : Scheme.{u}ᵒᵖ, (e.hom.app ⟨b⟩).toFunctor.FullyFaithful := fun b => by
        have := he b
        exact Functor.FullyFaithful.ofFullyFaithful _
      let t₀ : (schemeStack T).toSchPseudofunctor ⟶ G := t
      exact ⟨spaceRep_transport (Iso.refl _)
        (α_ t₀ e.inv e.hom ≪≫ whiskerLeftIso t₀ e.counit ≪≫ ρ_ t₀) hk R,
        by rw [spaceRep_transport_toBase]; exact hP⟩
  · rintro ⟨hA, hG, hR⟩
    refine ⟨hA, fun T => ?_, fun T t => ?_⟩
    · have := he (op T)
      exact @isGroupoid_of_reflects_iso (F.obj ⟨op T⟩) (G.obj ⟨op T⟩)
        inferInstance inferInstance (e.hom.app ⟨op T⟩).toFunctor inferInstance (hG T)
    · obtain ⟨R, hP⟩ := hR T (t ≫ e.hom)
      have hk : ∀ b : Scheme.{u}ᵒᵖ, (e.inv.app ⟨b⟩).toFunctor.FullyFaithful := fun b => by
        have := hei b
        exact Functor.FullyFaithful.ofFullyFaithful _
      let t₀ : (schemeStack T).toSchPseudofunctor ⟶ F := t
      exact ⟨spaceRep_transport (α_ δ e.hom e.inv ≪≫ whiskerLeftIso δ e.unit.symm ≪≫ ρ_ δ)
        (α_ t₀ e.hom e.inv ≪≫ whiskerLeftIso t₀ e.unit.symm ≪≫ ρ_ t₀) hk R,
        by rw [spaceRep_transport_toBase]; exact hP⟩

/-- For pseudofunctors `F G` on all schemes, an equivalence `e : F ≃ G`, a scheme `U` and a
morphism `a : h_U ⟶ F`, each of the following holds for `a` if and only if it holds for
`a ≫ e`: representability by algebraic spaces; representability by algebraic spaces with
projections smooth on some étale presentation; with projections surjective on some étale
presentation. -/
@[blueprint "def.stack_layer.users.normal_cone.representability_for_artin_clauses_transport"]
theorem representability_for_artin_clauses_transport {F G : SchPseudofunctor.{u}}
    (e : Bicategory.Equivalence F G) (U : Scheme.{u})
    (a : (schemeStack U).toSchPseudofunctor.StrongTrans F) :
    (IsRepresentableWith (fun _ _ _ => True) a ↔
      IsRepresentableWith (fun _ _ _ => True) (a ≫ e.hom)) ∧
    (IsRepresentableWith (HoldsViaSome @Smooth) a ↔
      IsRepresentableWith (HoldsViaSome @Smooth) (a ≫ e.hom)) ∧
    (IsRepresentableWith (HoldsViaSome @Surjective) a ↔
      IsRepresentableWith (HoldsViaSome @Surjective) (a ≫ e.hom)) :=
  ⟨isRepresentableWith_vcomp_equivalence_hom_iff _ e a,
    isRepresentableWith_vcomp_equivalence_hom_iff _ e a,
    isRepresentableWith_vcomp_equivalence_hom_iff _ e a⟩

end HodgeAtoms.Stack
