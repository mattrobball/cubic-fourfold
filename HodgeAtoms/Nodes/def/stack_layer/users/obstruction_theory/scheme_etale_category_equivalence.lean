module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import Mathlib.CategoryTheory.Equivalence

/-!
# The comparison functor from the small étale site of a scheme is an equivalence

New-layer restatement (all schemes of a universe `u`, no base) of the old
`…scheme_etale_comparison.scheme_etale_category_equivalence` and its children `fully_faithful`
and `essentially_surjective` (stated there for schemes over `Spec ℂ`; nothing in them uses the
complex numbers).
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The comparison functor from the small étale category of a scheme `S` to the scheme-chart
étale objects of the stack `h_S` is faithful and full. -/
@[blueprint "def.stack_layer.users.obstruction_theory.scheme_etale_category_equivalence.fully_faithful"]
theorem schemeEtaleComparison_fullyFaithful (S : Scheme.{u}) :
    (schemeEtaleComparisonFunctor S).Faithful ∧
      (schemeEtaleComparisonFunctor S).Full := by
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack S).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  have hom_ext : ∀ {A B : AlgebraicSpaceEtaleObject (schemeStack S).toSchPseudofunctor}
      (a b : EtaleSiteHom A B), a.φ = b.φ → a = b := by
    intro A B a b hab
    exact EtaleSiteHom.ext_α hab (fun C x => by
      cases a; cases b
      dsimp at hab
      subst hab
      exact heq_of_eq ((hsub _ _ _).elim _ _))
  constructor
  · constructor
    intro T T' f g h
    apply MorphismProperty.Over.Hom.ext
    have hφ := congrArg (fun q => q.hom.φ) h
    dsimp [schemeEtaleComparisonFunctor] at hφ
    exact AlgSpace.ofScheme.map_injective hφ
  · constructor
    intro T T' q
    let α : EtaleSiteHom _ _ := q.hom
    let h : T.left ⟶ T'.left := AlgSpace.ofScheme.preimage α.φ
    have hh : AlgSpace.ofScheme.map h = α.φ := AlgSpace.ofScheme.map_preimage α.φ
    have hEq := hom_eq (yoneda.obj S) (α.α (op T.left) (𝟙 T.left)).hom
    have hcomm : h ≫ T'.hom = T.hom := by
      have hφ : α.φ.hom.app (op T.left) (𝟙 T.left) = h := by
        rw [← hh, AlgSpace.ofScheme_map_hom]
        exact Category.id_comp h
      have e1 : 𝟙 T.left ≫ T.hom = α.φ.hom.app (op T.left) (𝟙 T.left) ≫ T'.hom := hEq
      rw [hφ] at e1
      simpa using e1.symm
    let k : T ⟶ T' := MorphismProperty.Over.homMk h hcomm trivial
    refine ⟨k, InducedCategory.hom_ext (hom_ext _ _ ?_)⟩
    exact hh

set_option linter.style.haveILetI false in
/-- Every object of the codomain of the comparison functor (scheme-chart étale objects of `h_S`)
is isomorphic to the image of a scheme étale over `S`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.scheme_etale_category_equivalence.essentially_surjective"]
theorem schemeEtaleComparison_essentiallySurjective (S : Scheme.{u}) :
    (schemeEtaleComparisonFunctor S).EssSurj := by
  constructor
  intro A
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack S).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  have hom_ext : ∀ {B C : AlgebraicSpaceEtaleObject (schemeStack S).toSchPseudofunctor}
      (a b : EtaleSiteHom B C), a.φ = b.φ → a = b := by
    intro B C a b hab
    exact EtaleSiteHom.ext_α hab (fun T x => by
      cases a; cases b
      dsimp at hab
      subst hab
      exact heq_of_eq ((hsub _ _ _).elim _ _))
  let e : A.object.V ≅ AlgSpace.ofScheme.obj A.U := A.chart
  have hσ (b : Scheme.{u}ᵒᵖ) :
      ((Pseudofunctor.ofPresheafMap e.inv.hom).app ⟨b⟩).toFunctor.IsEquivalence := by
    have hbij : Function.Bijective (e.inv.hom.app b) := by
      have hIso : IsIso e.inv.hom := (ObjectProperty.isIso_hom_iff e.inv).2 inferInstance
      letI : IsIso e.inv.hom := hIso
      exact (asIso (e.inv.hom.app b)).toEquiv.bijective
    refine ⟨Pseudofunctor.faithful_ofPresheafMap_app e.inv.hom ⟨b⟩,
      (Pseudofunctor.full_ofPresheafMap_app_iff e.inv.hom ⟨b⟩).2 hbij.1, ⟨fun Y => ?_⟩⟩
    obtain ⟨x, hx⟩ := hbij.2 (Pseudofunctor.ofPresheaf.objEquiv b Y)
    exact ⟨⟨⟨x⟩⟩, ⟨Pseudofunctor.ofPresheaf.isoMk hx⟩⟩
  let σ : (schemeStack A.U).toSchPseudofunctor ⟶ (ofAlgSpace A.object.V).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom e.inv.hom
  let ee : Bicategory.Equivalence (schemeStack A.U).toSchPseudofunctor
      (ofAlgSpace A.object.V).toSchPseudofunctor := by
    haveI : ∀ a : LocallyDiscrete (Scheme.{u}ᵒᵖ), ((σ.app a).toFunctor).IsEquivalence :=
      fun a => hσ a.as
    exact Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence σ
  have hrepη : IsRepresentableWith (HoldsViaSome @Etale) (ee.hom.vcomp A.object.v) :=
    IsRepresentableWith.comp_equivalence ee A.object.isEtale
  obtain ⟨α, hα⟩ := Pseudofunctor.exists_eq_ofPresheafMap (ee.hom.vcomp A.object.v)
  let φ : AlgSpace.ofScheme.obj A.U ⟶ AlgSpace.ofScheme.obj S := ObjectProperty.homMk α
  let f : A.U ⟶ S := AlgSpace.ofScheme.preimage φ
  have hmap : AlgSpace.ofScheme.map f = φ := AlgSpace.ofScheme.map_preimage φ
  have hhom : (AlgSpace.ofScheme.map f).hom = α := by
    rw [hmap]
    rfl
  have hf : Etale f :=
    (schemeYoneda_morphism_isEtale_iff S A.U f).2 <|
      (isEtaleSpaceHom_iff (AlgSpace.ofScheme.map f)).2 <| by
        rw (config := { transparency := .default }) [hhom, ← hα]
        exact hrepη
  let T : S.Etale := MorphismProperty.Over.mk ⊤ f hf
  let img := (schemeEtaleComparisonFunctor S).obj T
  have htrans : img.object.v =
      (HodgeAtoms.Stack.ofPresheafHom e.inv.hom).vcomp A.object.v := by
    have himg : img.object.v =
        HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map f).hom := by
      dsimp [img, T, schemeEtaleComparisonFunctor]
      rfl
    rw [himg, hhom]
    exact hα.symm
  let fwd : img.object ⟶ A.object :=
    EtaleSiteHom.ofComponents e.inv
      (fun C x => eqToIso (by
        have h1 :
            (img.object.v.app ⟨C⟩).toFunctor.obj ⟨⟨x⟩⟩ =
              (((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).vcomp A.object.v).app
                ⟨C⟩).toFunctor.obj ⟨⟨x⟩⟩ :=
          congrArg (fun η => (η.app ⟨C⟩).toFunctor.obj ⟨⟨x⟩⟩) htrans
        have h2 :
            (((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).vcomp A.object.v).app
              ⟨C⟩).toFunctor.obj ⟨⟨x⟩⟩ =
              (A.object.v.app ⟨C⟩).toFunctor.obj
                (((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).app ⟨C⟩).toFunctor.obj ⟨⟨x⟩⟩) :=
          rfl
        have h3 :
            ((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).app ⟨C⟩).toFunctor.obj ⟨⟨x⟩⟩ =
              ⟨⟨e.inv.hom.app C x⟩⟩ :=
          rfl
        rw (config := { transparency := .default }) [h1, h2, h3]))
      (fun {_ _} _ _ => (hsub _ _ _).elim _ _)
  let bwd : A.object ⟶ img.object :=
    EtaleSiteHom.ofComponents e.hom
      (fun C y => eqToIso (by
        have htri : e.inv.hom.app C (e.hom.hom.app C y) = y := by
          have hcomp : e.hom.hom ≫ e.inv.hom = 𝟙 A.object.V.obj := by
            simp
          have happ : e.hom.hom.app C ≫ e.inv.hom.app C = 𝟙 _ := by
            simp
          exact ConcreteCategory.congr_hom happ y
        have h1 :
            (img.object.v.app ⟨C⟩).toFunctor.obj ⟨⟨e.hom.hom.app C y⟩⟩ =
              (((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).vcomp A.object.v).app
                ⟨C⟩).toFunctor.obj ⟨⟨e.hom.hom.app C y⟩⟩ :=
          congrArg (fun η => (η.app ⟨C⟩).toFunctor.obj ⟨⟨e.hom.hom.app C y⟩⟩) htrans
        have h2 :
            (((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).vcomp A.object.v).app
              ⟨C⟩).toFunctor.obj ⟨⟨e.hom.hom.app C y⟩⟩ =
              (A.object.v.app ⟨C⟩).toFunctor.obj
                (((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).app ⟨C⟩).toFunctor.obj
                  ⟨⟨e.hom.hom.app C y⟩⟩) :=
          rfl
        have h3 :
            ((HodgeAtoms.Stack.ofPresheafHom e.inv.hom).app ⟨C⟩).toFunctor.obj
                ⟨⟨e.hom.hom.app C y⟩⟩ =
              ⟨⟨e.inv.hom.app C (e.hom.hom.app C y)⟩⟩ :=
          rfl
        rw (config := { transparency := .default }) [h1, h2, h3, htri]))
      (fun {_ _} _ _ => (hsub _ _ _).elim _ _)
  let i : img.object ≅ A.object :=
    { hom := fwd
      inv := bwd
      hom_inv_id := hom_ext _ _ e.inv_hom_id
      inv_hom_id := hom_ext _ _ e.hom_inv_id }
  exact ⟨T, ⟨InducedCategory.isoMk i⟩⟩

/-- The comparison functor from the small étale category of a scheme `S` to the scheme-chart
étale objects of the stack `h_S` is an equivalence of categories. -/
@[blueprint "def.stack_layer.users.obstruction_theory.scheme_etale_category_equivalence"]
theorem schemeEtaleComparison_categoryEquivalence (S : Scheme.{u}) :
    (schemeEtaleComparisonFunctor S).IsEquivalence :=
  ⟨(schemeEtaleComparison_fullyFaithful S).1,
    (schemeEtaleComparison_fullyFaithful S).2,
    schemeEtaleComparison_essentiallySurjective S⟩

end HodgeAtoms.Stack
