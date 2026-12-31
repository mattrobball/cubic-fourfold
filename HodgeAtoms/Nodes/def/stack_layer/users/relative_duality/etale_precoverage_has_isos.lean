module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.discreteCat
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Every isomorphism in the small étale site is a covering for the étale precoverage:
its underlying map of algebraic spaces is étale and the singleton family is jointly surjective. -/
@[blueprint "etale_precoverage_has_isos"]
theorem etalePrecoverage_hasIsos (X : SchPseudofunctor.{u}) :
    (etalePrecoverage X).HasIsos := by
  refine ⟨?_⟩
  intro S T f hf
  letI := hf
  let F : AlgebraicSpaceEtaleObject X ⥤ AlgSpace := {
    obj := fun U => U.V
    map := fun f => EtaleSiteHom.φ f
    map_id := by intro U; rfl
    map_comp := by intro U V W f g; rfl }
  letI : IsIso (EtaleSiteHom.φ f) := Functor.map_isIso F f
  letI : IsIso (EtaleSiteHom.φ f).hom :=
    Functor.map_isIso AlgSpace.toPresheaf (EtaleSiteHom.φ f)
  have hEt : IsEtaleSpaceHom (EtaleSiteHom.φ f) := by
    rw [isEtaleSpaceHom_iff]
    apply IsRepresentableWith.of_fiberwiseEquiv
    · rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro Q
      change (discreteCat.toPseudofunctor'.map
        ((EtaleSiteHom.φ f).hom.app (Opposite.op Q)).toLoc).toFunctor.IsEquivalence
      let g := (EtaleSiteHom.φ f).hom.app (Opposite.op Q)
      have hcat : IsIso (discreteCat.map g) := Functor.map_isIso discreteCat g
      let C := ULift.{u + 1} (Discrete ((S.V.obj).obj (Opposite.op Q)))
      let D := ULift.{u + 1} (Discrete ((T.V.obj).obj (Opposite.op Q)))
      letI : Category C := CategoryTheory.uliftCategory.{u, u, u + 1}
        (Discrete ((S.V.obj).obj (Opposite.op Q)))
      letI : Category D := CategoryTheory.uliftCategory.{u, u, u + 1}
        (Discrete ((T.V.obj).obj (Opposite.op Q)))
      have hC : Skeletal C := by
        change ∀ ⦃a b : C⦄, IsIsomorphic a b → a = b
        intro a b hab
        rcases hab with ⟨i⟩
        cases a with
        | up a =>
          cases b with
          | up b =>
            cases a with
            | mk a =>
              cases b with
              | mk b =>
                have h : a = b := i.hom.eq
                cases h
                rfl
      have hD : Skeletal D := by
        change ∀ ⦃a b : D⦄, IsIsomorphic a b → a = b
        intro a b hab
        rcases hab with ⟨i⟩
        cases a with
        | up a =>
          cases b with
          | up b =>
            cases a with
            | mk a =>
              cases b with
              | mk b =>
                have h : a = b := i.hom.eq
                cases h
                rfl
      letI : IsIso (discreteCat.map g) := hcat
      exact inferInstanceAs ((Cat.equivOfIso (asIso (discreteCat.map g))).functor.IsEquivalence)
    · intro Q
      refine ⟨⟨Q, 𝟙 _, EtaleAtlas.of_isIso _⟩, ?_⟩
      simpa using (inferInstance : Etale (𝟙 Q))
  change .singleton f ∈ (chartEtalePrecoverage X @Etale) T
  constructor
  · intro W g hg
    cases hg
    exact hEt
  · intro x
    refine ⟨S, f, ?_, ?_⟩
    · simp
    · let φIso : S.V ≅ T.V := asIso (EtaleSiteHom.φ f)
      refine ⟨Points.map φIso.inv.hom x, ?_⟩
      have hcomp : φIso.inv.hom ≫ (EtaleSiteHom.φ f).hom = 𝟙 _ := by
        simpa [φIso] using congrArg (fun g : T.V ⟶ T.V => g.hom) φIso.inv_hom_id
      change Points.map (EtaleSiteHom.φ f).hom (Points.map φIso.inv.hom x) = x
      rw [← pointsMap_comp, hcomp, pointsMap_id]

end HodgeAtoms.Stack
