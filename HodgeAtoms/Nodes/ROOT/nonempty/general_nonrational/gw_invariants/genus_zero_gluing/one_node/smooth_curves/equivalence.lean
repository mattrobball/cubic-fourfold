module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.def.stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory CategoryTheory.Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

universe u

/-- A space representation whose representing presheaf is a scheme gives the scheme-stack
equivalence over the atlas, with the projection 2-isomorphism. -/
theorem universalCurveChart_equiv
    {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T U : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) (d : R.space ≅ yoneda.obj U) (k : U ⟶ T)
    (hk : d.inv ≫ R.toBase = yoneda.map k) :
    ∃ e : Bicategory.Equivalence (schemeStack U).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U).toSchPseudofunctor)
        (G := (schemeStack T).toSchPseudofunctor))
        (e.hom.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))
        (schemeStackMap k)) := by
  let eta : (schemeStack U).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
    ofPresheafHom d.inv
  have etaeqv : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (eta.app a).toFunctor.IsEquivalence := by
    intro ⟨b⟩
    let e_b : (yoneda.obj U).obj b ≃ R.space.obj b := (d.symm.app b).toEquiv
    exact
      { faithful := ⟨by
          intro X Y f g _
          rcases f with ⟨f⟩; rcases g with ⟨g⟩; rfl⟩
        full := ⟨fun {x y} k => by
          obtain ⟨⟨px⟩⟩ := x; obtain ⟨⟨py⟩⟩ := y
          have hpxy : px = py := e_b.injective (hom_eq R.space (T := b.unop) k)
          subst hpxy; exact ⟨𝟙 _, Subsingleton.elim _ _⟩⟩
        essSurj := ⟨fun y => by
          obtain ⟨⟨py⟩⟩ := y
          refine ⟨⟨⟨e_b.symm py⟩⟩, ⟨eqToIso ?_⟩⟩
          exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b))))
            (e_b.apply_symm_apply py)⟩ }
  have : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (eta.app a).toFunctor.IsEquivalence := etaeqv
  let e₁ := eta.equivalenceOfIsEquivalence
  let e := e₁.trans R.bicategoricalEquivalence
  have hmap : CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1}
      (d.inv ≫ R.toBase) = schemeStackMap k := by
    rw [hk, ← HodgeAtoms.schemeStackMap_def]
  refine ⟨e, ⟨?_⟩⟩
  exact (Bicategory.associator eta R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) ≪≫
    Bicategory.whiskerLeftIso eta R.bicategoricalEquivalenceToBase ≪≫
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp d.inv R.toBase).symm ≪≫
    eqToIso hmap



end HodgeAtoms.Stack
