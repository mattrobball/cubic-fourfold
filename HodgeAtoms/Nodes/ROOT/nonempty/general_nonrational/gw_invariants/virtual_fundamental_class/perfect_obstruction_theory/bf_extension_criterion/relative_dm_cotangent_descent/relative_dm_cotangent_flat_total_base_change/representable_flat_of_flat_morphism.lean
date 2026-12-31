module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- A morphism of pseudofunctors on schemes that is representable by algebraic spaces
and satisfies the native étale-atlas flatness test `IsFlatMorphismDMStacks` is
representable by algebraic spaces with flat projections on some étale presentation. -/
@[blueprint "representable_flat_of_flat_morphism"]
theorem representableFlat_of_isFlatMorphismDMStacks
    {F G : SchPseudofunctor.{u}} {h : F.StrongTrans G}
    (hrep : IsRepresentableWith (fun _ _ _ => True) h)
    (hflat : IsFlatMorphismDMStacks h) :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h := by
  refine ⟨hrep.1, hrep.2.1, fun T t => ?_⟩
  obtain ⟨R, -⟩ := hrep.2.2 T t
  obtain ⟨U, a, ha⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let V : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  let π : EtalePresentation R.space := ⟨U, a, ha⟩
  let p₀ : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace V) :=
    HodgeAtoms.Stack.ofPresheafHom a
  have hp₀_hom : homOfStrongTrans p₀ = a := by
    ext b x
    rfl
  have hp₀_rep : ∀ (W : Scheme.{u})
      (s : (schemeStack W).toSchPseudofunctor.StrongTrans (ofAlgSpace V).toSchPseudofunctor),
      ∃ Q : SpaceRep p₀ s, HoldsViaSome @Etale Q.toBase ∧ HoldsViaSome @Surjective Q.toBase := by
    intro W s
    let g : yoneda.obj W ⟶ V.obj := homOfStrongTrans s
    obtain ⟨Y, w, fst, hpb⟩ := ha.etale.1 g
    have hpb' : IsPullback fst (yoneda.map w) (homOfStrongTrans p₀) g := by
      simpa [hp₀_hom] using hpb
    obtain ⟨Q, e, hQ⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj U) (Y := V) (m := p₀) (t := s)
      (IsAlgebraicSpace.yoneda_obj Y) hpb'
    let Q' : SpaceRep p₀ s := Q
    have e' : Q'.space = yoneda.obj Y := e
    have hQ' : Q'.toBase = eqToHom e' ≫ yoneda.map w := hQ
    let πY : EtalePresentation Q'.space :=
      { U := Y
        a := eqToHom e'.symm
        isEtaleAtlas := EtaleAtlas.of_isIso (eqToHom e'.symm) }
    have hcomp : yoneda.preimage (πY.a ≫ Q'.toBase) = w := by
      simp [πY, hQ']
    refine ⟨Q', ⟨πY, ?_⟩, ⟨πY, ?_⟩⟩
    · rw [hcomp]
      exact ha.etale.2 g fst w hpb
    · rw [hcomp]
      exact ha.surjective.2 g fst w hpb
  have hp₀E : IsRepresentableWith (HoldsViaSome @Etale) p₀ :=
    ⟨fun W => isGroupoid (yoneda.obj U) W, fun W => isGroupoid V.obj W,
      fun W s => by obtain ⟨Q, hE, -⟩ := hp₀_rep W s; exact ⟨Q, hE⟩⟩
  have hp₀S : IsRepresentableWith (HoldsViaSome @Surjective) p₀ :=
    ⟨fun W => isGroupoid (yoneda.obj U) W, fun W => isGroupoid V.obj W,
      fun W s => by obtain ⟨Q, -, hS⟩ := hp₀_rep W s; exact ⟨Q, hS⟩⟩
  let eqv := R.bicategoricalEquivalence
  let p : (schemeStack U).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} h t :=
    (p₀ : (schemeStack U).toSchPseudofunctor ⟶ (ofAlgSpace V).toSchPseudofunctor) ≫ eqv.hom
  have hpE : IsRepresentableWith (HoldsViaSome @Etale) p :=
    isRepresentableWith_postcomp_of_equivalenceData hp₀E eqv.hom eqv.inv
      eqv.unit.symm eqv.counit
  have hpS : IsRepresentableWith (HoldsViaSome @Surjective) p :=
    isRepresentableWith_postcomp_of_equivalenceData hp₀S eqv.hom eqv.inv
      eqv.unit.symm eqv.counit
  have hflatU : Flat (yoneda.preimage (homOfStrongTrans
      (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h t)))) :=
    hflat T t U p hpE hpS
  have hhom : homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h t)) =
      a ≫ R.toBase := by
    let p₀' : (schemeStack U).toSchPseudofunctor ⟶ (ofAlgSpace V).toSchPseudofunctor := p₀
    let iso : (p₀' ≫ eqv.hom) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h t ≅
        (HodgeAtoms.Stack.ofPresheafHom (a ≫ R.toBase) :
          (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) :=
      Bicategory.associator (B := SchPseudofunctor.{u}) p₀' eqv.hom
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h t) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) p₀'
          R.bicategoricalEquivalenceToBase ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp a R.toBase).symm
    ext b x
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((iso.hom.as.app (.mk b)).toNatTrans.app ⟨⟨x⟩⟩)
  refine ⟨R, π, ?_⟩
  rw [← hhom]
  exact hflatU

end HodgeAtoms.Stack
