module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.pullback_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_lft.smooth_atlas_equiv_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An étale presentation of an algebraic space induces a smooth atlas of its stack. -/
private theorem smoothSurjective_of_presheafAtlas (X : AlgSpace.{u}) {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace X))
    (ha : EtaleAtlas (homOfStrongTrans p)) :
    IsRepresentableWith (HoldsViaSome @Smooth) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p := by
  have htest (S : Scheme.{u}) (s : StackInGroupoids.Hom (schemeStack S) (ofAlgSpace X)) :
      ∃ V : SpaceRep p s, HoldsViaSome @Smooth V.toBase ∧ HoldsViaSome @Surjective V.toBase := by
    let f : yoneda.obj S ⟶ X.obj := homOfStrongTrans s
    obtain ⟨W, w, b, hpb⟩ := ha.etale.1 f
    obtain ⟨V, eV, hV⟩ := exists_spaceRep_toBase_eq (X := AlgSpace.ofScheme.obj U)
      (Y := X) (m := p) (t := s) (IsAlgebraicSpace.yoneda_obj W) hpb
    let π : EtalePresentation V.space := ⟨W, eqToHom eV.symm, EtaleAtlas.of_isIso _⟩
    have hcomp : yoneda.preimage (π.a ≫ V.toBase) = w := by simp [π, hV]
    have hw : Etale w := ha.etale.2 f b w hpb
    have hs : Smooth w := inferInstance
    have hj : Surjective w := ha.surjective.2 f b w hpb
    exact ⟨V, (holdsViaSome_iff_exists _).mpr ⟨π, (congrArg (@Smooth W S) hcomp).mpr hs⟩,
      (holdsViaSome_iff_exists _).mpr ⟨π, (congrArg (@Surjective W S) hcomp).mpr hj⟩⟩
  exact ⟨(isRepresentableWith_iff _).mpr
    ⟨(schemeStack U).isGroupoid, (ofAlgSpace X).isGroupoid, fun S s =>
      let ⟨V, hV⟩ := htest S s; ⟨V, hV.1⟩⟩,
    (isRepresentableWith_iff _).mpr
    ⟨(schemeStack U).isGroupoid, (ofAlgSpace X).isGroupoid, fun S s =>
      let ⟨V, hV⟩ := htest S s; ⟨V, hV.2⟩⟩⟩

/-- Read the atlas condition on an algebraic space equivalent to the source. -/
private theorem holdsViaSome_lft_of_equiv_atlas (X : AlgSpace.{u}) {F : SchPseudofunctor.{u}}
    (E : Bicategory.Equivalence (ofAlgSpace X).toSchPseudofunctor F)
    {T : Scheme.{u}} (q : F ⟶ (schemeStack T).toSchPseudofunctor)
    (h : ∀ A : SmoothAtlas F, LocallyOfFiniteType
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj T)
        (A.map ≫ q)))) :
    HoldsViaSome @LocallyOfFiniteType (homOfStrongTrans (X := X.obj) (Y := yoneda.obj T)
      (E.hom ≫ q)) := by
  obtain ⟨U, a, ha⟩ := X.property.exists_etaleAtlas
  let p : (schemeStack U).toSchPseudofunctor ⟶ (ofAlgSpace X).toSchPseudofunctor :=
    ofPresheafHom a
  have hpa : homOfStrongTrans (X := yoneda.obj U) (Y := X.obj) p = a :=
    CategoryTheory.Pseudofunctor.eq_of_ofPresheafMap_modification
      (mapNatTransHomOfStrongTransIso (ofPresheafHom a)).hom.as
  have hatlas : EtaleAtlas (homOfStrongTrans (X := yoneda.obj U) (Y := X.obj) p) :=
    (congrArg (fun m : yoneda.obj U ⟶ X.obj => EtaleAtlas m) hpa).mpr ha
  have hchart := smoothSurjective_of_presheafAtlas X p hatlas
  let A : SmoothAtlas (ofAlgSpace X).toSchPseudofunctor := ⟨U, p, hchart.1, hchart.2⟩
  have hA := smoothAtlas_equiv_transport E A
  have hL : LocallyOfFiniteType (yoneda.preimage
      (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T) ((p ≫ E.hom) ≫ q))) :=
    h ⟨U, p ≫ E.hom, hA.1, hA.2⟩
  have hassoc : (p ≫ E.hom) ≫ q ≅ p ≫ (E.hom ≫ q) :=
    Bicategory.associator p E.hom q
  have hcomp : homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      ((p ≫ E.hom) ≫ q) = a ≫ homOfStrongTrans (X := X.obj) (Y := yoneda.obj T)
        (E.hom ≫ q) := by
    refine Eq.trans (homOfStrongTrans_functorial.2.2
      (X := yoneda.obj U) (Y := yoneda.obj T) hassoc) ?_
    refine Eq.trans (homOfStrongTrans_functorial.2.1
      (X := yoneda.obj U) (Y := X.obj) (Z := yoneda.obj T) p (E.hom ≫ q)) ?_
    exact congrArg (fun b : yoneda.obj U ⟶ X.obj =>
      b ≫ homOfStrongTrans (X := X.obj) (Y := yoneda.obj T) (E.hom ≫ q)) hpa
  have hlft := (congrArg (fun b : yoneda.obj U ⟶ yoneda.obj T =>
    LocallyOfFiniteType (yoneda.preimage b)) hcomp).mp hL
  exact (holdsViaSome_iff_exists _).mpr ⟨⟨U, a, ha⟩, hlft⟩

/-- A base change of a proper morphism of algebraic spaces over `Spec K` along a scheme-valued
point is locally of finite type read on some étale presentation. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.rep_proper_g_lft"]
theorem normalizationGenericFibre_repProper_g_lft {K : Type u} [Field K]
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (T : Scheme.{u}) (ψ : yoneda.obj T ⟶ M₂.left.obj) :
    HoldsViaSome @LocallyOfFiniteType (Limits.pullback.snd g.left.hom ψ) := by
  have h := ((IsProperMorphismDMStacks.iff_stackPointsMap hM₁ hM₂ gStack).mp
    hg_proper).2.1 T (ofPresheafHom ψ)
  rw [hg_eq] at h
  have hmap {P Q : SchemePresheaf.{u}} (φ : P ⟶ Q) :
      homOfStrongTrans (ofPresheafHom φ) = φ :=
    CategoryTheory.Pseudofunctor.eq_of_ofPresheafMap_modification
      (mapNatTransHomOfStrongTransIso (ofPresheafHom φ)).hom.as
  -- Compare the two-fibre product and its projection with the presheaf pullback.
  have hp := pullback_is_algebraic_space M₁.left.property M₂.left.property g.left.hom T ψ
  obtain ⟨R, e, he⟩ := exists_spaceRep_toBase_eq (X := M₁.left) (Y := M₂.left)
    (m := ofPresheafHom g.left.hom) (t := ofPresheafHom ψ) hp
    (p₁ := Limits.pullback.fst g.left.hom ψ) (p₂ := Limits.pullback.snd g.left.hom ψ)
    (by rw [hmap, hmap]; exact IsPullback.of_hasPullback _ _)
  let X : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  have hR := holdsViaSome_lft_of_equiv_atlas X R.bicategoricalEquivalence
    (T := T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (ofPresheafHom g.left.hom) (ofPresheafHom ψ)) h
  have hproj : homOfStrongTrans (X := R.space) (Y := yoneda.obj T) (R.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (ofPresheafHom g.left.hom) (ofPresheafHom ψ)) = R.toBase :=
    (homOfStrongTrans_functorial.2.2 (X := R.space) (Y := yoneda.obj T)
      R.bicategoricalEquivalenceToBase).trans (hmap R.toBase)
  have hs : HoldsViaSome @LocallyOfFiniteType R.toBase :=
    (congrArg (fun q : R.space ⟶ yoneda.obj T => HoldsViaSome @LocallyOfFiniteType q)
      hproj).mp hR
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).mp hs
  rw [he, ← Category.assoc] at hπ
  exact (holdsViaSome_iff_exists _).mpr
    ⟨⟨π.U, π.a ≫ eqToHom e, π.isEtaleAtlas.comp_iso (eqToIso e)⟩, hπ⟩

end HodgeAtoms.Stack
