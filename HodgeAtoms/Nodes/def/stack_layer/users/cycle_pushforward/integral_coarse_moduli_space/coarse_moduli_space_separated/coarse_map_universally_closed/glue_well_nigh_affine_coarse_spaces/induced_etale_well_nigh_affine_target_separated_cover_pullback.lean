module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_presentation_alg_space_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.separated_comp
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pullback package for the separated cover of Tag 0DUS: the 2-fibre product
`Y' ×_Y h_V` of the representable étale separated morphism `h` with the well-nigh affine
presentation `v` is represented by a scheme `P`, the projection `gP : P ⟶ V` is étale and
separated (the base change of the separated `h`, transported across the isomorphism of
representing algebraic spaces), the other projection `a : h_P ⟶ Y'` is again a well-nigh
affine presentation of `Y'`, `a` is identified by a modification with the first projection
of a representing algebraic-space representation `R` transported along `e : h_P ≅ R.space`
(whose second projection is `gP`), and `a` followed by `h` is related by a modification to
`gP` followed by `v`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_well_nigh_affine_target_separated_cover_pullback"]
theorem coarseInduced_etale_of_wellNighAffineTarget_separatedCover_pullback
    (Y' Y : StackInGroupoids.{u})
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) Y)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (h : StackInGroupoids.Hom Y' Y)
    (hh_et : IsRepresentableWith (HoldsViaSome @Etale) h)
    (hh_sep : IsRepresentableWith IsSeparatedHom h) :
    ∃ (P : Scheme.{u}) (gP : P ⟶ V) (a : StackInGroupoids.Hom (schemeStack P) Y'),
      Etale gP ∧ IsSeparated gP ∧
      (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y'),
        ∃ (R : SpaceRep a t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
          e.hom ≫ R.toBase = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) ∧
      (∃ (R : SpaceRep h v) (e : yoneda.obj P ≅ R.space),
        e.hom ≫ R.toBase = yoneda.map gP ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((ofPresheafHom e.hom).vcomp
            (R.bicategoricalEquivalence.hom.vcomp
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h v)))
          a)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (a.vcomp h)
        ((ofPresheafHom (yoneda.map gP)).vcomp v)) := by
  classical
  have hh_et_copy := hh_et
  obtain ⟨hgY', hgY, hgrep_et⟩ := hh_et_copy
  obtain ⟨Ret, hRet⟩ := hgrep_et V v
  have hh_sep_copy := hh_sep
  obtain ⟨_, _, hgrep_sep⟩ := hh_sep_copy
  obtain ⟨Rsep, hRsep⟩ := hgrep_sep V v
  obtain ⟨φ, hφ⟩ := spaceRep_space_iso Ret Rsep
  have hRetsep : IsSeparatedHom Ret.toBase := by
    have hcomp : IsSeparatedHom (φ.hom ≫ Rsep.toBase) := by
      apply isSeparatedHom_comp_of_pullbacks φ.hom Rsep.toBase _ hRsep
      intro Z z
      refine ⟨pullback φ.hom z, pullback.fst φ.hom z, pullback.snd φ.hom z,
        IsPullback.of_hasPullback φ.hom z, ?_⟩
      haveI : IsIso (pullback.snd φ.hom z) := inferInstance
      let esnd : pullback φ.hom z ≅ yoneda.obj Z := asIso (pullback.snd φ.hom z)
      haveI : MorphismProperty.RespectsIso
          (MorphismProperty.presheaf @IsClosedImmersion.{u}) :=
        MorphismProperty.relative_respectsIso (P := @IsClosedImmersion.{u}) (F := yoneda)
      haveI : (MorphismProperty.presheaf @IsClosedImmersion.{u}).IsMultiplicative :=
        MorphismProperty.relative_isMultiplicative (P := @IsClosedImmersion.{u}) (F := yoneda)
      apply (isSeparatedHom_iff _).mpr
      have hid : MorphismProperty.presheaf @IsClosedImmersion.{u}
          (𝟙 (pullback esnd.hom esnd.hom)) :=
        MorphismProperty.id_mem _ _
      have hcomp' := MorphismProperty.RespectsIso.precomp
        (MorphismProperty.presheaf @IsClosedImmersion.{u}) (pullback.diagonal esnd.hom)
        (𝟙 (pullback esnd.hom esnd.hom)) hid
      rw [Category.comp_id] at hcomp'
      exact hcomp'
    rwa [hφ] at hcomp
  obtain ⟨P, e0, gP, he0, hgPet, hgPsep⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartPresentation_algSpaceScheme
      V Ret.space Ret.isAlgebraicSpace Ret.toBase hRet hRetsep
  have hη : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((ofPresheafHom e0.hom).app a).toFunctor).IsEquivalence := by
    intro a
    refine Functor.IsEquivalence.mk' (((ofPresheafHom e0.inv).app a).toFunctor) ?_ ?_
    · exact NatIso.ofComponents (fun x => eqToIso (by
        obtain ⟨⟨y⟩⟩ := x
        have h : e0.inv.app a.as (e0.hom.app a.as y) = y := by
          have h2 := congrArg (fun α : yoneda.obj P ⟶ yoneda.obj P =>
            ConcreteCategory.hom (α.app a.as) y) e0.hom_inv_id
          simpa using h2
        exact congrArg ULift.up (congrArg Discrete.mk h.symm)))
        (fun {X Y} _ => Subsingleton.elim _ _)
    · exact NatIso.ofComponents (fun x => eqToIso (by
        obtain ⟨⟨y⟩⟩ := x
        have h : e0.hom.app a.as (e0.inv.app a.as y) = y := by
          have h2 := congrArg (fun α : Ret.space ⟶ Ret.space =>
            ConcreteCategory.hom (α.app a.as) y) e0.inv_hom_id
          simpa using h2
        exact congrArg ULift.up (congrArg Discrete.mk h)))
        (fun {X Y} _ => Subsingleton.elim _ _)
  haveI : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((ofPresheafHom e0.hom).app a).toFunctor).IsEquivalence := hη
  let Eη : Bicategory.Equivalence
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P))
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Ret.space) :=
    (ofPresheafHom e0.hom).equivalenceOfIsEquivalence
  have hEη : Eη.hom = ofPresheafHom e0.hom :=
    CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom _
  have ha_v : IsRepresentableWith (fun {F : SchemePresheaf.{u}} {T : Scheme.{u}}
      (q : F ⟶ yoneda.obj T) =>
      ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ F) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v := by
    refine ⟨fun T => (schemeStack V).isGroupoid T, hgY, fun T t => hv T t⟩
  have hfst := SpaceRep.firstProjection_isRepresentableWith (R := Ret) hgY' ha_v
  have hvP_rep := IsRepresentableWith.comp_equivalence Eη hfst
  rw [hEη] at hvP_rep
  have hsquare : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((ofPresheafHom e0.hom).vcomp
        (Ret.bicategoricalEquivalence.hom.vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h v))).vcomp h)
      ((ofPresheafHom (yoneda.map gP)).vcomp v)) := by
    have s1 : Pseudofunctor.StrongTrans.Modification
        (((ofPresheafHom e0.hom).vcomp
          (Ret.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h v))).vcomp h)
        ((ofPresheafHom e0.hom).vcomp
          ((Ret.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h v)).vcomp h)) :=
      (Pseudofunctor.StrongTrans.associator _ _ _).hom.as
    have s2 : Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom e0.hom).vcomp
          ((Ret.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h v)).vcomp h))
        ((ofPresheafHom e0.hom).vcomp
          (Ret.bicategoricalEquivalence.hom.vcomp
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h v).vcomp h))) :=
      (Pseudofunctor.StrongTrans.whiskerLeft _
        ⟨(Pseudofunctor.StrongTrans.associator _ _ _).hom.as⟩).as
    have s3 : Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom e0.hom).vcomp
          (Ret.bicategoricalEquivalence.hom.vcomp
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h v).vcomp h)))
        ((ofPresheafHom e0.hom).vcomp
          (Ret.bicategoricalEquivalence.hom.vcomp
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h v).vcomp v))) :=
      (Pseudofunctor.StrongTrans.whiskerLeft _
        ⟨(Pseudofunctor.StrongTrans.whiskerLeft _
          ⟨(TauCeti.Stack.twoFiberProduct.iso h v).hom.as⟩).as⟩).as
    have s4 : Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom e0.hom).vcomp
          (Ret.bicategoricalEquivalence.hom.vcomp
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h v).vcomp v)))
        ((ofPresheafHom e0.hom).vcomp
          ((Ret.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h v)).vcomp v)) :=
      (Pseudofunctor.StrongTrans.whiskerLeft _
        ⟨(Pseudofunctor.StrongTrans.associator _ _ _).inv.as⟩).as
    have s5 : Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom e0.hom).vcomp
          ((Ret.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h v)).vcomp v))
        ((ofPresheafHom e0.hom).vcomp
          ((ofPresheafHom Ret.toBase).vcomp v)) :=
      (Pseudofunctor.StrongTrans.whiskerLeft _
        ⟨(Pseudofunctor.StrongTrans.whiskerRight
          Ret.bicategoricalEquivalenceToBase.hom v).as⟩).as
    have s6 : Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom e0.hom).vcomp
          ((ofPresheafHom Ret.toBase).vcomp v))
        (((ofPresheafHom e0.hom).vcomp (ofPresheafHom Ret.toBase)).vcomp v) :=
      (Pseudofunctor.StrongTrans.associator _ _ _).inv.as
    have s7 : Pseudofunctor.StrongTrans.Modification
        (((ofPresheafHom e0.hom).vcomp (ofPresheafHom Ret.toBase)).vcomp v)
        ((ofPresheafHom (e0.hom ≫ Ret.toBase)).vcomp v) :=
      (Pseudofunctor.StrongTrans.whiskerRight
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp e0.hom Ret.toBase).inv v).as
    rw [he0] at s7
    exact ⟨s1.vcomp (s2.vcomp (s3.vcomp (s4.vcomp (s5.vcomp (s6.vcomp s7)))))⟩
  refine ⟨P, gP, (ofPresheafHom e0.hom).vcomp
      (Ret.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h v)),
    hgPet, hgPsep, ?_, ⟨Ret, e0, he0, ⟨?_⟩⟩, hsquare⟩
  · intro T t
    obtain ⟨_, _, hw⟩ := hvP_rep
    obtain ⟨R1, Z, e1, p, hp1, hp2, hp3, hp4, hp5⟩ := hw T t
    exact ⟨R1, Z, e1, p, hp1, hp2, hp3, hp4, hp5⟩
  · exact { app := fun _ => 𝟙 _ }

end HodgeAtoms.Stack
