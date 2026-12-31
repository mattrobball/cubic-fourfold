module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.representable_flat_of_flat_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

namespace HodgeAtoms

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedVariables false in
/-- Under a flat representable 2-cartesian base change, the projection `h'` to the original source is flat in the native sense. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.stack_cotangent_flat_base_change_dm_and_flat_flat"]
theorem stackCotangentFlatBaseChange_dm_and_flat_flat
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hrep : IsRepresentableWith (fun _ _ _ => True) h)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h)
    (hflat : IsFlatMorphismDMStacks h ∨ IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h)
    (hcart : ∀ T : AlgebraicGeometry.Scheme.{u},
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app ⟨op T⟩).toFunctor (h.app ⟨op T⟩).toFunctor
        (X'.toSchPseudofunctor.obj ⟨op T⟩)).obj
        ({ fst := (h'.app ⟨op T⟩).toFunctor
           snd := (f'.app ⟨op T⟩).toFunctor
           iso := Cat.Hom.toNatIso
             { hom := comm.hom.as.app ⟨op T⟩
               inv := comm.inv.as.app ⟨op T⟩
               hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩) comm.hom_inv_id
               inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩) comm.inv_hom_id } } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (f.app ⟨op T⟩).toFunctor (h.app ⟨op T⟩).toFunctor
            (X'.toSchPseudofunctor.obj ⟨op T⟩))).IsEquivalence) :
    IsFlatMorphismDMStacks h' := by
  have hflatRep : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h := by
    cases hflat with
    | inl hnative =>
      exact representableFlat_of_isFlatMorphismDMStacks hrep hnative
    | inr hvia =>
      exact hvia
  let Z : StackInGroupoids.{u} := StackInGroupoids.twoFiberProduct f h
  let e : X'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h h' f' comm
  have hfst : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) :=
    twoFiberProductFst_isRepresentableWith_gen f h X.isGroupoid S'.isGroupoid hflatRep
  have he : StackInGroupoids.Hom.IsFiberwiseEquiv e := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    have hc := hcart T
    show ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h h' f' comm).app
      ⟨op T⟩).toFunctor.IsEquivalence
    rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
    exact hc
  have hcomp := IsRepresentableWith.precomp_fiberwiseEquiv e he
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) hfst
  have hrep' : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h' :=
    isRepresentableWith_of_iso
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f h h' f' comm) hcomp
  intro T t U p hpE hpS
  obtain ⟨R, hRflat⟩ := hrep'.2.2 T t
  let eqv := R.bicategoricalEquivalence
  have hqE : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) (p ≫ eqv.inv) :=
    isRepresentableWith_postcomp_of_equivalenceData hpE eqv.inv eqv.hom
      eqv.counit eqv.unit.symm
  have hqS : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Surjective) (p ≫ eqv.inv) :=
    isRepresentableWith_postcomp_of_equivalenceData hpS eqv.inv eqv.hom
      eqv.counit eqv.unit.symm
  let q := p ≫ eqv.inv
  let a : yoneda.obj U ⟶ R.space := homOfStrongTrans q
  let sndMap := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h' t
  have hhom : homOfStrongTrans (p ≫ sndMap) = a ≫ R.toBase := by
    have hIso : (p ≫ sndMap) ≅ ofPresheafHom (a ≫ R.toBase) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) p
          ((Bicategory.leftUnitor (B := SchPseudofunctor.{u}) sndMap).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eqv.counit.symm sndMap) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) p (eqv.inv ≫ eqv.hom) sndMap).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Bicategory.associator (B := SchPseudofunctor.{u}) p eqv.inv eqv.hom).symm sndMap ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) q eqv.hom sndMap ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q
          R.bicategoricalEquivalenceToBase ≪≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (mapNatTransHomOfStrongTransIso q) (ofPresheafHom R.toBase)).symm ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp a R.toBase).symm
    exact ((homOfStrongTrans_functorial (C := AlgebraicGeometry.Scheme.{u})).2.2 hIso).trans (by
      ext b x
      rfl)
  have ha : EtaleAtlas a := by
    have hr : yoneda.relativelyRepresentable a :=
      R.isAlgebraicSpace.representableDiagonal.relativelyRepresentable a
    have etale_of_yoneda {A B : AlgebraicGeometry.Scheme.{u}} {φ : A ⟶ B}
        (hφ : HoldsViaSome @AlgebraicGeometry.Etale (yoneda.map φ)) :
        AlgebraicGeometry.Etale φ := by
      obtain ⟨π, hπ⟩ := hφ
      let e : π.U ⟶ A := yoneda.preimage π.a
      have he_map : yoneda.map e = π.a := yoneda.map_preimage _
      have hatlas : EtaleAtlas (yoneda.map e) := by simpa [he_map] using π.isEtaleAtlas
      obtain ⟨hE, hS⟩ := (etaleAtlas_yoneda_map_iff e).mp hatlas
      have : AlgebraicGeometry.Etale e := hE
      have : AlgebraicGeometry.Surjective e := hS
      have hcomp_eq : yoneda.preimage (π.a ≫ yoneda.map φ) = e ≫ φ := by
        apply yoneda.map_injective
        simp [he_map]
      have : AlgebraicGeometry.Etale (e ≫ φ) := by simpa [hcomp_eq] using hπ
      have : AlgebraicGeometry.LocallyOfFinitePresentation φ :=
        AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_surjective e φ
      exact AlgebraicGeometry.Etale.of_comp_surjective e φ
    have surj_of_yoneda {A B : AlgebraicGeometry.Scheme.{u}} {φ : A ⟶ B}
        (hφ : HoldsViaSome @AlgebraicGeometry.Surjective (yoneda.map φ)) :
        AlgebraicGeometry.Surjective φ := by
      obtain ⟨π, hπ⟩ := hφ
      let e : π.U ⟶ A := yoneda.preimage π.a
      have he_map : yoneda.map e = π.a := yoneda.map_preimage _
      have hcomp_eq : yoneda.preimage (π.a ≫ yoneda.map φ) = e ≫ φ := by
        apply yoneda.map_injective
        simp [he_map]
      have hcomp : AlgebraicGeometry.Surjective (e ≫ φ) := by simpa [hcomp_eq] using hπ
      refine ⟨fun y => ?_⟩
      obtain ⟨w, hw⟩ := hcomp.surj y
      exact ⟨e w, by simpa [AlgebraicGeometry.Scheme.Hom.comp_apply] using hw⟩
    have holds_yoneda {P : MorphismProperty AlgebraicGeometry.Scheme.{u}}
        (hq : IsRepresentableWith (HoldsViaSome P) q)
        {S : AlgebraicGeometry.Scheme.{u}} (g : yoneda.obj S ⟶ R.space) :
        HoldsViaSome P (yoneda.map (hr.snd g)) := by
      let X : AlgSpace.{u} := AlgSpace.ofScheme.obj U
      let Y : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
      let tS : StackInGroupoids.Hom (schemeStack S) (ofAlgSpace Y) := ofPresheafHom g
      let m : StackInGroupoids.Hom (ofAlgSpace X) (ofAlgSpace Y) := q
      let Psch : AlgebraicGeometry.Scheme.{u} := hr.pullback g
      let fstP : Psch ⟶ U := hr.fst' g
      let sndP : Psch ⟶ S := hr.snd g
      have hpb : IsPullback (yoneda.map fstP) (yoneda.map sndP) a g := hr.isPullback' g
      obtain ⟨Rsch, eSpace, hto⟩ := exists_spaceRep_toBase_eq
        (X := X) (Y := Y) (m := m) (T := S) (t := tS)
        (P := yoneda.obj Psch) (IsAlgebraicSpace.yoneda_obj Psch) hpb
      obtain ⟨Rq, hRq⟩ := hq.2.2 S tS
      obtain ⟨isoRS, hisoRS⟩ := space_representation_iso_over_base Rq Rsch
      obtain ⟨π, hπ⟩ := hRq
      let πS : EtalePresentation Rsch.space :=
        ⟨π.U, π.a ≫ isoRS.hom, π.isEtaleAtlas.comp_iso isoRS⟩
      have hEq : πS.a ≫ Rsch.toBase = π.a ≫ Rq.toBase := by
        simp [πS, Category.assoc, hisoRS]
      have hπS : P (yoneda.preimage (πS.a ≫ Rsch.toBase)) := by
        rw [hEq]
        exact hπ
      let πY : EtalePresentation (yoneda.obj Psch) :=
        ⟨πS.U, πS.a ≫ eqToHom eSpace, πS.isEtaleAtlas.comp_iso (eqToIso eSpace)⟩
      refine ⟨πY, ?_⟩
      have hcomp : πY.a ≫ yoneda.map sndP = πS.a ≫ Rsch.toBase := by
        simp [πY, hto, Category.assoc]
      rw [hcomp]
      exact hπS
    refine EtaleAtlas.of_snd hr ?_ ?_
    · intro S g
      exact etale_of_yoneda (holds_yoneda hqE g)
    · intro S g
      exact surj_of_yoneda (holds_yoneda hqS g)
  have hEvery : HoldsViaEvery @AlgebraicGeometry.Flat R.toBase :=
    (holdsViaSome_iff_holdsViaEvery (P := @AlgebraicGeometry.Flat)
      (Or.inr (Or.inr (Or.inl rfl))) R.isAlgebraicSpace R.toBase).mp hRflat
  have hvcomp : homOfStrongTrans (p.vcomp sndMap) = homOfStrongTrans (p ≫ sndMap) := by
    ext b x
    rfl
  rw [hvcomp, hhom]
  exact hEvery ⟨U, a, ha⟩

end HodgeAtoms
