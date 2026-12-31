module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.locally_of_finite_presentation.ring_source_descent_finite_presentation.faithfully_flat_finite_presentation_approximation
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.dm_etale_atlas_criterion.smooth_unramified_slicing
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.dm_etale_atlas_criterion.etale_locus_descent_of_smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.dm_etale_atlas_criterion.dm_of_pointwise_etale_charts
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.Stack.transport
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_fibre_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.representation_qs_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_uc.composite_representation_of_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.compFibreToBaseRestrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.space_rep_of_modification

/-!
# Finite type, Deligne–Mumford, separated and proper stacks

The points, point topology, base-changed points and the finite-type, Deligne–Mumford, separated,
universally closed and proper notions for stacks (over all schemes; the relative notions for
stacks over a base scheme `B`), quasi-compact and quasi-separated morphisms of pseudofunctors,
the isomorphism presheaf `Isom_T(a, b)`, 2-cartesian squares of groupoid-valued pseudofunctors,
and the criteria relating them.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v u₁ v₁

attribute [local instance] CategoryTheory.uliftCategory

/-- The map of a smooth atlas on point spaces is continuous, open and surjective; for an
algebraic space the stack point space with its topology recovers the algebraic-space point
space. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.points_atlas_and_space_agreement"]
theorem points_atlas_and_space_agreement :
    (∀ X : AlgSpace.{u},
      Nonempty (@Homeomorph (Points X.obj)
        (dmFiniteTypeProperStacks.points (ofAlgSpace X)) inferInstance
        (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace X)))) ∧
    (∀ {X : StackInGroupoids.{u}} (A : SmoothAtlas X.toSchPseudofunctor),
      let f : A.U → dmFiniteTypeProperStacks.points X :=
        dmFiniteTypeProperStacks.pointOfScheme X A.U A.map
      @Continuous _ _ inferInstance (dmFiniteTypeProperStacks.pointsTopology X) f ∧
        @IsOpenMap _ _ inferInstance (dmFiniteTypeProperStacks.pointsTopology X) f ∧
        Function.Surjective f) := by
  constructor
  · intro X
    let toFun : Points X.obj → StackPoints (ofAlgSpace X) :=
      Points.lift (fun a : FieldPoint X.obj =>
        (Quot.mk _ ⟨a.S, a.isSpecOfField,
          (show ULift.{u + 1} (Discrete (X.obj.obj (op a.S))) from ⟨⟨a.x⟩⟩)⟩ :
          StackPoints (ofAlgSpace X))) (by
        rintro a b ⟨L, hL, i, j, h⟩
        have sub : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} X.obj).obj (.mk (op L))} (p q : M ⟶ N), p = q :=
          fun p q => Subsingleton.elim p q
        exact Quot.sound ⟨L, hL, i, j, ⟨⟨homOfEq X.obj h, homOfEq X.obj h.symm, sub _ _, sub _ _⟩⟩⟩)
    let invFun : StackPoints (ofAlgSpace X) → Points X.obj :=
      Quot.lift (fun a =>
        Points.mk (⟨a.S, a.isSpecOfField, pt X.obj a.x⟩ : FieldPoint X.obj)) (by
        rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
        exact Points.sound ⟨L, hL, i, j, hom_eq X.obj e.hom⟩)
    have hleft : Function.LeftInverse invFun toFun := by
      refine Points.ind fun a => ?_
      cases a
      dsimp only [toFun, invFun]
      erw [Points.lift_mk]; rfl
    have hright : Function.RightInverse invFun toFun := by
      refine Quot.ind fun a => ?_
      rcases a with ⟨S, hS, ⟨⟨x⟩⟩⟩
      dsimp only [toFun, invFun, Quot.lift_mk]
      erw [Points.lift_mk]; rfl
    have hcontTo : @Continuous _ _ inferInstance (StackPoints.instTopologicalSpace (ofAlgSpace X))
        toFun := by
      refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
      rw [continuous_coinduced_dom]
      let p : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace X) :=
        CategoryTheory.Pseudofunctor.ofPresheafMap u
      have hfun : (toFun ∘ fun y => Points.map u (schemePoint U y)) = StackPoints.ofScheme p := by
        funext y
        simp only [Function.comp_apply, HodgeAtoms.Stack.schemePoint_eq, Points.map_mk]
        change toFun (Points.mk ⟨Spec (U.residueField y),
          ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          u.app (op (Spec (U.residueField y))) (U.fromSpecResidueField y)⟩) =
          Quot.mk _ ⟨Spec (U.residueField y),
            ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            ⟨⟨X.obj.map (U.fromSpecResidueField y).op (u.app (op U) (𝟙 U))⟩⟩⟩
        have hnat := NatTrans.naturality_apply u (U.fromSpecResidueField y).op (𝟙 U)
        have hcomp : (yoneda.obj U).map (U.fromSpecResidueField y).op (𝟙 U) =
            U.fromSpecResidueField y := by
          change U.fromSpecResidueField y ≫ 𝟙 U = U.fromSpecResidueField y
          exact Category.comp_id _
        rw [hcomp] at hnat
        dsimp only [toFun]
        erw [Points.lift_mk, hnat]
      rw [hfun]
      exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := p) continuous_coinduced_rng)
    have hcontInv : @Continuous _ _ (StackPoints.instTopologicalSpace (ofAlgSpace X)) inferInstance
        invFun := by
      refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun p => ?_
      rw [continuous_coinduced_dom]
      let u : yoneda.obj U ⟶ X.obj := homOfStrongTrans p
      have hfun : (invFun ∘ StackPoints.ofScheme p) =
          fun y => Points.map u (schemePoint U y) := by
        funext y
        simp only [Function.comp_apply, HodgeAtoms.Stack.schemePoint_eq, Points.map_mk]
        change Points.mk (⟨Spec (U.residueField y),
          ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          X.obj.map (U.fromSpecResidueField y).op (u.app (op U) (𝟙 U))⟩ : FieldPoint X.obj) =
          Points.mk ⟨Spec (U.residueField y),
            ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            u.app (op (Spec (U.residueField y))) (U.fromSpecResidueField y)⟩
        have hnat := NatTrans.naturality_apply u (U.fromSpecResidueField y).op (𝟙 U)
        have hcomp : (yoneda.obj U).map (U.fromSpecResidueField y).op (𝟙 U) =
            U.fromSpecResidueField y := by
          change U.fromSpecResidueField y ≫ 𝟙 U = U.fromSpecResidueField y
          exact Category.comp_id _
        rw [hcomp] at hnat
        rw [hnat]
      rw [hfun]
      exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := u) continuous_coinduced_rng)
    exact ⟨@Homeomorph.mk _ _ inferInstance (StackPoints.instTopologicalSpace (ofAlgSpace X))
      ⟨toFun, invFun, hleft, hright⟩ hcontTo hcontInv⟩
  · intro X A
    have hfield : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
      intro S hS
      obtain ⟨K, hK, ⟨e⟩⟩ := hS
      let _ := hK.toField
      let e : S ≅ Spec (CommRingCat.of K) := e
      refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
      rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
        Subsingleton.elim (e.hom a) (e.hom b)]
    have hres : ∀ {S Y : Scheme.{u}}, IsSpecOfField S → ∀ f : S ⟶ Y,
        ∃ (y : Y) (k : S ⟶ Spec (Y.residueField y)), k ≫ Y.fromSpecResidueField y = f := by
      intro S Y hS f
      obtain ⟨K, hK, ⟨e⟩⟩ := hS
      let _ := hK.toField
      have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y (e.inv ≫ f)
      exact ⟨_, e.hom ≫ Spec.map _, by rw [Category.assoc, h, Iso.hom_inv_id_assoc]⟩
    have hpullIso : ∀ {S₁ S₂ S₃ : Scheme.{u}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃)
        (x : X.toSchPseudofunctor.obj (.mk (op S₃))),
        (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ≅
        (X.toSchPseudofunctor.map (f ≫ g).op.toLoc).toFunctor.obj x := fun f g x =>
      (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp g.op.toLoc f.op.toLoc)).symm.app x
    have hschemeNat : ∀ {U S : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) X)
        (v : S ⟶ U),
        (X.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          ((p.app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) ≅
        (p.app (.mk (op S))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨v⟩⟩) := by
      intro U S p v
      refine (Cat.Hom.toNatIso (p.naturality v.op.toLoc)).symm.app
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) ≪≫
        (p.app (.mk (op S))).toFunctor.mapIso
          (eqToIso (congrArg (fun m : S ⟶ U => (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨m⟩⟩))
            (Category.comp_id v)))
    have hrelEquiv : Equivalence (fun a b : StackFieldPoint X.toSchPseudofunctor =>
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
          Nonempty ((X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
            (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)) := by
      refine ⟨fun a => ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩,
        fun ⟨L, hL, i, j, ⟨e⟩⟩ => ⟨L, hL, j, i, ⟨e.symm⟩⟩, ?_⟩
      rintro a b c ⟨L₁, hL₁, i₁, j₁, ⟨e₁⟩⟩ ⟨L₂, hL₂, i₂, j₂, ⟨e₂⟩⟩
      have : Subsingleton b.S := (hfield b.isSpecOfField).1
      have : Nonempty L₁ := (hfield hL₁).2
      have : Nonempty L₂ := (hfield hL₂).2
      have : Surjective j₁ := ⟨fun s => ⟨Classical.arbitrary L₁, Subsingleton.elim _ _⟩⟩
      have : Surjective (pullback.snd j₁ i₂) := inferInstance
      obtain ⟨p, -⟩ := (pullback.snd j₁ i₂).surjective (Classical.arbitrary L₂)
      let P : Scheme.{u} := pullback j₁ i₂
      let L : Scheme.{u} := Spec (P.residueField p)
      have hL : IsSpecOfField L := ⟨P.residueField p, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let k₁ : L ⟶ L₁ := P.fromSpecResidueField p ≫ pullback.fst j₁ i₂
      let k₂ : L ⟶ L₂ := P.fromSpecResidueField p ≫ pullback.snd j₁ i₂
      have hcond : k₁ ≫ j₁ = k₂ ≫ i₂ := by
        simp only [k₁, k₂, Category.assoc, pullback.condition]
      refine ⟨L, hL, k₁ ≫ i₁, k₂ ≫ j₂, ⟨?_⟩⟩
      exact (hpullIso k₁ i₁ a.x).symm ≪≫
        (X.toSchPseudofunctor.map k₁.op.toLoc).toFunctor.mapIso e₁ ≪≫
        hpullIso k₁ j₁ b.x ≪≫
        eqToIso (by rw [hcond]) ≪≫
        (hpullIso k₂ i₂ b.x).symm ≪≫
        (X.toSchPseudofunctor.map k₂.op.toLoc).toFunctor.mapIso e₂ ≪≫
        hpullIso k₂ j₂ c.x
    have hquot_exact : ∀ {a b : StackFieldPoint X.toSchPseudofunctor},
        (Quot.mk _ a : StackPoints X) = Quot.mk _ b →
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
          Nonempty ((X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
            (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
      intro a b h
      have hgen := Quot.eq.1 h
      clear h
      induction hgen with
      | rel _ _ hr => exact hr
      | refl _ => exact hrelEquiv.refl _
      | symm _ _ _ ih => exact hrelEquiv.symm ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact hrelEquiv.trans ih₁ ih₂
    refine ⟨continuous_iSup_rng (i := A.U) (continuous_iSup_rng (i := A.map) continuous_coinduced_rng),
      ?_, ?_⟩
    · -- IsOpenMap
      intro V hV
      change @IsOpen (StackPoints X) (StackPoints.instTopologicalSpace X)
        (StackPoints.ofScheme A.map '' V)
      rw [isOpen_iSup_iff]
      intro T
      rw [isOpen_iSup_iff]
      intro t
      rw [isOpen_coinduced]
      obtain ⟨R, π, hsm⟩ := A.isSmooth.2.2 T t
      let g : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
      let h : π.U ⟶ A.U := yoneda.preimage (π.a ≫ R.toSource)
      have hg_eq : yoneda.map g = π.a ≫ R.toBase := yoneda.map_preimage _
      have hh_eq : yoneda.map h = π.a ≫ R.toSource := yoneda.map_preimage _
      have : Smooth g := hsm
      have : Flat g := inferInstance
      have : LocallyOfFinitePresentation g := inferInstance
      have : UniversallyOpen g := UniversallyOpen.of_flat g
      have hpre : StackPoints.ofScheme t ⁻¹' (StackPoints.ofScheme A.map '' V) =
          g '' (h ⁻¹' V) := by
        ext y
        constructor
        · rintro ⟨u, huV, huEq⟩
          obtain ⟨L, hL, i, j, ⟨e⟩⟩ := hquot_exact huEq.symm
          let fi : L ⟶ T := i ≫ T.fromSpecResidueField y
          let fj : L ⟶ A.U := j ≫ A.U.fromSpecResidueField u
          have e' : (A.map.app (.mk (op L))).toFunctor.obj ⟨⟨fj⟩⟩ ≅
              (t.app (.mk (op L))).toFunctor.obj ⟨⟨fi⟩⟩ :=
            (hschemeNat A.map fj).symm ≪≫
              (hpullIso j (A.U.fromSpecResidueField u) _).symm ≪≫
              e.symm ≪≫
              hpullIso i (T.fromSpecResidueField y) _ ≪≫
              hschemeNat t fi
          let c : CategoricalPullback (A.map.app (.mk (op L))).toFunctor
              (t.app (.mk (op L))).toFunctor :=
            ⟨(show ULift.{u + 1} (Discrete (L ⟶ A.U)) from ⟨⟨fj⟩⟩),
             (show ULift.{u + 1} (Discrete (L ⟶ T)) from ⟨⟨fi⟩⟩), e'⟩
          have : (R.equiv (op L)).IsEquivalence := R.isEquivalence (op L)
          let rObj := (R.equiv (op L)).asEquivalence.inverse.obj c
          let r : R.space.obj (op L) := pt R.space rObj
          let rc := (R.equiv (op L)).asEquivalence.counitIso.app c
          have hr_fst : R.toSource.app (op L) r = fj := hom_eq (yoneda.obj A.U) rc.hom.fst
          have hr_snd : R.toBase.app (op L) r = fi := hom_eq (yoneda.obj T) rc.hom.snd
          obtain ⟨W, w, wU, hpb⟩ := π.isEtaleAtlas.etale.1 (yonedaEquiv.symm r)
          have hwSurj : Surjective w := π.isEtaleAtlas.surjective.2 (yonedaEquiv.symm r) wU w hpb
          obtain ⟨l₀⟩ := (hfield hL).2
          obtain ⟨w₀, hw₀⟩ := hwSurj.1 l₀
          let uW : W ⟶ π.U := yoneda.preimage wU
          have huW_eq : yoneda.map uW = wU := yoneda.map_preimage _
          have hcondW : uW ≫ h = w ≫ fj := by
            apply Functor.map_injective yoneda
            calc yoneda.map (uW ≫ h) = wU ≫ π.a ≫ R.toSource := by
                  rw [Functor.map_comp, huW_eq, hh_eq]
              _ = (wU ≫ π.a) ≫ R.toSource := by rw [Category.assoc]
              _ = (yoneda.map w ≫ yonedaEquiv.symm r) ≫ R.toSource := by rw [hpb.w]
              _ = yoneda.map w ≫ (yonedaEquiv.symm r ≫ R.toSource) := by rw [Category.assoc]
              _ = yoneda.map w ≫ yoneda.map fj := by
                  congr 1
                  apply yonedaEquiv.injective
                  simpa [yonedaEquiv_comp, yonedaEquiv] using hr_fst
              _ = yoneda.map (w ≫ fj) := (Functor.map_comp _ _ _).symm
          have hcondT : uW ≫ g = w ≫ fi := by
            apply Functor.map_injective yoneda
            calc yoneda.map (uW ≫ g) = wU ≫ π.a ≫ R.toBase := by
                  rw [Functor.map_comp, huW_eq, hg_eq]
              _ = (wU ≫ π.a) ≫ R.toBase := by rw [Category.assoc]
              _ = (yoneda.map w ≫ yonedaEquiv.symm r) ≫ R.toBase := by rw [hpb.w]
              _ = yoneda.map w ≫ (yonedaEquiv.symm r ≫ R.toBase) := by rw [Category.assoc]
              _ = yoneda.map w ≫ yoneda.map fi := by
                  congr 1
                  apply yonedaEquiv.injective
                  simpa [yonedaEquiv_comp, yonedaEquiv] using hr_snd
              _ = yoneda.map (w ≫ fi) := (Functor.map_comp _ _ _).symm
          refine ⟨uW w₀, ?_, ?_⟩
          · change h (uW w₀) ∈ V
            rw [← Scheme.Hom.comp_apply, hcondW, Scheme.Hom.comp_apply]
            have : fj (w w₀) = u := by
              change (j ≫ A.U.fromSpecResidueField u) (w w₀) = u
              rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
            rw [this]
            exact huV
          · rw [← Scheme.Hom.comp_apply, hcondT, Scheme.Hom.comp_apply]
            change (i ≫ T.fromSpecResidueField y) (w w₀) = y
            rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
        · rintro ⟨w, hwV, rfl⟩
          refine ⟨h w, hwV, ?_⟩
          let L : Scheme.{u} := Spec (π.U.residueField w)
          have hL : IsSpecOfField L := ⟨π.U.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
          let k : L ⟶ π.U := π.U.fromSpecResidueField w
          obtain ⟨u', ku, hku⟩ := hres hL (k ≫ h)
          obtain ⟨y', ky, hky⟩ := hres hL (k ≫ g)
          have hw : k (default : Spec (π.U.residueField w)) = w :=
            Scheme.fromSpecResidueField_apply w default
          have hu' : u' = h w := by
            have h1 := congrArg (fun φ : L ⟶ A.U => φ (default : Spec (π.U.residueField w))) hku
            simpa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hw] using h1
          have hy' : y' = g w := by
            have h1 := congrArg (fun φ : L ⟶ T => φ (default : Spec (π.U.residueField w))) hky
            simpa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hw] using h1
          subst hu'; subst hy'
          let r : R.space.obj (op L) := π.a.app (op L) k
          let c := (R.equiv (op L)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op L))) from ⟨⟨r⟩⟩)
          have hcfst : pt (yoneda.obj A.U) c.fst = k ≫ h := by
            change (π.a ≫ R.toSource).app (op L) k = k ≫ h
            rw [← hh_eq]
            rfl
          have hcsnd : pt (yoneda.obj T) c.snd = k ≫ g := by
            change (π.a ≫ R.toBase).app (op L) k = k ≫ g
            rw [← hg_eq]
            rfl
          have hcfst_eq : (show (schemeStack A.U).toSchPseudofunctor.obj (.mk (op L)) from
              ⟨⟨k ≫ h⟩⟩) = c.fst :=
            pt_injective (P := yoneda.obj A.U) hcfst.symm
          have hcsnd_eq : c.snd = (show (schemeStack T).toSchPseudofunctor.obj (.mk (op L)) from
              ⟨⟨k ≫ g⟩⟩) :=
            pt_injective (P := yoneda.obj T) hcsnd
          refine Quot.sound ⟨L, hL, ku, ky, ⟨?_⟩⟩
          refine hpullIso ku (A.U.fromSpecResidueField (h w)) _ ≪≫
            eqToIso (by rw [hku]) ≪≫
            hschemeNat A.map (k ≫ h) ≪≫
            (A.map.app (.mk (op L))).toFunctor.mapIso (eqToIso hcfst_eq) ≪≫
            c.iso ≪≫
            (t.app (.mk (op L))).toFunctor.mapIso (eqToIso hcsnd_eq) ≪≫
            (hschemeNat t (k ≫ g)).symm ≪≫
            eqToIso (by rw [hky]) ≪≫
            (hpullIso ky (T.fromSpecResidueField (g w)) _).symm
      rw [hpre]
      exact g.isOpenMap _ (hV.preimage h.continuous)
    · -- Surjective
      refine Quot.ind fun ⟨S, hS, x⟩ => ?_
      let t : StackInGroupoids.Hom (schemeStack S) X := pointTrans X.toSchPseudofunctor S x
      obtain ⟨R, π, hsurj⟩ := A.isSurjective.2.2 S t
      let g : π.U ⟶ S := yoneda.preimage (π.a ≫ R.toBase)
      let h : π.U ⟶ A.U := yoneda.preimage (π.a ≫ R.toSource)
      have hg_eq : yoneda.map g = π.a ≫ R.toBase := yoneda.map_preimage _
      have hh_eq : yoneda.map h = π.a ≫ R.toSource := yoneda.map_preimage _
      obtain ⟨s₀⟩ := (hfield hS).2
      obtain ⟨w, -⟩ := hsurj.1 s₀
      refine ⟨h w, ?_⟩
      let L : Scheme.{u} := Spec (π.U.residueField w)
      have hL : IsSpecOfField L := ⟨π.U.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let k : L ⟶ π.U := π.U.fromSpecResidueField w
      obtain ⟨u', ku, hku⟩ := hres hL (k ≫ h)
      have hw : k (default : Spec (π.U.residueField w)) = w :=
        Scheme.fromSpecResidueField_apply w default
      have hu' : u' = h w := by
        have h1 := congrArg (fun φ : L ⟶ A.U => φ (default : Spec (π.U.residueField w))) hku
        simpa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hw] using h1
      subst hu'
      let r : R.space.obj (op L) := π.a.app (op L) k
      let c := (R.equiv (op L)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op L))) from ⟨⟨r⟩⟩)
      have hcfst : pt (yoneda.obj A.U) c.fst = k ≫ h := by
        change (π.a ≫ R.toSource).app (op L) k = k ≫ h
        rw [← hh_eq]
        rfl
      have hcsnd : pt (yoneda.obj S) c.snd = k ≫ g := by
        change (π.a ≫ R.toBase).app (op L) k = k ≫ g
        rw [← hg_eq]
        rfl
      have hcfst_eq : (show (schemeStack A.U).toSchPseudofunctor.obj (.mk (op L)) from
          ⟨⟨k ≫ h⟩⟩) = c.fst :=
        pt_injective (P := yoneda.obj A.U) hcfst.symm
      have hcsnd_eq : c.snd = (show (schemeStack S).toSchPseudofunctor.obj (.mk (op L)) from
          ⟨⟨k ≫ g⟩⟩) :=
        pt_injective (P := yoneda.obj S) hcsnd
      refine Quot.sound ⟨L, hL, ku, k ≫ g, ⟨?_⟩⟩
      refine hpullIso ku (A.U.fromSpecResidueField (h w)) _ ≪≫
        eqToIso (by rw [hku]) ≪≫
        hschemeNat A.map (k ≫ h) ≪≫
        (A.map.app (.mk (op L))).toFunctor.mapIso (eqToIso hcfst_eq) ≪≫
        c.iso ≪≫
        (t.app (.mk (op L))).toFunctor.mapIso (eqToIso hcsnd_eq)

/-- For any two smooth atlases of an algebraic stack over B, local finite type of the
structure map transfers. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.finite_type_atlas_lft_transfer"]
theorem finite_type_atlas_lft_transfer {B : Scheme.{u}} (𝒳 : StackOver B)
    (h𝒳 : IsAlgebraicStack 𝒳.X) (A1 A2 : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (h1 : LocallyOfFiniteType (𝒳.str ((A1.map.app (.mk (op A1.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A1.U ⟶ A1.U)) from ⟨⟨𝟙 A1.U⟩⟩)))) :
    LocallyOfFiniteType (𝒳.str ((A2.map.app (.mk (op A2.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A2.U ⟶ A2.U)) from ⟨⟨𝟙 A2.U⟩⟩))) := by
  classical
  let _ := h𝒳
  -- Step 1: LocallyOfFiniteType descends along precomposition by a flat, locally of finite
  -- presentation, surjective morphism of schemes.
  have lft_of_fppf_comp : ∀ {W U V : Scheme.{u}} (e : W ⟶ U) (f : U ⟶ V),
      Flat e → LocallyOfFinitePresentation e → Surjective e →
      LocallyOfFiniteType (e ≫ f) → LocallyOfFiniteType f := by
    have affineCase : ∀ {W U V : Scheme.{u}} [IsAffine U] [IsAffine V]
        (e : W ⟶ U) (f : U ⟶ V),
        Flat e → LocallyOfFinitePresentation e → Surjective e →
        LocallyOfFiniteType (e ≫ f) → LocallyOfFiniteType f := by
      intro W U V _ _ e f hflat hlfp hsurj hcomp
      have : Flat e := hflat
      have : LocallyOfFinitePresentation e := hlfp
      let 𝒰 := W.affineCover
      let g (i : 𝒰.I₀) : 𝒰.X i ⟶ U := 𝒰.f i ≫ e
      have hopen (i : 𝒰.I₀) : IsOpen (Set.range (g i)) := by
        have : Flat (g i) := by dsimp [g]; infer_instance
        have : LocallyOfFinitePresentation (g i) := by dsimp [g]; infer_instance
        have : UniversallyOpen (g i) := UniversallyOpen.of_flat (g i)
        exact (g i).isOpenMap.isOpen_range
      have hcover : Set.univ ⊆ ⋃ i, Set.range (g i) := by
        intro x _
        obtain ⟨w, hw⟩ := hsurj.surj x
        obtain ⟨i, y, hy⟩ := 𝒰.exists_eq w
        exact Set.mem_iUnion.mpr ⟨i, ⟨y, by change e (𝒰.f i y) = x; rw [hy, hw]⟩⟩
      obtain ⟨t, ht⟩ :=
        isCompact_univ.elim_finite_subcover (fun i : 𝒰.I₀ => Set.range (g i)) hopen hcover
      let J := {i : 𝒰.I₀ // i ∈ t}
      have : Finite J := inferInstance
      let a : (∐ fun i : J => 𝒰.X i.1) ⟶ U := Limits.Sigma.desc fun i : J => g i.1
      have : IsAffine (∐ fun i : J => 𝒰.X i.1) := inferInstance
      have hrange : ⋃ i : J, Set.range (g i.1) = Set.univ := by
        apply Set.eq_univ_iff_forall.mpr
        intro x
        have hx := ht (Set.mem_univ x)
        simp only [Set.mem_iUnion] at hx
        rcases hx with ⟨i, hi, y, hy⟩
        exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ⟨y, hy⟩⟩
      have haS : Surjective a := Surjective.sigmaDesc_of_union_range_eq_univ hrange
      have : IsZariskiLocalAtSource @Flat :=
        HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
      have : IsZariskiLocalAtSource @LocallyOfFinitePresentation :=
        HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
      have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
        HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
      have haFlat : Flat a := by
        let 𝒱 := sigmaOpenCover (fun i : J => 𝒰.X i.1)
        rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) 𝒱]
        intro i
        have hcomp_i : 𝒱.f i ≫ a = g i.1 := by
          change Limits.Sigma.ι (fun i : J => 𝒰.X i.1) i ≫ a = g i.1
          simp [a, g]
        rw [hcomp_i]
        exact IsZariskiLocalAtSource.comp hflat (𝒰.f i.1)
      have haLFP : LocallyOfFinitePresentation a := by
        let 𝒱 := sigmaOpenCover (fun i : J => 𝒰.X i.1)
        rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation) 𝒱]
        intro i
        have hcomp_i : 𝒱.f i ≫ a = g i.1 := by
          change Limits.Sigma.ι (fun i : J => 𝒰.X i.1) i ≫ a = g i.1
          simp [a, g]
        rw [hcomp_i]
        exact IsZariskiLocalAtSource.comp hlfp (𝒰.f i.1)
      have haLFT : LocallyOfFiniteType (a ≫ f) := by
        have hSigma : LocallyOfFiniteType (Limits.Sigma.desc fun i : J => g i.1 ≫ f) := by
          apply IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFiniteType)
          intro i
          exact IsZariskiLocalAtSource.comp hcomp (𝒰.f i.1)
        have hEq : a ≫ f = Limits.Sigma.desc (fun i : J => g i.1 ≫ f) := by
          apply Limits.Sigma.hom_ext
          intro i
          simp [a, g, Category.assoc]
        rwa [hEq]
      rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)] at haLFT ⊢
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at haLFT
      have hff : a.appTop.hom.FaithfullyFlat :=
        (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine a).mp ⟨haFlat, haS⟩
      have hfp : a.appTop.hom.FinitePresentation :=
        HasRingHomProperty.appTop (P := @LocallyOfFinitePresentation) _ haLFP
      obtain ⟨A₀, B₀, f₀, i, j, k, hf₀i, hjk, hf₀, hjff, -, eq, -⟩ :=
        faithfully_flat_finite_presentation_approximation _ _ _ f.appTop a.appTop hff hfp
      have hk : k.hom.FiniteType := by
        refine RingHom.FiniteType.of_comp_finiteType (f := (f₀ ≫ j).hom) ?_
        rw [← CommRingCat.hom_comp, Category.assoc, hjk, ← Category.assoc, hf₀i]
        exact haLFT
      have hi : i.hom.FiniteType := by
        let := j.hom.toAlgebra; let := i.hom.toAlgebra; let := k.hom.toAlgebra
        have : Module.FaithfullyFlat A₀ B₀ := hjff
        have : Algebra.FiniteType B₀ Γ(∐ fun i : J => 𝒰.X i.1, ⊤) := hk
        have : Algebra.FiniteType B₀ (TensorProduct A₀ B₀ Γ(U, ⊤)) :=
          Algebra.FiniteType.equiv this eq.symm
        exact Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat B₀
      rw [← hf₀i, CommRingCat.hom_comp]
      let := f₀.hom.toAlgebra
      have : Algebra.FinitePresentation Γ(V, ⊤) A₀ := hf₀
      exact hi.comp (Algebra.FiniteType.of_finitePresentation : Algebra.FiniteType Γ(V, ⊤) A₀)
    intro W U V e f hflat hlfp hsurj hcomp
    have : Flat e := hflat
    have : LocallyOfFinitePresentation e := hlfp
    have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
    have : IsZariskiLocalAtTarget @LocallyOfFiniteType :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFiniteType)
        (Q := RingHom.FiniteType)
    rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFiniteType)
      (fun i : V.affineOpens => i.1) (iSup_affineOpens_eq_top V)]
    intro v
    let f₁ := f ∣_ v.1
    let e₁ := e ∣_ (f ⁻¹ᵁ v.1)
    have he₁F : Flat e₁ := by dsimp [e₁]; infer_instance
    have he₁LFP : LocallyOfFinitePresentation e₁ := by dsimp [e₁]; infer_instance
    have he₁S : Surjective e₁ := IsZariskiLocalAtTarget.restrict hsurj (f ⁻¹ᵁ v.1)
    have hp₁ : LocallyOfFiniteType (e₁ ≫ f₁) := by
      have hcomp' : (e ≫ f) ∣_ v.1 = e₁ ≫ f₁ := by
        dsimp [e₁, f₁]
        rw [morphismRestrict_comp]
      rw [← hcomp']
      exact IsZariskiLocalAtTarget.restrict hcomp v.1
    let X := (f ⁻¹ᵁ v.1).toScheme
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) X.affineCover]
    intro i
    let j := X.affineCover.f i
    let U₂ := j.opensRange
    let e₂ := e₁ ∣_ U₂
    let f₂ := U₂.ι ≫ f₁
    have he₂F : Flat e₂ := by dsimp [e₂]; infer_instance
    have he₂LFP : LocallyOfFinitePresentation e₂ := by dsimp [e₂]; infer_instance
    have he₂S : Surjective e₂ := IsZariskiLocalAtTarget.restrict he₁S U₂
    have : IsAffine U₂.toScheme := isAffineOpen_opensRange j
    have hp₂ : LocallyOfFiniteType (e₂ ≫ f₂) := by
      have hcomp' : e₂ ≫ f₂ = (e₁ ⁻¹ᵁ U₂).ι ≫ e₁ ≫ f₁ := by
        calc e₂ ≫ f₂ = (e₁ ∣_ U₂ ≫ U₂.ι) ≫ f₁ := by simp [e₂, f₂, Category.assoc]
          _ = ((e₁ ⁻¹ᵁ U₂).ι ≫ e₁) ≫ f₁ := by rw [morphismRestrict_ι]
          _ = (e₁ ⁻¹ᵁ U₂).ι ≫ e₁ ≫ f₁ := by simp [Category.assoc]
      rw [hcomp']
      simpa [Category.assoc] using (IsZariskiLocalAtSource.comp hp₁ (e₁ ⁻¹ᵁ U₂).ι)
    have hP₂ : LocallyOfFiniteType f₂ := affineCase e₂ f₂ he₂F he₂LFP he₂S hp₂
    have hrange : Set.range j = Set.range U₂.ι := by rw [Scheme.Opens.range_ι]; rfl
    let k := IsOpenImmersion.isoOfRangeEq j U₂.ι hrange
    have hj : j = k.hom ≫ U₂.ι := by simp [k]
    change LocallyOfFiniteType (j ≫ f₁)
    rw [hj]
    simpa [f₂, Category.assoc] using IsZariskiLocalAtSource.comp hP₂ k.hom
  -- Step 2: Build the 2-fibre product of `A1` and `A2` over `𝒳.X`.
  obtain ⟨R, π, hsm⟩ := A1.isSmooth.2.2 A2.U A2.map
  let g : π.U ⟶ A2.U := yoneda.preimage (π.a ≫ R.toBase)
  let h : π.U ⟶ A1.U := yoneda.preimage (π.a ≫ R.toSource)
  have hg_eq : yoneda.map g = π.a ≫ R.toBase := yoneda.map_preimage _
  have hh_eq : yoneda.map h = π.a ≫ R.toSource := yoneda.map_preimage _
  -- Step 3: `g` is smooth and surjective.
  have hgSurj : Surjective g := by
    obtain ⟨R', π', hsurj'⟩ := A1.isSurjective.2.2 A2.U A2.map
    obtain ⟨eIso, heIso⟩ := space_representation_iso_over_base R R'
    let g' : π'.U ⟶ A2.U := yoneda.preimage (π'.a ≫ R'.toBase)
    have hg'_eq : yoneda.map g' = π'.a ≫ R'.toBase := yoneda.map_preimage _
    obtain ⟨W, v, u', hpb⟩ := π.isEtaleAtlas.etale.1 (π'.a ≫ eIso.inv)
    have hvSurj : Surjective v := π.isEtaleAtlas.surjective.2 (π'.a ≫ eIso.inv) u' v hpb
    let u : W ⟶ π.U := yoneda.preimage u'
    have hu_eq : yoneda.map u = u' := yoneda.map_preimage _
    have hcomm : u ≫ g = v ≫ g' := by
      apply Functor.map_injective yoneda
      calc yoneda.map (u ≫ g) = u' ≫ π.a ≫ R.toBase := by
            rw [Functor.map_comp, hu_eq, hg_eq]
        _ = (u' ≫ π.a) ≫ R.toBase := by rw [Category.assoc]
        _ = (yoneda.map v ≫ π'.a ≫ eIso.inv) ≫ R.toBase := by rw [hpb.w]
        _ = yoneda.map v ≫ π'.a ≫ eIso.inv ≫ R.toBase := by simp [Category.assoc]
        _ = yoneda.map v ≫ π'.a ≫ R'.toBase := by
            congr 2; rw [← heIso]; simp
        _ = yoneda.map (v ≫ g') := by rw [Functor.map_comp, hg'_eq]
    refine ⟨fun y => ?_⟩
    obtain ⟨w', hw'⟩ := hsurj'.1 y
    obtain ⟨w₀, hw₀⟩ := hvSurj.1 w'
    refine ⟨u w₀, ?_⟩
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply, hw₀, hw']
  -- Step 4: `h` is locally of finite type (from smoothness of `A2` via flipping `R`).
  have hhLFT : LocallyOfFiniteType h := by
    let flipF (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (A1.map.app ⟨b⟩).toFunctor (A2.map.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (A2.map.app ⟨b⟩).toFunctor (A1.map.app ⟨b⟩).toFunctor :=
      { obj := fun c => ⟨c.snd, c.fst, c.iso.symm⟩
        map := fun {c d} k => ⟨k.snd, k.fst, by
          change (A2.map.app ⟨b⟩).toFunctor.map k.snd ≫ d.iso.inv =
            c.iso.inv ≫ (A1.map.app ⟨b⟩).toFunctor.map k.fst
          rw [Iso.comp_inv_eq, Category.assoc, k.w, ← Category.assoc, Iso.inv_hom_id,
            Category.id_comp]⟩ }
    let flipG (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (A2.map.app ⟨b⟩).toFunctor (A1.map.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (A1.map.app ⟨b⟩).toFunctor (A2.map.app ⟨b⟩).toFunctor :=
      { obj := fun c => ⟨c.snd, c.fst, c.iso.symm⟩
        map := fun {c d} k => ⟨k.snd, k.fst, by
          change (A1.map.app ⟨b⟩).toFunctor.map k.snd ≫ d.iso.inv =
            c.iso.inv ≫ (A2.map.app ⟨b⟩).toFunctor.map k.fst
          rw [Iso.comp_inv_eq, Category.assoc, k.w, ← Category.assoc, Iso.inv_hom_id,
            Category.id_comp]⟩ }
    have hflipEquiv (b : Scheme.{u}ᵒᵖ) : (flipF b).IsEquivalence :=
      CategoryTheory.Equivalence.isEquivalence_functor
        (CategoryTheory.Equivalence.mk (flipF b) (flipG b) (Iso.refl _) (Iso.refl _))
    have htwoIso : ∀ {F₁ F₂ : SchPseudofunctor.{u}} (m₁ : F₁ ⟶ 𝒳.X.toSchPseudofunctor)
        (m₂ : F₂ ⟶ 𝒳.X.toSchPseudofunctor) {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
        (x : CategoricalPullback (m₁.app ⟨b⟩).toFunctor (m₂.app ⟨b⟩).toFunctor),
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} m₁ m₂ u).obj x).iso.hom =
          (m₁.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom ≫
            (m₂.naturality u.toLoc).inv.toNatTrans.app x.snd := by
      intro F₁ F₂ m₁ m₂ b b' u x
      rfl
    have hflipNat {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A1.map A2.map u ⋙ flipF b' ≅
          flipF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A2.map A1.map u := by
      refine NatIso.ofComponents (fun c =>
        CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
      · change (A2.map.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A2.map A1.map u).obj ((flipF b).obj c)).iso.hom =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A1.map A2.map u).obj c).iso.inv ≫
            (A1.map.app ⟨b'⟩).toFunctor.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        suffices H : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A2.map A1.map u).obj ((flipF b).obj c)).iso.hom ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A1.map A2.map u).obj c).iso.hom = 𝟙 _ by
          have H' : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A2.map A1.map u).obj ((flipF b).obj c)).iso.hom ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A1.map A2.map u).obj c).iso.hom = 𝟙 _ := H
          exact ((Iso.eq_comp_inv ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A1.map A2.map u).obj c).iso).2 H').trans
            (Category.id_comp _)
        rw [htwoIso A1.map A2.map u c, htwoIso A2.map A1.map u ((flipF b).obj c)]
        dsimp [flipF]
        have hnat1 := congrArg (fun α => α.toNatTrans.app c.fst) (A1.map.naturality u.toLoc).inv_hom_id
        have hnat2 := congrArg (fun α => α.toNatTrans.app c.snd) (A2.map.naturality u.toLoc).hom_inv_id
        change (A1.map.naturality u.toLoc).inv.toNatTrans.app c.fst ≫
            (A1.map.naturality u.toLoc).hom.toNatTrans.app c.fst = 𝟙 _ at hnat1
        change (A2.map.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
            (A2.map.naturality u.toLoc).inv.toNatTrans.app c.snd = 𝟙 _ at hnat2
        calc ((A2.map.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
              (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.inv ≫
              (A1.map.naturality u.toLoc).inv.toNatTrans.app c.fst) ≫
              (A1.map.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
              (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
              (A2.map.naturality u.toLoc).inv.toNatTrans.app c.snd
            = (A2.map.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
              (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.inv ≫
              ((A1.map.naturality u.toLoc).inv.toNatTrans.app c.fst ≫
                (A1.map.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
              (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
              (A2.map.naturality u.toLoc).inv.toNatTrans.app c.snd := by simp only [Category.assoc]
          _ = (A2.map.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
              ((𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.inv ≫
                (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom) ≫
              (A2.map.naturality u.toLoc).inv.toNatTrans.app c.snd := by
                rw [hnat1]; erw [Category.id_comp]; simp only [Category.assoc]
          _ = (A2.map.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
              (A2.map.naturality u.toLoc).inv.toNatTrans.app c.snd := by
                rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
                  CategoryTheory.Functor.map_id]; erw [Category.id_comp]
          _ = 𝟙 _ := hnat2
      · intro c d k
        have sub1 : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj A1.U)).obj (.mk (op b'.unop))}
            (p q : M ⟶ N), p = q := fun p q => Subsingleton.elim p q
        have sub2 : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj A2.U)).obj (.mk (op b'.unop))}
            (p q : M ⟶ N), p = q := fun p q => Subsingleton.elim p q
        exact CategoricalPullback.hom_ext (sub2 _ _) (sub1 _ _)
    let Rflip : SpaceRep A2.map A1.map :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ flipF b
        isEquivalence := fun b => by
          have : (R.equiv b).IsEquivalence := R.isEquivalence b
          have : (flipF b).IsEquivalence := hflipEquiv b
          infer_instance
        naturality := fun u =>
          (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (flipF _) ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv _) (hflipNat u) }
    have hRflip_toBase : Rflip.toBase = R.toSource := rfl
    obtain ⟨R₂, π₂, hsm₂⟩ := A2.isSmooth.2.2 A1.U A1.map
    obtain ⟨eIso, heIso⟩ := space_representation_iso_over_base Rflip R₂
    let g₂ : π₂.U ⟶ A1.U := yoneda.preimage (π₂.a ≫ R₂.toBase)
    have hg₂_eq : yoneda.map g₂ = π₂.a ≫ R₂.toBase := yoneda.map_preimage _
    obtain ⟨W, v₁, v₂', hpb⟩ := π₂.isEtaleAtlas.etale.1 (π.a ≫ eIso.hom)
    have hv₁Et : Etale v₁ := π₂.isEtaleAtlas.etale.2 (π.a ≫ eIso.hom) v₂' v₁ hpb
    have hv₁Surj : Surjective v₁ := π₂.isEtaleAtlas.surjective.2 (π.a ≫ eIso.hom) v₂' v₁ hpb
    let v₂ : W ⟶ π₂.U := yoneda.preimage v₂'
    have hv₂_eq : yoneda.map v₂ = v₂' := yoneda.map_preimage _
    have hv₂Et : Etale v₂ := by
      have hpb' : IsPullback (yoneda.map v₁) (yoneda.map v₂) (π.a ≫ eIso.hom) π₂.a := by
        simpa [hv₂_eq] using hpb.flip
      exact (π.isEtaleAtlas.comp_iso eIso).etale.2 π₂.a (yoneda.map v₁) v₂ hpb'
    have hcomm : v₁ ≫ h = v₂ ≫ g₂ := by
      apply Functor.map_injective yoneda
      calc yoneda.map (v₁ ≫ h) = yoneda.map v₁ ≫ π.a ≫ R.toSource := by
            rw [Functor.map_comp, hh_eq]
        _ = (yoneda.map v₁ ≫ π.a ≫ eIso.hom) ≫ R₂.toBase := by
            rw [← hRflip_toBase, ← heIso]; simp [Category.assoc]
        _ = (v₂' ≫ π₂.a) ≫ R₂.toBase := by rw [← hpb.w]
        _ = yoneda.map v₂ ≫ π₂.a ≫ R₂.toBase := by rw [hv₂_eq, Category.assoc]
        _ = yoneda.map (v₂ ≫ g₂) := by rw [Functor.map_comp, hg₂_eq]
    have : Etale v₁ := hv₁Et
    have : Etale v₂ := hv₂Et
    have : Smooth g₂ := hsm₂
    have hcomp_lft : LocallyOfFiniteType (v₁ ≫ h) := by
      rw [hcomm]; infer_instance
    exact lft_of_fppf_comp v₁ h inferInstance inferInstance hv₁Surj hcomp_lft
  -- Step 5: `h ≫ str1 = g ≫ str2`.
  let str1 := 𝒳.str ((A1.map.app (.mk (op A1.U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (A1.U ⟶ A1.U)) from ⟨⟨𝟙 A1.U⟩⟩))
  let str2 := 𝒳.str ((A2.map.app (.mk (op A2.U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (A2.U ⟶ A2.U)) from ⟨⟨𝟙 A2.U⟩⟩))
  have hstr_eq : h ≫ str1 = g ≫ str2 := by
    let r : R.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U)
    let c := (R.equiv (op π.U)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨r⟩⟩)
    have hcfst : pt (yoneda.obj A1.U) c.fst = h := by
      have h1 : (π.a ≫ R.toSource).app (op π.U) (𝟙 π.U) = h := by
        rw [← hh_eq]; exact Category.id_comp h
      exact h1
    have hcsnd : pt (yoneda.obj A2.U) c.snd = g := by
      have h1 : (π.a ≫ R.toBase).app (op π.U) (𝟙 π.U) = g := by
        rw [← hg_eq]; exact Category.id_comp g
      exact h1
    have hstr_iso : ∀ {S : Scheme.{u}} {x y : 𝒳.X.toSchPseudofunctor.obj (.mk (op S))},
        (x ≅ y) → 𝒳.str x = 𝒳.str y := fun {S} _ _ e =>
      hom_eq (yoneda.obj B) ((𝒳.toBase.app (.mk (op S))).toFunctor.map e.hom)
    have hstr_nat : ∀ {U S : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) 𝒳.X)
        (v : S ⟶ U),
        𝒳.str ((p.app (.mk (op S))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨v⟩⟩)) =
        v ≫ 𝒳.str ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) := by
      intro U S p v
      have e1 : (p.app (.mk (op S))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨v⟩⟩) ≅
          (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
            ((p.app (.mk (op U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) :=
        ((p.app (.mk (op S))).toFunctor.mapIso
          (eqToIso (congrArg (fun m : S ⟶ U => (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨m⟩⟩))
            (Category.comp_id v).symm))) ≪≫
          (Cat.Hom.toNatIso (p.naturality v.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
      refine (hstr_iso e1).trans ?_
      exact hom_eq (yoneda.obj B)
        ((𝒳.toBase.naturality v.op.toLoc).hom.toNatTrans.app
          ((p.app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))
    have h1eq : (show (schemeStack A1.U).toSchPseudofunctor.obj (.mk (op π.U)) from ⟨⟨h⟩⟩) = c.fst :=
      pt_injective (P := yoneda.obj A1.U) hcfst.symm
    have h2eq : c.snd = (show (schemeStack A2.U).toSchPseudofunctor.obj (.mk (op π.U)) from ⟨⟨g⟩⟩) :=
      pt_injective (P := yoneda.obj A2.U) hcsnd
    calc h ≫ str1 = 𝒳.str ((A1.map.app (.mk (op π.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (π.U ⟶ A1.U)) from ⟨⟨h⟩⟩)) := (hstr_nat A1.map h).symm
      _ = 𝒳.str ((A1.map.app (.mk (op π.U))).toFunctor.obj c.fst) := by rw [h1eq]
      _ = 𝒳.str ((A2.map.app (.mk (op π.U))).toFunctor.obj c.snd) := hstr_iso c.iso
      _ = 𝒳.str ((A2.map.app (.mk (op π.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (π.U ⟶ A2.U)) from ⟨⟨g⟩⟩)) := by rw [h2eq]
      _ = g ≫ str2 := hstr_nat A2.map g
  have : Smooth g := hsm
  have : LocallyOfFiniteType h := hhLFT
  have : LocallyOfFiniteType str1 := h1
  have hcomp : LocallyOfFiniteType (g ≫ str2) := by
    rw [← hstr_eq]; infer_instance
  exact lft_of_fppf_comp g str2 inferInstance inferInstance hgSurj hcomp

/-- Over a quasi-compact quasi-separated base, locally of finite type plus compact point
space gives finite type. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.finite_type_atlas_qc_from_compact"]
theorem finite_type_atlas_qc_from_compact {B : Scheme.{u}} (𝒳 : StackOver B)
    (h𝒳 : IsAlgebraicStack 𝒳.X) (hBcomp : CompactSpace B) (hBqs : QuasiSeparatedSpace B)
    (hLocally : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack 𝒳)
    (hPointsCompact : @CompactSpace (dmFiniteTypeProperStacks.points 𝒳.X)
      (dmFiniteTypeProperStacks.pointsTopology 𝒳.X)) :
    dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳 := by
  classical
  let _ := hBcomp
  obtain ⟨_, A, hAlft⟩ := hLocally
  obtain ⟨_, hfOpen, hfSurj⟩ := points_atlas_and_space_agreement.2 A
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points 𝒳.X) :=
    dmFiniteTypeProperStacks.pointsTopology 𝒳.X
  let f : A.U → dmFiniteTypeProperStacks.points 𝒳.X :=
    dmFiniteTypeProperStacks.pointOfScheme 𝒳.X A.U A.map
  have hcover : Set.univ ⊆ ⋃ V : A.U.affineOpens, f '' (V.1 : Set A.U) := by
    intro p _
    obtain ⟨u, rfl⟩ := hfSurj p
    have hu : u ∈ ⨆ V : A.U.affineOpens, V.1 := by
      rw [iSup_affineOpens_eq_top]; trivial
    obtain ⟨V, hVu⟩ := TopologicalSpace.Opens.mem_iSup.mp hu
    exact Set.mem_iUnion.mpr ⟨V, ⟨u, hVu, rfl⟩⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun V : A.U.affineOpens => f '' (V.1 : Set A.U))
    (fun V => hfOpen _ V.1.isOpen) hcover
  let Wopen : A.U.Opens := ⨆ V ∈ t, V.1
  let W : Scheme.{u} := Wopen.toScheme
  let ι : W ⟶ A.U := Wopen.ι
  have hW_set : (Wopen : Set A.U) = ⋃ V ∈ t, (V.1 : Set A.U) := by
    ext u
    simp [Wopen]
  have hW_cpt : CompactSpace W := by
    have h1 : IsCompact (Wopen : Set A.U) := by
      rw [hW_set]
      exact t.isCompact_biUnion fun V _ => V.2.isCompact
    rw [← isCompact_univ_iff, Wopen.ι.isOpenEmbedding.isInducing.isCompact_iff,
      Set.image_univ, Scheme.Opens.range_ι]
    exact h1
  let st : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map ι)
  let map' : (schemeStack W).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp st A.map
  -- Helper: equivalence relation and lifting for `StackPoints`
  have hfield : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  have hpullIso : ∀ {S₁ S₂ S₃ : Scheme.{u}} (f₁ : S₁ ⟶ S₂) (f₂ : S₂ ⟶ S₃)
      (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op S₃))),
      (𝒳.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj x) ≅
      (𝒳.X.toSchPseudofunctor.map (f₁ ≫ f₂).op.toLoc).toFunctor.obj x := fun f₁ f₂ x =>
    (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp f₂.op.toLoc f₁.op.toLoc)).symm.app x
  have hschemeNat : ∀ {U S : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) 𝒳.X)
      (v : S ⟶ U),
      (𝒳.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) ≅
      (p.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨v⟩⟩) := by
    intro U S p v
    refine (Cat.Hom.toNatIso (p.naturality v.op.toLoc)).symm.app
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) ≪≫
      (p.app (.mk (op S))).toFunctor.mapIso
        (eqToIso (congrArg (fun m : S ⟶ U => (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨m⟩⟩))
          (Category.comp_id v)))
  have hrelEquiv : Equivalence (fun a b : StackFieldPoint 𝒳.X.toSchPseudofunctor =>
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((𝒳.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
          (𝒳.X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)) := by
    refine ⟨fun a => ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩,
      fun ⟨L, hL, i, j, ⟨e⟩⟩ => ⟨L, hL, j, i, ⟨e.symm⟩⟩, ?_⟩
    rintro a b c ⟨L₁, hL₁, i₁, j₁, ⟨e₁⟩⟩ ⟨L₂, hL₂, i₂, j₂, ⟨e₂⟩⟩
    have : Subsingleton b.S := (hfield b.isSpecOfField).1
    have : Nonempty L₁ := (hfield hL₁).2
    have : Nonempty L₂ := (hfield hL₂).2
    have : Surjective j₁ := ⟨fun _ => ⟨Classical.arbitrary L₁, Subsingleton.elim _ _⟩⟩
    have : Surjective (pullback.snd j₁ i₂) := inferInstance
    obtain ⟨p, -⟩ := (pullback.snd j₁ i₂).surjective (Classical.arbitrary L₂)
    let P : Scheme.{u} := pullback j₁ i₂
    let L : Scheme.{u} := Spec (P.residueField p)
    have hL : IsSpecOfField L := ⟨P.residueField p, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let k₁ : L ⟶ L₁ := P.fromSpecResidueField p ≫ pullback.fst j₁ i₂
    let k₂ : L ⟶ L₂ := P.fromSpecResidueField p ≫ pullback.snd j₁ i₂
    have hcond : k₁ ≫ j₁ = k₂ ≫ i₂ := by simp only [k₁, k₂, Category.assoc, pullback.condition]
    refine ⟨L, hL, k₁ ≫ i₁, k₂ ≫ j₂, ⟨?_⟩⟩
    exact (hpullIso k₁ i₁ a.x).symm ≪≫
      (𝒳.X.toSchPseudofunctor.map k₁.op.toLoc).toFunctor.mapIso e₁ ≪≫
      hpullIso k₁ j₁ b.x ≪≫
      eqToIso (by rw [hcond]) ≪≫
      (hpullIso k₂ i₂ b.x).symm ≪≫
      (𝒳.X.toSchPseudofunctor.map k₂.op.toLoc).toFunctor.mapIso e₂ ≪≫
      hpullIso k₂ j₂ c.x
  have hquot_exact : ∀ {a b : StackFieldPoint 𝒳.X.toSchPseudofunctor},
      (Quot.mk _ a : StackPoints 𝒳.X) = Quot.mk _ b →
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((𝒳.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
          (𝒳.X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
    intro a b h
    have hgen := Quot.eq.1 h
    clear h
    induction hgen with
    | rel _ _ hr => exact hr
    | refl _ => exact hrelEquiv.refl _
    | symm _ _ _ ih => exact hrelEquiv.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact hrelEquiv.trans ih₁ ih₂
  -- Show `map'` is representable with smooth and surjective projections.
  have hrep : ∀ (T : Scheme.{u}) (q : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor),
      ∃ R' : SpaceRep map' q,
        HoldsViaSome @Smooth R'.toBase ∧ HoldsViaSome @Surjective R'.toBase := by
    intro T q
    obtain ⟨R, π, hsm⟩ := A.isSmooth.2.2 T q
    let P : SchemePresheaf.{u} := pullback R.toSource (yoneda.map ι)
    have hP : IsAlgebraicSpace P :=
      isAlgebraicSpace_pullback R.toSource (yoneda.map ι) R.isAlgebraicSpace
        (IsAlgebraicSpace.yoneda_obj W) (IsAlgebraicSpace.yoneda_obj A.U)
    let p₁ : P ⟶ R.space := pullback.fst R.toSource (yoneda.map ι)
    let p₂ : P ⟶ yoneda.obj W := pullback.snd R.toSource (yoneda.map ι)
    let mk : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, F.obj b →
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
    have hcond : ∀ (b : Scheme.{u}ᵒᵖ) (z : P.obj b),
        R.toSource.app b (p₁.app b z) = p₂.app b z ≫ ι := fun b z =>
      ConcreteCategory.congr_hom (congr_app (pullback.condition (f := R.toSource) (g := yoneda.map ι)) b) z
    have efst : ∀ (b : Scheme.{u}ᵒᵖ) (z : P.obj b),
        (st.app ⟨b⟩).toFunctor.obj (mk (p₂.app b z)) = ((R.equiv b).obj (mk (p₁.app b z))).fst := by
      intro b z
      apply pt_injective (P := yoneda.obj A.U)
      exact (hcond b z).symm
    let E (b : Scheme.{u}ᵒᵖ) : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ ⥤
        CategoricalPullback (map'.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor :=
      { obj := fun z =>
          let pz := pt P (T := b.unop) z
          ⟨mk (p₂.app b pz), ((R.equiv b).obj (mk (p₁.app b pz))).snd,
            (A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso (efst b pz)) ≪≫
              ((R.equiv b).obj (mk (p₁.app b pz))).iso⟩
        map := fun {z₁ z₂} k => by
          have hz : z₁ = z₂ := pt_injective (P := P) (hom_eq P k)
          subst hz; exact 𝟙 _
        map_id := fun _ => rfl
        map_comp := fun {z₁ z₂ z₃} k₁ k₂ => by
          have h₁ : z₁ = z₂ := pt_injective (P := P) (hom_eq P k₁)
          have h₂ : z₂ = z₃ := pt_injective (P := P) (hom_eq P k₂)
          subst h₁; subst h₂; simp }
    have hEequiv (b : Scheme.{u}ᵒᵖ) : (E b).IsEquivalence := by
      have : (R.equiv b).IsEquivalence := R.isEquivalence b
      have hpb := (Types.isPullback_iff _ _ _ _).1
        ((IsPullback.of_hasPullback R.toSource (yoneda.map ι)).app b)
      have subP : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj (.mk (op b.unop))} (k₁ k₂ : M ⟶ N), k₁ = k₂ :=
        fun k₁ k₂ => Subsingleton.elim k₁ k₂
      have subW : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj (.mk (op b.unop))} (k₁ k₂ : M ⟶ N),
          k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim k₁ k₂
      have subT : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj (.mk (op b.unop))} (k₁ k₂ : M ⟶ N),
          k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim k₁ k₂
      have subU : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj A.U)).obj (.mk (op b.unop))} (k₁ k₂ : M ⟶ N),
          k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim k₁ k₂
      refine
        { faithful := ⟨fun _ => subP _ _⟩
          full := ⟨fun {z₁ z₂} k => ?_⟩
          essSurj := ⟨fun d => ?_⟩ }
      · have h2 : p₂.app b (pt P (T := b.unop) z₁) = p₂.app b (pt P (T := b.unop) z₂) :=
          hom_eq (yoneda.obj W) k.fst
        let c₁ := (R.equiv b).obj (mk (p₁.app b (pt P (T := b.unop) z₁)))
        let c₂ := (R.equiv b).obj (mk (p₁.app b (pt P (T := b.unop) z₂)))
        have hc_fst : pt (yoneda.obj A.U) c₁.fst = pt (yoneda.obj A.U) c₂.fst := by
          change R.toSource.app b (p₁.app b (pt P (T := b.unop) z₁)) =
            R.toSource.app b (p₁.app b (pt P (T := b.unop) z₂))
          rw [hcond, hcond, h2]
        let k' : c₁ ⟶ c₂ :=
          { fst := homOfEq (yoneda.obj A.U) hc_fst
            snd := k.snd
            w := by
              have kw : (A.map.app ⟨b⟩).toFunctor.map ((st.app ⟨b⟩).toFunctor.map k.fst) ≫
                  ((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b (pt P (T := b.unop) z₂))).hom ≫
                    c₂.iso.hom) =
                ((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b (pt P (T := b.unop) z₁))).hom ≫
                  c₁.iso.hom) ≫ (q.app ⟨b⟩).toFunctor.map k.snd := k.w
              have hcomp_eq : (eqToIso (efst b (pt P (T := b.unop) z₁))).hom ≫
                  homOfEq (yoneda.obj A.U) hc_fst =
                (st.app ⟨b⟩).toFunctor.map k.fst ≫ (eqToIso (efst b (pt P (T := b.unop) z₂))).hom :=
                subU _ _
              have h1 := congrArg (A.map.app ⟨b⟩).toFunctor.map hcomp_eq
              erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h1
              let he1 := ((A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso (efst b (pt P (T := b.unop) z₁))))
              calc (A.map.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj A.U) hc_fst) ≫ c₂.iso.hom
                  = he1.inv ≫ (he1.hom ≫ (A.map.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj A.U) hc_fst)) ≫
                    c₂.iso.hom := by simp [he1, Category.assoc]
                _ = he1.inv ≫ ((A.map.app ⟨b⟩).toFunctor.map ((st.app ⟨b⟩).toFunctor.map k.fst) ≫
                    ((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b (pt P (T := b.unop) z₂))).hom ≫
                      c₂.iso.hom)) := by
                        change he1.inv ≫ (((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b (pt P (T := b.unop) z₁))).hom ≫
                          (A.map.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj A.U) hc_fst)) ≫ c₂.iso.hom) = _
                        rw [h1, Category.assoc]
                _ = he1.inv ≫ (he1.hom ≫ c₁.iso.hom) ≫ (q.app ⟨b⟩).toFunctor.map k.snd := by
                        rw [kw]; rfl
                _ = c₁.iso.hom ≫ (q.app ⟨b⟩).toFunctor.map k.snd := by simp [he1, Category.assoc] }
        have h1 : p₁.app b (pt P (T := b.unop) z₁) = p₁.app b (pt P (T := b.unop) z₂) :=
          hom_eq R.space ((R.equiv b).preimage k')
        have hz_pt : pt P (T := b.unop) z₁ = pt P (T := b.unop) z₂ := hpb.2.1 _ _ ⟨h1, h2⟩
        have hz : z₁ = z₂ := pt_injective (P := P) hz_pt
        subst hz
        exact ⟨𝟙 z₁, CategoricalPullback.hom_ext (subW _ _) (subT _ _)⟩
      · let d₀ : CategoricalPullback (A.map.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor :=
          ⟨(st.app ⟨b⟩).toFunctor.obj d.fst, d.snd, d.iso⟩
        let rObj := (R.equiv b).asEquivalence.inverse.obj d₀
        let r : R.space.obj b := pt R.space rObj
        let rc := (R.equiv b).asEquivalence.counitIso.app d₀
        have hr_fst : R.toSource.app b r = pt (yoneda.obj W) d.fst ≫ ι :=
          hom_eq (yoneda.obj A.U) rc.hom.fst
        obtain ⟨z, hz₁, hz₂⟩ := hpb.2.2 r (pt (yoneda.obj W) d.fst) hr_fst
        have hz1_obj : mk (p₁.app b z) = rObj :=
          pt_injective (P := R.space) (T := b.unop) hz₁
        have hz1_eq : (R.equiv b).obj (mk (p₁.app b z)) = (R.equiv b).obj rObj :=
          congrArg (R.equiv b).obj hz1_obj
        let hsnd_iso : ((E b).obj (mk z)).snd ≅ d.snd :=
          eqToIso (show ((E b).obj (mk z)).snd = ((R.equiv b).obj rObj).snd from
            congrArg CategoricalPullback.snd hz1_eq) ≪≫
          (⟨rc.hom.snd, rc.inv.snd, subT _ _, subT _ _⟩ : ((R.equiv b).obj rObj).snd ≅ d.snd)
        let hfst_m : (mk (p₂.app b z) : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj (.mk (op b.unop))) ⟶
            d.fst := homOfEq (yoneda.obj W) (T := b.unop) hz₂
        let hfst_inv : d.fst ⟶
            (mk (p₂.app b z) : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj (.mk (op b.unop))) :=
          homOfEq (yoneda.obj W) (T := b.unop) hz₂.symm
        have hrc_w' : ∀ (xObj : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) (hx : xObj = rObj),
            (A.map.app ⟨b⟩).toFunctor.map (eqToIso (congrArg (fun t => ((R.equiv b).obj t).fst) hx)).hom ≫
              (A.map.app ⟨b⟩).toFunctor.map rc.hom.fst ≫ d.iso.hom =
            ((R.equiv b).obj xObj).iso.hom ≫
              (q.app ⟨b⟩).toFunctor.map (eqToIso (congrArg (fun t => ((R.equiv b).obj t).snd) hx)).hom ≫
              (q.app ⟨b⟩).toFunctor.map rc.hom.snd := by
          rintro _ rfl
          simp only [eqToIso_refl, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
          exact rc.hom.w
        refine ⟨mk z, ⟨CategoricalPullback.mkIso
          ⟨hfst_m, hfst_inv, subW _ _, subW _ _⟩
          hsnd_iso ?_⟩⟩
        dsimp [E, hsnd_iso]
        have hcomp_eq : (st.app ⟨b⟩).toFunctor.map hfst_m =
            (eqToIso (efst b z)).hom ≫
              (eqToIso (congrArg (fun t => ((R.equiv b).obj t).fst) hz1_obj)).hom ≫ rc.hom.fst := subU _ _
        change (A.map.app ⟨b⟩).toFunctor.map ((st.app ⟨b⟩).toFunctor.map hfst_m) ≫
            d.iso.hom =
          ((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b z)).hom ≫
            ((R.equiv b).obj (mk (p₁.app b z))).iso.hom) ≫
          (q.app ⟨b⟩).toFunctor.map
            ((eqToIso (congrArg (fun t => ((R.equiv b).obj t).snd) hz1_obj)).hom ≫ rc.hom.snd)
        erw [hcomp_eq, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]
        congr 1
        exact hrc_w' (mk (p₁.app b z)) hz1_obj
    have hEnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).map u.toLoc).toFunctor ⋙ E b' ≅
          E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} map' q u := by
      intro b b' u
      have subW : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj (.mk (op b'.unop))} (k₁ k₂ : M ⟶ N),
          k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim k₁ k₂
      have subT : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj (.mk (op b'.unop))} (k₁ k₂ : M ⟶ N),
          k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim k₁ k₂
      have subU : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj A.U)).obj (.mk (op b'.unop))} (k₁ k₂ : M ⟶ N),
          k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim k₁ k₂
      refine NatIso.ofComponents (fun z => ?_) (fun {z₁ z₂} k =>
        CategoricalPullback.hom_ext (subW _ _) (subT _ _))
      let pz := pt P (T := b.unop) z
      have h1 : p₁.app b' (P.map u pz) = R.space.map u (p₁.app b pz) :=
        NatTrans.naturality_apply p₁ u pz
      have h2 : p₂.app b' (P.map u pz) = u.unop ≫ p₂.app b pz :=
        NatTrans.naturality_apply p₂ u pz
      let rn := (R.naturality u).app (mk (p₁.app b pz))
      let hfst_iso : mk (p₂.app b' (P.map u pz)) ≅
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).map u.toLoc).toFunctor.obj (mk (p₂.app b pz)) :=
        ⟨homOfEq (yoneda.obj W) h2, homOfEq (yoneda.obj W) h2.symm, subW _ _, subW _ _⟩
      let hsnd_iso : ((R.equiv b').obj (mk (p₁.app b' (P.map u pz)))).snd ≅
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.obj
            (((R.equiv b).obj (mk (p₁.app b pz))).snd) :=
        eqToIso (congrArg (fun r => ((R.equiv b').obj (mk r)).snd) h1) ≪≫
          ⟨rn.hom.snd, rn.inv.snd, subT _ _, subT _ _⟩
      refine CategoricalPullback.mkIso hfst_iso hsnd_iso ?_
      have hrn_w := rn.hom.w
      change (A.map.app ⟨b'⟩).toFunctor.map (rn.hom.fst) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map q u).obj ((R.equiv b).obj (mk (p₁.app b pz)))).iso.hom =
        ((R.equiv b').obj (mk (R.space.map u (p₁.app b pz)))).iso.hom ≫
          (q.app ⟨b'⟩).toFunctor.map rn.hom.snd at hrn_w
      have htwoMap' : ∀ (x : CategoricalPullback (map'.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor),
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} map' q u).obj x).iso.hom =
            (map'.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
              (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom ≫
              (q.naturality u.toLoc).inv.toNatTrans.app x.snd := by
        intro x; rfl
      have htwoA : ∀ (x : CategoricalPullback (A.map.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor),
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map q u).obj x).iso.hom =
            (A.map.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
              (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom ≫
              (q.naturality u.toLoc).inv.toNatTrans.app x.snd := by
        intro x; rfl
      have hnat_comp := Pseudofunctor.StrongTrans.comp_naturality_hom_app st A.map u.toLoc (mk (p₂.app b pz))
      change (map'.app ⟨b'⟩).toFunctor.map hfst_iso.hom ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} map' q u).obj ((E b).obj z)).iso.hom =
        ((E b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).map u.toLoc).toFunctor.obj z)).iso.hom ≫
          (q.app ⟨b'⟩).toFunctor.map hsnd_iso.hom
      rw [htwoMap']
      dsimp only [E]
      have hnat_comp' : (map'.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b (pt P (T := b.unop) z))) =
          (A.map.app ⟨b'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b pz))) ≫
            (A.map.naturality u.toLoc).hom.toNatTrans.app ((st.app ⟨b⟩).toFunctor.obj (mk (p₂.app b pz))) :=
        hnat_comp
      rw [hnat_comp']
      have hA_nat := (Cat.Hom.toNatIso (A.map.naturality u.toLoc)).hom.naturality (eqToIso (efst b pz)).hom
      have hA_nat' : (A.map.naturality u.toLoc).hom.toNatTrans.app ((st.app ⟨b⟩).toFunctor.obj (mk (p₂.app b pz))) ≫
          (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b pz)).hom) =
        (A.map.app ⟨b'⟩).toFunctor.map (((schemeStack A.U).toSchPseudofunctor.map u.toLoc).toFunctor.map
          (eqToIso (efst b pz)).hom) ≫
          (A.map.naturality u.toLoc).hom.toNatTrans.app ((R.equiv b).obj (mk (p₁.app b pz))).fst := hA_nat.symm
      change (A.map.app ⟨b'⟩).toFunctor.map ((st.app ⟨b'⟩).toFunctor.map hfst_iso.hom) ≫
          ((A.map.app ⟨b'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b pz))) ≫
            (A.map.naturality u.toLoc).hom.toNatTrans.app ((st.app ⟨b⟩).toFunctor.obj (mk (p₂.app b pz)))) ≫
          (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
            ((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b pz)).hom ≫
              ((R.equiv b).obj (mk (p₁.app b pz))).iso.hom) ≫
          (q.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj (mk (p₁.app b pz))).snd =
        ((A.map.app ⟨b'⟩).toFunctor.map (eqToIso (efst b' (P.map u pz))).hom ≫
            ((R.equiv b').obj (mk (p₁.app b' (P.map u pz)))).iso.hom) ≫
          (q.app ⟨b'⟩).toFunctor.map hsnd_iso.hom
      rw [CategoryTheory.Functor.map_comp]
      have hmorU : (st.app ⟨b'⟩).toFunctor.map hfst_iso.hom ≫
            (st.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b pz)) ≫
            ((schemeStack A.U).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToIso (efst b pz)).hom =
          (eqToIso (efst b' (P.map u pz))).hom ≫
            (eqToIso (congrArg (fun r => ((R.equiv b').obj (mk r)).fst) h1)).hom ≫ rn.hom.fst :=
        subU _ _
      have hstep1 : (A.map.app ⟨b'⟩).toFunctor.map ((st.app ⟨b'⟩).toFunctor.map hfst_iso.hom) ≫
            ((A.map.app ⟨b'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b pz))) ≫
              (A.map.naturality u.toLoc).hom.toNatTrans.app ((st.app ⟨b⟩).toFunctor.obj (mk (p₂.app b pz)))) ≫
            ((𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((A.map.app ⟨b⟩).toFunctor.map (eqToIso (efst b pz)).hom) ≫
              (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((R.equiv b).obj (mk (p₁.app b pz))).iso.hom) ≫
            (q.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj (mk (p₁.app b pz))).snd =
          (A.map.app ⟨b'⟩).toFunctor.map ((st.app ⟨b'⟩).toFunctor.map hfst_iso.hom ≫
              (st.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b pz)) ≫
              ((schemeStack A.U).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToIso (efst b pz)).hom) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map q u).obj ((R.equiv b).obj (mk (p₁.app b pz)))).iso.hom := by
        rw [htwoA]
        have hm1 := (A.map.app ⟨b'⟩).toFunctor.map_comp
          ((st.app ⟨b'⟩).toFunctor.map hfst_iso.hom)
          ((st.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b pz)) ≫
            ((schemeStack A.U).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToIso (efst b pz)).hom)
        have hm2 := (A.map.app ⟨b'⟩).toFunctor.map_comp
          ((st.naturality u.toLoc).hom.toNatTrans.app (mk (p₂.app b pz)))
          (((schemeStack A.U).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToIso (efst b pz)).hom)
        erw [hm1, hm2]
        simp only [Category.assoc]
        rw [reassoc_of% hA_nat']
        repeat erw [Category.assoc]
        rfl
      refine hstep1.trans ?_
      rw [hmorU]
      have hm3 := (A.map.app ⟨b'⟩).toFunctor.map_comp
        (eqToIso (efst b' (P.map u pz))).hom
        ((eqToIso (congrArg (fun r => ((R.equiv b').obj (mk r)).fst) h1)).hom ≫ rn.hom.fst)
      have hm4 := (A.map.app ⟨b'⟩).toFunctor.map_comp
        (eqToIso (congrArg (fun r => ((R.equiv b').obj (mk r)).fst) h1)).hom
        rn.hom.fst
      erw [hm3, hm4, Category.assoc, Category.assoc, hrn_w]
      have hlast : ∀ (r : R.space.obj b') (hr : r = R.space.map u (p₁.app b pz)),
          (A.map.app ⟨b'⟩).toFunctor.map (eqToIso (congrArg (fun x => ((R.equiv b').obj (mk x)).fst) hr)).hom ≫
            (((R.equiv b').obj (mk (R.space.map u (p₁.app b pz)))).iso.hom ≫
              (q.app ⟨b'⟩).toFunctor.map rn.hom.snd) =
          ((R.equiv b').obj (mk r)).iso.hom ≫
            (q.app ⟨b'⟩).toFunctor.map
              ((eqToIso (congrArg (fun x => ((R.equiv b').obj (mk x)).snd) hr)).hom ≫ rn.hom.snd) := by
        rintro _ rfl
        simp only [eqToIso_refl, Iso.refl_hom, CategoryTheory.Functor.map_id]
        erw [Category.id_comp, Category.id_comp]
      rw [Category.assoc]
      exact congrArg _ (hlast (p₁.app b' (P.map u pz)) h1)
    let R' : SpaceRep map' q :=
      { space := P
        isAlgebraicSpace := hP
        equiv := E
        isEquivalence := hEequiv
        naturality := hEnat }
    have hR'_toBase : R'.toBase = p₁ ≫ R.toBase := by
      ext b z; rfl
    -- Build the étale presentation of `P` by pulling back `π.a` along `p₁ : P ⟶ R.space`.
    let g : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
    let h : π.U ⟶ A.U := yoneda.preimage (π.a ≫ R.toSource)
    have hg_eq : yoneda.map g = π.a ≫ R.toBase := yoneda.map_preimage _
    have hh_eq : yoneda.map h = π.a ≫ R.toSource := yoneda.map_preimage _
    let e₁ : yoneda.obj (pullback h ι) ≅ pullback (yoneda.map h) (yoneda.map ι) :=
      PreservesPullback.iso yoneda h ι
    let e₂ : pullback (π.a ≫ R.toSource) (yoneda.map ι) ≅ pullback π.a p₁ :=
      (pullbackRightPullbackFstIso R.toSource (yoneda.map ι) π.a).symm
    let e : yoneda.obj (pullback h ι) ≅ pullback π.a p₁ :=
      e₁ ≪≫ pullback.congrHom hh_eq rfl ≪≫ e₂
    let p' : yoneda.obj (pullback h ι) ⟶ P := e.hom ≫ pullback.snd π.a p₁
    let u' : yoneda.obj (pullback h ι) ⟶ yoneda.obj π.U := e.hom ≫ pullback.fst π.a p₁
    have hpull : IsPullback u' p' π.a p₁ :=
      IsPullback.of_iso_pullback
        ⟨by simpa [u', p', Category.assoc] using (pullback.condition (f := π.a) (g := p₁))⟩
        e rfl rfl
    have hpEtale : MorphismProperty.presheaf @Etale p' :=
      (MorphismProperty.relative_isStableUnderBaseChange (P := @Etale) (F := yoneda)).of_isPullback
        hpull π.isEtaleAtlas.etale
    have hpSurj : MorphismProperty.presheaf @Surjective p' :=
      (MorphismProperty.relative_isStableUnderBaseChange (P := @Surjective) (F := yoneda)).of_isPullback
        hpull π.isEtaleAtlas.surjective
    let π' : EtalePresentation P := ⟨pullback h ι, p', ⟨hpEtale, hpSurj⟩⟩
    have hu'_eq : u' = yoneda.map (pullback.fst h ι) := by
      have he2_fst : e₂.hom ≫ pullback.fst π.a p₁ =
          pullback.fst (π.a ≫ R.toSource) (yoneda.map ι) :=
        pullbackRightPullbackFstIso_inv_fst R.toSource (yoneda.map ι) π.a
      calc u' = e₁.hom ≫ (pullback.congrHom hh_eq rfl).hom ≫
            (e₂.hom ≫ pullback.fst π.a p₁) := by simp [u', e, Category.assoc]
        _ = e₁.hom ≫ (pullback.congrHom hh_eq rfl).hom ≫
            pullback.fst (π.a ≫ R.toSource) (yoneda.map ι) := by rw [he2_fst]
        _ = e₁.hom ≫ pullback.fst (yoneda.map h) (yoneda.map ι) := by
              simp [pullback.congrHom, pullback.map]
        _ = yoneda.map (pullback.fst h ι) := PreservesPullback.iso_hom_fst yoneda h ι
    have hcomp_base : π'.a ≫ R'.toBase = yoneda.map (pullback.fst h ι ≫ g) := by
      calc π'.a ≫ R'.toBase = (p' ≫ p₁) ≫ R.toBase := by rw [hR'_toBase, ← Category.assoc]
        _ = (u' ≫ π.a) ≫ R.toBase := by rw [hpull.w]
        _ = yoneda.map (pullback.fst h ι) ≫ (π.a ≫ R.toBase) := by rw [hu'_eq, Category.assoc]
        _ = yoneda.map (pullback.fst h ι ≫ g) := by rw [← hg_eq, Functor.map_comp]
    have hpre_eq : yoneda.preimage (π'.a ≫ R'.toBase) = pullback.fst h ι ≫ g := by
      rw [hcomp_base, yoneda.preimage_map]
    refine ⟨R', ⟨π', ?_⟩, ⟨π', ?_⟩⟩
    · rw [hpre_eq]
      have : Smooth g := hsm
      have : IsOpenImmersion (pullback.fst h ι) := inferInstance
      infer_instance
    · rw [hpre_eq]
      refine ⟨fun y => ?_⟩
      have hy_mem : StackPoints.ofScheme q y ∈ ⋃ V ∈ t, f '' (V.1 : Set A.U) :=
        ht (Set.mem_univ _)
      rcases Set.mem_iUnion.1 hy_mem with ⟨V, hV⟩
      rcases Set.mem_iUnion.1 hV with ⟨hVt, u, huV, huEq⟩
      have huW : u ∈ (Wopen : Set A.U) := by
        rw [hW_set]; exact Set.mem_biUnion hVt huV
      obtain ⟨L, hL, i, j, ⟨eIso⟩⟩ := hquot_exact huEq.symm
      let fi : L ⟶ T := i ≫ T.fromSpecResidueField y
      let fj : L ⟶ A.U := j ≫ A.U.fromSpecResidueField u
      have eIso' : (A.map.app (.mk (op L))).toFunctor.obj ⟨⟨fj⟩⟩ ≅
          (q.app (.mk (op L))).toFunctor.obj ⟨⟨fi⟩⟩ :=
        (hschemeNat A.map fj).symm ≪≫
          (hpullIso j (A.U.fromSpecResidueField u) _).symm ≪≫
          eIso.symm ≪≫
          hpullIso i (T.fromSpecResidueField y) _ ≪≫
          hschemeNat q fi
      let c : CategoricalPullback (A.map.app (.mk (op L))).toFunctor
          (q.app (.mk (op L))).toFunctor :=
        ⟨(show ULift.{u + 1} (Discrete (L ⟶ A.U)) from ⟨⟨fj⟩⟩),
         (show ULift.{u + 1} (Discrete (L ⟶ T)) from ⟨⟨fi⟩⟩), eIso'⟩
      have : (R.equiv (op L)).IsEquivalence := R.isEquivalence (op L)
      let rObj := (R.equiv (op L)).asEquivalence.inverse.obj c
      let r : R.space.obj (op L) := pt R.space rObj
      let rc := (R.equiv (op L)).asEquivalence.counitIso.app c
      have hr_fst : R.toSource.app (op L) r = fj := hom_eq (yoneda.obj A.U) rc.hom.fst
      have hr_snd : R.toBase.app (op L) r = fi := hom_eq (yoneda.obj T) rc.hom.snd
      obtain ⟨Z, zL, zU, hpbZ⟩ := π.isEtaleAtlas.etale.1 (yonedaEquiv.symm r)
      have hzSurj : Surjective zL := π.isEtaleAtlas.surjective.2 (yonedaEquiv.symm r) zU zL hpbZ
      obtain ⟨l₀⟩ := (hfield hL).2
      obtain ⟨z₀, -⟩ := hzSurj.1 l₀
      let uZ : Z ⟶ π.U := yoneda.preimage zU
      have huZ_eq : yoneda.map uZ = zU := yoneda.map_preimage _
      have hcondU : uZ ≫ h = zL ≫ fj := by
        apply Functor.map_injective yoneda
        calc yoneda.map (uZ ≫ h) = (zU ≫ π.a) ≫ R.toSource := by
              rw [Functor.map_comp, huZ_eq, hh_eq, Category.assoc]
          _ = yoneda.map zL ≫ (yonedaEquiv.symm r ≫ R.toSource) := by rw [hpbZ.w, Category.assoc]
          _ = yoneda.map (zL ≫ fj) := by
              rw [Functor.map_comp]; congr 1
              apply yonedaEquiv.injective
              simpa [yonedaEquiv_comp, yonedaEquiv] using hr_fst
      have hcondT : uZ ≫ g = zL ≫ fi := by
        apply Functor.map_injective yoneda
        calc yoneda.map (uZ ≫ g) = (zU ≫ π.a) ≫ R.toBase := by
              rw [Functor.map_comp, huZ_eq, hg_eq, Category.assoc]
          _ = yoneda.map zL ≫ (yonedaEquiv.symm r ≫ R.toBase) := by rw [hpbZ.w, Category.assoc]
          _ = yoneda.map (zL ≫ fi) := by
              rw [Functor.map_comp]; congr 1
              apply yonedaEquiv.injective
              simpa [yonedaEquiv_comp, yonedaEquiv] using hr_snd
      have hw_h : h (uZ z₀) = u := by
        rw [← Scheme.Hom.comp_apply, hcondU, Scheme.Hom.comp_apply]
        change (j ≫ A.U.fromSpecResidueField u) (zL z₀) = u
        rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
      have hw_g : g (uZ z₀) = y := by
        rw [← Scheme.Hom.comp_apply, hcondT, Scheme.Hom.comp_apply]
        change (i ≫ T.fromSpecResidueField y) (zL z₀) = y
        rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
      have hmem_range : uZ z₀ ∈ Set.range (pullback.fst h ι) := by
        rw [IsOpenImmersion.range_pullbackFst ι h]
        change h (uZ z₀) ∈ Set.range ι
        rw [hw_h, Scheme.Opens.range_ι]
        exact huW
      obtain ⟨v, hv⟩ := hmem_range
      exact ⟨v, by rw [Scheme.Hom.comp_apply, hv, hw_g]⟩
  let A' : SmoothAtlas 𝒳.X.toSchPseudofunctor :=
    { U := W
      map := map'
      isSmooth := ⟨fun T => isGroupoid (yoneda.obj W) T, 𝒳.X.isGroupoid,
        fun T q => let ⟨R', hS, _⟩ := hrep T q; ⟨R', hS⟩⟩
      isSurjective := ⟨fun T => isGroupoid (yoneda.obj W) T, 𝒳.X.isGroupoid,
        fun T q => let ⟨R', _, hSu⟩ := hrep T q; ⟨R', hSu⟩⟩ }
  have hstr_A' : 𝒳.str ((A'.map.app (.mk (op A'.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A'.U ⟶ A'.U)) from ⟨⟨𝟙 A'.U⟩⟩)) =
      ι ≫ 𝒳.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) := by
    have hstr_iso : ∀ {S : Scheme.{u}} {x y : 𝒳.X.toSchPseudofunctor.obj (.mk (op S))},
        (x ≅ y) → 𝒳.str x = 𝒳.str y := fun {S} _ _ e =>
      hom_eq (yoneda.obj B) ((𝒳.toBase.app (.mk (op S))).toFunctor.map e.hom)
    have e1 : (A'.map.app (.mk (op W))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩) ≅
        (𝒳.X.toSchPseudofunctor.map ι.op.toLoc).toFunctor.obj
          ((A.map.app (.mk (op A.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) :=
      (A.map.app (.mk (op W))).toFunctor.mapIso
        (eqToIso (congrArg (fun m : W ⟶ A.U => (show ULift.{u + 1} (Discrete (W ⟶ A.U)) from ⟨⟨m⟩⟩))
          (Category.id_comp ι))) ≪≫
        (hschemeNat A.map ι).symm
    refine (hstr_iso e1).trans ?_
    exact hom_eq (yoneda.obj B)
      ((𝒳.toBase.naturality ι.op.toLoc).hom.toNatTrans.app
        ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))
  refine ⟨h𝒳, A', ?_, ?_⟩
  · change QuasiCompact (𝒳.str ((A'.map.app (.mk (op A'.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A'.U ⟶ A'.U)) from ⟨⟨𝟙 A'.U⟩⟩)))
    rw [hstr_A']
    exact quasiCompact_of_compactSpace _
  · change LocallyOfFiniteType (𝒳.str ((A'.map.app (.mk (op A'.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A'.U ⟶ A'.U)) from ⟨⟨𝟙 A'.U⟩⟩)))
    rw [hstr_A']
    have : LocallyOfFiniteType (𝒳.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hAlft
    infer_instance

/-- For an algebraic stack `𝒳` over `B`: locally of finite type does not depend on the smooth
atlas, and, when `B` is quasi-compact and quasi-separated, finite type is locally of finite type
plus quasi-compactness of the point space. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.finite_type_atlas_criterion"]
theorem finite_type_atlas_criterion {B : Scheme.{u}} (𝒳 : StackOver B)
    (h𝒳 : IsAlgebraicStack 𝒳.X) :
    ((∀ A : SmoothAtlas 𝒳.X.toSchPseudofunctor,
        LocallyOfFiniteType (𝒳.str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))) ↔
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack 𝒳) ∧
    (CompactSpace B → QuasiSeparatedSpace B →
      (dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳 ↔
        dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack 𝒳 ∧
          @CompactSpace (dmFiniteTypeProperStacks.points 𝒳.X)
            (dmFiniteTypeProperStacks.pointsTopology 𝒳.X))) := by
  constructor
  · constructor
    · intro h
      obtain ⟨A⟩ := h𝒳.nonempty_smoothAtlas
      exact ⟨h𝒳, A, h A⟩
    · rintro ⟨_, A, hA⟩ A'
      exact finite_type_atlas_lft_transfer 𝒳 h𝒳 A A' hA
  · intro hBcomp hBqs
    constructor
    · rintro ⟨hAlg, A, hqc, hlft⟩
      refine ⟨⟨hAlg, A, hlft⟩, ?_⟩
      have hUcomp : CompactSpace A.U := by
        have hcomp : IsCompact ((𝒳.str ((A.map.app (.mk (op A.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) ⁻¹' Set.univ) :=
          hqc.isCompact_preimage Set.univ isOpen_univ isCompact_univ
        simpa [← isCompact_univ_iff] using hcomp
      obtain ⟨hcont, _, hsurj⟩ := points_atlas_and_space_agreement.2 A
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points 𝒳.X) :=
        dmFiniteTypeProperStacks.pointsTopology 𝒳.X
      rw [← isCompact_univ_iff, ← hsurj.range_eq]
      exact isCompact_range hcont
    · rintro ⟨hLocally, hPointsCompact⟩
      exact finite_type_atlas_qc_from_compact 𝒳 h𝒳 hBcomp hBqs hLocally hPointsCompact

/-- Finite type for an algebraic space as a stack agrees with quasi-compact plus LFT on etale presentation. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.algebraic_space_agreement_finite_type"]
theorem algebraic_space_agreement_finite_type {B : Scheme.{u}} (X : Over (AlgSpace.ofScheme.obj B))
    (hBcomp : CompactSpace B) (hBqs : QuasiSeparatedSpace B) :
    (dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace X) ↔
      IsQuasiCompactHom X.hom.hom ∧ HoldsViaSome @LocallyOfFiniteType X.hom.hom) := by
  classical
  -- Helper: build a `SpaceRep` for morphisms between discrete stacks from a presheaf pullback.
  have mkSpaceRep : ∀ {U Y : AlgSpace.{u}}
      (m : StackInGroupoids.Hom (ofAlgSpace U) (ofAlgSpace Y))
      {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace Y).toSchPseudofunctor)
      {P : SchemePresheaf.{u}} (hP : IsAlgebraicSpace P)
      {p₁ : P ⟶ U.obj} {p₂ : P ⟶ yoneda.obj T}
      (_ : IsPullback p₁ p₂ (homOfStrongTrans m) (homOfStrongTrans t)),
      ∃ R : SpaceRep m t, ∃ e : R.space = P, R.toBase = eqToHom e ≫ p₂ := by
    intro U Y m T t P hP p₁ p₂ hp
    let φ : U.obj ⟶ Y.obj := homOfStrongTrans m
    let ψ : yoneda.obj T ⟶ Y.obj := homOfStrongTrans t
    have sub : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
        (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))) (a b : M ⟶ N), a = b :=
      fun _ _ _ _ a b => Subsingleton.elim a b
    let isoEq : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
        {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))}, pt F M = pt F N → (M ≅ N) :=
      fun F S _ _ h => ⟨homOfEq F h, homOfEq F h.symm, sub F S _ _ _ _, sub F S _ _ _ _⟩
    have hb := fun b => (Types.isPullback_iff _ _ _ _).1 (hp.app b)
    have hc : ∀ (b : Scheme.{u}ᵒᵖ) (z : P.obj b), φ.app b (p₁.app b z) = ψ.app b (p₂.app b z) :=
      fun b z => ConcreteCategory.congr_hom (hb b).1 z
    have cpsub : ∀ {b : Scheme.{u}ᵒᵖ}
        {x y : CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor} (a b' : x ⟶ y),
        a = b' := fun {b} {_ _} _ _ =>
      CategoricalPullback.hom_ext (sub U.obj b.unop _ _ _ _) (sub (yoneda.obj T) b.unop _ _ _ _)
    let mk : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, F.obj b →
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
    let E : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ ⥤
        CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
      { obj := fun z => ⟨mk (p₁.app b (pt _ (T := b.unop) z)), mk (p₂.app b (pt _ (T := b.unop) z)),
          isoEq Y.obj b.unop (hc b (pt _ (T := b.unop) z))⟩
        map := fun {z z'} k =>
          { fst := homOfEq U.obj (T := b.unop) (congrArg (p₁.app b) (hom_eq _ k))
            snd := homOfEq (yoneda.obj T) (T := b.unop) (congrArg (p₂.app b) (hom_eq _ k))
            w := sub Y.obj b.unop _ _ _ _ }
        map_id := fun _ => cpsub _ _
        map_comp := fun _ _ => cpsub _ _ }
    let R : SpaceRep m t :=
      { space := P
        isAlgebraicSpace := hP
        equiv := E
        isEquivalence := fun b =>
          { faithful := ⟨fun _ => sub _ b.unop _ _ _ _⟩
            full := ⟨fun k => ⟨homOfEq _ (T := b.unop)
              ((hb b).2.1 _ _ ⟨hom_eq U.obj k.fst, hom_eq (yoneda.obj T) k.snd⟩), cpsub _ _⟩⟩
            essSurj := ⟨fun c => by
              obtain ⟨x, hx₁, hx₂⟩ := (hb b).2.2 (pt U.obj (T := b.unop) c.fst)
                (pt (yoneda.obj T) (T := b.unop) c.snd) (hom_eq Y.obj c.iso.hom)
              exact ⟨mk x, ⟨CategoricalPullback.mkIso (isoEq U.obj b.unop hx₁)
                (isoEq (yoneda.obj T) b.unop hx₂) (sub Y.obj b.unop _ _ _ _)⟩⟩⟩ }
        naturality := fun {b b'} u => NatIso.ofComponents
          (fun z => CategoricalPullback.mkIso
            (isoEq U.obj b'.unop (NatTrans.naturality_apply p₁ u (pt _ (T := b.unop) z)))
            (isoEq (yoneda.obj T) b'.unop (NatTrans.naturality_apply p₂ u (pt _ (T := b.unop) z)))
            (sub Y.obj b'.unop _ _ _ _))
          (fun _ => cpsub _ _) }
    refine ⟨R, rfl, ?_⟩
    rw [eqToHom_refl, Category.id_comp]
    ext b x; rfl
  -- Any étale presentation of `X.left.obj` gives a `SmoothAtlas` of `ofAlgSpace X.left`.
  let atlasOfEtale (π : EtalePresentation X.left.obj) :
      SmoothAtlas (ofAlgSpace X.left).toSchPseudofunctor := by
    let p : StackInGroupoids.Hom (schemeStack π.U) (ofAlgSpace X.left) :=
      CategoryTheory.Pseudofunctor.ofPresheafMap π.a
    have hp_hom : homOfStrongTrans p = π.a := by ext b x; rfl
    have hrep : ∀ (T : Scheme.{u})
        (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace X.left).toSchPseudofunctor),
        ∃ R : SpaceRep p t, HoldsViaSome @Smooth R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
      intro T t
      let g : yoneda.obj T ⟶ X.left.obj := homOfStrongTrans t
      obtain ⟨W, w, fst, hpb⟩ := π.isEtaleAtlas.etale.1 g
      have hpb' : IsPullback fst (yoneda.map w) (homOfStrongTrans p) g := by
        simpa [hp_hom] using hpb
      obtain ⟨R, e, hR⟩ := mkSpaceRep (U := AlgSpace.ofScheme.obj π.U) (Y := X.left) p t
        (IsAlgebraicSpace.yoneda_obj W) hpb'
      let R' : SpaceRep p t := R
      have e' : R'.space = yoneda.obj W := e
      have hR' : R'.toBase = eqToHom e' ≫ yoneda.map w := hR
      let πW : EtalePresentation R'.space := ⟨W, eqToHom e'.symm, EtaleAtlas.of_isIso _⟩
      have hcomp : yoneda.preimage (πW.a ≫ R'.toBase) = w := by simp [πW, hR']
      have hwEt : Etale w := π.isEtaleAtlas.etale.2 g fst w hpb
      have hwSurj : Surjective w := π.isEtaleAtlas.surjective.2 g fst w hpb
      refine ⟨R', ⟨πW, ?_⟩, ⟨πW, ?_⟩⟩
      · rw [hcomp]; infer_instance
      · rw [hcomp]; exact hwSurj
    exact
      { U := π.U
        map := p
        isSmooth := ⟨fun T => isGroupoid (yoneda.obj π.U) T, fun T => isGroupoid X.left.obj T,
          fun T t => let ⟨R, hS, _⟩ := hrep T t; ⟨R, hS⟩⟩
        isSurjective := ⟨fun T => isGroupoid (yoneda.obj π.U) T, fun T => isGroupoid X.left.obj T,
          fun T t => let ⟨R, _, hSu⟩ := hrep T t; ⟨R, hSu⟩⟩ }
  have hatlasStr : ∀ π : EtalePresentation X.left.obj,
      (StackOver.ofAlgSpace X).str (((atlasOfEtale π).map.app (.mk (op (atlasOfEtale π).U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete ((atlasOfEtale π).U ⟶ (atlasOfEtale π).U)) from ⟨⟨𝟙 _⟩⟩)) =
      yoneda.preimage (π.a ≫ X.hom.hom) := by
    intro π
    apply Functor.map_injective yoneda
    rw [yoneda.map_preimage]
    ext S f
    change f ≫ (π.a ≫ X.hom.hom).app (op π.U) (𝟙 π.U) = (π.a ≫ X.hom.hom).app S f
    have hnat := NatTrans.naturality_apply (π.a ≫ X.hom.hom) f.op (𝟙 π.U)
    have hid : (yoneda.obj π.U).map f.op (𝟙 π.U) = f := Category.comp_id f
    rw [hid] at hnat
    exact hnat.symm
  -- `ofAlgSpace X.left` is an algebraic stack.
  have hAlg : IsAlgebraicStack (ofAlgSpace X.left) := by
    refine ⟨fun U a => ⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid X.left.obj T,
      fun T t => ?_⟩, ?_⟩
    · let φ := homOfStrongTrans a
      let ψ := homOfStrongTrans t
      obtain ⟨R, -, -⟩ := mkSpaceRep (U := AlgSpace.ofScheme.obj U) (Y := X.left) a t
        (isAlgebraicSpace_pullback φ ψ (IsAlgebraicSpace.yoneda_obj U)
          (IsAlgebraicSpace.yoneda_obj T) X.left.property)
        (IsPullback.of_hasPullback φ ψ)
      exact ⟨R, trivial⟩
    · obtain ⟨U, a, ha⟩ := X.left.property.exists_etaleAtlas
      exact ⟨atlasOfEtale ⟨U, a, ha⟩⟩
  -- Equivalence for locally of finite type.
  have hLFT_iff : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack (StackOver.ofAlgSpace X) ↔
      HoldsViaSome @LocallyOfFiniteType X.hom.hom := by
    constructor
    · intro hLoc
      obtain ⟨U, a, ha⟩ := X.left.property.exists_etaleAtlas
      let π : EtalePresentation X.left.obj := ⟨U, a, ha⟩
      have hA := (finite_type_atlas_criterion (StackOver.ofAlgSpace X) hAlg).1.2 hLoc (atlasOfEtale π)
      rw [hatlasStr π] at hA
      exact ⟨π, hA⟩
    · rintro ⟨π, hπ⟩
      refine ⟨hAlg, atlasOfEtale π, ?_⟩
      change LocallyOfFiniteType ((StackOver.ofAlgSpace X).str _)
      rw [hatlasStr π]
      exact hπ
  have hfield : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  have hres : ∀ {S Y : Scheme.{u}}, IsSpecOfField S → ∀ f : S ⟶ Y,
      ∃ (y : Y) (k : S ⟶ Spec (Y.residueField y)), k ≫ Y.fromSpecResidueField y = f := by
    intro S Y hS f
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y (e.inv ≫ f)
    exact ⟨_, e.hom ≫ Spec.map _, by rw [Category.assoc, h, Iso.hom_inv_id_assoc]⟩
  constructor
  · intro hFT
    obtain ⟨_, A, hqc, hlft⟩ := hFT
    refine ⟨?_, hLFT_iff.1 ⟨hAlg, A, hlft⟩⟩
    let q : X.left.obj ⟶ yoneda.obj B := X.hom.hom
    intro V hV s
    change CompactSpace (Points (pullback q (yoneda.map s)))
    let strA := (StackOver.ofAlgSpace X).str ((A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
    let uA : yoneda.obj A.U ⟶ X.left.obj := homOfStrongTrans A.map
    have huA_comp : uA ≫ q = yoneda.map strA := by
      ext S f
      change q.app S (uA.app S f) = f ≫ strA
      have hnat := NatTrans.naturality_apply uA f.op (𝟙 A.U)
      have hid : (yoneda.obj A.U).map f.op (𝟙 A.U) = f := Category.comp_id f
      rw [hid] at hnat
      rw [hnat, NatTrans.naturality_apply q f.op (uA.app (op A.U) (𝟙 A.U))]
      rfl
    let Z : Scheme.{u} := pullback strA s
    have : QuasiCompact strA := hqc
    have : QuasiCompact (pullback.snd strA s) := inferInstance
    have hZ_cpt : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (pullback.snd strA s)
    let m : yoneda.obj Z ⟶ pullback q (yoneda.map s) :=
      pullback.lift (yoneda.map (pullback.fst strA s) ≫ uA) (yoneda.map (pullback.snd strA s))
        (by
          rw [Category.assoc, huA_comp, ← Functor.map_comp, ← Functor.map_comp, pullback.condition])
    let fZ : Z → Points (pullback q (yoneda.map s)) :=
      fun z => Points.map m (schemePoint Z z)
    have hfZ_cont : Continuous fZ :=
      continuous_iSup_rng (i := Z) (continuous_iSup_rng (i := m) continuous_coinduced_rng)
    have hfZ_surj : Function.Surjective fZ := by
      refine Points.ind fun ⟨S, hS, z⟩ => ?_
      let x : X.left.obj.obj (op S) := (pullback.fst q (yoneda.map s)).app (op S) z
      let v : S ⟶ V := (pullback.snd q (yoneda.map s)).app (op S) z
      have hxv : q.app (op S) x = v ≫ s :=
        ConcreteCategory.congr_hom (congr_app (pullback.condition (f := q) (g := yoneda.map s)) (op S)) z
      let t : StackInGroupoids.Hom (schemeStack S) (ofAlgSpace X.left) :=
        CategoryTheory.Pseudofunctor.ofPresheafMap (yonedaEquiv.symm x)
      obtain ⟨R, π, hsurj⟩ := A.isSurjective.2.2 S t
      let g : π.U ⟶ S := yoneda.preimage (π.a ≫ R.toBase)
      let h : π.U ⟶ A.U := yoneda.preimage (π.a ≫ R.toSource)
      have hg_eq : yoneda.map g = π.a ≫ R.toBase := yoneda.map_preimage _
      have hh_eq : yoneda.map h = π.a ≫ R.toSource := yoneda.map_preimage _
      obtain ⟨s₀⟩ := (hfield hS).2
      obtain ⟨w, -⟩ := hsurj.1 s₀
      let L : Scheme.{u} := Spec (π.U.residueField w)
      have hL : IsSpecOfField L := ⟨π.U.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let k : L ⟶ π.U := π.U.fromSpecResidueField w
      let i : L ⟶ S := k ≫ g
      let wL : L ⟶ A.U := k ≫ h
      let r : R.space.obj (op L) := π.a.app (op L) k
      let c := (R.equiv (op L)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op L))) from ⟨⟨r⟩⟩)
      have hcfst : pt (yoneda.obj A.U) c.fst = wL := by
        change (π.a ≫ R.toSource).app (op L) k = k ≫ h; rw [← hh_eq]; rfl
      have hcsnd : pt (yoneda.obj S) c.snd = i := by
        change (π.a ≫ R.toBase).app (op L) k = k ≫ g; rw [← hg_eq]; rfl
      have huA_eq : uA.app (op L) wL = X.left.obj.map i.op x := by
        have he1 := hom_eq X.left.obj c.iso.hom
        have h1 : pt X.left.obj ((A.map.app (.mk (op L))).toFunctor.obj c.fst) = uA.app (op L) wL := by
          rw [← hcfst]; rfl
        have h2 : pt X.left.obj ((t.app (.mk (op L))).toFunctor.obj c.snd) = X.left.obj.map i.op x := by
          rw [← hcsnd]
          rfl
        exact h1.symm.trans (he1.trans h2)
      have hcommZ : wL ≫ strA = (i ≫ v) ≫ s := by
        have h1 := ConcreteCategory.congr_hom (congr_app huA_comp (op L)) wL
        change q.app (op L) (uA.app (op L) wL) = wL ≫ strA at h1
        rw [← h1, huA_eq, NatTrans.naturality_apply q i.op x]
        change i ≫ q.app (op S) x = (i ≫ v) ≫ s
        rw [hxv]; exact (Category.assoc i v s).symm
      let lZ : L ⟶ Z := pullback.lift wL (i ≫ v) hcommZ
      obtain ⟨z₀, k', hk'⟩ := hres hL lZ
      refine ⟨z₀, ?_⟩
      simp only [fZ, HodgeAtoms.Stack.schemePoint_eq, Points.map_mk]
      refine Points.sound ⟨L, hL, k', i, ?_⟩
      have hpb := (Types.isPullback_iff _ _ _ _).1
        ((IsPullback.of_hasPullback q (yoneda.map s)).app (op L))
      apply hpb.2.1
      constructor
      · have hn1 := NatTrans.naturality_apply (pullback.fst q (yoneda.map s)) k'.op
          (m.app (op (Spec (Z.residueField z₀))) (Z.fromSpecResidueField z₀))
        have hn2 := NatTrans.naturality_apply (pullback.fst q (yoneda.map s)) i.op z
        change (pullback.fst q (yoneda.map s)).app (op L)
            ((pullback q (yoneda.map s)).map k'.op (m.app _ (Z.fromSpecResidueField z₀))) =
          (pullback.fst q (yoneda.map s)).app (op L)
            ((pullback q (yoneda.map s)).map i.op z)
        rw [hn1, hn2]
        have hm1 : m ≫ pullback.fst q (yoneda.map s) = yoneda.map (pullback.fst strA s) ≫ uA :=
          pullback.lift_fst _ _ _
        have hm1_app : (pullback.fst q (yoneda.map s)).app (op (Spec (Z.residueField z₀)))
            (m.app (op (Spec (Z.residueField z₀))) (Z.fromSpecResidueField z₀)) =
            uA.app (op (Spec (Z.residueField z₀))) (Z.fromSpecResidueField z₀ ≫ pullback.fst strA s) :=
          ConcreteCategory.congr_hom (congr_app hm1 (op (Spec (Z.residueField z₀))))
            (Z.fromSpecResidueField z₀)
        rw [hm1_app, ← NatTrans.naturality_apply uA k'.op]
        change uA.app (op L) (k' ≫ Z.fromSpecResidueField z₀ ≫ pullback.fst strA s) =
          X.left.obj.map i.op x
        rw [← Category.assoc, hk', pullback.lift_fst]
        exact huA_eq
      · have hn1 := NatTrans.naturality_apply (pullback.snd q (yoneda.map s)) k'.op
          (m.app (op (Spec (Z.residueField z₀))) (Z.fromSpecResidueField z₀))
        have hn2 := NatTrans.naturality_apply (pullback.snd q (yoneda.map s)) i.op z
        change (pullback.snd q (yoneda.map s)).app (op L)
            ((pullback q (yoneda.map s)).map k'.op (m.app _ (Z.fromSpecResidueField z₀))) =
          (pullback.snd q (yoneda.map s)).app (op L)
            ((pullback q (yoneda.map s)).map i.op z)
        rw [hn1, hn2]
        have hm2 : m ≫ pullback.snd q (yoneda.map s) = yoneda.map (pullback.snd strA s) :=
          pullback.lift_snd _ _ _
        have hm2_app : (pullback.snd q (yoneda.map s)).app (op (Spec (Z.residueField z₀)))
            (m.app (op (Spec (Z.residueField z₀))) (Z.fromSpecResidueField z₀)) =
            Z.fromSpecResidueField z₀ ≫ pullback.snd strA s :=
          ConcreteCategory.congr_hom (congr_app hm2 (op (Spec (Z.residueField z₀))))
            (Z.fromSpecResidueField z₀)
        rw [hm2_app]
        change k' ≫ Z.fromSpecResidueField z₀ ≫ pullback.snd strA s = i ≫ v
        rw [← Category.assoc, hk', pullback.lift_snd]
    have hrange := hfZ_surj.range_eq
    rw [← isCompact_univ_iff, ← hrange]
    exact isCompact_range hfZ_cont
  · rintro ⟨hQC, hLFT⟩
    refine ((finite_type_atlas_criterion (StackOver.ofAlgSpace X) hAlg).2 hBcomp hBqs).2
      ⟨hLFT_iff.2 hLFT, ?_⟩
    obtain ⟨H⟩ := points_atlas_and_space_agreement.1 X.left
    have hX_cpt : CompactSpace (Points X.left.obj) := by
      have hBcover : Set.univ ⊆ ⋃ V : B.affineOpens, (V.1 : Set B) := by
        intro b _
        have hb : b ∈ ⨆ V : B.affineOpens, V.1 := by rw [iSup_affineOpens_eq_top]; trivial
        obtain ⟨V, hVb⟩ := TopologicalSpace.Opens.mem_iSup.mp hb
        exact Set.mem_iUnion.mpr ⟨V, hVb⟩
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
        (fun V : B.affineOpens => (V.1 : Set B)) (fun V => V.1.isOpen) hBcover
      have pcont : ∀ {A₁ A₂ : SchemePresheaf.{u}} (φ : A₁ ⟶ A₂), Continuous (Points.map φ) := by
        intro A₁ A₂ φ
        refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
        rw [continuous_coinduced_dom]
        have h : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
            fun y => Points.map (u ≫ φ) (schemePoint U y) :=
          funext fun y => (pointsMap_comp u φ _).symm
        rw [h]
        exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
      have hXcover : Set.univ ⊆
          ⋃ V ∈ t, Set.range (Points.map (pullback.fst X.hom.hom (yoneda.map V.1.ι))) := by
        intro p _
        refine Points.ind (fun ⟨S, hS, x⟩ => ?_) p
        let qS : S ⟶ B := X.hom.hom.app (op S) x
        have : Subsingleton S := (hfield hS).1
        obtain ⟨s₀⟩ := (hfield hS).2
        have hs₀ := ht (Set.mem_univ (qS s₀))
        rcases Set.mem_iUnion.1 hs₀ with ⟨V, hV⟩
        rcases Set.mem_iUnion.1 hV with ⟨hVt, hqV⟩
        have hrange : Set.range qS ⊆ Set.range V.1.ι := by
          rintro _ ⟨s', rfl⟩
          rw [Subsingleton.elim s' s₀, Scheme.Opens.range_ι]
          exact hqV
        let qV : S ⟶ V.1.toScheme := IsOpenImmersion.lift V.1.ι qS hrange
        have hqV_eq : qV ≫ V.1.ι = qS := IsOpenImmersion.lift_fac V.1.ι qS hrange
        have hpb := (Types.isPullback_iff _ _ _ _).1
          ((IsPullback.of_hasPullback X.hom.hom (yoneda.map V.1.ι)).app (op S))
        obtain ⟨z, hz₁, -⟩ := hpb.2.2 x qV hqV_eq.symm
        refine Set.mem_iUnion.mpr ⟨V, Set.mem_iUnion.mpr ⟨hVt,
          ⟨Points.mk ⟨S, hS, z⟩, ?_⟩⟩⟩
        rw [Points.map_mk]
        change Points.mk (⟨S, hS, (pullback.fst X.hom.hom (yoneda.map V.1.ι)).app (op S) z⟩ :
          FieldPoint X.left.obj) = Points.mk ⟨S, hS, x⟩
        rw [hz₁]
      rw [← isCompact_univ_iff]
      refine IsCompact.of_isClosed_subset
        (t.isCompact_biUnion fun V _ => ?_) isClosed_univ hXcover
      have : CompactSpace (Points (pullback X.hom.hom (yoneda.map V.1.ι))) :=
        hQC V.1.toScheme V.2 V.1.ι
      exact isCompact_range (pcont _)
    exact @Homeomorph.compactSpace _ _ _ (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace X.left))
      hX_cpt H

/-- LFT on some etale presentation implies DM and unramified etale presentation of Isom. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.algebraic_space_agreement_dm"]
theorem algebraic_space_agreement_dm {B : Scheme.{u}} (X : Over (AlgSpace.ofScheme.obj B))
    (h : HoldsViaSome @LocallyOfFiniteType X.hom.hom) :
    dmFiniteTypeProperStacks.IsDeligneMumfordStack (ofAlgSpace X.left) ∧
      (∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace X.left))
        (R : SpaceRep a b),
        ∃ π : EtalePresentation R.isomSpace,
          FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
            LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase))) := by
  classical
  let _ := h
  have mkSpaceRep : ∀ {U Y : AlgSpace.{u}}
      (m : StackInGroupoids.Hom (ofAlgSpace U) (ofAlgSpace Y))
      {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace Y).toSchPseudofunctor)
      {P : SchemePresheaf.{u}} (hP : IsAlgebraicSpace P)
      {p₁ : P ⟶ U.obj} {p₂ : P ⟶ yoneda.obj T}
      (_ : IsPullback p₁ p₂ (homOfStrongTrans m) (homOfStrongTrans t)),
      ∃ R : SpaceRep m t, ∃ e : R.space = P, R.toBase = eqToHom e ≫ p₂ := by
    intro U Y m T t P hP p₁ p₂ hp
    let φ : U.obj ⟶ Y.obj := homOfStrongTrans m
    let ψ : yoneda.obj T ⟶ Y.obj := homOfStrongTrans t
    have sub : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
        (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))) (a b : M ⟶ N), a = b :=
      fun _ _ _ _ a b => Subsingleton.elim a b
    let isoEq : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
        {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))}, pt F M = pt F N → (M ≅ N) :=
      fun F S _ _ h => ⟨homOfEq F h, homOfEq F h.symm, sub F S _ _ _ _, sub F S _ _ _ _⟩
    have hb := fun b => (Types.isPullback_iff _ _ _ _).1 (hp.app b)
    have hc : ∀ (b : Scheme.{u}ᵒᵖ) (z : P.obj b), φ.app b (p₁.app b z) = ψ.app b (p₂.app b z) :=
      fun b z => ConcreteCategory.congr_hom (hb b).1 z
    have cpsub : ∀ {b : Scheme.{u}ᵒᵖ}
        {x y : CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor} (a b' : x ⟶ y),
        a = b' := fun {b} {_ _} _ _ =>
      CategoricalPullback.hom_ext (sub U.obj b.unop _ _ _ _) (sub (yoneda.obj T) b.unop _ _ _ _)
    let mk : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, F.obj b →
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
    let E : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ ⥤
        CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
      { obj := fun z => ⟨mk (p₁.app b (pt _ (T := b.unop) z)), mk (p₂.app b (pt _ (T := b.unop) z)),
          isoEq Y.obj b.unop (hc b (pt _ (T := b.unop) z))⟩
        map := fun {z z'} k =>
          { fst := homOfEq U.obj (T := b.unop) (congrArg (p₁.app b) (hom_eq _ k))
            snd := homOfEq (yoneda.obj T) (T := b.unop) (congrArg (p₂.app b) (hom_eq _ k))
            w := sub Y.obj b.unop _ _ _ _ }
        map_id := fun _ => cpsub _ _
        map_comp := fun _ _ => cpsub _ _ }
    let R : SpaceRep m t :=
      { space := P
        isAlgebraicSpace := hP
        equiv := E
        isEquivalence := fun b =>
          { faithful := ⟨fun _ => sub _ b.unop _ _ _ _⟩
            full := ⟨fun k => ⟨homOfEq _ (T := b.unop)
              ((hb b).2.1 _ _ ⟨hom_eq U.obj k.fst, hom_eq (yoneda.obj T) k.snd⟩), cpsub _ _⟩⟩
            essSurj := ⟨fun c => by
              obtain ⟨x, hx₁, hx₂⟩ := (hb b).2.2 (pt U.obj (T := b.unop) c.fst)
                (pt (yoneda.obj T) (T := b.unop) c.snd) (hom_eq Y.obj c.iso.hom)
              exact ⟨mk x, ⟨CategoricalPullback.mkIso (isoEq U.obj b.unop hx₁)
                (isoEq (yoneda.obj T) b.unop hx₂) (sub Y.obj b.unop _ _ _ _)⟩⟩⟩ }
        naturality := fun {b b'} u => NatIso.ofComponents
          (fun z => CategoricalPullback.mkIso
            (isoEq U.obj b'.unop (NatTrans.naturality_apply p₁ u (pt _ (T := b.unop) z)))
            (isoEq (yoneda.obj T) b'.unop (NatTrans.naturality_apply p₂ u (pt _ (T := b.unop) z)))
            (sub Y.obj b'.unop _ _ _ _))
          (fun _ => cpsub _ _) }
    refine ⟨R, rfl, ?_⟩
    rw [eqToHom_refl, Category.id_comp]
    ext b x; rfl
  constructor
  · -- Part 1: `IsDeligneMumford (ofAlgSpace X.left)`
    obtain ⟨U, pU, hpU⟩ := X.left.property.exists_etaleAtlas
    let p : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace X.left) :=
      CategoryTheory.Pseudofunctor.ofPresheafMap pU
    have hp_hom : homOfStrongTrans p = pU := by ext b x; rfl
    have hrep : ∀ (T : Scheme.{u})
        (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace X.left).toSchPseudofunctor),
        ∃ R : SpaceRep p t, HoldsViaSome @Etale R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
      intro T t
      let g : yoneda.obj T ⟶ X.left.obj := homOfStrongTrans t
      obtain ⟨W, w, fst, hpb⟩ := hpU.etale.1 g
      have hpb' : IsPullback fst (yoneda.map w) (homOfStrongTrans p) g := by
        simpa [hp_hom] using hpb
      obtain ⟨R, e, hR⟩ := mkSpaceRep (U := AlgSpace.ofScheme.obj U) (Y := X.left) p t
        (IsAlgebraicSpace.yoneda_obj W) hpb'
      let R' : SpaceRep p t := R
      have e' : R'.space = yoneda.obj W := e
      have hR' : R'.toBase = eqToHom e' ≫ yoneda.map w := hR
      let πW : EtalePresentation R'.space := ⟨W, eqToHom e'.symm, EtaleAtlas.of_isIso _⟩
      have hcomp : yoneda.preimage (πW.a ≫ R'.toBase) = w := by simp [πW, hR']
      refine ⟨R', ⟨πW, ?_⟩, ⟨πW, ?_⟩⟩
      · rw [hcomp]; exact hpU.etale.2 g fst w hpb
      · rw [hcomp]; exact hpU.surjective.2 g fst w hpb
    refine ⟨⟨fun V a => ⟨fun T => isGroupoid (yoneda.obj V) T, fun T => isGroupoid X.left.obj T,
        fun T t => ?_⟩, ⟨?_⟩⟩, U, p, ?_, ?_⟩
    · let φ := homOfStrongTrans a
      let ψ := homOfStrongTrans t
      obtain ⟨R, -, -⟩ := mkSpaceRep (U := AlgSpace.ofScheme.obj V) (Y := X.left) a t
        (isAlgebraicSpace_pullback φ ψ (IsAlgebraicSpace.yoneda_obj V)
          (IsAlgebraicSpace.yoneda_obj T) X.left.property)
        (IsPullback.of_hasPullback φ ψ)
      exact ⟨R, trivial⟩
    · exact
        { U := U
          map := p
          isSmooth := ⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid X.left.obj T,
            fun T t => let ⟨R, ⟨πW, hEt⟩, _⟩ := hrep T t; ⟨R, πW, inferInstance⟩⟩
          isSurjective := ⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid X.left.obj T,
            fun T t => let ⟨R, _, hSu⟩ := hrep T t; ⟨R, hSu⟩⟩ }
    · exact ⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid X.left.obj T,
        fun T t => let ⟨R, hEt, _⟩ := hrep T t; ⟨R, hEt⟩⟩
    · exact ⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid X.left.obj T,
        fun T t => let ⟨R, _, hSu⟩ := hrep T t; ⟨R, hSu⟩⟩
  · -- Part 2: `R.isomSpace` has a scheme presentation with `FormallyUnramified` and `LocallyOfFiniteType`.
    intro T a b R
    let φ : yoneda.obj T ⟶ X.left.obj := homOfStrongTrans a
    let ψ : yoneda.obj T ⟶ X.left.obj := homOfStrongTrans b
    -- First show `IsPullback R.toSource R.toBase φ ψ`.
    have hpbR : IsPullback R.toSource R.toBase φ ψ := by
      have sub : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
          (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))) (x y : M ⟶ N), x = y :=
        fun _ _ _ _ x y => Subsingleton.elim x y
      let isoEq : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
          {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))}, pt F M = pt F N → (M ≅ N) :=
        fun F S _ _ h => ⟨homOfEq F h, homOfEq F h.symm, sub F S _ _ _ _, sub F S _ _ _ _⟩
      refine IsPullback.of_forall_isPullback_app fun s => ?_
      have : (R.equiv s).IsEquivalence := R.isEquivalence s
      rw [Types.isPullback_iff]
      refine ⟨?_, ?_, ?_⟩
      · ext x
        exact hom_eq X.left.obj ((R.equiv s).obj
          (show ULift.{u + 1} (Discrete (R.space.obj s)) from ⟨⟨x⟩⟩)).iso.hom
      · rintro x y ⟨h₁, h₂⟩
        let n : (R.equiv s).obj (show ULift.{u + 1} (Discrete (R.space.obj s)) from ⟨⟨x⟩⟩) ⟶
            (R.equiv s).obj (show ULift.{u + 1} (Discrete (R.space.obj s)) from ⟨⟨y⟩⟩) :=
          { fst := homOfEq (yoneda.obj T) h₁
            snd := homOfEq (yoneda.obj T) h₂
            w := sub X.left.obj s.unop _ _ _ _ }
        exact hom_eq R.space ((R.equiv s).preimage n)
      · intro x y hxy
        let c : CategoricalPullback (a.app ⟨s⟩).toFunctor (b.app ⟨s⟩).toFunctor :=
          ⟨(show ULift.{u + 1} (Discrete ((yoneda.obj T).obj s)) from ⟨⟨x⟩⟩),
           (show ULift.{u + 1} (Discrete ((yoneda.obj T).obj s)) from ⟨⟨y⟩⟩),
           isoEq X.left.obj s.unop hxy⟩
        let i := (R.equiv s).asEquivalence.counitIso.app c
        exact ⟨pt R.space (T := s.unop) ((R.equiv s).asEquivalence.inverse.obj c),
          hom_eq (yoneda.obj T) i.hom.fst, hom_eq (yoneda.obj T) i.hom.snd⟩
    -- Pull back `diag X.left.obj` along `prod.lift φ ψ`.
    have hdiag := X.left.property.representableDiagonal.monomorphisms_diag
    obtain ⟨Z, f, uZ, hpbZ⟩ := hdiag.1 (prod.lift φ ψ)
    have hfMono : Mono f := hdiag.2 (prod.lift φ ψ) uZ f hpbZ
    -- Identify `yoneda.obj Z ≅ R.isomSpace` over `yoneda.obj T`.
    have hf_eq : yoneda.map f ≫ φ = yoneda.map f ≫ ψ := by
      have h1 := hpbZ.w =≫ prod.fst
      have h2 := hpbZ.w =≫ prod.snd
      simp only [Category.assoc, prod.lift_fst, prod.lift_snd, Category.comp_id] at h1 h2
      exact h1.symm.trans h2
    let k : yoneda.obj Z ⟶ R.space := hpbR.lift (yoneda.map f) (yoneda.map f) hf_eq
    have hk_src : k ≫ R.toSource = yoneda.map f := hpbR.lift_fst _ _ _
    have hk_base : k ≫ R.toBase = yoneda.map f := hpbR.lift_snd _ _ _
    let eHom : yoneda.obj Z ⟶ R.isomSpace := equalizer.lift k (hk_src.trans hk_base.symm)
    have hisom_eq : R.isomToBase ≫ φ = R.isomToBase ≫ ψ := by
      change (equalizer.ι R.toSource R.toBase ≫ R.toBase) ≫ φ = _
      rw [← equalizer.condition, Category.assoc, hpbR.w, ← Category.assoc]
      rfl
    let eInv : R.isomSpace ⟶ yoneda.obj Z :=
      hpbZ.lift (R.isomToBase ≫ φ) R.isomToBase (by
        apply prod.hom_ext
        · simp
        · simp [hisom_eq])
    have heHom_base : eHom ≫ R.isomToBase = yoneda.map f := by
      change equalizer.lift k _ ≫ equalizer.ι R.toSource R.toBase ≫ R.toBase = yoneda.map f
      rw [equalizer.lift_ι_assoc, hk_base]
    have heInv_base : eInv ≫ yoneda.map f = R.isomToBase := hpbZ.lift_snd _ _ _
    let e : yoneda.obj Z ≅ R.isomSpace :=
      { hom := eHom
        inv := eInv
        hom_inv_id := by
          apply (cancel_mono (yoneda.map f)).1
          rw [Category.assoc, heInv_base, heHom_base, Category.id_comp]
        inv_hom_id := by
          change (eInv ≫ eHom : equalizer R.toSource R.toBase ⟶ equalizer R.toSource R.toBase) = 𝟙 _
          apply equalizer.hom_ext
          have h1 : (eInv ≫ eHom : equalizer R.toSource R.toBase ⟶ equalizer R.toSource R.toBase) ≫
              equalizer.ι R.toSource R.toBase = eInv ≫ k := by
            show (eInv ≫ equalizer.lift k _) ≫ equalizer.ι R.toSource R.toBase = eInv ≫ k
            rw [Category.assoc, equalizer.lift_ι]
          rw [h1, Category.id_comp]
          apply hpbR.hom_ext
          · rw [Category.assoc, hk_src, heInv_base]
            exact (equalizer.condition R.toSource R.toBase).symm
          · rw [Category.assoc, hk_base, heInv_base]
            rfl }
    have : IsIso e.hom := Iso.isIso_hom e
    let π : EtalePresentation R.isomSpace := ⟨Z, e.hom, EtaleAtlas.of_isIso e.hom⟩
    have hpre : yoneda.preimage (π.a ≫ R.isomToBase) = f := by
      change yoneda.preimage (eHom ≫ R.isomToBase) = f
      rw [heHom_base, yoneda.preimage_map]
    refine ⟨π, ?_, ?_⟩
    · rw [hpre]
      have : IsIso (pullback.fst f f) := inferInstance
      have hdiag_iso : IsIso (pullback.diagonal f) :=
        IsIso.of_isIso_comp_right (pullback.diagonal f) (pullback.fst f f)
      have : IsOpenImmersion (pullback.diagonal f) := inferInstance
      infer_instance
    · rw [hpre]
      -- Prove `LocallyOfFiniteType f` via fppf descent along an étale cover of `T`.
      obtain ⟨U, pU, hpU⟩ := X.left.property.exists_etaleAtlas
      obtain ⟨V₁, v₁, u₁', hpb1⟩ := hpU.etale.1 φ
      have hv₁Et : Etale v₁ := hpU.etale.2 φ u₁' v₁ hpb1
      have hv₁Surj : Surjective v₁ := hpU.surjective.2 φ u₁' v₁ hpb1
      let u₁ : V₁ ⟶ U := yoneda.preimage u₁'
      have hu₁_eq : yoneda.map u₁ = u₁' := yoneda.map_preimage _
      obtain ⟨V₂, v₂, u₂', hpb2⟩ := hpU.etale.1 (yoneda.map v₁ ≫ ψ)
      have hv₂Et : Etale v₂ := hpU.etale.2 (yoneda.map v₁ ≫ ψ) u₂' v₂ hpb2
      have hv₂Surj : Surjective v₂ := hpU.surjective.2 (yoneda.map v₁ ≫ ψ) u₂' v₂ hpb2
      let u₂ : V₂ ⟶ U := yoneda.preimage u₂'
      have hu₂_eq : yoneda.map u₂ = u₂' := yoneda.map_preimage _
      let v : V₂ ⟶ T := v₂ ≫ v₁
      have hvEt : Etale v := inferInstance
      have hvSurj : Surjective v := inferInstance
      obtain ⟨W, w, wU', hpbW⟩ := hpU.etale.1 (yoneda.map u₂ ≫ pU)
      have hwEt : Etale w := hpU.etale.2 (yoneda.map u₂ ≫ pU) wU' w hpbW
      let wU : W ⟶ U := yoneda.preimage wU'
      have hwU_eq : yoneda.map wU = wU' := yoneda.map_preimage _
      let diagU := pullback.diagonal (terminal.from U)
      let pairW : W ⟶ pullback (terminal.from U) (terminal.from U) :=
        pullback.lift wU (w ≫ v₂ ≫ u₁) (Subsingleton.elim _ _)
      let D : Scheme.{u} := pullback diagU pairW
      let kD : D ⟶ W := pullback.snd diagU pairW
      have hkD_eq : kD ≫ wU = kD ≫ w ≫ v₂ ≫ u₁ := by
        have h1 := (pullback.condition (f := diagU) (g := pairW)) =≫ pullback.fst _ _
        have h2 := (pullback.condition (f := diagU) (g := pairW)) =≫ pullback.snd _ _
        simp only [Category.assoc, diagU, pullback.diagonal_fst, pullback.diagonal_snd,
          Category.comp_id, pairW, pullback.lift_fst, pullback.lift_snd] at h1 h2
        exact h1.symm.trans h2
      have hkD_imm : IsImmersion kD :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (IsPullback.of_hasPullback diagU pairW) (inferInstance : IsImmersion diagU)
      have hD_lft : LocallyOfFiniteType (kD ≫ w) := by
        have : LocallyOfFiniteType kD := inferInstance
        have : LocallyOfFiniteType w := inferInstance
        infer_instance
      have hD_comm : yoneda.map (kD ≫ w ≫ v) ≫ φ = yoneda.map (kD ≫ w ≫ v) ≫ ψ := by
        calc yoneda.map (kD ≫ w ≫ v) ≫ φ
            = yoneda.map (kD ≫ w ≫ v₂) ≫ (yoneda.map v₁ ≫ φ) := by
                simp only [v, Functor.map_comp, Category.assoc]
          _ = yoneda.map (kD ≫ w ≫ v₂) ≫ (yoneda.map u₁ ≫ pU) := by
                rw [← hpb1.w, hu₁_eq]
          _ = yoneda.map (kD ≫ w ≫ v₂ ≫ u₁) ≫ pU := by
                simp only [Functor.map_comp, Category.assoc]
          _ = yoneda.map (kD ≫ wU) ≫ pU := by congr 1; exact congrArg yoneda.map hkD_eq.symm
          _ = yoneda.map kD ≫ (wU' ≫ pU) := by rw [Functor.map_comp, Category.assoc, hwU_eq]
          _ = yoneda.map kD ≫ (yoneda.map w ≫ yoneda.map u₂ ≫ pU) := by rw [hpbW.w]
          _ = yoneda.map (kD ≫ w) ≫ (u₂' ≫ pU) := by
                simp only [Functor.map_comp, Category.assoc, hu₂_eq]
          _ = yoneda.map (kD ≫ w) ≫ (yoneda.map v₂ ≫ yoneda.map v₁ ≫ ψ) := by rw [hpb2.w]
          _ = yoneda.map (kD ≫ w ≫ v) ≫ ψ := by
                simp only [v, Functor.map_comp, Category.assoc]
      let dZ' : yoneda.obj D ⟶ yoneda.obj Z :=
        hpbZ.lift (yoneda.map (kD ≫ w ≫ v) ≫ φ) (yoneda.map (kD ≫ w ≫ v)) (by
          apply prod.hom_ext
          · simp
          · simpa only [Functor.map_comp, Category.assoc, prod.lift_snd, Category.comp_id] using hD_comm)
      let dZ : D ⟶ Z := yoneda.preimage dZ'
      have hdZ_eq : yoneda.map dZ = dZ' := yoneda.map_preimage _
      have hdZ_f : dZ ≫ f = (kD ≫ w) ≫ v := by
        apply Functor.map_injective yoneda
        rw [Functor.map_comp, hdZ_eq]
        have h1 : dZ' ≫ yoneda.map f = yoneda.map (kD ≫ w ≫ v) := hpbZ.lift_snd _ _ _
        rw [h1, Category.assoc]
      have hpbD : IsPullback (kD ≫ w) dZ v f := by
        let liftD : ∀ s : PullbackCone v f, s.pt ⟶ D := fun s =>
          have hs_eq : yoneda.map (s.fst ≫ v₂ ≫ u₁) ≫ pU = yoneda.map (s.fst ≫ u₂) ≫ pU := by
            calc yoneda.map (s.fst ≫ v₂ ≫ u₁) ≫ pU
                = yoneda.map (s.fst ≫ v₂) ≫ (u₁' ≫ pU) := by
                    simp only [Functor.map_comp, Category.assoc, hu₁_eq]
              _ = yoneda.map (s.fst ≫ v₂) ≫ (yoneda.map v₁ ≫ φ) := by rw [hpb1.w]
              _ = yoneda.map (s.fst ≫ v) ≫ φ := by simp only [v, Functor.map_comp, Category.assoc]
              _ = yoneda.map (s.snd ≫ f) ≫ φ := by rw [s.condition]
              _ = yoneda.map s.snd ≫ (yoneda.map f ≫ φ) := by rw [Functor.map_comp, Category.assoc]
              _ = yoneda.map s.snd ≫ (yoneda.map f ≫ ψ) := by rw [hf_eq]
              _ = yoneda.map (s.fst ≫ v) ≫ ψ := by
                    rw [← Category.assoc, ← Functor.map_comp, ← s.condition]
              _ = yoneda.map s.fst ≫ (yoneda.map v₂ ≫ yoneda.map v₁ ≫ ψ) := by
                    simp only [v, Functor.map_comp, Category.assoc]
              _ = yoneda.map s.fst ≫ (u₂' ≫ pU) := by rw [← hpb2.w]
              _ = yoneda.map (s.fst ≫ u₂) ≫ pU := by
                    simp only [Functor.map_comp, Category.assoc, hu₂_eq]
          let sW' : yoneda.obj s.pt ⟶ yoneda.obj W :=
            hpbW.lift (yoneda.map (s.fst ≫ v₂ ≫ u₁)) (yoneda.map s.fst) (by
              simpa [Functor.map_comp, Category.assoc] using hs_eq)
          let sW : s.pt ⟶ W := yoneda.preimage sW'
          have hsW_wU : sW ≫ wU = s.fst ≫ v₂ ≫ u₁ := by
            apply Functor.map_injective yoneda
            rw [Functor.map_comp, yoneda.map_preimage, hwU_eq]
            exact hpbW.lift_fst _ _ _
          have hsW_w : sW ≫ w = s.fst := by
            apply Functor.map_injective yoneda
            rw [Functor.map_comp, yoneda.map_preimage]
            exact hpbW.lift_snd _ _ _
          pullback.lift (s.fst ≫ v₂ ≫ u₁) sW (by
            apply pullback.hom_ext
            · simp [diagU, pairW, hsW_wU]
            · simp only [diagU, pairW, Category.assoc, pullback.diagonal_snd, Category.comp_id,
                pullback.lift_snd]
              rw [← Category.assoc sW, hsW_w])
        have hliftD_w : ∀ s : PullbackCone v f, liftD s ≫ kD ≫ w = s.fst := by
          intro s
          dsimp only [liftD]
          simp only [kD, ← Category.assoc, pullback.lift_snd]
          apply Functor.map_injective yoneda
          rw [Functor.map_comp, yoneda.map_preimage]
          exact hpbW.lift_snd _ _ _
        have hliftD_wU : ∀ s : PullbackCone v f, liftD s ≫ kD ≫ wU = s.fst ≫ v₂ ≫ u₁ := by
          intro s
          dsimp only [liftD]
          simp only [kD, ← Category.assoc, pullback.lift_snd]
          apply Functor.map_injective yoneda
          rw [Functor.map_comp, yoneda.map_preimage, hwU_eq]
          exact hpbW.lift_fst _ _ _
        refine ⟨⟨hdZ_f.symm⟩, ⟨PullbackCone.IsLimit.mk _ liftD hliftD_w ?_ ?_⟩⟩
        · intro s
          apply (cancel_mono f).1
          rw [Category.assoc, hdZ_f, ← Category.assoc, hliftD_w s, s.condition]
        · intro s l hl1 _
          have hkD_mono : Mono kD := inferInstance
          apply (cancel_mono kD).1
          apply Functor.map_injective yoneda
          apply hpbW.hom_ext
          · have h1 : (l ≫ kD) ≫ wU = (liftD s ≫ kD) ≫ wU := by
              calc (l ≫ kD) ≫ wU = l ≫ kD ≫ wU := Category.assoc _ _ _
                _ = l ≫ kD ≫ w ≫ v₂ ≫ u₁ := by rw [hkD_eq]
                _ = (l ≫ kD ≫ w) ≫ v₂ ≫ u₁ := by simp only [Category.assoc]
                _ = s.fst ≫ v₂ ≫ u₁ := by rw [hl1]
                _ = (liftD s ≫ kD) ≫ wU := by rw [Category.assoc, hliftD_wU s]
            simpa only [Functor.map_comp, Category.assoc, hwU_eq] using congrArg yoneda.map h1
          · have h2 : (l ≫ kD) ≫ w = (liftD s ≫ kD) ≫ w := by
              rw [Category.assoc, hl1, Category.assoc, hliftD_w s]
            simpa only [Functor.map_comp, Category.assoc] using congrArg yoneda.map h2
      have : IsZariskiLocalAtTarget @LocallyOfFiniteType :=
        HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFiniteType)
          (Q := RingHom.FiniteType)
      have : UniversallyOpen v := UniversallyOpen.of_flat v
      have hv_open : IsOpenMap v := v.isOpenMap
      -- Cover `T` by open images `O_y = v '' W_y` of affine opens `W_y ⊆ V₂` mapping into affine opens of `T`.
      have hcov : ∀ t : T, ∃ O : T.Opens, t ∈ O ∧ LocallyOfFiniteType (f ∣_ O) := by
        intro t
        obtain ⟨y, hy⟩ := hvSurj.1 t
        obtain ⟨_, ⟨U_t, hUt_aff, rfl⟩, hUt_mem, -⟩ :=
          T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ t) isOpen_univ
        obtain ⟨_, ⟨W_y, hWy_aff, rfl⟩, hWy_mem, hWy_sub⟩ :=
          V₂.isBasis_affineOpens.exists_subset_of_mem_open
            (show y ∈ (v ⁻¹ᵁ U_t : Set V₂) by rw [← hy] at hUt_mem; exact hUt_mem)
            (v ⁻¹ᵁ U_t).isOpen
        let W_y' : V₂.Opens := W_y
        let O : T.Opens := ⟨v '' (W_y' : Set V₂), hv_open _ W_y'.isOpen⟩
        have htO : t ∈ O := ⟨y, hWy_mem, hy⟩
        have hO_le : O ≤ U_t := by
          rintro _ ⟨x, hx, rfl⟩
          exact hWy_sub hx
        have hO_qs : QuasiSeparatedSpace O := by
          have : IsAffine U_t := hUt_aff
          let inc : (O : Scheme.{u}) ⟶ (U_t : Scheme.{u}) := T.homOfLE hO_le
          have : IsOpenImmersion inc := inferInstance
          exact quasiSeparatedSpace_of_quasiSeparated inc
        let vW : (W_y' : Scheme.{u}) ⟶ (O : Scheme.{u}) :=
          IsOpenImmersion.lift O.ι (W_y'.ι ≫ v) (by
            rintro _ ⟨x, rfl⟩
            exact ⟨⟨v x.1, x.1, x.2, rfl⟩, rfl⟩)
        have hvW_comp : vW ≫ O.ι = W_y'.ι ≫ v := IsOpenImmersion.lift_fac _ _ _
        have hvW_surj : Surjective vW := by
          refine ⟨fun o => ?_⟩
          obtain ⟨x, hx, hxv⟩ := o.2
          refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
          change (vW ≫ O.ι) ⟨x, hx⟩ = o.1
          rw [hvW_comp]
          exact hxv
        have hvW_flat : Flat vW := by
          have hWle : W_y' ≤ v ⁻¹ᵁ O := fun x hx => ⟨x, hx, rfl⟩
          have hvW_fac : vW = V₂.homOfLE hWle ≫ (v ∣_ O) := by
            apply (cancel_mono O.ι).1
            rw [hvW_comp, Category.assoc, morphismRestrict_ι, ← Category.assoc (V₂.homOfLE hWle),
              Scheme.homOfLE_ι]
          rw [hvW_fac]
          infer_instance
        have hvW_qc : QuasiCompact vW := by
          have : IsAffine W_y' := hWy_aff
          exact quasiCompact_of_compactSpace vW
        let fO : (f ⁻¹ᵁ O).toScheme ⟶ O.toScheme := f ∣_ O
        have hpbO : IsPullback fO (f ⁻¹ᵁ O).ι O.ι f :=
          isPullback_morphismRestrict f O
        have hpb_top : IsPullback (pullback.fst (kD ≫ w) W_y'.ι) (pullback.snd (kD ≫ w) W_y'.ι)
            (kD ≫ w) W_y'.ι := IsPullback.of_hasPullback _ _
        have hpb_outer : IsPullback (pullback.fst (kD ≫ w) W_y'.ι ≫ dZ)
            (pullback.snd (kD ≫ w) W_y'.ι) f (vW ≫ O.ι) := by
          rw [hvW_comp]
          exact hpb_top.paste_horiz hpbD.flip
        have hpb_inner : IsPullback
            (hpbO.flip.lift (pullback.fst (kD ≫ w) W_y'.ι ≫ dZ) (pullback.snd (kD ≫ w) W_y'.ι ≫ vW)
              (by simpa [Category.assoc] using hpb_outer.w))
            (pullback.snd (kD ≫ w) W_y'.ι) fO vW :=
          IsPullback.of_right (by simpa [Category.assoc] using hpb_outer)
            (hpbO.flip.lift_snd _ _ _) hpbO.flip
        have hP_lft : LocallyOfFiniteType (pullback.snd (kD ≫ w) W_y'.ι) :=
          MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb_top hD_lft
        have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) vW :=
          ⟨⟨hvW_surj, hvW_flat⟩, hvW_qc⟩
        exact ⟨O, htO, MorphismProperty.of_isPullback_of_descendsAlong
          (P := @LocallyOfFiniteType) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
          hpb_inner.flip hQ hP_lft⟩
      choose O hO_mem hO_lft using hcov
      have hiSup : ⨆ t : T, O t = ⊤ := eq_top_iff.2 fun t _ =>
        TopologicalSpace.Opens.mem_iSup.2 ⟨t, hO_mem t⟩
      exact (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFiniteType) O hiSup).2 hO_lft

/-- Separated for an algebraic space as a stack agrees with separatedness of the structure morphism. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.algebraic_space_agreement_separated"]
theorem algebraic_space_agreement_separated {B : Scheme.{u}} (X : Over (AlgSpace.ofScheme.obj B)) :
    (dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace X) ↔ IsSeparatedHom X.hom.hom) := by
  classical
  let q : X.left.obj ⟶ yoneda.obj B := X.hom.hom
  have hAlg : IsAlgebraicStack (ofAlgSpace X.left) := by
    have mkSpaceRep : ∀ {U Y : AlgSpace.{u}}
        (m : StackInGroupoids.Hom (ofAlgSpace U) (ofAlgSpace Y))
        {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace Y).toSchPseudofunctor)
        {P : SchemePresheaf.{u}} (hP : IsAlgebraicSpace P)
        {p₁ : P ⟶ U.obj} {p₂ : P ⟶ yoneda.obj T}
        (_ : IsPullback p₁ p₂ (homOfStrongTrans m) (homOfStrongTrans t)),
        ∃ R : SpaceRep m t, ∃ e : R.space = P, R.toBase = eqToHom e ≫ p₂ := by
      intro U Y m T t P hP p₁ p₂ hp
      let φ : U.obj ⟶ Y.obj := homOfStrongTrans m
      let ψ : yoneda.obj T ⟶ Y.obj := homOfStrongTrans t
      have sub : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
          (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))) (a b : M ⟶ N), a = b :=
        fun _ _ _ _ a b => Subsingleton.elim a b
      let isoEq : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
          {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))}, pt F M = pt F N → (M ≅ N) :=
        fun F S _ _ h => ⟨homOfEq F h, homOfEq F h.symm, sub F S _ _ _ _, sub F S _ _ _ _⟩
      have hb := fun b => (Types.isPullback_iff _ _ _ _).1 (hp.app b)
      have hc : ∀ (b : Scheme.{u}ᵒᵖ) (z : P.obj b), φ.app b (p₁.app b z) = ψ.app b (p₂.app b z) :=
        fun b z => ConcreteCategory.congr_hom (hb b).1 z
      have cpsub : ∀ {b : Scheme.{u}ᵒᵖ}
          {x y : CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor} (a b' : x ⟶ y),
          a = b' := fun {b} {_ _} _ _ =>
        CategoricalPullback.hom_ext (sub U.obj b.unop _ _ _ _) (sub (yoneda.obj T) b.unop _ _ _ _)
      let mk : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, F.obj b →
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
      let E : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ ⥤
          CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
        { obj := fun z => ⟨mk (p₁.app b (pt _ (T := b.unop) z)), mk (p₂.app b (pt _ (T := b.unop) z)),
            isoEq Y.obj b.unop (hc b (pt _ (T := b.unop) z))⟩
          map := fun {z z'} k =>
            { fst := homOfEq U.obj (T := b.unop) (congrArg (p₁.app b) (hom_eq _ k))
              snd := homOfEq (yoneda.obj T) (T := b.unop) (congrArg (p₂.app b) (hom_eq _ k))
              w := sub Y.obj b.unop _ _ _ _ }
          map_id := fun _ => cpsub _ _
          map_comp := fun _ _ => cpsub _ _ }
      let R : SpaceRep m t :=
        { space := P
          isAlgebraicSpace := hP
          equiv := E
          isEquivalence := fun b =>
            { faithful := ⟨fun _ => sub _ b.unop _ _ _ _⟩
              full := ⟨fun k => ⟨homOfEq _ (T := b.unop)
                ((hb b).2.1 _ _ ⟨hom_eq U.obj k.fst, hom_eq (yoneda.obj T) k.snd⟩), cpsub _ _⟩⟩
              essSurj := ⟨fun c => by
                obtain ⟨x, hx₁, hx₂⟩ := (hb b).2.2 (pt U.obj (T := b.unop) c.fst)
                  (pt (yoneda.obj T) (T := b.unop) c.snd) (hom_eq Y.obj c.iso.hom)
                exact ⟨mk x, ⟨CategoricalPullback.mkIso (isoEq U.obj b.unop hx₁)
                  (isoEq (yoneda.obj T) b.unop hx₂) (sub Y.obj b.unop _ _ _ _)⟩⟩⟩ }
          naturality := fun {b b'} u => NatIso.ofComponents
            (fun z => CategoricalPullback.mkIso
              (isoEq U.obj b'.unop (NatTrans.naturality_apply p₁ u (pt _ (T := b.unop) z)))
              (isoEq (yoneda.obj T) b'.unop (NatTrans.naturality_apply p₂ u (pt _ (T := b.unop) z)))
              (sub Y.obj b'.unop _ _ _ _))
            (fun _ => cpsub _ _) }
      refine ⟨R, rfl, ?_⟩
      rw [eqToHom_refl, Category.id_comp]
      ext b x; rfl
    obtain ⟨U, pU, hpU⟩ := X.left.property.exists_etaleAtlas
    let p : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace X.left) :=
      CategoryTheory.Pseudofunctor.ofPresheafMap pU
    have hp_hom : homOfStrongTrans p = pU := by ext b x; rfl
    refine ⟨fun V a => ⟨fun T => isGroupoid (yoneda.obj V) T, fun T => isGroupoid X.left.obj T,
        fun T t => ?_⟩, ⟨?_⟩⟩
    · let φ := homOfStrongTrans a
      let ψ := homOfStrongTrans t
      obtain ⟨R, -, -⟩ := mkSpaceRep (U := AlgSpace.ofScheme.obj V) (Y := X.left) a t
        (isAlgebraicSpace_pullback φ ψ (IsAlgebraicSpace.yoneda_obj V)
          (IsAlgebraicSpace.yoneda_obj T) X.left.property)
        (IsPullback.of_hasPullback φ ψ)
      exact ⟨R, trivial⟩
    · have hrep : ∀ (T : Scheme.{u})
          (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace X.left).toSchPseudofunctor),
          ∃ R : SpaceRep p t, HoldsViaSome @Smooth R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
        intro T t
        let g : yoneda.obj T ⟶ X.left.obj := homOfStrongTrans t
        obtain ⟨W, w, fst, hpb⟩ := hpU.etale.1 g
        have hpb' : IsPullback fst (yoneda.map w) (homOfStrongTrans p) g := by
          simpa [hp_hom] using hpb
        obtain ⟨R, e, hR⟩ := mkSpaceRep (U := AlgSpace.ofScheme.obj U) (Y := X.left) p t
          (IsAlgebraicSpace.yoneda_obj W) hpb'
        let R' : SpaceRep p t := R
        have e' : R'.space = yoneda.obj W := e
        have hR' : R'.toBase = eqToHom e' ≫ yoneda.map w := hR
        let πW : EtalePresentation R'.space := ⟨W, eqToHom e'.symm, EtaleAtlas.of_isIso _⟩
        have hcomp : yoneda.preimage (πW.a ≫ R'.toBase) = w := by simp [πW, hR']
        have hwEt : Etale w := hpU.etale.2 g fst w hpb
        refine ⟨R', ⟨πW, ?_⟩, ⟨πW, ?_⟩⟩
        · rw [hcomp]; infer_instance
        · rw [hcomp]; exact hpU.surjective.2 g fst w hpb
      exact
        { U := U
          map := p
          isSmooth := ⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid X.left.obj T,
            fun T t => let ⟨R, hS, _⟩ := hrep T t; ⟨R, hS⟩⟩
          isSurjective := ⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid X.left.obj T,
            fun T t => let ⟨R, _, hSu⟩ := hrep T t; ⟨R, hSu⟩⟩ }
  -- Helper: transport `IsProperHom` across an isomorphism over `yoneda.obj T`.
  have properIso : ∀ {A₁ A₂ : SchemePresheaf.{u}} {T : Scheme.{u}}
      {q₁ : A₁ ⟶ yoneda.obj T} {q₂ : A₂ ⟶ yoneda.obj T}
      (e : A₁ ≅ A₂) (_ : e.hom ≫ q₂ = q₁), IsProperHom q₁ ↔ IsProperHom q₂ := by
    intro A₁ A₂ T q₁ q₂ e he
    have he_inv : e.inv ≫ q₁ = q₂ := by rw [← he]; simp
    have hsome : HoldsViaSome @LocallyOfFiniteType q₁ ↔ HoldsViaSome @LocallyOfFiniteType q₂ := by
      constructor
      · rintro ⟨π, hπ⟩
        refine ⟨⟨π.U, π.a ≫ e.hom, π.isEtaleAtlas.comp_iso e⟩, ?_⟩
        simpa [Category.assoc, he] using hπ
      · rintro ⟨π, hπ⟩
        refine ⟨⟨π.U, π.a ≫ e.inv, π.isEtaleAtlas.comp_iso e.symm⟩, ?_⟩
        simpa [Category.assoc, he_inv] using hπ
    have hsep : IsSeparatedHom q₁ ↔ IsSeparatedHom q₂ := by
      unfold IsSeparatedHom
      let pbIso : pullback q₁ q₁ ≅ pullback q₂ q₂ := asIso
        (pullback.map q₁ q₁ q₂ q₂ e.hom e.hom (𝟙 _) (by simpa using he.symm) (by simpa using he.symm))
      have hdiag : e.hom ≫ pullback.diagonal q₂ = pullback.diagonal q₁ ≫ pbIso.hom := by
        apply pullback.hom_ext <;> simp [pbIso, pullback.map]
      have : (MorphismProperty.presheaf @IsClosedImmersion).RespectsIso :=
        MorphismProperty.relative_respectsIso (P := @IsClosedImmersion) (F := yoneda)
      exact MorphismProperty.arrow_mk_iso_iff
        (P := MorphismProperty.presheaf @IsClosedImmersion) (Arrow.isoMk e pbIso hdiag)
    have hqc : IsQuasiCompactHom q₁ ↔ IsQuasiCompactHom q₂ := by
      unfold IsQuasiCompactHom
      constructor
      · intro h V hV s
        let pbIso : pullback q₁ (yoneda.map s) ≅ pullback q₂ (yoneda.map s) := asIso
          (pullback.map q₁ (yoneda.map s) q₂ (yoneda.map s) e.hom (𝟙 _) (𝟙 _)
            (by simpa using he.symm) (by simp))
        exact @Homeomorph.compactSpace _ _ _ _ (h V hV s) (pointsMap_isHomeomorph pbIso.hom).homeomorph
      · intro h V hV s
        let pbIso : pullback q₁ (yoneda.map s) ≅ pullback q₂ (yoneda.map s) := asIso
          (pullback.map q₁ (yoneda.map s) q₂ (yoneda.map s) e.hom (𝟙 _) (𝟙 _)
            (by simpa using he.symm) (by simp))
        exact @Homeomorph.compactSpace _ _ _ _ (h V hV s) (pointsMap_isHomeomorph pbIso.hom).homeomorph.symm
    have huc : IsUniversallyClosedHom q₁ ↔ IsUniversallyClosedHom q₂ := by
      unfold IsUniversallyClosedHom
      constructor
      · intro h T' s
        let pbIso : pullback q₂ (yoneda.map s) ≅ pullback q₁ (yoneda.map s) := asIso
          (pullback.map q₂ (yoneda.map s) q₁ (yoneda.map s) e.inv (𝟙 _) (𝟙 _)
            (by simpa using he_inv.symm) (by simp))
        have hcomp : Points.map (pullback.snd q₁ (yoneda.map s)) ∘ Points.map pbIso.hom =
            Points.map (pullback.snd q₂ (yoneda.map s)) := by
          funext x
          change Points.map (pullback.snd q₁ (yoneda.map s)) (Points.map pbIso.hom x) = _
          rw [← pointsMap_comp]
          simp [pbIso, pullback.map]
        rw [← hcomp]
        exact (h T' s).comp (pointsMap_isHomeomorph pbIso.hom).homeomorph.isClosedMap
      · intro h T' s
        let pbIso : pullback q₁ (yoneda.map s) ≅ pullback q₂ (yoneda.map s) := asIso
          (pullback.map q₁ (yoneda.map s) q₂ (yoneda.map s) e.hom (𝟙 _) (𝟙 _)
            (by simpa using he.symm) (by simp))
        have hcomp : Points.map (pullback.snd q₂ (yoneda.map s)) ∘ Points.map pbIso.hom =
            Points.map (pullback.snd q₁ (yoneda.map s)) := by
          funext x
          change Points.map (pullback.snd q₂ (yoneda.map s)) (Points.map pbIso.hom x) = _
          rw [← pointsMap_comp]
          simp [pbIso, pullback.map]
        rw [← hcomp]
        exact (h T' s).comp (pointsMap_isHomeomorph pbIso.hom).homeomorph.isClosedMap
    unfold IsProperHom
    rw [hsep, hqc, hsome, huc]
  -- Core identification: for `T`, `a, b` with equal structure maps to `B`, `R : SpaceRep a b`,
  -- `R.isomToBase` is isomorphic over `yoneda.obj T` to `yoneda.map f` for a mono `f : Z ⟶ T`
  -- that is the pullback of `pullback.diagonal q` along `pullback.lift (homOfStrongTrans a) (homOfStrongTrans b)`.
  have isomPullback : ∀ (T : Scheme.{u})
      (a b : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace X.left))
      (hstr : homOfStrongTrans a ≫ q = homOfStrongTrans b ≫ q) (R : SpaceRep a b),
      ∃ (Z : Scheme.{u}) (f : Z ⟶ T) (uZ : yoneda.obj Z ⟶ X.left.obj)
        (e : yoneda.obj Z ≅ R.isomSpace),
        Mono f ∧ e.hom ≫ R.isomToBase = yoneda.map f ∧
        IsPullback uZ (yoneda.map f) (pullback.diagonal q)
          (pullback.lift (homOfStrongTrans a) (homOfStrongTrans b) hstr) := by
    intro T a b hstr R
    let φ := homOfStrongTrans a
    let ψ := homOfStrongTrans b
    have hpbR : IsPullback R.toSource R.toBase φ ψ := by
      have sub : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
          (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))) (x y : M ⟶ N), x = y :=
        fun _ _ _ _ x y => Subsingleton.elim x y
      let isoEq : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
          {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))}, pt F M = pt F N → (M ≅ N) :=
        fun F S _ _ h => ⟨homOfEq F h, homOfEq F h.symm, sub F S _ _ _ _, sub F S _ _ _ _⟩
      refine IsPullback.of_forall_isPullback_app fun s => ?_
      have : (R.equiv s).IsEquivalence := R.isEquivalence s
      rw [Types.isPullback_iff]
      refine ⟨?_, ?_, ?_⟩
      · ext x
        exact hom_eq X.left.obj ((R.equiv s).obj
          (show ULift.{u + 1} (Discrete (R.space.obj s)) from ⟨⟨x⟩⟩)).iso.hom
      · rintro x y ⟨h₁, h₂⟩
        let n : (R.equiv s).obj (show ULift.{u + 1} (Discrete (R.space.obj s)) from ⟨⟨x⟩⟩) ⟶
            (R.equiv s).obj (show ULift.{u + 1} (Discrete (R.space.obj s)) from ⟨⟨y⟩⟩) :=
          { fst := homOfEq (yoneda.obj T) h₁
            snd := homOfEq (yoneda.obj T) h₂
            w := sub X.left.obj s.unop _ _ _ _ }
        exact hom_eq R.space ((R.equiv s).preimage n)
      · intro x y hxy
        let c : CategoricalPullback (a.app ⟨s⟩).toFunctor (b.app ⟨s⟩).toFunctor :=
          ⟨(show ULift.{u + 1} (Discrete ((yoneda.obj T).obj s)) from ⟨⟨x⟩⟩),
           (show ULift.{u + 1} (Discrete ((yoneda.obj T).obj s)) from ⟨⟨y⟩⟩),
           isoEq X.left.obj s.unop hxy⟩
        let i := (R.equiv s).asEquivalence.counitIso.app c
        exact ⟨pt R.space (T := s.unop) ((R.equiv s).asEquivalence.inverse.obj c),
          hom_eq (yoneda.obj T) i.hom.fst, hom_eq (yoneda.obj T) i.hom.snd⟩
    have hdiag := X.left.property.representableDiagonal.monomorphisms_diag
    obtain ⟨Z, f, uZ, hpbZ⟩ := hdiag.1 (prod.lift φ ψ)
    have hfMono : Mono f := hdiag.2 (prod.lift φ ψ) uZ f hpbZ
    have huZ_φ : uZ = yoneda.map f ≫ φ := by
      have h1 := hpbZ.w =≫ prod.fst
      simpa [Category.assoc] using h1
    have huZ_ψ : uZ = yoneda.map f ≫ ψ := by
      have h2 := hpbZ.w =≫ prod.snd
      simpa [Category.assoc] using h2
    have hf_eq : yoneda.map f ≫ φ = yoneda.map f ≫ ψ := huZ_φ.symm.trans huZ_ψ
    let k : yoneda.obj Z ⟶ R.space := hpbR.lift (yoneda.map f) (yoneda.map f) hf_eq
    have hk_src : k ≫ R.toSource = yoneda.map f := hpbR.lift_fst _ _ _
    have hk_base : k ≫ R.toBase = yoneda.map f := hpbR.lift_snd _ _ _
    let eHom : yoneda.obj Z ⟶ R.isomSpace := equalizer.lift k (hk_src.trans hk_base.symm)
    have hisom_eq : R.isomToBase ≫ φ = R.isomToBase ≫ ψ := by
      change (equalizer.ι R.toSource R.toBase ≫ R.toBase) ≫ φ = _
      rw [← equalizer.condition, Category.assoc, hpbR.w, ← Category.assoc]
      rfl
    let eInv : R.isomSpace ⟶ yoneda.obj Z :=
      hpbZ.lift (R.isomToBase ≫ φ) R.isomToBase (by
        apply prod.hom_ext
        · simp
        · simp [hisom_eq])
    have heHom_base : eHom ≫ R.isomToBase = yoneda.map f := by
      change equalizer.lift k _ ≫ equalizer.ι R.toSource R.toBase ≫ R.toBase = yoneda.map f
      rw [equalizer.lift_ι_assoc, hk_base]
    have heInv_base : eInv ≫ yoneda.map f = R.isomToBase := hpbZ.lift_snd _ _ _
    let e : yoneda.obj Z ≅ R.isomSpace :=
      { hom := eHom
        inv := eInv
        hom_inv_id := by
          apply (cancel_mono (yoneda.map f)).1
          rw [Category.assoc, heInv_base, heHom_base, Category.id_comp]
        inv_hom_id := by
          change (eInv ≫ eHom : equalizer R.toSource R.toBase ⟶ equalizer R.toSource R.toBase) = 𝟙 _
          apply equalizer.hom_ext
          have h1 : (eInv ≫ eHom : equalizer R.toSource R.toBase ⟶ equalizer R.toSource R.toBase) ≫
              equalizer.ι R.toSource R.toBase = eInv ≫ k := by
            show (eInv ≫ equalizer.lift k _) ≫ equalizer.ι R.toSource R.toBase = eInv ≫ k
            rw [Category.assoc, equalizer.lift_ι]
          rw [h1, Category.id_comp]
          apply hpbR.hom_ext
          · rw [Category.assoc, hk_src, heInv_base]
            exact (equalizer.condition R.toSource R.toBase).symm
          · rw [Category.assoc, hk_base, heInv_base]
            rfl }
    have hpbDiag : IsPullback uZ (yoneda.map f) (pullback.diagonal q)
        (pullback.lift φ ψ hstr) := by
      refine ⟨⟨by
          apply pullback.hom_ext
          · simp [huZ_φ]
          · simp [huZ_ψ]⟩,
        ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
      · intro s
        have hs1 := s.condition =≫ pullback.fst q q
        have hs2 := s.condition =≫ pullback.snd q q
        simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
          Category.comp_id, pullback.lift_fst, pullback.lift_snd] at hs1 hs2
        exact hpbZ.lift s.fst s.snd (by
          apply prod.hom_ext
          · simp only [Category.assoc, prod.lift_fst, Category.comp_id]
            simpa using hs1
          · simp only [Category.assoc, prod.lift_snd, Category.comp_id]
            simpa using hs2)
      · intro s; exact hpbZ.lift_fst _ _ _
      · intro s; exact hpbZ.lift_snd _ _ _
      · intro s l hl1 hl2
        apply hpbZ.hom_ext
        · exact hl1.trans (hpbZ.lift_fst _ _ _).symm
        · exact hl2.trans (hpbZ.lift_snd _ _ _).symm
    exact ⟨Z, f, uZ, e, hfMono, heHom_base, hpbDiag⟩
  constructor
  · -- `IsSeparatedStack → IsSeparatedHom`
    intro hSep
    refine ⟨?_, ?_⟩
    · intro T s
      let φ : yoneda.obj T ⟶ X.left.obj := s ≫ pullback.fst q q
      let ψ : yoneda.obj T ⟶ X.left.obj := s ≫ pullback.snd q q
      have hstr : φ ≫ q = ψ ≫ q := by
        simp only [φ, ψ, Category.assoc, pullback.condition]
      let a : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace X.left) :=
        CategoryTheory.Pseudofunctor.ofPresheafMap φ
      let b : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace X.left) :=
        CategoryTheory.Pseudofunctor.ofPresheafMap ψ
      obtain ⟨R, -⟩ := (hAlg.diagonal T a).2.2 T b
      have hstr' : homOfStrongTrans a ≫ q = homOfStrongTrans b ≫ q := hstr
      obtain ⟨Z, f, uZ, e, hfMono, he, hpbDiag⟩ := isomPullback T a b hstr' R
      have hs_eq : pullback.lift (homOfStrongTrans a) (homOfStrongTrans b) hstr' = s := by
        apply pullback.hom_ext <;> simp [φ, ψ, a, b] <;> rfl
      rw [hs_eq] at hpbDiag
      exact ⟨Z, f, uZ, hpbDiag⟩
    · intro T Z' s uZ' f' hpb'
      let φ : yoneda.obj T ⟶ X.left.obj := s ≫ pullback.fst q q
      let ψ : yoneda.obj T ⟶ X.left.obj := s ≫ pullback.snd q q
      have hstr : φ ≫ q = ψ ≫ q := by
        simp only [φ, ψ, Category.assoc, pullback.condition]
      let a : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace X.left) :=
        CategoryTheory.Pseudofunctor.ofPresheafMap φ
      let b : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace X.left) :=
        CategoryTheory.Pseudofunctor.ofPresheafMap ψ
      have ha_eq : homOfStrongTrans a = φ := by ext c x; rfl
      have hb_eq : homOfStrongTrans b = ψ := by ext c x; rfl
      have hstr_pt : (StackOver.ofAlgSpace X).str ((a.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
          (StackOver.ofAlgSpace X).str ((b.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) :=
        ConcreteCategory.congr_hom (congr_app hstr (op T)) (𝟙 T)
      obtain ⟨R, -⟩ := (hAlg.diagonal T a).2.2 T b
      have hPropR : IsProperHom R.isomToBase := hSep.2 T a b hstr_pt R
      have hstr' : homOfStrongTrans a ≫ q = homOfStrongTrans b ≫ q := by
        rw [ha_eq, hb_eq]; exact hstr
      obtain ⟨Z, f, uZ, e, hfMono, he, hpbDiag⟩ := isomPullback T a b hstr' R
      have hs_eq : pullback.lift (homOfStrongTrans a) (homOfStrongTrans b) hstr' = s := by
        apply pullback.hom_ext <;> simp [ha_eq, hb_eq, φ, ψ]
      rw [hs_eq] at hpbDiag
      have hPropY : IsProperHom (yoneda.map f) := (properIso e he).2 hPropR
      have hPropF : IsProper f := (scheme_agreement f).2.2.2.2.2.2.2.2.1 hPropY
      have hClosedF : IsClosedImmersion f :=
        (IsClosedImmersion.iff_isProper_and_mono f).2 ⟨hPropF, hfMono⟩
      let isoZ : yoneda.obj Z' ≅ yoneda.obj Z :=
        hpb'.isLimit.conePointUniqueUpToIso hpbDiag.isLimit
      let isoSch : Z' ≅ Z := yoneda.preimageIso isoZ
      have hf'_eq : f' = isoSch.hom ≫ f := by
        apply Functor.map_injective yoneda
        rw [Functor.map_comp, show yoneda.map isoSch.hom = isoZ.hom from yoneda.map_preimage _]
        exact (hpb'.isLimit.conePointUniqueUpToIso_hom_comp hpbDiag.isLimit WalkingCospan.right).symm
      rw [hf'_eq]
      infer_instance
  · -- `IsSeparatedHom → IsSeparatedStack`
    intro hSep
    refine ⟨hAlg, fun T a b hstr_pt R => ?_⟩
    let a' : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace X.left) := a
    let b' : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace X.left) := b
    have hstr : homOfStrongTrans a' ≫ q = homOfStrongTrans b' ≫ q := by
      ext S u
      obtain ⟨S⟩ := S
      have h1 := NatTrans.naturality_apply (homOfStrongTrans a' ≫ q) u.op (𝟙 T)
      have h2 := NatTrans.naturality_apply (homOfStrongTrans b' ≫ q) u.op (𝟙 T)
      have hid : (yoneda.obj T).map u.op (𝟙 T) = u := by
        change u ≫ 𝟙 T = u; exact Category.comp_id u
      rw [hid] at h1 h2
      change (homOfStrongTrans a' ≫ q).app (op S) u = (homOfStrongTrans b' ≫ q).app (op S) u
      rw [h1, h2]
      exact congrArg ((yoneda.obj B).map u.op) hstr_pt
    obtain ⟨Z, f, uZ, e, -, he, hpbDiag⟩ := isomPullback T a' b' hstr R
    have hClosedF : IsClosedImmersion f :=
      hSep.2 (pullback.lift (homOfStrongTrans a') (homOfStrongTrans b') hstr) uZ f hpbDiag
    have hPropF : IsProper f := inferInstance
    have hPropY : IsProperHom (yoneda.map f) := (scheme_agreement f).2.2.2.2.2.2.2.2.2 hPropF
    exact (properIso e he).1 hPropY

/-- Universally closed for an algebraic space as a stack agrees with universally closedness of the structure morphism. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.algebraic_space_agreement_universally_closed"]
theorem algebraic_space_agreement_universally_closed {B : Scheme.{u}} (X : Over (AlgSpace.ofScheme.obj B)) :
    (dmFiniteTypeProperStacks.IsUniversallyClosedStack (StackOver.ofAlgSpace X) ↔
      IsUniversallyClosedHom X.hom.hom) := by
  let q : X.left.obj ⟶ yoneda.obj B := X.hom.hom
  have key : ∀ T : Over B,
      @IsClosedMap (dmFiniteTypeProperStacks.baseChangePoints (StackOver.ofAlgSpace X) T)
        (Points (yoneda.obj T.left))
        (dmFiniteTypeProperStacks.baseChangePointsTopology (StackOver.ofAlgSpace X) T)
        inferInstance
        (dmFiniteTypeProperStacks.baseChangePointsProjection (StackOver.ofAlgSpace X) T) ↔
      IsClosedMap (Points.map (pullback.snd q (yoneda.map T.hom))) := by
    intro T
    let P : SchemePresheaf.{u} := pullback q (yoneda.map T.hom)
    let p₁ : P ⟶ X.left.obj := pullback.fst q (yoneda.map T.hom)
    let p₂ : P ⟶ yoneda.obj T.left := pullback.snd q (yoneda.map T.hom)
    have hcond : ∀ (S : Scheme.{u}) (z : P.obj (op S)),
        q.app (op S) (p₁.app (op S) z) = p₂.app (op S) z ≫ T.hom := by
      intro S z
      have := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := q) (g := yoneda.map T.hom)) (op S)) z
      exact this
    have pbExt : ∀ {S : Scheme.{u}} {z₁ z₂ : P.obj (op S)},
        p₁.app (op S) z₁ = p₁.app (op S) z₂ → p₂.app (op S) z₁ = p₂.app (op S) z₂ → z₁ = z₂ := by
      intro S z₁ z₂ h₁ h₂
      have hpb := (Types.isPullback_iff _ _ _ _).1
        ((IsPullback.of_hasPullback q (yoneda.map T.hom)).app (op S))
      exact hpb.2.1 z₁ z₂ ⟨h₁, h₂⟩
    let pbLift : ∀ {S : Scheme.{u}} (x : X.left.obj.obj (op S)) (m : S ⟶ T.left),
        m ≫ T.hom = q.app (op S) x → P.obj (op S) := fun {S} x m h =>
      (pullback.lift (yonedaEquiv.symm x) (yoneda.map m) (by
        apply yonedaEquiv.injective
        change q.app (op S) (yonedaEquiv (yonedaEquiv.symm x)) =
          (yoneda.map T.hom).app (op S) (yonedaEquiv (yoneda.map m))
        rw [Equiv.apply_symm_apply]
        simpa [yonedaEquiv] using h.symm)).app (op S) (𝟙 S)
    have pbLift_fst : ∀ {S : Scheme.{u}} (x : X.left.obj.obj (op S)) (m : S ⟶ T.left)
        (h : m ≫ T.hom = q.app (op S) x), p₁.app (op S) (pbLift x m h) = x := by
      intro S x m h
      change (pullback.lift (yonedaEquiv.symm x) (yoneda.map m) _ ≫ p₁).app (op S) (𝟙 S) = x
      rw [pullback.lift_fst]
      exact yonedaEquiv.apply_symm_apply x
    have pbLift_snd : ∀ {S : Scheme.{u}} (x : X.left.obj.obj (op S)) (m : S ⟶ T.left)
        (h : m ≫ T.hom = q.app (op S) x), p₂.app (op S) (pbLift x m h) = m := by
      intro S x m h
      change (pullback.lift (yonedaEquiv.symm x) (yoneda.map m) _ ≫ p₂).app (op S) (𝟙 S) = m
      rw [pullback.lift_snd]
      exact Category.id_comp m
    let t : StackInGroupoids.Hom (schemeStack T.left) (schemeStack B) :=
      CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map T.hom)
    let B_stack : StackInGroupoids.{u} :=
      twoFibreProductStack (StackOver.ofAlgSpace X).toBase t
    have subB : ∀ {S : Scheme.{u}}
        {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).obj (.mk (op S))} (u v : M ⟶ N), u = v :=
      fun u v => Subsingleton.elim u v
    let toFun : StackPoints B_stack → Points P :=
      StackPoints.lift (fun a =>
        Points.mk (⟨a.S, a.isSpecOfField,
          pbLift (pt X.left.obj a.x.fst) (pt (yoneda.obj T.left) a.x.snd)
            (hom_eq (yoneda.obj B) a.x.iso.hom).symm⟩ : FieldPoint P)) (by
        rintro a b h
        obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp h
        refine Points.sound ⟨L, hL, i, j, pbExt ?_ ?_⟩
        · change p₁.app (op L) (P.map i.op (pbLift (pt X.left.obj a.x.fst)
              (pt (yoneda.obj T.left) a.x.snd) (hom_eq (yoneda.obj B) a.x.iso.hom).symm)) =
            p₁.app (op L) (P.map j.op (pbLift (pt X.left.obj b.x.fst)
              (pt (yoneda.obj T.left) b.x.snd) (hom_eq (yoneda.obj B) b.x.iso.hom).symm))
          rw [NatTrans.naturality_apply p₁, NatTrans.naturality_apply p₁,
            pbLift_fst (pt X.left.obj a.x.fst) (pt (yoneda.obj T.left) a.x.snd)
              (hom_eq (yoneda.obj B) a.x.iso.hom).symm,
            pbLift_fst (pt X.left.obj b.x.fst) (pt (yoneda.obj T.left) b.x.snd)
              (hom_eq (yoneda.obj B) b.x.iso.hom).symm]
          exact hom_eq X.left.obj e.hom.fst
        · change p₂.app (op L) (P.map i.op (pbLift (pt X.left.obj a.x.fst)
              (pt (yoneda.obj T.left) a.x.snd) (hom_eq (yoneda.obj B) a.x.iso.hom).symm)) =
            p₂.app (op L) (P.map j.op (pbLift (pt X.left.obj b.x.fst)
              (pt (yoneda.obj T.left) b.x.snd) (hom_eq (yoneda.obj B) b.x.iso.hom).symm))
          rw [NatTrans.naturality_apply p₂, NatTrans.naturality_apply p₂,
            pbLift_snd (pt X.left.obj a.x.fst) (pt (yoneda.obj T.left) a.x.snd)
              (hom_eq (yoneda.obj B) a.x.iso.hom).symm,
            pbLift_snd (pt X.left.obj b.x.fst) (pt (yoneda.obj T.left) b.x.snd)
              (hom_eq (yoneda.obj B) b.x.iso.hom).symm]
          exact hom_eq (yoneda.obj T.left) e.hom.snd)
    let invObj : ∀ {S : Scheme.{u}} (z : P.obj (op S)),
        B_stack.toSchPseudofunctor.obj (.mk (op S)) := fun {S} z =>
      { fst := (show ULift.{u + 1} (Discrete (X.left.obj.obj (op S))) from ⟨⟨p₁.app (op S) z⟩⟩)
        snd := (show ULift.{u + 1} (Discrete (S ⟶ T.left)) from ⟨⟨p₂.app (op S) z⟩⟩)
        iso := ⟨homOfEq (yoneda.obj B) (hcond S z),
          homOfEq (yoneda.obj B) (hcond S z).symm, subB _ _, subB _ _⟩ }
    let invFun : Points P → StackPoints B_stack :=
      Points.lift (fun a : FieldPoint P =>
        StackPoints.mk ⟨a.S, a.isSpecOfField, invObj a.x⟩) (by
        rintro a b ⟨L, hL, i, j, h⟩
        have h₁ : X.left.obj.map i.op (p₁.app (op a.S) a.x) =
            X.left.obj.map j.op (p₁.app (op b.S) b.x) := by
          rw [← NatTrans.naturality_apply p₁, ← NatTrans.naturality_apply p₁, h]
        have h₂ : i ≫ p₂.app (op a.S) a.x = j ≫ p₂.app (op b.S) b.x := by
          change (yoneda.obj T.left).map i.op (p₂.app (op a.S) a.x) =
            (yoneda.obj T.left).map j.op (p₂.app (op b.S) b.x)
          rw [← NatTrans.naturality_apply p₂, ← NatTrans.naturality_apply p₂, h]
        have subX : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} X.left.obj).obj (.mk (op L))} (u v : M ⟶ N),
            u = v := fun u v => Subsingleton.elim u v
        have subT : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T.left)).obj (.mk (op L))}
            (u v : M ⟶ N), u = v := fun u v => Subsingleton.elim u v
        exact StackPoints.mk_eq_of_pullback_iso a.isSpecOfField b.isSpecOfField hL i j
          (CategoricalPullback.mkIso
            ⟨homOfEq X.left.obj h₁, homOfEq X.left.obj h₁.symm, subX _ _, subX _ _⟩
            ⟨homOfEq (yoneda.obj T.left) h₂, homOfEq (yoneda.obj T.left) h₂.symm,
              subT _ _, subT _ _⟩
            (subB _ _)))
    have hleft : Function.LeftInverse invFun toFun := by
      refine StackPoints.ind fun a => ?_
      rcases a with ⟨S, hS, c⟩
      dsimp only [Function.LeftInverse, toFun, invFun]
      rw [StackPoints.lift_mk]
      erw [Points.lift_mk]
      have hfst : p₁.app (op S) (pbLift (pt X.left.obj c.fst) (pt (yoneda.obj T.left) c.snd)
          (hom_eq (yoneda.obj B) c.iso.hom).symm) = pt X.left.obj c.fst :=
        pbLift_fst (pt X.left.obj c.fst) (pt (yoneda.obj T.left) c.snd)
          (hom_eq (yoneda.obj B) c.iso.hom).symm
      have hsnd : p₂.app (op S) (pbLift (pt X.left.obj c.fst) (pt (yoneda.obj T.left) c.snd)
          (hom_eq (yoneda.obj B) c.iso.hom).symm) = pt (yoneda.obj T.left) c.snd :=
        pbLift_snd (pt X.left.obj c.fst) (pt (yoneda.obj T.left) c.snd)
          (hom_eq (yoneda.obj B) c.iso.hom).symm
      have hsubX : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} X.left.obj).obj (.mk (op S))} (u v : M ⟶ N),
          u = v := fun u v => Subsingleton.elim u v
      have hsubT : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T.left)).obj (.mk (op S))}
          (u v : M ⟶ N), u = v := fun u v => Subsingleton.elim u v
      exact StackPoints.mk_eq_of_pullback_iso hS hS hS (𝟙 S) (𝟙 S)
        ((B_stack.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.mapIso
          (CategoricalPullback.mkIso
            ⟨homOfEq X.left.obj hfst, homOfEq X.left.obj hfst.symm, hsubX _ _, hsubX _ _⟩
            ⟨homOfEq (yoneda.obj T.left) hsnd, homOfEq (yoneda.obj T.left) hsnd.symm,
              hsubT _ _, hsubT _ _⟩
            (subB _ _)))
    have hright : Function.RightInverse invFun toFun := by
      refine Points.ind fun a => ?_
      rcases a with ⟨S, hS, z⟩
      dsimp only [Function.RightInverse, Function.LeftInverse, toFun, invFun]
      erw [Points.lift_mk]
      rw [StackPoints.lift_mk]
      change Points.mk (⟨S, hS, pbLift (p₁.app (op S) z) (p₂.app (op S) z) (hcond S z).symm⟩ : FieldPoint P) =
        Points.mk ⟨S, hS, z⟩
      congr 2
      exact pbExt (pbLift_fst _ _ (hcond S z).symm) (pbLift_snd _ _ (hcond S z).symm)
    have hcontTo : @Continuous _ _
        (dmFiniteTypeProperStacks.baseChangePointsTopology (StackOver.ofAlgSpace X) T)
        inferInstance toFun := by
      refine continuous_iSup_dom.2 fun W => continuous_iSup_dom.2 fun p => ?_
      refine continuous_coinduced_dom.2 ?_
      let fB : (StackOver.ofAlgSpace X).X.toSchPseudofunctor ⟶
          (schemeStack B).toSchPseudofunctor := (StackOver.ofAlgSpace X).toBase
      let tB : (schemeStack T.left).toSchPseudofunctor ⟶
          (schemeStack B).toSchPseudofunctor := t
      let pF : (schemeStack W).toSchPseudofunctor ⟶ B_stack.toSchPseudofunctor := p
      let φ₁ : yoneda.obj W ⟶ X.left.obj :=
        homOfStrongTrans (pF ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fB tB)
      let φ₂ : yoneda.obj W ⟶ yoneda.obj T.left :=
        homOfStrongTrans (pF ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fB tB)
      have hφ : φ₁ ≫ q = φ₂ ≫ yoneda.map T.hom := by
        ext S f
        exact hom_eq (yoneda.obj B)
          (((p.app (.mk S)).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S.unop ⟶ W)) from ⟨⟨f⟩⟩)).iso.hom)
      let w : yoneda.obj W ⟶ P := pullback.lift φ₁ φ₂ hφ
      have hfun : (toFun ∘ StackPoints.ofScheme p) = fun s => Points.map w (schemePoint W s) := by
        funext s
        simp only [Function.comp_apply, HodgeAtoms.Stack.schemePoint_eq, Points.map_mk]
        have hnat₁ := NatTrans.naturality_apply φ₁ (W.fromSpecResidueField s).op (𝟙 W)
        have hnat₂ := NatTrans.naturality_apply φ₂ (W.fromSpecResidueField s).op (𝟙 W)
        have hid : (yoneda.obj W).map (W.fromSpecResidueField s).op (𝟙 W) =
            W.fromSpecResidueField s := by
          change W.fromSpecResidueField s ≫ 𝟙 W = W.fromSpecResidueField s
          exact Category.comp_id _
        rw [hid] at hnat₁ hnat₂
        let c : B_stack.toSchPseudofunctor.obj (.mk (op (Spec (W.residueField s)))) :=
          (B_stack.toSchPseudofunctor.map (W.fromSpecResidueField s).op.toLoc).toFunctor.obj
            ((p.app (.mk (op W))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))
        have hof : StackPoints.ofScheme p s = StackPoints.mk
            ⟨Spec (W.residueField s), ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, c⟩ :=
          (StackPoints.mk_eq_quot_mk _).symm
        rw [hof]
        dsimp only [toFun]
        rw [StackPoints.lift_mk]
        congr 2
        refine pbExt ?_ ?_
        · refine (pbLift_fst (pt X.left.obj c.fst) (pt (yoneda.obj T.left) c.snd)
              (hom_eq (yoneda.obj B) c.iso.hom).symm).trans ?_
          change X.left.obj.map (W.fromSpecResidueField s).op (φ₁.app (op W) (𝟙 W)) =
            (w ≫ p₁).app _ _
          rw [pullback.lift_fst, hnat₁]
        · refine (pbLift_snd (pt X.left.obj c.fst) (pt (yoneda.obj T.left) c.snd)
              (hom_eq (yoneda.obj B) c.iso.hom).symm).trans ?_
          change (yoneda.obj T.left).map (W.fromSpecResidueField s).op (φ₂.app (op W) (𝟙 W)) =
            (w ≫ p₂).app _ _
          rw [pullback.lift_snd, hnat₂]
      change Continuous (toFun ∘ StackPoints.ofScheme p)
      rw [hfun]
      exact continuous_iSup_rng (i := W) (continuous_iSup_rng (i := w) continuous_coinduced_rng)
    have hcontInv : @Continuous _ _ inferInstance
        (dmFiniteTypeProperStacks.baseChangePointsTopology (StackOver.ofAlgSpace X) T) invFun := by
      refine continuous_iSup_dom.2 fun W => continuous_iSup_dom.2 fun w => ?_
      refine continuous_coinduced_dom.2 ?_
      let fB : (StackOver.ofAlgSpace X).X.toSchPseudofunctor ⟶
          (schemeStack B).toSchPseudofunctor := (StackOver.ofAlgSpace X).toBase
      let tB : (schemeStack T.left).toSchPseudofunctor ⟶
          (schemeStack B).toSchPseudofunctor := t
      let p₁Map : (schemeStack W).toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace X).X.toSchPseudofunctor :=
        CategoryTheory.Pseudofunctor.ofPresheafMap (w ≫ p₁)
      let p₂Map : (schemeStack W).toSchPseudofunctor ⟶
          (schemeStack T.left).toSchPseudofunctor :=
        CategoryTheory.Pseudofunctor.ofPresheafMap (w ≫ p₂)
      let θ : @Iso ((schemeStack W).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) _
          (p₁Map ≫ fB) (p₂Map ≫ tB) :=
        @eqToIso ((schemeStack W).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) _
          (p₁Map ≫ fB) (p₂Map ≫ tB)
          (strongTrans_eq_of_pt fun S x => hcond S (w.app (op S) (pt (yoneda.obj W) x)))
      let p : StackInGroupoids.Hom (schemeStack W) B_stack :=
        twoFibreProductLift.{u, u + 1} fB tB p₁Map p₂Map θ
      have hfun : (invFun ∘ fun y => Points.map w (schemePoint W y)) =
          StackPoints.ofScheme p := by
        funext s
        simp only [Function.comp_apply, HodgeAtoms.Stack.schemePoint_eq, Points.map_mk]
        dsimp only [invFun]
        erw [Points.lift_mk]
        have hnat₁ := NatTrans.naturality_apply (w ≫ p₁) (W.fromSpecResidueField s).op (𝟙 W)
        have hnat₂ := NatTrans.naturality_apply (w ≫ p₂) (W.fromSpecResidueField s).op (𝟙 W)
        have hid : (yoneda.obj W).map (W.fromSpecResidueField s).op (𝟙 W) =
            W.fromSpecResidueField s := by
          change W.fromSpecResidueField s ≫ 𝟙 W = W.fromSpecResidueField s
          exact Category.comp_id _
        rw [hid] at hnat₁ hnat₂
        have hsubX : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} X.left.obj).obj
            (.mk (op (Spec (W.residueField s))))} (u v : M ⟶ N), u = v :=
          fun u v => Subsingleton.elim u v
        have hsubT : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T.left)).obj
            (.mk (op (Spec (W.residueField s))))} (u v : M ⟶ N), u = v :=
          fun u v => Subsingleton.elim u v
        have hof : StackPoints.ofScheme p s = StackPoints.mk
            ⟨Spec (W.residueField s), ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              (B_stack.toSchPseudofunctor.map (W.fromSpecResidueField s).op.toLoc).toFunctor.obj
                ((p.app (.mk (op W))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))⟩ :=
          (StackPoints.mk_eq_quot_mk _).symm
        rw [hof]
        have hfst_p : pt X.left.obj ((B_stack.toSchPseudofunctor.map
              (W.fromSpecResidueField s).op.toLoc).toFunctor.obj
              ((p.app (.mk (op W))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))).fst =
            (w ≫ p₁).app (op (Spec (W.residueField s))) (W.fromSpecResidueField s) := by
          have h1 := congrArg (pt X.left.obj)
            (twoFibreProductLift_app_obj_fst.{u, u + 1} fB tB p₁Map p₂Map θ (.mk (op W))
              (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))
          change X.left.obj.map (W.fromSpecResidueField s).op
            (pt X.left.obj (((twoFibreProductLift.{u, u + 1} fB tB p₁Map p₂Map θ).app
              (.mk (op W))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)).fst) = _
          rw [h1]
          exact hnat₁.symm
        have hsnd_p : pt (yoneda.obj T.left) ((B_stack.toSchPseudofunctor.map
              (W.fromSpecResidueField s).op.toLoc).toFunctor.obj
              ((p.app (.mk (op W))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))).snd =
            (w ≫ p₂).app (op (Spec (W.residueField s))) (W.fromSpecResidueField s) := by
          have h2 := congrArg (pt (yoneda.obj T.left))
            (twoFibreProductLift_app_obj_snd.{u, u + 1} fB tB p₁Map p₂Map θ (.mk (op W))
              (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))
          change (yoneda.obj T.left).map (W.fromSpecResidueField s).op
            (pt (yoneda.obj T.left) (((twoFibreProductLift.{u, u + 1} fB tB p₁Map p₂Map θ).app
              (.mk (op W))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)).snd) = _
          rw [h2]
          exact hnat₂.symm
        exact StackPoints.mk_eq_of_pullback_iso
          ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
          ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
          ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
          (𝟙 _) (𝟙 _)
          ((B_stack.toSchPseudofunctor.map (𝟙 (Spec (W.residueField s))).op.toLoc).toFunctor.mapIso
            (CategoricalPullback.mkIso
              ⟨homOfEq X.left.obj hfst_p.symm, homOfEq X.left.obj hfst_p, hsubX _ _, hsubX _ _⟩
              ⟨homOfEq (yoneda.obj T.left) hsnd_p.symm, homOfEq (yoneda.obj T.left) hsnd_p,
                hsubT _ _, hsubT _ _⟩
              (subB _ _)))
      change Continuous (invFun ∘ fun y => Points.map w (schemePoint W y))
      rw [hfun]
      exact continuous_iSup_rng (i := W) (continuous_iSup_rng (i := p) continuous_coinduced_rng)
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.baseChangePoints (StackOver.ofAlgSpace X) T) :=
      dmFiniteTypeProperStacks.baseChangePointsTopology (StackOver.ofAlgSpace X) T
    let H : dmFiniteTypeProperStacks.baseChangePoints (StackOver.ofAlgSpace X) T ≃ₜ Points P :=
      Homeomorph.mk ⟨toFun, invFun, hleft, hright⟩ hcontTo hcontInv
    have hcomm : Points.map p₂ ∘ H =
        dmFiniteTypeProperStacks.baseChangePointsProjection (StackOver.ofAlgSpace X) T := by
      funext a
      revert a
      refine StackPoints.ind fun a => ?_
      change Points.map p₂ (toFun (StackPoints.mk a)) =
        dmFiniteTypeProperStacks.baseChangePointsProjection (StackOver.ofAlgSpace X) T (StackPoints.mk a)
      dsimp only [toFun, dmFiniteTypeProperStacks, Function.comp_apply]
      rw [StackPoints.lift_mk, Points.map_mk, StackPoints.map_mk, StackPoints.lift_mk]
      change Points.mk (⟨a.S, a.isSpecOfField, p₂.app (op a.S) (pbLift (pt X.left.obj a.x.fst)
          (pt (yoneda.obj T.left) a.x.snd) (hom_eq (yoneda.obj B) a.x.iso.hom).symm)⟩ :
        FieldPoint (yoneda.obj T.left)) =
        Points.mk (⟨a.S, a.isSpecOfField, pt (yoneda.obj T.left) a.x.snd⟩ :
          FieldPoint (yoneda.obj T.left))
      rw [pbLift_snd (pt X.left.obj a.x.fst) (pt (yoneda.obj T.left) a.x.snd)
        (hom_eq (yoneda.obj B) a.x.iso.hom).symm]
    have hcomm' : Points.map p₂ =
        dmFiniteTypeProperStacks.baseChangePointsProjection (StackOver.ofAlgSpace X) T ∘ H.symm := by
      funext z
      have := congrFun hcomm (H.symm z)
      simpa using this
    constructor
    · intro h
      rw [hcomm']
      exact h.comp H.symm.isClosedMap
    · intro h
      rw [← hcomm]
      exact h.comp H.isClosedMap
  constructor
  · intro h T' s
    exact (key (Over.mk s)).1 (h (Over.mk s))
  · intro h T
    exact (key T).2 (h T.left T.hom)

/-- Proper for an algebraic space as a stack agrees with properness of the structure morphism. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.algebraic_space_agreement_proper"]
theorem algebraic_space_agreement_proper {B : Scheme.{u}} (X : Over (AlgSpace.ofScheme.obj B))
    (hBcomp : CompactSpace B) (hBqs : QuasiSeparatedSpace B) :
    (dmFiniteTypeProperStacks.IsProperStack (StackOver.ofAlgSpace X) ↔ IsProperHom X.hom.hom) := by
  change (dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace X) ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace X) ∧
      dmFiniteTypeProperStacks.IsUniversallyClosedStack (StackOver.ofAlgSpace X)) ↔
    (IsSeparatedHom X.hom.hom ∧
      (IsQuasiCompactHom X.hom.hom ∧ HoldsViaSome @LocallyOfFiniteType X.hom.hom) ∧
      IsUniversallyClosedHom X.hom.hom)
  rw [algebraic_space_agreement_finite_type X hBcomp hBqs,
    algebraic_space_agreement_separated X,
    algebraic_space_agreement_universally_closed X]
  tauto

/-- For an algebraic space `X` over `B` with structure map `q : X ⟶ h_B`, the stack notions for
`X` agree with the algebraic-space notions for `q` (finite type and properness when `B` is
quasi-compact and quasi-separated), and an algebraic space locally of finite type over `B` is
Deligne–Mumford with unramified diagonal. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.algebraic_space_agreement"]
theorem algebraic_space_agreement {B : Scheme.{u}} (X : Over (AlgSpace.ofScheme.obj B)) :
    let q : X.left.obj ⟶ yoneda.obj B := X.hom.hom
    (CompactSpace B → QuasiSeparatedSpace B →
      (dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace X) ↔
        IsQuasiCompactHom q ∧ HoldsViaSome @LocallyOfFiniteType q)) ∧
    (HoldsViaSome @LocallyOfFiniteType q →
      dmFiniteTypeProperStacks.IsDeligneMumfordStack (ofAlgSpace X.left) ∧
        (∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace X.left))
          (R : SpaceRep a b),
          ∃ π : EtalePresentation R.isomSpace,
            FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
              LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase)))) ∧
    (dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace X) ↔ IsSeparatedHom q) ∧
    (dmFiniteTypeProperStacks.IsUniversallyClosedStack (StackOver.ofAlgSpace X) ↔
      IsUniversallyClosedHom q) ∧
    (CompactSpace B → QuasiSeparatedSpace B →
      (dmFiniteTypeProperStacks.IsProperStack (StackOver.ofAlgSpace X) ↔ IsProperHom q)) := by
  refine ⟨fun hBcomp hBqs => algebraic_space_agreement_finite_type X hBcomp hBqs, ?_, ?_, ?_, fun hBcomp hBqs => algebraic_space_agreement_proper X hBcomp hBqs⟩
  · intro h
    exact algebraic_space_agreement_dm X h
  · exact algebraic_space_agreement_separated X
  · exact algebraic_space_agreement_universally_closed X

private def isomLiftGamma {G : SchPseudofunctor.{u}} {U T T₁ : Scheme.{u}}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (a : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (R_a : SpaceRep p a) (π_a : yoneda.obj T₁ ⟶ R_a.space)
    (v : T₁ ⟶ T) (a' : T₁ ⟶ U)
    (hv : yoneda.map v = π_a ≫ R_a.toBase)
    (ha' : yoneda.map a' = π_a ≫ R_a.toSource)
    (c : Scheme.{u}ᵒᵖ) (g : c.unop ⟶ T₁) :
    (p.app ⟨c⟩).toFunctor.obj (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨c⟩ from ⟨⟨g ≫ a'⟩⟩) ≅
      (a.app ⟨c⟩).toFunctor.obj (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨c⟩ from ⟨⟨g ≫ v⟩⟩) :=
  let discIso : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (_ : pt P M = pt P N), M ≅ N :=
    fun {P b M N} h => eqToIso (pt_injective h)
  have hπa_src : pt (yoneda.obj U) ((R_a.equiv c).obj ((show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_a.space).obj ⟨c⟩ from ⟨⟨π_a.app c g⟩⟩))).fst = g ≫ a' :=
    (congrArg (fun φ : yoneda.obj T₁ ⟶ yoneda.obj U => φ.app c g) ha').symm
  have hπa_base : pt (yoneda.obj T) ((R_a.equiv c).obj ((show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_a.space).obj ⟨c⟩ from ⟨⟨π_a.app c g⟩⟩))).snd = g ≫ v :=
    (congrArg (fun φ : yoneda.obj T₁ ⟶ yoneda.obj T => φ.app c g) hv).symm
  (p.app ⟨c⟩).toFunctor.mapIso (discIso hπa_src.symm) ≪≫
    ((R_a.equiv c).obj ((show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_a.space).obj ⟨c⟩ from ⟨⟨π_a.app c g⟩⟩))).iso ≪≫
    (a.app ⟨c⟩).toFunctor.mapIso (discIso hπa_base)

private lemma isomLiftGamma_nat {G : SchPseudofunctor.{u}} {U T T₁ : Scheme.{u}}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (a : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (R_a : SpaceRep p a) (π_a : yoneda.obj T₁ ⟶ R_a.space)
    (v : T₁ ⟶ T) (a' : T₁ ⟶ U)
    (hv : yoneda.map v = π_a ≫ R_a.toBase)
    (ha' : yoneda.map a' = π_a ≫ R_a.toSource)
    {c c' : Scheme.{u}ᵒᵖ} (k : c ⟶ c') (g : c.unop ⟶ T₁) :
    (p.naturality k.toLoc).hom.toNatTrans.app (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨c⟩ from ⟨⟨g ≫ a'⟩⟩) ≫
      (G.map k.toLoc).toFunctor.map (isomLiftGamma p a R_a π_a v a' hv ha' c g).hom ≫
      (a.naturality k.toLoc).inv.toNatTrans.app (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨c⟩ from ⟨⟨g ≫ v⟩⟩) =
    (p.app ⟨c'⟩).toFunctor.map (homOfEq (yoneda.obj U) (by change k.unop ≫ (g ≫ a') = (k.unop ≫ g) ≫ a'; rw [Category.assoc])) ≫
      (isomLiftGamma p a R_a π_a v a' hv ha' c' (k.unop ≫ g)).hom ≫
      (a.app ⟨c'⟩).toFunctor.map (homOfEq (yoneda.obj T) (by change (k.unop ≫ g) ≫ v = k.unop ≫ (g ≫ v); rw [Category.assoc])) := by
  let mk : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, P.obj b → (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
  have sub_disc : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ} {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (k₁ k₂ : M ⟶ N), k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim _ _
  let discIso : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ} {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (_ : pt P M = pt P N), M ≅ N := fun {P b M N} h => eqToIso (pt_injective h)
  have twoFibreProductMap_obj_iso_hom' : ∀ {F G' H : SchPseudofunctor.{u}} (f : F ⟶ G') (g : H ⟶ G') {a b : Scheme.{u}ᵒᵖ} (u : a ⟶ b) (x : CategoricalPullback (f.app ⟨a⟩).toFunctor (g.app ⟨a⟩).toFunctor), ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj x).iso.hom = (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫ (G'.map u.toLoc).toFunctor.map x.iso.hom ≫ (g.naturality u.toLoc).inv.toNatTrans.app x.snd := fun {F G' H f g a b u x} => twoFibreProduct_map_obj_iso_hom f g u x
  have hπa_src : ∀ (c : Scheme.{u}ᵒᵖ) (g : c.unop ⟶ T₁),
      pt (yoneda.obj U) ((R_a.equiv c).obj (mk (π_a.app c g))).fst = g ≫ a' := fun c g =>
    (congrArg (fun φ : yoneda.obj T₁ ⟶ yoneda.obj U => φ.app c g) ha').symm
  have hπa_base : ∀ (c : Scheme.{u}ᵒᵖ) (g : c.unop ⟶ T₁),
      pt (yoneda.obj T) ((R_a.equiv c).obj (mk (π_a.app c g))).snd = g ≫ v := fun c g =>
    (congrArg (fun φ : yoneda.obj T₁ ⟶ yoneda.obj T => φ.app c g) hv).symm
  have hnat_π := NatTrans.naturality_apply π_a k g
  let r₁ := (R_a.equiv c).obj (mk (π_a.app c g))
  let r₂ := (R_a.equiv c').obj (mk (π_a.app c' (k.unop ≫ g)))
  have iso_r : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p a k).obj r₁ ≅ r₂ :=
    ((R_a.naturality k).app (mk (π_a.app c g))).symm ≪≫
      (R_a.equiv c').mapIso (discIso hnat_π.symm)
  have hw := iso_r.hom.w
  rw [twoFibreProductMap_obj_iso_hom'] at hw
  have hp_nat := (Cat.Hom.toNatIso (p.naturality k.toLoc)).hom.naturality
    (discIso (P := yoneda.obj U) (b := c) (M := mk (g ≫ a')) (N := r₁.fst) (hπa_src c g).symm).hom
  have ha_nat := (Cat.Hom.toNatIso (a.naturality k.toLoc)).inv.naturality
    (discIso (P := yoneda.obj T) (b := c) (M := r₁.snd) (N := mk (g ≫ v)) (hπa_base c g)).hom
  have h1 : (p.naturality k.toLoc).hom.toNatTrans.app (mk (g ≫ a')) ≫
      (G.map k.toLoc).toFunctor.map ((p.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c) (M := mk (g ≫ a')) (N := r₁.fst) (hπa_src c g).symm).hom) =
      (p.app ⟨c'⟩).toFunctor.map (((schemeStack U).toSchPseudofunctor.map k.toLoc).toFunctor.map (discIso (P := yoneda.obj U) (b := c) (M := mk (g ≫ a')) (N := r₁.fst) (hπa_src c g).symm).hom) ≫
        (p.naturality k.toLoc).hom.toNatTrans.app r₁.fst := hp_nat.symm
  have h2 : (G.map k.toLoc).toFunctor.map ((a.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c) (M := r₁.snd) (N := mk (g ≫ v)) (hπa_base c g)).hom) ≫
      (a.naturality k.toLoc).inv.toNatTrans.app (mk (g ≫ v)) =
      (a.naturality k.toLoc).inv.toNatTrans.app r₁.snd ≫
        (a.app ⟨c'⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.map k.toLoc).toFunctor.map (discIso (P := yoneda.obj T) (b := c) (M := r₁.snd) (N := mk (g ≫ v)) (hπa_base c g)).hom) := ha_nat
  dsimp [isomLiftGamma]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  erw [h2, ← Category.assoc ((p.naturality k.toLoc).hom.toNatTrans.app _), h1, Category.assoc]
  have hw' : (p.naturality k.toLoc).hom.toNatTrans.app r₁.fst ≫
      (G.map k.toLoc).toFunctor.map r₁.iso.hom ≫
      (a.naturality k.toLoc).inv.toNatTrans.app r₁.snd =
      (p.app ⟨c'⟩).toFunctor.map iso_r.hom.fst ≫ r₂.iso.hom ≫ (a.app ⟨c'⟩).toFunctor.map iso_r.inv.snd := by
    have hcomp_inv := congrArg (· ≫ (a.app ⟨c'⟩).toFunctor.map iso_r.inv.snd) hw
    have hids : iso_r.hom.snd ≫ iso_r.inv.snd = 𝟙 _ := sub_disc _ _
    erw [Category.assoc, Category.assoc,
      ← CategoryTheory.Functor.map_comp, hids, CategoryTheory.Functor.map_id,
      Category.comp_id] at hcomp_inv
    exact hcomp_inv.symm
  rw [← Category.assoc ((G.map k.toLoc).toFunctor.map r₁.iso.hom),
    ← Category.assoc ((p.naturality k.toLoc).hom.toNatTrans.app r₁.fst), hw']
  have hL : ∀ {A₁ A₂ A₃ A₄ A₅ A₆ : G.obj ⟨c'⟩}
      (x₁ : A₁ ⟶ A₂) (x₂ : A₂ ⟶ A₃) (y : A₃ ⟶ A₄) (z₁ : A₄ ⟶ A₅) (z₂ : A₅ ⟶ A₆),
      x₁ ≫ (x₂ ≫ y ≫ z₁) ≫ z₂ = (x₁ ≫ x₂) ≫ y ≫ (z₁ ≫ z₂) := by
    intros; simp only [Category.assoc]
  have hR : ∀ {A₁ A₂ A₃ A₄ A₅ A₆ : G.obj ⟨c'⟩}
      (x₁ : A₁ ⟶ A₂) (x₂ : A₂ ⟶ A₃) (y : A₃ ⟶ A₄) (z₁ : A₄ ⟶ A₅) (z₂ : A₅ ⟶ A₆),
      x₁ ≫ x₂ ≫ y ≫ z₁ ≫ z₂ = (x₁ ≫ x₂) ≫ y ≫ (z₁ ≫ z₂) := by
    intros; simp only [Category.assoc]
  erw [hL, hR]
  erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact congrArg₂ (· ≫ ·) (congrArg _ (sub_disc _ _))
    (congrArg (_ ≫ ·) (congrArg _ (sub_disc _ _)))

private noncomputable def isomLiftFwdObj {G : SchPseudofunctor.{u}} {U T T₁ : Scheme.{u}}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (R_a : SpaceRep p a) (π_a : yoneda.obj T₁ ⟶ R_a.space)
    (v : T₁ ⟶ T) (a' : T₁ ⟶ U)
    (hv : yoneda.map v = π_a ≫ R_a.toBase)
    (ha' : yoneda.map a' = π_a ≫ R_a.toSource)
    (R_b : SpaceRep p
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map v) :
        (schemeStack T₁).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫ b : (schemeStack T₁).toSchPseudofunctor ⟶ _))
    (c : Scheme.{u}ᵒᵖ) (z : (equalizer R_b.toSource (R_b.toBase ≫ yoneda.map a')).obj c) :
    CategoricalPullback (a.app ⟨c⟩).toFunctor (b.app ⟨c⟩).toFunctor :=
  let discIso : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (_ : pt P M = pt P N), M ≅ N :=
    fun {P b M N} h => eqToIso (pt_injective h)
  let y := (equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c z
  let g : c.unop ⟶ T₁ := R_b.toBase.app c y
  have heq : R_b.toSource.app c y = g ≫ a' :=
    congrArg (fun φ : equalizer R_b.toSource (R_b.toBase ≫ yoneda.map a') ⟶ yoneda.obj U => φ.app c z)
      (equalizer.condition R_b.toSource (R_b.toBase ≫ yoneda.map a'))
  let rb := R_b.objOf (b := c) y
  ⟨(CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) c).symm (g ≫ v),
    (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) c).symm (g ≫ v),
    (isomLiftGamma p a R_a π_a v a' hv ha' c g).symm ≪≫
      (p.app ⟨c⟩).toFunctor.mapIso (discIso heq.symm) ≪≫
      rb.iso ≪≫
      (b.app ⟨c⟩).toFunctor.mapIso (discIso (by change R_b.toBase.app c y ≫ v = g ≫ v; rfl))⟩

private noncomputable def isomLiftFwdRaw {G : SchPseudofunctor.{u}} {U T T₁ : Scheme.{u}}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (R : SpaceRep a b) (R_a : SpaceRep p a) (π_a : yoneda.obj T₁ ⟶ R_a.space)
    (v : T₁ ⟶ T) (a' : T₁ ⟶ U)
    (hv : yoneda.map v = π_a ≫ R_a.toBase)
    (ha' : yoneda.map a' = π_a ≫ R_a.toSource)
    (R_b : SpaceRep p
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map v) :
        (schemeStack T₁).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫ b : (schemeStack T₁).toSchPseudofunctor ⟶ _)) :
    equalizer R_b.toSource (R_b.toBase ≫ yoneda.map a') ⟶ R.space :=
  let mk : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, P.obj b → (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
  have sub_disc : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ} {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (k₁ k₂ : M ⟶ N), k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim _ _
  let discIso : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ} {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (_ : pt P M = pt P N), M ≅ N := fun {P b M N} h => CategoryTheory.Pseudofunctor.ofPresheaf.isoMk (P := P) (X := b) h
  have twoFibreProductMap_obj_iso_hom' : ∀ {F G' H : SchPseudofunctor.{u}} (f : F ⟶ G') (g : H ⟶ G') {a b : Scheme.{u}ᵒᵖ} (u : a ⟶ b) (x : CategoricalPullback (f.app ⟨a⟩).toFunctor (g.app ⟨a⟩).toFunctor), ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj x).iso.hom = (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫ (G'.map u.toLoc).toFunctor.map x.iso.hom ≫ (g.naturality u.toLoc).inv.toNatTrans.app x.snd := fun {F G' H f g a b u x} => twoFibreProduct_map_obj_iso_hom f g u x
  let st_v : (schemeStack T₁).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map v)
  let b₁ : (schemeStack T₁).toSchPseudofunctor.StrongTrans G := st_v ≫ b
  let E_sh : SchemePresheaf.{u} := equalizer R_b.toSource (R_b.toBase ≫ yoneda.map a')
  let E_R (c : Scheme.{u}ᵒᵖ) := (letI := R.isEquivalence c; (R.equiv c).asEquivalence)
  haveI : ∀ c, (R.equiv c).IsEquivalence := R.isEquivalence
  let γ := isomLiftGamma p a R_a π_a v a' hv ha'
  have hγ_nat := @isomLiftGamma_nat G U T T₁ p a R_a π_a v a' hv ha'
  let fwdObj := isomLiftFwdObj p a b R_a π_a v a' hv ha' R_b
  { app := fun c => TypeCat.ofHom fun z => pt R.space (T := c.unop) ((E_R c).inverse.obj (fwdObj c z))
    naturality := by
        intro c c' k
        ext z
        let z' := E_sh.map k z
        let y := (equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c z
        let y' := (equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c' z'
        have hy' : R_b.space.map k y = y' :=
          (NatTrans.naturality_apply (equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')) k z).symm
        let g : c.unop ⟶ T₁ := R_b.toBase.app c y
        have hg' : k.unop ≫ g = R_b.toBase.app c' y' := by
          rw [← hy']
          exact (NatTrans.naturality_apply R_b.toBase k y).symm
        let i₁ := (R.naturality k).app ((E_R c).inverse.obj (fwdObj c z))
        let i₂ := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b k).mapIso ((E_R c).counitIso.app (fwdObj c z))
        let i₅ := ((E_R c').counitIso.app (fwdObj c' z')).symm
        have hgv : k.unop ≫ (g ≫ v) = R_b.toBase.app c' y' ≫ v := by rw [← hg', Category.assoc]
        have iso_mid : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b k).obj (fwdObj c z) ≅ fwdObj c' z' := by
          refine CategoricalPullback.mkIso (discIso hgv) (discIso hgv) ?_
          change (a.app ⟨c'⟩).toFunctor.map (discIso hgv).hom ≫ (fwdObj c' z').iso.hom =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b k).obj (fwdObj c z)).iso.hom ≫ (b.app ⟨c'⟩).toFunctor.map (discIso hgv).hom
          rw [twoFibreProductMap_obj_iso_hom']
          -- Use `hγ_nat` and `R_b.naturality`
          have hγk := hγ_nat k g
          have hγk_inv : (a.naturality k.toLoc).hom.toNatTrans.app (mk (g ≫ v)) ≫
              (G.map k.toLoc).toFunctor.map (γ c g).inv ≫
              (p.naturality k.toLoc).inv.toNatTrans.app (mk (g ≫ a')) =
              (a.app ⟨c'⟩).toFunctor.map (discIso (by change k.unop ≫ (g ≫ v) = (k.unop ≫ g) ≫ v; rw [Category.assoc])).hom ≫
                (γ c' (k.unop ≫ g)).inv ≫
                (p.app ⟨c'⟩).toFunctor.map (discIso (by change (k.unop ≫ g) ≫ a' = k.unop ≫ (g ≫ a'); rw [Category.assoc])).hom := by
            -- Invert `hγk`
            let I_a := (Cat.Hom.toNatIso (a.naturality k.toLoc)).app (mk (g ≫ v))
            let I_p := (Cat.Hom.toNatIso (p.naturality k.toLoc)).app (mk (g ≫ a'))
            let I_g := (G.map k.toLoc).toFunctor.mapIso (γ c g)
            let I_g' := γ c' (k.unop ≫ g)
            let d_p := (p.app ⟨c'⟩).toFunctor.mapIso (discIso (P := yoneda.obj U) (b := c')
              (M := ((schemeStack U).toSchPseudofunctor.map k.toLoc).toFunctor.obj (mk (g ≫ a')))
              (N := mk ((k.unop ≫ g) ≫ a'))
              (by change k.unop ≫ (g ≫ a') = (k.unop ≫ g) ≫ a'; rw [Category.assoc]))
            let d_a := (a.app ⟨c'⟩).toFunctor.mapIso (discIso (P := yoneda.obj T) (b := c')
              (M := mk ((k.unop ≫ g) ≫ v))
              (N := ((schemeStack T).toSchPseudofunctor.map k.toLoc).toFunctor.obj (mk (g ≫ v)))
              (by change (k.unop ≫ g) ≫ v = k.unop ≫ (g ≫ v); rw [Category.assoc]))
            have h_iso : I_p.hom ≫ I_g.hom ≫ I_a.inv = d_p.hom ≫ I_g'.hom ≫ d_a.hom := hγk
            have h_inv := congrArg Iso.inv (show I_p ≪≫ I_g ≪≫ I_a.symm = d_p ≪≫ I_g' ≪≫ d_a by
              ext; exact h_iso)
            simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
              Category.assoc, I_a, I_p, I_g, I_g', d_p, d_a] at h_inv
            refine h_inv.trans ?_
            exact congrArg₂ (· ≫ ·) (congrArg _ (sub_disc _ _))
              (congrArg (_ ≫ ·) (congrArg _ (sub_disc _ _)))
          let rb := (R_b.equiv c).obj (mk y)
          let rb' := (R_b.equiv c').obj (mk y')
          have iso_rb : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p b₁ k).obj rb ≅ rb' :=
            ((R_b.naturality k).app (mk y)).symm ≪≫ (R_b.equiv c').mapIso (discIso hy')
          have hw_rb := iso_rb.hom.w
          erw [twoFibreProductMap_obj_iso_hom'] at hw_rb
          have H_b₁ := Pseudofunctor.StrongTrans.comp_naturality_hom_app st_v b k.toLoc rb.snd
          have key_b₁ : (b.naturality k.toLoc).inv.toNatTrans.app ((st_v.app ⟨c⟩).toFunctor.obj rb.snd) =
              (b₁.naturality k.toLoc).inv.toNatTrans.app rb.snd ≫
                (b.app ⟨c'⟩).toFunctor.map ((st_v.naturality k.toLoc).hom.toNatTrans.app rb.snd) := by
            let IA := (Cat.Hom.toNatIso (b₁.naturality k.toLoc)).app rb.snd
            let IB := (Cat.Hom.toNatIso (b.naturality k.toLoc)).app ((st_v.app ⟨c⟩).toFunctor.obj rb.snd)
            show IB.inv = IA.inv ≫ (b.app ⟨c'⟩).toFunctor.map ((st_v.naturality k.toLoc).hom.toNatTrans.app rb.snd)
            exact ((Iso.inv_comp_eq IA).mpr ((Iso.eq_comp_inv IB).mpr H_b₁.symm)).symm
          -- Combine `hγk_inv` and `hw_rb`
          have heq_y : R_b.toSource.app c y = g ≫ a' :=
            congrArg (fun φ : E_sh ⟶ yoneda.obj U => φ.app c z)
              (equalizer.condition R_b.toSource (R_b.toBase ≫ yoneda.map a'))
          have hrb_part : (p.naturality k.toLoc).hom.toNatTrans.app (mk (g ≫ a')) ≫
              (G.map k.toLoc).toFunctor.map ((p.app ⟨c⟩).toFunctor.map (discIso heq_y.symm).hom) ≫
              (G.map k.toLoc).toFunctor.map rb.iso.hom ≫
              (G.map k.toLoc).toFunctor.map ((b.app ⟨c⟩).toFunctor.map (discIso (by change R_b.toBase.app c y ≫ v = g ≫ v; rfl)).hom) ≫
              (b.naturality k.toLoc).inv.toNatTrans.app (mk (g ≫ v)) =
              (p.app ⟨c'⟩).toFunctor.map (discIso (by
                change k.unop ≫ (g ≫ a') = R_b.toSource.app c' y'
                rw [← hy', ← heq_y]
                exact (NatTrans.naturality_apply R_b.toSource k y).symm)).hom ≫
                rb'.iso.hom ≫
                (b.app ⟨c'⟩).toFunctor.map (discIso (by change R_b.toBase.app c' y' ≫ v = k.unop ≫ (g ≫ v); exact hgv.symm)).hom := by
            have hp_n := (Cat.Hom.toNatIso (p.naturality k.toLoc)).hom.naturality (discIso (P := yoneda.obj U) (b := c) (M := mk (g ≫ a')) (N := rb.fst) heq_y.symm).hom
            have hb_n := (Cat.Hom.toNatIso (b.naturality k.toLoc)).inv.naturality (discIso (P := yoneda.obj T) (b := c) (M := (st_v.app ⟨c⟩).toFunctor.obj rb.snd) (N := mk (g ≫ v)) (by change R_b.toBase.app c y ≫ v = g ≫ v; rfl)).hom
            erw [hb_n, ← Category.assoc ((p.naturality k.toLoc).hom.toNatTrans.app _), ← hp_n, Category.assoc]
            change _ ≫ (p.naturality k.toLoc).hom.toNatTrans.app rb.fst ≫
              (G.map k.toLoc).toFunctor.map rb.iso.hom ≫
              (b.naturality k.toLoc).inv.toNatTrans.app ((st_v.app ⟨c⟩).toFunctor.obj rb.snd) ≫ _ = _
            rw [key_b₁]
            have hreassoc : ∀ {A₁ A₂ A₃ A₄ A₅ A₆ A₇ : G.obj ⟨c'⟩}
                (x₁ : A₁ ⟶ A₂) (x₂ : A₂ ⟶ A₃) (x₃ : A₃ ⟶ A₄) (x₄ : A₄ ⟶ A₅) (x₅ : A₅ ⟶ A₆) (x₆ : A₆ ⟶ A₇),
                x₁ ≫ x₂ ≫ x₃ ≫ (x₄ ≫ x₅) ≫ x₆ = x₁ ≫ (x₂ ≫ x₃ ≫ x₄) ≫ (x₅ ≫ x₆) := by
              intros; simp only [Category.assoc]
            erw [hreassoc]
            have hw_rb' : (p.naturality k.toLoc).hom.toNatTrans.app rb.fst ≫
                (G.map k.toLoc).toFunctor.map rb.iso.hom ≫
                (b₁.naturality k.toLoc).inv.toNatTrans.app rb.snd =
                (p.app ⟨c'⟩).toFunctor.map iso_rb.hom.fst ≫ rb'.iso.hom ≫ (b₁.app ⟨c'⟩).toFunctor.map iso_rb.inv.snd := by
              have hc := congrArg (· ≫ (b₁.app ⟨c'⟩).toFunctor.map iso_rb.inv.snd) hw_rb
              have hids : iso_rb.hom.snd ≫ iso_rb.inv.snd = 𝟙 _ := sub_disc _ _
              erw [Category.assoc, Category.assoc,
                ← CategoryTheory.Functor.map_comp, hids, CategoryTheory.Functor.map_id,
                Category.comp_id] at hc
              exact hc.symm
            erw [hw_rb']
            have hL2 : ∀ {A₁ A₂ A₃ A₄ A₅ A₆ A₇ : G.obj ⟨c'⟩}
                (x₁ : A₁ ⟶ A₂) (x₂ : A₂ ⟶ A₃) (y : A₃ ⟶ A₄) (z₁ : A₄ ⟶ A₅) (z₂ : A₅ ⟶ A₆) (z₃ : A₆ ⟶ A₇),
                x₁ ≫ (x₂ ≫ y ≫ z₁) ≫ (z₂ ≫ z₃) = (x₁ ≫ x₂) ≫ y ≫ (z₁ ≫ z₂ ≫ z₃) := by
              intros; simp only [Category.assoc]
            erw [hL2]
            change ((p.app ⟨c'⟩).toFunctor.map (((schemeStack U).toSchPseudofunctor.map k.toLoc).toFunctor.map (discIso _).hom) ≫
                (p.app ⟨c'⟩).toFunctor.map iso_rb.hom.fst) ≫
              rb'.iso.hom ≫
              (b.app ⟨c'⟩).toFunctor.map ((st_v.app ⟨c'⟩).toFunctor.map iso_rb.inv.snd) ≫
              (b.app ⟨c'⟩).toFunctor.map ((st_v.naturality k.toLoc).hom.toNatTrans.app rb.snd) ≫
              (b.app ⟨c'⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.map k.toLoc).toFunctor.map (discIso _).hom) = _
            refine congrArg₂ (· ≫ ·) ?_ (congrArg (rb'.iso.hom ≫ ·) ?_)
            · exact ((p.app ⟨c'⟩).toFunctor.map_comp _ _).symm.trans
                (congrArg (p.app ⟨c'⟩).toFunctor.map (sub_disc _ _))
            · exact (congrArg (_ ≫ ·) ((b.app ⟨c'⟩).toFunctor.map_comp _ _).symm).trans
                (((b.app ⟨c'⟩).toFunctor.map_comp _ _).symm.trans
                  (congrArg (b.app ⟨c'⟩).toFunctor.map (sub_disc _ _)))
          have hfull : (a.naturality k.toLoc).hom.toNatTrans.app (mk (g ≫ v)) ≫
              (G.map k.toLoc).toFunctor.map (γ c g).inv ≫
              (G.map k.toLoc).toFunctor.map ((p.app ⟨c⟩).toFunctor.map
                (discIso (P := yoneda.obj U) (b := c) (M := mk (g ≫ a')) (N := rb.fst) heq_y.symm).hom) ≫
              (G.map k.toLoc).toFunctor.map rb.iso.hom ≫
              (G.map k.toLoc).toFunctor.map ((b.app ⟨c⟩).toFunctor.map
                (discIso (P := yoneda.obj T) (b := c) (M := (st_v.app ⟨c⟩).toFunctor.obj rb.snd)
                  (N := mk (g ≫ v)) (by change R_b.toBase.app c y ≫ v = g ≫ v; rfl)).hom) ≫
              (b.naturality k.toLoc).inv.toNatTrans.app (mk (g ≫ v)) =
              (a.app ⟨c'⟩).toFunctor.map (discIso (by change k.unop ≫ (g ≫ v) = (k.unop ≫ g) ≫ v; rw [Category.assoc])).hom ≫
                (γ c' (k.unop ≫ g)).inv ≫
                (p.app ⟨c'⟩).toFunctor.map (discIso (by change (k.unop ≫ g) ≫ a' = R_b.toSource.app c' y'; rw [hg']; exact (congrArg (fun φ : E_sh ⟶ yoneda.obj U => φ.app c' z') (equalizer.condition R_b.toSource (R_b.toBase ≫ yoneda.map a'))).symm)).hom ≫
                rb'.iso.hom ≫
                (b.app ⟨c'⟩).toFunctor.map (discIso (by change R_b.toBase.app c' y' ≫ v = k.unop ≫ (g ≫ v); exact hgv.symm)).hom := by
            let I_p := (Cat.Hom.toNatIso (p.naturality k.toLoc)).app (mk (g ≫ a'))
            calc _ = ((a.naturality k.toLoc).hom.toNatTrans.app (mk (g ≫ v)) ≫
                  (G.map k.toLoc).toFunctor.map (γ c g).inv ≫ I_p.inv) ≫
                  (I_p.hom ≫
                    (G.map k.toLoc).toFunctor.map ((p.app ⟨c⟩).toFunctor.map
                      (discIso (P := yoneda.obj U) (b := c) (M := mk (g ≫ a')) (N := rb.fst) heq_y.symm).hom) ≫
                    (G.map k.toLoc).toFunctor.map rb.iso.hom ≫
                    (G.map k.toLoc).toFunctor.map ((b.app ⟨c⟩).toFunctor.map
                      (discIso (P := yoneda.obj T) (b := c) (M := (st_v.app ⟨c⟩).toFunctor.obj rb.snd)
                        (N := mk (g ≫ v)) (by change R_b.toBase.app c y ≫ v = g ≫ v; rfl)).hom) ≫
                    (b.naturality k.toLoc).inv.toNatTrans.app (mk (g ≫ v))) := by
                    simp only [Category.assoc, Iso.inv_hom_id_assoc]
              _ = _ := by
                    dsimp only [I_p]
                    erw [hγk_inv, hrb_part]
                    simp only [Category.assoc]
                    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
                    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
                      (((p.app ⟨c'⟩).toFunctor.map_comp _ _).symm.trans
                        (congrArg (p.app ⟨c'⟩).toFunctor.map (sub_disc _ _))))
          have hmap_fwd : (G.map k.toLoc).toFunctor.map (fwdObj c z).iso.hom =
              (G.map k.toLoc).toFunctor.map (γ c g).inv ≫
              (G.map k.toLoc).toFunctor.map ((p.app ⟨c⟩).toFunctor.map
                (discIso (P := yoneda.obj U) (b := c) (M := mk (g ≫ a')) (N := rb.fst) heq_y.symm).hom) ≫
              (G.map k.toLoc).toFunctor.map rb.iso.hom ≫
              (G.map k.toLoc).toFunctor.map ((b.app ⟨c⟩).toFunctor.map
                (discIso (P := yoneda.obj T) (b := c) (M := (st_v.app ⟨c⟩).toFunctor.obj rb.snd)
                  (N := mk (g ≫ v)) (by change R_b.toBase.app c y ≫ v = g ≫ v; rfl)).hom) := by
            change (G.map k.toLoc).toFunctor.map ((γ c g).inv ≫ _) = _
            erw [CategoryTheory.Functor.map_comp]
            congr 1
            change (G.map k.toLoc).toFunctor.map (_ ≫ _) = _
            erw [CategoryTheory.Functor.map_comp]
            congr 1
            exact (G.map k.toLoc).toFunctor.map_comp _ _
          have hfwd_lhs : (fwdObj c' z').iso.hom =
              (γ c' (R_b.toBase.app c' y')).inv ≫
              (p.app ⟨c'⟩).toFunctor.map (discIso (by
                change R_b.toBase.app c' y' ≫ a' = R_b.toSource.app c' y'
                exact (congrArg (fun φ : E_sh ⟶ yoneda.obj U => φ.app c' z')
                  (equalizer.condition R_b.toSource (R_b.toBase ≫ yoneda.map a'))).symm)).hom ≫
              rb'.iso.hom ≫
              (b.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
                (M := (st_v.app ⟨c'⟩).toFunctor.obj rb'.snd) (N := mk (R_b.toBase.app c' y' ≫ v))
                (by change R_b.toBase.app c' y' ≫ v = R_b.toBase.app c' y' ≫ v; rfl)).hom :=
            rfl
          rw [hfwd_lhs, hmap_fwd]
          have hreassoc_fwd : ∀ {A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : G.obj ⟨c'⟩}
              (x₁ : A₁ ⟶ A₂) (x₂ : A₂ ⟶ A₃) (x₃ : A₃ ⟶ A₄) (x₄ : A₄ ⟶ A₅)
              (x₅ : A₅ ⟶ A₆) (x₆ : A₆ ⟶ A₇) (x₇ : A₇ ⟶ A₈),
              (x₁ ≫ (x₂ ≫ x₃ ≫ x₄ ≫ x₅) ≫ x₆) ≫ x₇ =
                (x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅ ≫ x₆) ≫ x₇ := by
            intros; simp only [Category.assoc]
          erw [hreassoc_fwd, hfull]
          change (a.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
              (M := mk (k.unop ≫ (g ≫ v))) (N := mk (R_b.toBase.app c' y' ≫ v)) hgv).hom ≫
            (γ c' (R_b.toBase.app c' y')).inv ≫
            (p.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c')
              (M := mk (R_b.toBase.app c' y' ≫ a')) (N := rb'.fst) _).hom ≫
            rb'.iso.hom ≫
            (b.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
              (M := (st_v.app ⟨c'⟩).toFunctor.obj rb'.snd) (N := mk (R_b.toBase.app c' y' ≫ v))
              (by change R_b.toBase.app c' y' ≫ v = R_b.toBase.app c' y' ≫ v; rfl)).hom =
            ((a.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
              (M := mk (k.unop ≫ (g ≫ v))) (N := mk ((k.unop ≫ g) ≫ v))
              (by change k.unop ≫ (g ≫ v) = (k.unop ≫ g) ≫ v; rw [Category.assoc])).hom ≫
            (γ c' (k.unop ≫ g)).inv ≫
            (p.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c')
              (M := mk ((k.unop ≫ g) ≫ a')) (N := rb'.fst) _).hom ≫
            rb'.iso.hom ≫
            (b.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
              (M := (st_v.app ⟨c'⟩).toFunctor.obj rb'.snd) (N := mk (k.unop ≫ (g ≫ v)))
              (by change R_b.toBase.app c' y' ≫ v = k.unop ≫ (g ≫ v); exact hgv.symm)).hom) ≫
            (b.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
              (M := mk (k.unop ≫ (g ≫ v))) (N := mk (R_b.toBase.app c' y' ≫ v)) hgv).hom
          -- Transport `k.unop ≫ g = R_b.toBase.app c' y'` into `γ c'`
          have hγ_eq : ∀ {g₁ g₂ : c'.unop ⟶ T₁} (h : g₁ = g₂),
              (a.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
                (M := mk (g₁ ≫ v)) (N := mk (g₂ ≫ v)) (by rw [h])).hom ≫ (γ c' g₂).inv =
                (γ c' g₁).inv ≫ (p.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c')
                  (M := mk (g₁ ≫ a')) (N := mk (g₂ ≫ a')) (by rw [h])).hom := by
            rintro g₁ g₂ rfl
            have ht1 : (discIso (P := yoneda.obj T) (b := c') (M := mk (g₁ ≫ v)) (N := mk (g₁ ≫ v)) rfl).hom = 𝟙 _ := sub_disc _ _
            have hu1 : (discIso (P := yoneda.obj U) (b := c') (M := mk (g₁ ≫ a')) (N := mk (g₁ ≫ a')) rfl).hom = 𝟙 _ := sub_disc _ _
            erw [ht1, hu1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]
          simp only [Category.assoc]
          have hcancel : (b.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
              (M := (st_v.app ⟨c'⟩).toFunctor.obj rb'.snd) (N := mk (k.unop ≫ (g ≫ v)))
              (by change R_b.toBase.app c' y' ≫ v = k.unop ≫ (g ≫ v); exact hgv.symm)).hom ≫
              (b.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
                (M := mk (k.unop ≫ (g ≫ v))) (N := mk (R_b.toBase.app c' y' ≫ v)) hgv).hom =
              (b.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
                (M := (st_v.app ⟨c'⟩).toFunctor.obj rb'.snd) (N := mk (R_b.toBase.app c' y' ≫ v))
                (by change R_b.toBase.app c' y' ≫ v = R_b.toBase.app c' y' ≫ v; rfl)).hom :=
            ((b.app ⟨c'⟩).toFunctor.map_comp _ _).symm.trans
              (congrArg (b.app ⟨c'⟩).toFunctor.map (sub_disc _ _))
          erw [Category.assoc rb'.iso.hom, hcancel]
          have htr := hγ_eq hg'
          rw [← Category.assoc ((a.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
            (M := mk (k.unop ≫ (g ≫ v))) (N := mk (R_b.toBase.app c' y' ≫ v)) hgv).hom)]
          have hre : (a.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
                (M := mk (k.unop ≫ (g ≫ v))) (N := mk (R_b.toBase.app c' y' ≫ v)) hgv).hom ≫
              (γ c' (R_b.toBase.app c' y')).inv =
              (a.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
                (M := mk (k.unop ≫ (g ≫ v))) (N := mk ((k.unop ≫ g) ≫ v))
                (by change k.unop ≫ (g ≫ v) = (k.unop ≫ g) ≫ v; rw [Category.assoc])).hom ≫
                (γ c' (k.unop ≫ g)).inv ≫
                (p.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c')
                  (M := mk ((k.unop ≫ g) ≫ a')) (N := mk (R_b.toBase.app c' y' ≫ a')) (by rw [hg'])).hom := by
            rw [← htr]
            exact (congrArg (· ≫ (γ c' (R_b.toBase.app c' y')).inv)
              (((a.app ⟨c'⟩).toFunctor.map_comp _ _).symm.trans
                (congrArg (a.app ⟨c'⟩).toFunctor.map (sub_disc _ _))).symm).trans (Category.assoc _ _ _)
          rw [hre]
          simp only [Category.assoc]
          refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
          rw [← Category.assoc ((p.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c')
            (M := mk ((k.unop ≫ g) ≫ a')) (N := mk (R_b.toBase.app c' y' ≫ a')) (by rw [hg'])).hom)]
          refine congrArg (· ≫ _) ?_
          exact ((p.app ⟨c'⟩).toFunctor.map_comp _ _).symm.trans
            (congrArg (p.app ⟨c'⟩).toFunctor.map (sub_disc _ _))
        exact ((hom_eq R.space ((R.equiv c').preimage
          (i₁ ≪≫ i₂ ≪≫ iso_mid ≪≫ i₅).hom)).symm.trans (pt_map R.space k.unop _)) }

private noncomputable def isomLiftBwdObj {G : SchPseudofunctor.{u}} {U T T₁ : Scheme.{u}}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (R : SpaceRep a b) (R_a : SpaceRep p a) (π_a : yoneda.obj T₁ ⟶ R_a.space)
    (v : T₁ ⟶ T) (a' : T₁ ⟶ U)
    (hv : yoneda.map v = π_a ≫ R_a.toBase)
    (ha' : yoneda.map a' = π_a ≫ R_a.toSource)
    (c : Scheme.{u}ᵒᵖ) (z : (pullback R.isomToBase (yoneda.map v)).obj c) :
    CategoricalPullback (p.app ⟨c⟩).toFunctor
      (((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map v) :
        (schemeStack T₁).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫ b : (schemeStack T₁).toSchPseudofunctor ⟶ _).app ⟨c⟩).toFunctor :=
  let discIso : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (_ : pt P M = pt P N), M ≅ N :=
    fun {P b M N} h => eqToIso (pt_injective h)
  let xi := (pullback.fst R.isomToBase (yoneda.map v)).app c z
  let x := (equalizer.ι R.toSource R.toBase).app c xi
  let g : c.unop ⟶ T₁ := (pullback.snd R.isomToBase (yoneda.map v)).app c z
  have heq_x : R.toSource.app c x = R.toBase.app c x :=
    congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T => φ.app c xi)
      (equalizer.condition R.toSource R.toBase)
  have heq_gv : R.toBase.app c x = g ≫ v :=
    congrArg (fun φ : pullback R.isomToBase (yoneda.map v) ⟶ yoneda.obj T => φ.app c z)
      (pullback.condition (f := R.isomToBase) (g := yoneda.map v))
  let rx := (R.equiv c).obj ((show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨c⟩ from ⟨⟨x⟩⟩))
  ⟨(show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨c⟩ from ⟨⟨g ≫ a'⟩⟩), (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₁)).obj ⟨c⟩ from ⟨⟨g⟩⟩),
    isomLiftGamma p a R_a π_a v a' hv ha' c g ≪≫
      (a.app ⟨c⟩).toFunctor.mapIso (discIso (heq_x.trans heq_gv).symm) ≪≫
      rx.iso ≪≫
      (b.app ⟨c⟩).toFunctor.mapIso (discIso heq_gv)⟩

private noncomputable def isomLiftBwdRaw {G : SchPseudofunctor.{u}} {U T T₁ : Scheme.{u}}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (R : SpaceRep a b) (R_a : SpaceRep p a) (π_a : yoneda.obj T₁ ⟶ R_a.space)
    (v : T₁ ⟶ T) (a' : T₁ ⟶ U)
    (hv : yoneda.map v = π_a ≫ R_a.toBase)
    (ha' : yoneda.map a' = π_a ≫ R_a.toSource)
    (R_b : SpaceRep p
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map v) :
        (schemeStack T₁).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫ b : (schemeStack T₁).toSchPseudofunctor ⟶ _)) :
    pullback R.isomToBase (yoneda.map v) ⟶ R_b.space :=
  let mk : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, P.obj b → (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
  have sub_disc : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ} {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (k₁ k₂ : M ⟶ N), k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim _ _
  let discIso : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ} {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (_ : pt P M = pt P N), M ≅ N := fun {P b M N} h => eqToIso (pt_injective (P := P) (T := b.unop) h)
  have twoFibreProductMap_obj_iso_hom' : ∀ {F G' H : SchPseudofunctor.{u}} (f : F ⟶ G') (g : H ⟶ G') {a b : Scheme.{u}ᵒᵖ} (u : a ⟶ b) (x : CategoricalPullback (f.app ⟨a⟩).toFunctor (g.app ⟨a⟩).toFunctor), ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj x).iso.hom = (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫ (G'.map u.toLoc).toFunctor.map x.iso.hom ≫ (g.naturality u.toLoc).inv.toNatTrans.app x.snd := fun {F G' H f g a b u x} => twoFibreProduct_map_obj_iso_hom f g u x
  let st_v : (schemeStack T₁).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map v)
  let b₁ : (schemeStack T₁).toSchPseudofunctor.StrongTrans G := st_v ≫ b
  let E_Rb (c : Scheme.{u}ᵒᵖ) := (letI := R_b.isEquivalence c; (R_b.equiv c).asEquivalence)
  haveI : ∀ c, (R_b.equiv c).IsEquivalence := R_b.isEquivalence
  let γ := isomLiftGamma p a R_a π_a v a' hv ha'
  have hγ_nat := @isomLiftGamma_nat G U T T₁ p a R_a π_a v a' hv ha'
  let bwdObj := isomLiftBwdObj p a b R R_a π_a v a' hv ha'
  { app := fun c => TypeCat.ofHom fun z => pt R_b.space (T := c.unop) ((E_Rb c).inverse.obj (bwdObj c z))
    naturality := by
        intro c c' k
        ext z
        let z' := (pullback R.isomToBase (yoneda.map v)).map k z
        let xi := (pullback.fst R.isomToBase (yoneda.map v)).app c z
        let xi' := (pullback.fst R.isomToBase (yoneda.map v)).app c' z'
        let x := (equalizer.ι R.toSource R.toBase).app c xi
        let x' := (equalizer.ι R.toSource R.toBase).app c' xi'
        have hx' : R.space.map k x = x' := by
          have h1 := (NatTrans.naturality_apply (pullback.fst R.isomToBase (yoneda.map v)) k z).symm
          have h2 := (NatTrans.naturality_apply (equalizer.ι R.toSource R.toBase) k xi).symm
          exact h2.trans (congrArg _ h1)
        let g : c.unop ⟶ T₁ := (pullback.snd R.isomToBase (yoneda.map v)).app c z
        let g' : c'.unop ⟶ T₁ := (pullback.snd R.isomToBase (yoneda.map v)).app c' z'
        have hg' : k.unop ≫ g = g' :=
          (NatTrans.naturality_apply (pullback.snd R.isomToBase (yoneda.map v)) k z).symm
        let i₁ := (R_b.naturality k).app ((E_Rb c).inverse.obj (bwdObj c z))
        let i₂ := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p b₁ k).mapIso ((E_Rb c).counitIso.app (bwdObj c z))
        let i₅ := ((E_Rb c').counitIso.app (bwdObj c' z')).symm
        have hga' : k.unop ≫ (g ≫ a') = g' ≫ a' := by rw [← hg', Category.assoc]
        have iso_mid : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p b₁ k).obj (bwdObj c z) ≅ bwdObj c' z' := by
          refine CategoricalPullback.mkIso (discIso hga') (discIso hg') ?_
          change (p.app ⟨c'⟩).toFunctor.map (discIso hga').hom ≫ (bwdObj c' z').iso.hom =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p b₁ k).obj (bwdObj c z)).iso.hom ≫ (b₁.app ⟨c'⟩).toFunctor.map (discIso hg').hom
          erw [twoFibreProductMap_obj_iso_hom']
          have hγk := hγ_nat k g
          let rx := (R.equiv c).obj (mk x)
          let rx' := (R.equiv c').obj (mk x')
          have iso_rx : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b k).obj rx ≅ rx' :=
            ((R.naturality k).app (mk x)).symm ≪≫ (R.equiv c').mapIso (discIso hx')
          have hw_rx := iso_rx.hom.w
          rw [twoFibreProductMap_obj_iso_hom'] at hw_rx
          have H_b₁ := Pseudofunctor.StrongTrans.comp_naturality_hom_app st_v b k.toLoc (mk g)
          have key_b₁ : (b₁.naturality k.toLoc).inv.toNatTrans.app (mk g) =
              (b.naturality k.toLoc).inv.toNatTrans.app (mk (g ≫ v)) ≫
                (b.app ⟨c'⟩).toFunctor.map ((st_v.naturality k.toLoc).inv.toNatTrans.app (mk g)) := by
            let IA := (Cat.Hom.toNatIso (b₁.naturality k.toLoc)).app (mk g)
            let IB := (Cat.Hom.toNatIso (b.naturality k.toLoc)).app (mk (g ≫ v))
            let IC := (b.app ⟨c'⟩).toFunctor.mapIso ((Cat.Hom.toNatIso (st_v.naturality k.toLoc)).app (mk g))
            have h_eq : IA.hom = IC.hom ≫ IB.hom := H_b₁
            show IA.inv = IB.inv ≫ IC.inv
            have h_inv := congrArg Iso.inv (show IA = IC ≪≫ IB by ext; exact h_eq)
            erw [Iso.trans_inv, Functor.mapIso_inv] at h_inv
            exact h_inv
          have heq_x : R.toSource.app c x = R.toBase.app c x :=
            congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T => φ.app c xi)
              (equalizer.condition R.toSource R.toBase)
          have heq_gv : R.toBase.app c x = g ≫ v :=
            congrArg (fun φ : pullback R.isomToBase (yoneda.map v) ⟶ yoneda.obj T => φ.app c z)
              (pullback.condition (f := R.isomToBase) (g := yoneda.map v))
          have hrx_part : (a.naturality k.toLoc).hom.toNatTrans.app (mk (g ≫ v)) ≫
              (G.map k.toLoc).toFunctor.map ((a.app ⟨c⟩).toFunctor.map
                (discIso (P := yoneda.obj T) (b := c) (M := mk (g ≫ v)) (N := rx.fst) (heq_x.trans heq_gv).symm).hom) ≫
              (G.map k.toLoc).toFunctor.map rx.iso.hom ≫
              (G.map k.toLoc).toFunctor.map ((b.app ⟨c⟩).toFunctor.map
                (discIso (P := yoneda.obj T) (b := c) (M := rx.snd) (N := mk (g ≫ v)) heq_gv).hom) ≫
              (b.naturality k.toLoc).inv.toNatTrans.app (mk (g ≫ v)) =
              (a.app ⟨c'⟩).toFunctor.map (discIso (by
                change k.unop ≫ (g ≫ v) = R.toSource.app c' x'
                have h1 := congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T => φ.app c' xi') (equalizer.condition R.toSource R.toBase)
                have h2 := congrArg (fun φ : pullback R.isomToBase (yoneda.map v) ⟶ yoneda.obj T => φ.app c' z')
                  (pullback.condition (f := R.isomToBase) (g := yoneda.map v))
                rw [← Category.assoc, hg']
                exact (h1.trans h2).symm)).hom ≫
                rx'.iso.hom ≫
                (b.app ⟨c'⟩).toFunctor.map (discIso (by
                  change R.toBase.app c' x' = k.unop ≫ (g ≫ v)
                  have h2 := congrArg (fun φ : pullback R.isomToBase (yoneda.map v) ⟶ yoneda.obj T => φ.app c' z')
                    (pullback.condition (f := R.isomToBase) (g := yoneda.map v))
                  rw [← Category.assoc, hg']
                  exact h2)).hom := by
            have ha_n := (Cat.Hom.toNatIso (a.naturality k.toLoc)).hom.naturality
              (discIso (P := yoneda.obj T) (b := c) (M := mk (g ≫ v)) (N := rx.fst) (heq_x.trans heq_gv).symm).hom
            have hb_n := (Cat.Hom.toNatIso (b.naturality k.toLoc)).inv.naturality
              (discIso (P := yoneda.obj T) (b := c) (M := rx.snd) (N := mk (g ≫ v)) heq_gv).hom
            erw [hb_n, ← Category.assoc ((a.naturality k.toLoc).hom.toNatTrans.app _), ← ha_n, Category.assoc]
            have hw_rx' : (a.naturality k.toLoc).hom.toNatTrans.app rx.fst ≫
                (G.map k.toLoc).toFunctor.map rx.iso.hom ≫
                (b.naturality k.toLoc).inv.toNatTrans.app rx.snd =
                (a.app ⟨c'⟩).toFunctor.map iso_rx.hom.fst ≫ rx'.iso.hom ≫ (b.app ⟨c'⟩).toFunctor.map iso_rx.inv.snd := by
              have hc := congrArg (· ≫ (b.app ⟨c'⟩).toFunctor.map iso_rx.inv.snd) hw_rx
              have hids : iso_rx.hom.snd ≫ iso_rx.inv.snd = 𝟙 _ := sub_disc _ _
              erw [Category.assoc, Category.assoc,
                ← CategoryTheory.Functor.map_comp, hids, CategoryTheory.Functor.map_id,
                Category.comp_id] at hc
              exact hc.symm
            have hreassoc : ∀ {A₁ A₂ A₃ A₄ A₅ A₆ : G.obj ⟨c'⟩}
                (x₁ : A₁ ⟶ A₂) (x₂ : A₂ ⟶ A₃) (x₃ : A₃ ⟶ A₄) (x₄ : A₄ ⟶ A₅) (x₅ : A₅ ⟶ A₆),
                x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅ = x₁ ≫ (x₂ ≫ x₃ ≫ x₄) ≫ x₅ := by
              intros; simp only [Category.assoc]
            erw [hreassoc, hw_rx']
            have hL2 : ∀ {A₁ A₂ A₃ A₄ A₅ A₆ : G.obj ⟨c'⟩}
                (x₁ : A₁ ⟶ A₂) (x₂ : A₂ ⟶ A₃) (y : A₃ ⟶ A₄) (z₁ : A₄ ⟶ A₅) (z₂ : A₅ ⟶ A₆),
                x₁ ≫ (x₂ ≫ y ≫ z₁) ≫ z₂ = (x₁ ≫ x₂) ≫ y ≫ (z₁ ≫ z₂) := by
              intros; simp only [Category.assoc]
            erw [hL2]
            change ((a.app ⟨c'⟩).toFunctor.map _ ≫
                (a.app ⟨c'⟩).toFunctor.map iso_rx.hom.fst) ≫
              rx'.iso.hom ≫
              ((b.app ⟨c'⟩).toFunctor.map iso_rx.inv.snd ≫
                (b.app ⟨c'⟩).toFunctor.map _) = _
            refine congrArg₂ (· ≫ ·) ?_ (congrArg (rx'.iso.hom ≫ ·) ?_)
            · exact ((a.app ⟨c'⟩).toFunctor.map_comp _ _).symm.trans
                (congrArg (a.app ⟨c'⟩).toFunctor.map (sub_disc _ _))
            · exact ((b.app ⟨c'⟩).toFunctor.map_comp _ _).symm.trans
                (congrArg (b.app ⟨c'⟩).toFunctor.map (sub_disc _ _))
          erw [key_b₁]
          let I_a := (Cat.Hom.toNatIso (a.naturality k.toLoc)).app (mk (g ≫ v))
          have hfull : (p.naturality k.toLoc).hom.toNatTrans.app (mk (g ≫ a')) ≫
              (G.map k.toLoc).toFunctor.map (γ c g).hom ≫
              (G.map k.toLoc).toFunctor.map ((a.app ⟨c⟩).toFunctor.map
                (discIso (P := yoneda.obj T) (b := c) (M := mk (g ≫ v)) (N := rx.fst) (heq_x.trans heq_gv).symm).hom) ≫
              (G.map k.toLoc).toFunctor.map rx.iso.hom ≫
              (G.map k.toLoc).toFunctor.map ((b.app ⟨c⟩).toFunctor.map
                (discIso (P := yoneda.obj T) (b := c) (M := rx.snd) (N := mk (g ≫ v)) heq_gv).hom) ≫
              (b.naturality k.toLoc).inv.toNatTrans.app (mk (g ≫ v)) =
              (p.app ⟨c'⟩).toFunctor.map (discIso (by change k.unop ≫ (g ≫ a') = (k.unop ≫ g) ≫ a'; rw [Category.assoc])).hom ≫
                (γ c' (k.unop ≫ g)).hom ≫
                (a.app ⟨c'⟩).toFunctor.map (discIso (by
                  change (k.unop ≫ g) ≫ v = R.toSource.app c' x'
                  have h1 := congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T => φ.app c' xi') (equalizer.condition R.toSource R.toBase)
                  have h2 := congrArg (fun φ : pullback R.isomToBase (yoneda.map v) ⟶ yoneda.obj T => φ.app c' z')
                    (pullback.condition (f := R.isomToBase) (g := yoneda.map v))
                  rw [hg']; exact (h1.trans h2).symm)).hom ≫
                rx'.iso.hom ≫
                (b.app ⟨c'⟩).toFunctor.map (discIso (by
                  change R.toBase.app c' x' = k.unop ≫ (g ≫ v)
                  have h2 := congrArg (fun φ : pullback R.isomToBase (yoneda.map v) ⟶ yoneda.obj T => φ.app c' z')
                    (pullback.condition (f := R.isomToBase) (g := yoneda.map v))
                  rw [← Category.assoc, hg']; exact h2)).hom := by
            calc _ = ((p.naturality k.toLoc).hom.toNatTrans.app (mk (g ≫ a')) ≫
                  (G.map k.toLoc).toFunctor.map (γ c g).hom ≫ I_a.inv) ≫
                  (I_a.hom ≫
                    (G.map k.toLoc).toFunctor.map ((a.app ⟨c⟩).toFunctor.map
                      (discIso (P := yoneda.obj T) (b := c) (M := mk (g ≫ v)) (N := rx.fst) (heq_x.trans heq_gv).symm).hom) ≫
                    (G.map k.toLoc).toFunctor.map rx.iso.hom ≫
                    (G.map k.toLoc).toFunctor.map ((b.app ⟨c⟩).toFunctor.map
                      (discIso (P := yoneda.obj T) (b := c) (M := rx.snd) (N := mk (g ≫ v)) heq_gv).hom) ≫
                    (b.naturality k.toLoc).inv.toNatTrans.app (mk (g ≫ v))) := by
                    simp only [Category.assoc, Iso.inv_hom_id_assoc]
              _ = _ := by
                    dsimp only [I_a]
                    erw [hγk, hrx_part]
                    simp only [Category.assoc]
                    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
                    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
                      (((a.app ⟨c'⟩).toFunctor.map_comp _ _).symm.trans
                        (congrArg (a.app ⟨c'⟩).toFunctor.map (sub_disc _ _))))
          have hmap_bwd : (G.map k.toLoc).toFunctor.map (bwdObj c z).iso.hom =
              (G.map k.toLoc).toFunctor.map (γ c g).hom ≫
              (G.map k.toLoc).toFunctor.map ((a.app ⟨c⟩).toFunctor.map
                (discIso (P := yoneda.obj T) (b := c) (M := mk (g ≫ v)) (N := rx.fst) (heq_x.trans heq_gv).symm).hom) ≫
              (G.map k.toLoc).toFunctor.map rx.iso.hom ≫
              (G.map k.toLoc).toFunctor.map ((b.app ⟨c⟩).toFunctor.map
                (discIso (P := yoneda.obj T) (b := c) (M := rx.snd) (N := mk (g ≫ v)) heq_gv).hom) := by
            change (G.map k.toLoc).toFunctor.map ((γ c g).hom ≫ _) = _
            erw [CategoryTheory.Functor.map_comp]
            congr 1
            change (G.map k.toLoc).toFunctor.map (_ ≫ _) = _
            erw [CategoryTheory.Functor.map_comp]
            congr 1
            exact (G.map k.toLoc).toFunctor.map_comp _ _
          have hbwd_lhs : (bwdObj c' z').iso.hom =
              (γ c' g').hom ≫
              (a.app ⟨c'⟩).toFunctor.map (discIso (by
                change g' ≫ v = R.toSource.app c' x'
                have h1 := congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T => φ.app c' xi') (equalizer.condition R.toSource R.toBase)
                have h2 := congrArg (fun φ : pullback R.isomToBase (yoneda.map v) ⟶ yoneda.obj T => φ.app c' z')
                  (pullback.condition (f := R.isomToBase) (g := yoneda.map v))
                exact (h1.trans h2).symm)).hom ≫
              rx'.iso.hom ≫
              (b.app ⟨c'⟩).toFunctor.map (discIso (by
                change R.toBase.app c' x' = g' ≫ v
                exact congrArg (fun φ : pullback R.isomToBase (yoneda.map v) ⟶ yoneda.obj T => φ.app c' z')
                  (pullback.condition (f := R.isomToBase) (g := yoneda.map v)))).hom :=
            rfl
          erw [hbwd_lhs, hmap_bwd]
          have hreassoc_full : ∀ {A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ : G.obj ⟨c'⟩}
              (x₁ : A₁ ⟶ A₂) (x₂ : A₂ ⟶ A₃) (x₃ : A₃ ⟶ A₄) (x₄ : A₄ ⟶ A₅)
              (x₅ : A₅ ⟶ A₆) (x₆ : A₆ ⟶ A₇) (x₇ : A₇ ⟶ A₈) (x₈ : A₈ ⟶ A₉),
              (x₁ ≫ (x₂ ≫ x₃ ≫ x₄ ≫ x₅) ≫ x₆ ≫ x₇) ≫ x₈ =
                (x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅ ≫ x₆) ≫ (x₇ ≫ x₈) := by
            intros; simp only [Category.assoc]
          erw [hreassoc_full, hfull]
          change (p.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c')
              (M := mk (k.unop ≫ (g ≫ a'))) (N := mk (g' ≫ a')) hga').hom ≫
            (γ c' g').hom ≫
            (a.app ⟨c'⟩).toFunctor.map (_ : mk (g' ≫ v) ⟶ rx'.fst) ≫
            rx'.iso.hom ≫
            (b.app ⟨c'⟩).toFunctor.map (_ : rx'.snd ⟶ mk (g' ≫ v)) =
            ((p.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c')
              (M := mk (k.unop ≫ (g ≫ a'))) (N := mk ((k.unop ≫ g) ≫ a'))
              (by change k.unop ≫ (g ≫ a') = (k.unop ≫ g) ≫ a'; rw [Category.assoc])).hom ≫
            (γ c' (k.unop ≫ g)).hom ≫
            (a.app ⟨c'⟩).toFunctor.map (_ : mk ((k.unop ≫ g) ≫ v) ⟶ rx'.fst) ≫
            rx'.iso.hom ≫
            (b.app ⟨c'⟩).toFunctor.map (_ : rx'.snd ⟶ mk (k.unop ≫ (g ≫ v)))) ≫
            ((b.app ⟨c'⟩).toFunctor.map ((st_v.naturality k.toLoc).inv.toNatTrans.app (mk g)) ≫
            (b₁.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T₁) (b := c')
              (M := mk (k.unop ≫ g)) (N := mk g') hg').hom)
          have hγ_eq : ∀ {g₁ g₂ : c'.unop ⟶ T₁} (h : g₁ = g₂),
              (p.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c')
                (M := mk (g₁ ≫ a')) (N := mk (g₂ ≫ a')) (by rw [h])).hom ≫ (γ c' g₂).hom =
                (γ c' g₁).hom ≫ (a.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
                  (M := mk (g₁ ≫ v)) (N := mk (g₂ ≫ v)) (by rw [h])).hom := by
            rintro g₁ g₂ rfl
            have ht1 : (discIso (P := yoneda.obj T) (b := c') (M := mk (g₁ ≫ v)) (N := mk (g₁ ≫ v)) rfl).hom = 𝟙 _ := sub_disc _ _
            have hu1 : (discIso (P := yoneda.obj U) (b := c') (M := mk (g₁ ≫ a')) (N := mk (g₁ ≫ a')) rfl).hom = 𝟙 _ := sub_disc _ _
            erw [ht1, hu1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]
          have htr := hγ_eq hg'
          simp only [Category.assoc]
          rw [← Category.assoc ((p.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c')
            (M := mk (k.unop ≫ (g ≫ a'))) (N := mk (g' ≫ a')) hga').hom)]
          have hre : (p.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c')
                (M := mk (k.unop ≫ (g ≫ a'))) (N := mk (g' ≫ a')) hga').hom ≫ (γ c' g').hom =
              (p.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c')
                (M := mk (k.unop ≫ (g ≫ a'))) (N := mk ((k.unop ≫ g) ≫ a'))
                (by change k.unop ≫ (g ≫ a') = (k.unop ≫ g) ≫ a'; rw [Category.assoc])).hom ≫
                (γ c' (k.unop ≫ g)).hom ≫
                (a.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
                  (M := mk ((k.unop ≫ g) ≫ v)) (N := mk (g' ≫ v)) (by rw [hg'])).hom := by
            rw [← htr]
            exact (congrArg (· ≫ (γ c' g').hom)
              (((p.app ⟨c'⟩).toFunctor.map_comp _ _).symm.trans
                (congrArg (p.app ⟨c'⟩).toFunctor.map (sub_disc _ _))).symm).trans (Category.assoc _ _ _)
          rw [hre]
          simp only [Category.assoc]
          refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
          rw [← Category.assoc ((a.app ⟨c'⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c')
            (M := mk ((k.unop ≫ g) ≫ v)) (N := mk (g' ≫ v)) (by rw [hg'])).hom)]
          refine congrArg₂ (· ≫ ·) ?_ (congrArg (rx'.iso.hom ≫ ·) ?_)
          · exact ((a.app ⟨c'⟩).toFunctor.map_comp _ _).symm.trans
              (congrArg (a.app ⟨c'⟩).toFunctor.map (sub_disc _ _))
          · change (b.app ⟨c'⟩).toFunctor.map _ =
              (b.app ⟨c'⟩).toFunctor.map _ ≫ (b.app ⟨c'⟩).toFunctor.map _ ≫
                (b.app ⟨c'⟩).toFunctor.map ((st_v.app ⟨c'⟩).toFunctor.map
                  (discIso (P := yoneda.obj T₁) (b := c') (M := mk (k.unop ≫ g)) (N := mk g') hg').hom)
            exact ((congrArg (_ ≫ ·) ((b.app ⟨c'⟩).toFunctor.map_comp _ _).symm).trans
              (((b.app ⟨c'⟩).toFunctor.map_comp _ _).symm.trans
                (congrArg (b.app ⟨c'⟩).toFunctor.map (sub_disc _ _)))).symm
        exact ((hom_eq R_b.space ((R_b.equiv c').preimage
          (i₁ ≪≫ i₂ ≪≫ iso_mid ≪≫ i₅).hom)).symm.trans (pt_map R_b.space k.unop _)) }

/-- Over a lift `π_a : h_{T₁} ⟶ R_a` of `a : h_T ⟶ X` along `p : h_U ⟶ X`, the base change of
`Isom_T(a, b)` along `v : T₁ ⟶ T` is isomorphic over `h_{T₁}` to the equalizer of the two maps
`R_b ⟶ h_U`. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.dm_etale_atlas_criterion.isom_etale_lift_iso"]
theorem isom_etale_lift_iso {X : StackInGroupoids.{u}} {U T T₁ : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (a b : StackInGroupoids.Hom (schemeStack T) X)
    (R : SpaceRep a b) (R_a : SpaceRep p a) (π_a : yoneda.obj T₁ ⟶ R_a.space)
    (v : T₁ ⟶ T) (a' : T₁ ⟶ U)
    (hv : yoneda.map v = π_a ≫ R_a.toBase)
    (ha' : yoneda.map a' = π_a ≫ R_a.toSource)
    (R_b : SpaceRep p
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map v) :
        (schemeStack T₁).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫ b : (schemeStack T₁).toSchPseudofunctor ⟶ _)) :
    ∃ e : equalizer R_b.toSource (R_b.toBase ≫ yoneda.map a') ≅
        pullback R.isomToBase (yoneda.map v),
      e.hom ≫ pullback.snd R.isomToBase (yoneda.map v) =
        equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a') ≫ R_b.toBase := by
  classical
  let mk : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, P.obj b → (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
  have sub_disc : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ} {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (k₁ k₂ : M ⟶ N), k₁ = k₂ := fun k₁ k₂ => Subsingleton.elim _ _
  let discIso : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ} {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (_ : pt P M = pt P N), M ≅ N := fun {P b M N} h => ⟨homOfEq P (T := b.unop) h, homOfEq P (T := b.unop) h.symm, sub_disc _ _, sub_disc _ _⟩
  let st_v : (schemeStack T₁).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map v)
  let b₁ : StackInGroupoids.Hom (schemeStack T₁) X := st_v ≫ b
  let E_sh : SchemePresheaf.{u} := equalizer R_b.toSource (R_b.toBase ≫ yoneda.map a')
  have _ : ∀ c, (R.equiv c).IsEquivalence := R.isEquivalence
  have _ : ∀ c, (R_b.equiv c).IsEquivalence := R_b.isEquivalence
  let E_R (c : Scheme.{u}ᵒᵖ) := (letI := R.isEquivalence c; (R.equiv c).asEquivalence)
  let E_Rb (c : Scheme.{u}ᵒᵖ) := (letI := R_b.isEquivalence c; (R_b.equiv c).asEquivalence)
  let γ := isomLiftGamma p a R_a π_a v a' hv ha'
  let fwdObj := isomLiftFwdObj p a b R_a π_a v a' hv ha' R_b
  let fwd₁_raw := isomLiftFwdRaw p a b R R_a π_a v a' hv ha' R_b
  have hfwd₁_eq : fwd₁_raw ≫ R.toSource = fwd₁_raw ≫ R.toBase := by
    ext c z
    have h1 := hom_eq (yoneda.obj T) ((E_R c).counitIso.app (fwdObj c z)).hom.fst
    have h2 := hom_eq (yoneda.obj T) ((E_R c).counitIso.app (fwdObj c z)).hom.snd
    exact h1.trans h2.symm
  let fwd₁ : E_sh ⟶ R.isomSpace := equalizer.lift fwd₁_raw hfwd₁_eq
  let fwd₂ : E_sh ⟶ yoneda.obj T₁ := equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a') ≫ R_b.toBase
  have hfwd_comm : fwd₁ ≫ R.isomToBase = fwd₂ ≫ yoneda.map v := by
    ext c z
    have h1 : (equalizer.ι R.toSource R.toBase).app c (fwd₁.app c z) = fwd₁_raw.app c z :=
      congrArg (fun φ : E_sh ⟶ R.space => φ.app c z) (equalizer.lift_ι fwd₁_raw hfwd₁_eq)
    change R.toBase.app c ((equalizer.ι R.toSource R.toBase).app c (fwd₁.app c z)) = fwd₂.app c z ≫ v
    rw [h1]
    exact hom_eq (yoneda.obj T) ((E_R c).counitIso.app (fwdObj c z)).hom.snd
  let fwd : E_sh ⟶ pullback R.isomToBase (yoneda.map v) := pullback.lift fwd₁ fwd₂ hfwd_comm
  let bwdObj := isomLiftBwdObj p a b R R_a π_a v a' hv ha'
  let bwd_raw := isomLiftBwdRaw p a b R R_a π_a v a' hv ha' R_b
  have hbwd_eq : bwd_raw ≫ R_b.toSource = bwd_raw ≫ (R_b.toBase ≫ yoneda.map a') := by
    ext c z
    have h1 : R_b.toSource.app c (bwd_raw.app c z) =
        (pullback.snd R.isomToBase (yoneda.map v)).app c z ≫ a' :=
      hom_eq (yoneda.obj U) ((E_Rb c).counitIso.app (bwdObj c z)).hom.fst
    have h2 : R_b.toBase.app c (bwd_raw.app c z) =
        (pullback.snd R.isomToBase (yoneda.map v)).app c z :=
      hom_eq (yoneda.obj T₁) ((E_Rb c).counitIso.app (bwdObj c z)).hom.snd
    change R_b.toSource.app c (bwd_raw.app c z) = R_b.toBase.app c (bwd_raw.app c z) ≫ a'
    rw [h1, h2]
  let bwd : pullback R.isomToBase (yoneda.map v) ⟶ E_sh := equalizer.lift bwd_raw hbwd_eq
  have hfwd_bwd : fwd ≫ bwd = 𝟙 E_sh := by
    apply equalizer.hom_ext
    rw [Category.id_comp, Category.assoc, equalizer.lift_ι]
    ext c z
    let y := (equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c z
    let g := R_b.toBase.app c y
    have heq : R_b.toSource.app c y = g ≫ a' :=
      congrArg (fun φ : E_sh ⟶ yoneda.obj U => φ.app c z)
        (equalizer.condition R_b.toSource (R_b.toBase ≫ yoneda.map a'))
    have hf1 : (pullback.fst R.isomToBase (yoneda.map v)).app c (fwd.app c z) = fwd₁.app c z :=
      congrArg (fun φ : E_sh ⟶ R.isomSpace => φ.app c z) (pullback.lift_fst fwd₁ fwd₂ hfwd_comm)
    have hf2 : (pullback.snd R.isomToBase (yoneda.map v)).app c (fwd.app c z) = g :=
      congrArg (fun φ : E_sh ⟶ yoneda.obj T₁ => φ.app c z) (pullback.lift_snd fwd₁ fwd₂ hfwd_comm)
    have hf1' : (equalizer.ι R.toSource R.toBase).app c (fwd₁.app c z) = fwd₁_raw.app c z :=
      congrArg (fun φ : E_sh ⟶ R.space => φ.app c z) (equalizer.lift_ι fwd₁_raw hfwd₁_eq)
    let x := (equalizer.ι R.toSource R.toBase).app c ((pullback.fst R.isomToBase (yoneda.map v)).app c (fwd.app c z))
    have hx_eq : x = fwd₁_raw.app c z := by dsimp [x]; rw [hf1, hf1']
    have iso_bwd : bwdObj c (fwd.app c z) ≅ (R_b.equiv c).obj (mk y) := by
      refine CategoricalPullback.mkIso
        (discIso (by change (pullback.snd R.isomToBase (yoneda.map v)).app c (fwd.app c z) ≫ a' = R_b.toSource.app c y; rw [hf2, heq]))
        (discIso (by change (pullback.snd R.isomToBase (yoneda.map v)).app c (fwd.app c z) = g; exact hf2)) ?_
      have hcr := (E_R c).counitIso.app (fwdObj c z)
      have hrx : (R.equiv c).obj (mk x) ≅ fwdObj c z :=
        (R.equiv c).mapIso (discIso hx_eq) ≪≫ hcr
      have hγ_eq : ∀ {g₁ g₂ : c.unop ⟶ T₁} (h : g₁ = g₂),
          (γ c g₁).hom ≫ (a.app ⟨c⟩).toFunctor.map (discIso (by rw [h])).hom =
            (p.app ⟨c⟩).toFunctor.map (discIso (by rw [h])).hom ≫ (γ c g₂).hom := by
        rintro g₁ g₂ rfl
        have ht1 : (discIso (P := yoneda.obj T) (b := c) (M := mk (g₁ ≫ v)) (N := mk (g₁ ≫ v)) rfl).hom = 𝟙 _ := sub_disc _ _
        have hu1 : (discIso (P := yoneda.obj U) (b := c) (M := mk (g₁ ≫ a')) (N := mk (g₁ ≫ a')) rfl).hom = 𝟙 _ := sub_disc _ _
        erw [ht1, hu1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
      dsimp [bwdObj, fwdObj, isomLiftBwdObj, isomLiftFwdObj, SpaceRep.objOf, Pseudofunctor.ofPresheaf.objEquiv, Equiv.coe_fn_symm_mk]
      simp only [Category.assoc]
      -- Transport `γ` along `hf2` and cancel `γ ≪≫ γ.symm`
      have h1 : (γ c ((pullback.snd R.isomToBase (yoneda.map v)).app c (fwd.app c z))).hom ≫
          (a.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c)
            (M := mk ((pullback.snd R.isomToBase (yoneda.map v)).app c (fwd.app c z) ≫ v))
            (N := ((R.equiv c).obj (mk x)).fst) (by
              change (pullback.snd R.isomToBase (yoneda.map v)).app c (fwd.app c z) ≫ v = R.toSource.app c x
              exact (congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T => φ.app c _) (equalizer.condition R.toSource R.toBase) |>.trans
                (congrArg (fun φ : pullback R.isomToBase (yoneda.map v) ⟶ yoneda.obj T => φ.app c (fwd.app c z))
                  (pullback.condition (f := R.isomToBase) (g := yoneda.map v)))).symm)).hom =
          (p.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c)
            (M := mk ((pullback.snd R.isomToBase (yoneda.map v)).app c (fwd.app c z) ≫ a'))
            (N := mk (g ≫ a')) (by rw [hf2])).hom ≫
          (γ c g).hom ≫ (a.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c)
            (M := mk (g ≫ v)) (N := ((R.equiv c).obj (mk x)).fst) (by
              change g ≫ v = R.toSource.app c x
              rw [← hf2]
              exact (congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T => φ.app c _) (equalizer.condition R.toSource R.toBase) |>.trans
                (congrArg (fun φ : pullback R.isomToBase (yoneda.map v) ⟶ yoneda.obj T => φ.app c (fwd.app c z))
                  (pullback.condition (f := R.isomToBase) (g := yoneda.map v)))).symm)).hom := by
        calc _ = (γ c ((pullback.snd R.isomToBase (yoneda.map v)).app c (fwd.app c z))).hom ≫
              ((a.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c)
                (M := mk ((pullback.snd R.isomToBase (yoneda.map v)).app c (fwd.app c z) ≫ v))
                (N := mk (g ≫ v)) (by rw [hf2])).hom ≫
              (a.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c)
                (M := mk (g ≫ v)) (N := ((R.equiv c).obj (mk x)).fst) _).hom) := by
              congr 1
              exact (((a.app ⟨c⟩).toFunctor.map_comp _ _).symm.trans
                (congrArg (a.app ⟨c⟩).toFunctor.map (sub_disc _ _))).symm
          _ = ((γ c ((pullback.snd R.isomToBase (yoneda.map v)).app c (fwd.app c z))).hom ≫
              (a.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c)
                (M := mk ((pullback.snd R.isomToBase (yoneda.map v)).app c (fwd.app c z) ≫ v))
                (N := mk (g ≫ v)) (by rw [hf2])).hom) ≫ _ := (Category.assoc _ _ _).symm
          _ = ((p.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c)
                (M := mk ((pullback.snd R.isomToBase (yoneda.map v)).app c (fwd.app c z) ≫ a'))
                (N := mk (g ≫ a')) (by rw [hf2])).hom ≫ (γ c g).hom) ≫ _ :=
              congrArg (· ≫ _) (hγ_eq hf2)
          _ = _ := Category.assoc _ _ _
      erw [← Category.assoc ((γ c _).hom), h1, Category.assoc, Category.assoc]
      have h2 : (a.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c)
            (M := mk (g ≫ v)) (N := ((R.equiv c).obj (mk x)).fst) (by
              change g ≫ v = R.toSource.app c x
              rw [← hf2]
              exact (congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T => φ.app c _) (equalizer.condition R.toSource R.toBase) |>.trans
                (congrArg (fun φ : pullback R.isomToBase (yoneda.map v) ⟶ yoneda.obj T => φ.app c (fwd.app c z))
                  (pullback.condition (f := R.isomToBase) (g := yoneda.map v)))).symm)).hom ≫
          ((R.equiv c).obj (mk x)).iso.hom =
          (fwdObj c z).iso.hom ≫ (b.app ⟨c⟩).toFunctor.map hrx.inv.snd :=
        (congrArg (· ≫ ((R.equiv c).obj (mk x)).iso.hom)
          (congrArg (a.app ⟨c⟩).toFunctor.map (sub_disc _ _))).trans hrx.inv.w
      dsimp only [Iso.trans]
      simp only [Category.assoc]
      erw [← Category.assoc _ ((R.equiv c).obj (mk x)).iso.hom, h2]
      dsimp [fwdObj, isomLiftFwdObj, Iso.trans, Iso.symm, γ, g, y, Functor.mapIso, SpaceRep.objOf, Pseudofunctor.ofPresheaf.objEquiv, Equiv.coe_fn_symm_mk]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      repeat erw [Category.assoc]
      erw [← CategoryTheory.Functor.map_comp_assoc,
        ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp]
      have hright_id : ∀ (f : ((R_b.equiv c).obj (mk y)).snd ⟶ ((R_b.equiv c).obj (mk y)).snd),
          ((st_v ≫ b).app ⟨c⟩).toFunctor.map f = 𝟙 _ := fun f => by
        rw [show f = 𝟙 _ from sub_disc _ _, CategoryTheory.Functor.map_id]
      have hright_id' : ∀ (f : (st_v.app ⟨c⟩).toFunctor.obj ((R_b.equiv c).obj (mk y)).snd ⟶
            (st_v.app ⟨c⟩).toFunctor.obj ((R_b.equiv c).obj (mk y)).snd),
          (b.app ⟨c⟩).toFunctor.map f = 𝟙 _ := fun f => by
        rw [show f = 𝟙 _ from sub_disc _ _, CategoryTheory.Functor.map_id]
      erw [hright_id', Category.comp_id]
      congr 1
      exact congrArg (p.app ⟨c⟩).toFunctor.map (sub_disc _ _)
    have hcomp := (E_Rb c).counitIso.app (bwdObj c (fwd.app c z)) ≪≫ iso_bwd
    exact hom_eq R_b.space ((R_b.equiv c).preimage hcomp.hom)
  have hbwd_fwd : bwd ≫ fwd = 𝟙 (pullback R.isomToBase (yoneda.map v)) := by
    apply pullback.hom_ext
    · apply equalizer.hom_ext
      dsimp only [fwd]
      rw [Category.id_comp, Category.assoc bwd, pullback.lift_fst]
      dsimp only [fwd₁]
      erw [Category.assoc, equalizer.lift_ι]
      ext c z
      let xi := (pullback.fst R.isomToBase (yoneda.map v)).app c z
      let x := (equalizer.ι R.toSource R.toBase).app c xi
      let g := (pullback.snd R.isomToBase (yoneda.map v)).app c z
      have hb1 : (equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z) = bwd_raw.app c z :=
        congrArg (fun φ : pullback R.isomToBase (yoneda.map v) ⟶ R_b.space => φ.app c z) (equalizer.lift_ι bwd_raw hbwd_eq)
      have hgb : R_b.toBase.app c (bwd_raw.app c z) = g :=
        hom_eq (yoneda.obj T₁) ((E_Rb c).counitIso.app (bwdObj c z)).hom.snd
      have hgb' : R_b.toBase.app c ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)) = g := by
        rw [hb1]; exact hgb
      have iso_fwd : fwdObj c (bwd.app c z) ≅ (R.equiv c).obj (mk x) := by
        have heq_x : R.toSource.app c x = R.toBase.app c x :=
          congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T => φ.app c xi) (equalizer.condition R.toSource R.toBase)
        have heq_gv : R.toBase.app c x = g ≫ v :=
          congrArg (fun φ : pullback R.isomToBase (yoneda.map v) ⟶ yoneda.obj T => φ.app c z)
            (pullback.condition (f := R.isomToBase) (g := yoneda.map v))
        refine CategoricalPullback.mkIso
          (discIso (by change R_b.toBase.app c _ ≫ v = R.toSource.app c x; rw [hgb', heq_x, heq_gv]))
          (discIso (by change R_b.toBase.app c _ ≫ v = R.toBase.app c x; rw [hgb', heq_gv])) ?_
        have hcrb : (R_b.equiv c).obj (mk ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z))) ≅
            bwdObj c z :=
          (R_b.equiv c).mapIso (discIso hb1) ≪≫ (E_Rb c).counitIso.app (bwdObj c z)
        have hw_rb := hcrb.hom.w
        have hγ_eq : ∀ {g₁ g₂ : c.unop ⟶ T₁} (h : g₁ = g₂),
            (γ c g₁).inv ≫ (p.app ⟨c⟩).toFunctor.map (discIso (by rw [h])).hom =
              (a.app ⟨c⟩).toFunctor.map (discIso (by rw [h])).hom ≫ (γ c g₂).inv := by
          rintro g₁ g₂ rfl
          have ht1 : (discIso (P := yoneda.obj T) (b := c) (M := mk (g₁ ≫ v)) (N := mk (g₁ ≫ v)) rfl).hom = 𝟙 _ := sub_disc _ _
          have hu1 : (discIso (P := yoneda.obj U) (b := c) (M := mk (g₁ ≫ a')) (N := mk (g₁ ≫ a')) rfl).hom = 𝟙 _ := sub_disc _ _
          erw [ht1, hu1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]
        dsimp only [fwdObj, isomLiftFwdObj, Iso.trans, SpaceRep.objOf, Pseudofunctor.ofPresheaf.objEquiv, Equiv.coe_fn_symm_mk]
        have h2 : (p.app ⟨c⟩).toFunctor.map
            (discIso (P := yoneda.obj U) (b := c) (M := mk (g ≫ a'))
              (N := ((R_b.equiv c).obj (mk ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)))).fst)
              (hom_eq (yoneda.obj U) hcrb.inv.fst)).hom ≫
            ((R_b.equiv c).obj (mk ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)))).iso.hom =
            (bwdObj c z).iso.hom ≫ (b₁.app ⟨c⟩).toFunctor.map hcrb.inv.snd := by
          have hids : hcrb.hom.snd ≫ hcrb.inv.snd = 𝟙 _ := sub_disc _ _
          have hc1 : (p.app ⟨c⟩).toFunctor.map hcrb.hom.fst ≫ (bwdObj c z).iso.hom ≫ (b₁.app ⟨c⟩).toFunctor.map hcrb.inv.snd =
              ((R_b.equiv c).obj (mk ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)))).iso.hom :=
            (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ (b₁.app ⟨c⟩).toFunctor.map hcrb.inv.snd) hw_rb).trans <|
            (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) (((b₁.app ⟨c⟩).toFunctor.map_comp _ _).symm.trans <|
              (congrArg (b₁.app ⟨c⟩).toFunctor.map hids).trans ((b₁.app ⟨c⟩).toFunctor.map_id _))).trans <|
            Category.comp_id _
          have hidf : hcrb.inv.fst ≫ hcrb.hom.fst = 𝟙 _ := sub_disc _ _
          have hc2 : (p.app ⟨c⟩).toFunctor.map hcrb.inv.fst ≫
              ((R_b.equiv c).obj (mk ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)))).iso.hom =
              (bwdObj c z).iso.hom ≫ (b₁.app ⟨c⟩).toFunctor.map hcrb.inv.snd := by
            have hc' := congrArg ((p.app ⟨c⟩).toFunctor.map hcrb.inv.fst ≫ ·) hc1
            erw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hidf,
              CategoryTheory.Functor.map_id, Category.id_comp] at hc'
            exact hc'.symm
          have hfst_eq : (p.app ⟨c⟩).toFunctor.map
              (discIso (P := yoneda.obj U) (b := c) (M := mk (g ≫ a'))
                (N := ((R_b.equiv c).obj (mk ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)))).fst)
                (hom_eq (yoneda.obj U) hcrb.inv.fst)).hom =
              (p.app ⟨c⟩).toFunctor.map hcrb.inv.fst :=
            congrArg (p.app ⟨c⟩).toFunctor.map (sub_disc _ _)
          exact (congrArg (· ≫ _) hfst_eq).trans hc2
        have h1 : (γ c (R_b.toBase.app c ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)))).inv ≫
            (p.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c)
              (M := mk (R_b.toBase.app c ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)) ≫ a'))
              (N := ((R_b.equiv c).obj (mk ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)))).fst)
              (by
                change R_b.toBase.app c _ ≫ a' = R_b.toSource.app c _
                exact (congrArg (fun φ : E_sh ⟶ yoneda.obj U => φ.app c (bwd.app c z))
                  (equalizer.condition R_b.toSource (R_b.toBase ≫ yoneda.map a'))).symm)).hom =
            (a.app ⟨c⟩).toFunctor.map (discIso (by rw [hgb'])).hom ≫
            (γ c g).inv ≫ (p.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c)
              (M := mk (g ≫ a'))
              (N := ((R_b.equiv c).obj (mk ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)))).fst)
              (hom_eq (yoneda.obj U) hcrb.inv.fst)).hom := by
          calc (γ c _).inv ≫ (p.app ⟨c⟩).toFunctor.map _
              = (γ c _).inv ≫ ((p.app ⟨c⟩).toFunctor.map (discIso (by rw [hgb'])).hom ≫
                  (p.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c)
                    (M := mk (g ≫ a'))
                    (N := ((R_b.equiv c).obj (mk ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)))).fst)
                    (hom_eq (yoneda.obj U) hcrb.inv.fst)).hom) := by
                  erw [← CategoryTheory.Functor.map_comp]
                  exact congrArg (_ ≫ ·) (congrArg (p.app ⟨c⟩).toFunctor.map (sub_disc _ _))
            _ = ((γ c _).inv ≫ (p.app ⟨c⟩).toFunctor.map (discIso (by rw [hgb'])).hom) ≫ _ :=
                  (Category.assoc _ _ _).symm
            _ = ((a.app ⟨c⟩).toFunctor.map (discIso (by rw [hgb'])).hom ≫ (γ c g).inv) ≫ _ :=
                  congrArg (· ≫ _) (hγ_eq hgb')
            _ = _ := Category.assoc _ _ _
        have h2' : ∀ {Z : X.toSchPseudofunctor.obj ⟨c⟩}
            (tail : (b₁.app ⟨c⟩).toFunctor.obj ((R_b.equiv c).obj (mk ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)))).snd ⟶ Z),
            (p.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj U) (b := c) (M := mk (g ≫ a'))
              (N := ((R_b.equiv c).obj (mk ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)))).fst)
              (hom_eq (yoneda.obj U) hcrb.inv.fst)).hom ≫
            ((R_b.equiv c).obj (mk ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)))).iso.hom ≫ tail =
            (bwdObj c z).iso.hom ≫ (b₁.app ⟨c⟩).toFunctor.map hcrb.inv.snd ≫ tail :=
          fun tail => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ tail) h2).trans (Category.assoc _ _ _))
        have hcancel : ∀ {Z : X.toSchPseudofunctor.obj ⟨c⟩}
            (tail : (b₁.app ⟨c⟩).toFunctor.obj (bwdObj c z).snd ⟶ Z),
            (γ c g).inv ≫ (bwdObj c z).iso.hom ≫ tail =
            (a.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c)
              (M := mk (g ≫ v)) (N := ((R.equiv c).obj (mk x)).fst) (heq_x.trans heq_gv).symm).hom ≫
            ((R.equiv c).obj (mk x)).iso.hom ≫
            (b.app ⟨c⟩).toFunctor.map (discIso (P := yoneda.obj T) (b := c)
              (M := ((R.equiv c).obj (mk x)).snd) (N := mk (g ≫ v)) heq_gv).hom ≫ tail := by
          intro Z tail
          dsimp only [bwdObj, isomLiftBwdObj, Iso.trans]
          exact (congrArg ((γ c g).inv ≫ ·)
            ((Category.assoc _ _ _).trans <|
              congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans <|
                congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans <|
            ((Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ _) (γ c g).inv_hom_id).trans (Category.id_comp _))
        rw [Category.assoc, Category.assoc, Category.assoc,
          ← Category.assoc ((isomLiftGamma _ _ _ _ _ _ _ _ _ _).symm.hom)]
        erw [h1]
        rw [Category.assoc, Category.assoc]
        erw [h2']
        erw [hcancel]
        have hb1_map : (b₁.app ⟨c⟩).toFunctor.map hcrb.inv.snd =
            (b.app ⟨c⟩).toFunctor.map ((st_v.app ⟨c⟩).toFunctor.map hcrb.inv.snd) := rfl
        rw [hb1_map]
        erw [← CategoryTheory.Functor.map_comp_assoc,
          ← CategoryTheory.Functor.map_comp,
          ← CategoryTheory.Functor.map_comp,
          ← CategoryTheory.Functor.map_comp]
        have hb_id : (b.app ⟨c⟩).toFunctor.map
            ((discIso (P := yoneda.obj T) (b := c) (M := ((R.equiv c).obj (mk x)).snd)
              (N := mk (g ≫ v)) heq_gv).hom ≫
              (st_v.app ⟨c⟩).toFunctor.map hcrb.inv.snd ≫
              (discIso (P := yoneda.obj T) (b := c)
                (M := mk (R_b.toBase.app c ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)) ≫ v))
                (N := mk (R_b.toBase.app c ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)) ≫ v)) rfl).hom ≫
              (discIso (P := yoneda.obj T) (b := c)
                (M := mk (R_b.toBase.app c ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)) ≫ v))
                (N := ((R.equiv c).obj (mk x)).snd)
                (by change R_b.toBase.app c _ ≫ v = R.toBase.app c x; rw [hgb', heq_gv])).hom) = 𝟙 _ :=
          (congrArg (b.app ⟨c⟩).toFunctor.map (sub_disc _ (𝟙 _))).trans ((b.app ⟨c⟩).toFunctor.map_id _)
        erw [hb_id, Category.comp_id]
        exact congrArg (· ≫ _) (congrArg (a.app ⟨c⟩).toFunctor.map (sub_disc _ _))
      have hcomp := (E_R c).counitIso.app (fwdObj c (bwd.app c z)) ≪≫ iso_fwd
      exact hom_eq R.space ((R.equiv c).preimage hcomp.hom)
    · rw [Category.id_comp, Category.assoc, pullback.lift_snd]
      ext c z
      have hb1 : (equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z) = bwd_raw.app c z :=
        congrArg (fun φ : pullback R.isomToBase (yoneda.map v) ⟶ R_b.space => φ.app c z) (equalizer.lift_ι bwd_raw hbwd_eq)
      change R_b.toBase.app c ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c (bwd.app c z)) =
        (pullback.snd R.isomToBase (yoneda.map v)).app c z
      rw [hb1]
      exact hom_eq (yoneda.obj T₁) ((E_Rb c).counitIso.app (bwdObj c z)).hom.snd
  let iso_E : E_sh ≅ pullback R.isomToBase (yoneda.map v) := ⟨fwd, bwd, hfwd_bwd, hbwd_fwd⟩
  exact ⟨iso_E, pullback.lift_snd fwd₁ fwd₂ hfwd_comm⟩
/-- Backwards direction of `dm_etale_atlas_criterion`: a Deligne–Mumford stack has an unramified
(and locally of finite type) diagonal, witnessed by the étale presentation of `Isom_T(a, b)`
obtained from an étale atlas after base change and passage to the scheme equalizer (Stacks Project,
Tag 06N3). -/
@[blueprint "def.stack_layer.users.dm_realization.v1.dm_etale_atlas_criterion.unramified_diagonal_of_dm"]
theorem unramified_diagonal_of_dm (X : StackInGroupoids.{u})
    (hDM : dmFiniteTypeProperStacks.IsDeligneMumfordStack X) :
    ∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) X) (R : SpaceRep a b),
      ∃ π : EtalePresentation R.isomSpace,
        FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
          LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase)) := by
  intro T a b R
  classical
  obtain ⟨U, p, hp_et, hp_surj⟩ := hDM.exists_etale_atlas
  obtain ⟨R_a, π_a, hv_et⟩ := hp_et.2.2 T a
  obtain ⟨R_a', π_a', hv'_surj⟩ := hp_surj.2.2 T a
  let T₁ := π_a.U
  let v : T₁ ⟶ T := yoneda.preimage (π_a.a ≫ R_a.toBase)
  let a' : T₁ ⟶ U := yoneda.preimage (π_a.a ≫ R_a.toSource)
  have hv_et' : Etale v := hv_et
  have hv_surj : Surjective v := by
    obtain ⟨e_a, he_a⟩ := space_representation_iso_over_base R_a R_a'
    let π_a'' : EtalePresentation R_a.space :=
      ⟨π_a'.U, π_a'.a ≫ e_a.inv, π_a'.isEtaleAtlas.comp_iso e_a.symm⟩
    have hpre : yoneda.preimage (π_a''.a ≫ R_a.toBase) = yoneda.preimage (π_a'.a ≫ R_a'.toBase) := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, yoneda.map_preimage, Category.assoc]
      have : e_a.inv ≫ R_a.toBase = R_a'.toBase := by
        rw [← he_a, Iso.inv_hom_id_assoc]
      rw [this]
    have hsome : HoldsViaSome @Surjective R_a.toBase := ⟨π_a'', by rw [hpre]; exact hv'_surj⟩
    exact (holdsViaSome_iff_holdsViaEvery (P := @Surjective) (Or.inr (Or.inl rfl))
      R_a.isAlgebraicSpace R_a.toBase).mp hsome π_a
  let st_v : (schemeStack T₁).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map v)
  let b₁ : StackInGroupoids.Hom (schemeStack T₁) X := st_v ≫ b
  obtain ⟨R_b, π_b, hq_et⟩ := hp_et.2.2 T₁ b₁
  let q : π_b.U ⟶ T₁ := yoneda.preimage (π_b.a ≫ R_b.toBase)
  let u : π_b.U ⟶ U := yoneda.preimage (π_b.a ≫ R_b.toSource)
  let E_sh : SchemePresheaf.{u} := equalizer R_b.toSource (R_b.toBase ≫ yoneda.map a')
  obtain ⟨iso_E, hiso_E⟩ := isom_etale_lift_iso p a b R R_a π_a.a v a'
    (yoneda.map_preimage (π_a.a ≫ R_a.toBase))
    (yoneda.map_preimage (π_a.a ≫ R_a.toSource)) R_b
  -- Scheme equalizer `E = equalizer u (q ≫ a')` gives an étale presentation of `R.isomSpace`
  let E : Scheme.{u} := equalizer u (q ≫ a')
  let ι : E ⟶ π_b.U := equalizer.ι u (q ≫ a')
  have he_E_cond : (yoneda.map ι ≫ π_b.a) ≫ R_b.toSource =
      (yoneda.map ι ≫ π_b.a) ≫ (R_b.toBase ≫ yoneda.map a') := by
    rw [Category.assoc, Category.assoc, ← yoneda.map_preimage (π_b.a ≫ R_b.toSource),
      ← Category.assoc π_b.a, ← yoneda.map_preimage (π_b.a ≫ R_b.toBase),
      ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg yoneda.map (equalizer.condition u (q ≫ a'))
  let e_E : yoneda.obj E ⟶ E_sh := equalizer.lift (yoneda.map ι ≫ π_b.a) he_E_cond
  have hpb_E : IsPullback (yoneda.map ι) e_E π_b.a
      (equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')) := by
    apply IsPullback.of_forall_isPullback_app
    intro c
    rw [Types.isPullback_iff]
    refine ⟨congr_app (equalizer.lift_ι (yoneda.map ι ≫ π_b.a) he_E_cond).symm c, ?_, ?_⟩
    · rintro f₁ f₂ ⟨h₁, _⟩
      change f₁ ≫ ι = f₂ ≫ ι at h₁
      exact (cancel_mono ι).mp h₁
    · intro w z hwz
      have hcond_z : R_b.toSource.app c ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c z) =
          R_b.toBase.app c ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c z) ≫ a' :=
        congrArg (fun φ : E_sh ⟶ yoneda.obj U => φ.app c z)
          (equalizer.condition R_b.toSource (R_b.toBase ≫ yoneda.map a'))
      have hw_cond : w ≫ u = w ≫ (q ≫ a') := by
        have hu_w : R_b.toSource.app c (π_b.a.app c w) = w ≫ u :=
          (congrArg (fun φ : yoneda.obj π_b.U ⟶ yoneda.obj U => φ.app c w)
            (yoneda.map_preimage (π_b.a ≫ R_b.toSource))).symm
        have hq_w : R_b.toBase.app c (π_b.a.app c w) = w ≫ q :=
          (congrArg (fun φ : yoneda.obj π_b.U ⟶ yoneda.obj T₁ => φ.app c w)
            (yoneda.map_preimage (π_b.a ≫ R_b.toBase))).symm
        rw [← hu_w, hwz, hcond_z, ← hwz, hq_w, Category.assoc]
      refine ⟨equalizer.lift w hw_cond, equalizer.lift_ι w hw_cond, ?_⟩
      have he_i : (equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c
          (e_E.app c (equalizer.lift w hw_cond)) =
          (equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c z := by
        have h1 := congrArg (fun φ : yoneda.obj E ⟶ R_b.space => φ.app c (equalizer.lift w hw_cond))
          (equalizer.lift_ι (yoneda.map ι ≫ π_b.a) he_E_cond)
        change (e_E ≫ equalizer.ι _ _).app c (equalizer.lift w hw_cond) = _
        rw [h1]
        change π_b.a.app c (equalizer.lift w hw_cond ≫ ι) = _
        rw [equalizer.lift_ι, hwz]
      exact (mono_iff_injective ((equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')).app c)).mp
        inferInstance he_i
  have he_E_atlas : EtaleAtlas e_E :=
    ⟨(MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) (P := @Etale.{u})).of_isPullback
        hpb_E π_b.isEtaleAtlas.etale,
     (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) (P := @Surjective.{u})).of_isPullback
        hpb_E π_b.isEtaleAtlas.surjective⟩
  have hpbfst_et : MorphismProperty.presheaf @Etale.{u} (pullback.fst R.isomToBase (yoneda.map v)) :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) (P := @Etale.{u})).of_isPullback
      (IsPullback.of_hasPullback R.isomToBase (yoneda.map v)).flip
      ((etaleAtlas_yoneda_map_iff v).2 ⟨hv_et', hv_surj⟩).etale
  have hpbfst_surj : MorphismProperty.presheaf @Surjective.{u} (pullback.fst R.isomToBase (yoneda.map v)) :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) (P := @Surjective.{u})).of_isPullback
      (IsPullback.of_hasPullback R.isomToBase (yoneda.map v)).flip
      ((etaleAtlas_yoneda_map_iff v).2 ⟨hv_et', hv_surj⟩).surjective
  have hcomp_et : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition := by
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    exact MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  have hcomp_surj : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition := by
    have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    exact MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Surjective.{u})
  let a_E : yoneda.obj E ⟶ R.isomSpace := e_E ≫ iso_E.hom ≫ pullback.fst R.isomToBase (yoneda.map v)
  have ha_E_atlas : EtaleAtlas a_E := by
    have h1 := he_E_atlas.comp_iso iso_E
    dsimp only [a_E]
    erw [← Category.assoc]
    exact ⟨MorphismProperty.comp_mem _ _ _ h1.etale hpbfst_et,
      MorphismProperty.comp_mem _ _ _ h1.surjective hpbfst_surj⟩
  refine ⟨⟨E, a_E, ha_E_atlas⟩, ?_⟩
  have hcomp_base : yoneda.preimage (a_E ≫ R.isomToBase) = ι ≫ q ≫ v := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    calc a_E ≫ R.isomToBase
        = e_E ≫ iso_E.hom ≫ (pullback.fst R.isomToBase (yoneda.map v) ≫ R.isomToBase) := by
          dsimp only [a_E]; erw [Category.assoc, Category.assoc]
      _ = e_E ≫ iso_E.hom ≫ (pullback.snd R.isomToBase (yoneda.map v) ≫ yoneda.map v) := by
          rw [pullback.condition]
      _ = (e_E ≫ equalizer.ι R_b.toSource (R_b.toBase ≫ yoneda.map a')) ≫ R_b.toBase ≫ yoneda.map v := by
          erw [← Category.assoc iso_E.hom, hiso_E, Category.assoc, ← Category.assoc e_E]
      _ = yoneda.map ι ≫ (π_b.a ≫ R_b.toBase) ≫ yoneda.map v := by
          rw [equalizer.lift_ι]; simp only [Category.assoc]
      _ = yoneda.map (ι ≫ q ≫ v) := by
          rw [← yoneda.map_preimage (π_b.a ≫ R_b.toBase), ← Functor.map_comp, ← Functor.map_comp]
  rw [hcomp_base]
  have _ : Etale q := hq_et
  have _ : Etale v := hv_et'
  have hι_fu : FormallyUnramified ι := by
    have _ : IsIso (pullback.diagonal ι) := inferInstance
    exact inferInstance
  have hι_imm : IsImmersion ι := by
    have hpb_diag : IsPullback (ι ≫ u) ι (pullback.diagonal (terminal.from U))
        (pullback.lift u (q ≫ a') (Subsingleton.elim _ _)) := by
      refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => equalizer.lift s.snd ?_) ?_ ?_ ?_⟩⟩
      · apply pullback.hom_ext
        · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, pullback.lift_fst]
        · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, pullback.lift_snd]
          exact equalizer.condition u (q ≫ a')
      · have h1 := congrArg (· ≫ pullback.fst (terminal.from U) (terminal.from U)) s.condition
        have h2 := congrArg (· ≫ pullback.snd (terminal.from U) (terminal.from U)) s.condition
        simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
          Category.comp_id, pullback.lift_fst, pullback.lift_snd] at h1 h2
        exact h1.symm.trans h2
      · intro s
        have h1 := congrArg (· ≫ pullback.fst (terminal.from U) (terminal.from U)) s.condition
        simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, pullback.lift_fst] at h1
        rw [← Category.assoc, equalizer.lift_ι, ← h1]
      · intro s; exact equalizer.lift_ι _ _
      · intro s m _ hm2
        apply equalizer.hom_ext
        rw [equalizer.lift_ι, hm2]
    exact MorphismProperty.of_isPullback hpb_diag inferInstance
  have _ : FormallyUnramified ι := hι_fu
  have _ : IsImmersion ι := hι_imm
  exact ⟨MorphismProperty.comp_mem @FormallyUnramified ι (q ≫ v) hι_fu
      (MorphismProperty.comp_mem @FormallyUnramified q v inferInstance inferInstance),
    inferInstance⟩

/-- Forwards direction of `dm_etale_atlas_criterion`: an algebraic stack whose diagonal is
unramified and locally of finite type (in the sense of the left-hand side) has an étale surjective
atlas from a scheme, i.e. is Deligne–Mumford (Stacks Project, Tag 06N3). The proof slices a smooth
atlas along the unramified diagonal at each point, descends the étale locus along the atlas, and
assembles a pointwise étale cover into an étale surjective atlas. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.dm_etale_atlas_criterion.etale_atlas_of_unramified_diagonal"]
theorem etale_atlas_of_unramified_diagonal (X : StackInGroupoids.{u}) (hX : IsAlgebraicStack X)
    (h : ∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) X) (R : SpaceRep a b),
      ∃ π : EtalePresentation R.isomSpace,
        FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
          LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase))) :
    dmFiniteTypeProperStacks.IsDeligneMumfordStack X := by
  classical
  let mk : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, P.obj b →
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
  have sub_disc : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (k₁ k₂ : M ⟶ N), k₁ = k₂ := by
    intro P b M N k₁ k₂
    cases k₁
    cases k₂
    rfl
  let discIso : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (_ : pt P M = pt P N), M ≅ N :=
    fun {P b M N} h =>
      { hom := homOfEq P (T := b.unop) h
        inv := homOfEq P (T := b.unop) h.symm
        hom_inv_id := sub_disc _ _
        inv_hom_id := sub_disc _ _ }
  have twoFibreProductMap_obj_iso_hom' : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G)
      (g : H ⟶ G) {a b : Scheme.{u}ᵒᵖ} (u : a ⟶ b)
      (x : CategoricalPullback (f.app ⟨a⟩).toFunctor (g.app ⟨a⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj x).iso.hom =
        (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫ (G.map u.toLoc).toFunctor.map x.iso.hom ≫
          (g.naturality u.toLoc).inv.toNatTrans.app x.snd := by
    intro F G H f g a b u x
    rfl
  let hunram := h
  obtain ⟨A⟩ := hX.nonempty_smoothAtlas
  let U := A.U
  obtain ⟨R_UU, π_sm, hsm_base⟩ := A.isSmooth.2.2 U A.map
  let T := U ⨯ U
  let p₁ : T ⟶ U := prod.fst
  let p₂ : T ⟶ U := prod.snd
  let st₁ : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map p₁)
  let st₂ : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map p₂)
  let a : StackInGroupoids.Hom (schemeStack T) X := st₁ ≫ A.map
  let b : StackInGroupoids.Hom (schemeStack T) X := st₂ ≫ A.map
  obtain ⟨R_ab, _⟩ := (hX.diagonal T a).2.2 T b
  obtain ⟨π_ab, hunr_m, hlft_m⟩ := hunram T a b R_ab
  -- Build isomorphism `R_ab.isomSpace ≅ R_UU.space` compatible with the two projections to `h_U`
  have _ : ∀ c, (R_UU.equiv c).IsEquivalence := R_UU.isEquivalence
  have _ : ∀ c, (R_ab.equiv c).IsEquivalence := R_ab.isEquivalence
  let E_UU (c : Scheme.{u}ᵒᵖ) := (R_UU.equiv c).asEquivalence
  let E_ab (c : Scheme.{u}ᵒᵖ) := (R_ab.equiv c).asEquivalence
  let C_ab_to_UU (c : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a.app ⟨c⟩).toFunctor (b.app ⟨c⟩).toFunctor ⥤
        CategoricalPullback (A.map.app ⟨c⟩).toFunctor (A.map.app ⟨c⟩).toFunctor :=
    { obj := fun q => ⟨(st₁.app ⟨c⟩).toFunctor.obj q.fst, (st₂.app ⟨c⟩).toFunctor.obj q.snd, q.iso⟩
      map := fun k => ⟨(st₁.app ⟨c⟩).toFunctor.map k.fst, (st₂.app ⟨c⟩).toFunctor.map k.snd, k.w⟩ }
  have hC_nat : ∀ {c c' : Scheme.{u}ᵒᵖ} (u : c ⟶ c'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u ⋙ C_ab_to_UU c' ≅ C_ab_to_UU c ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map u := by
    intro c c' u
    refine NatIso.ofComponents (fun q => CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (st₁.naturality u.toLoc)).app q.fst)
      ((Cat.Hom.toNatIso (st₂.naturality u.toLoc)).app q.snd) ?_) ?_
    · have H₁ := Pseudofunctor.StrongTrans.comp_naturality_hom_app st₁ A.map u.toLoc q.fst
      have H₂ := Pseudofunctor.StrongTrans.comp_naturality_hom_app st₂ A.map u.toLoc q.snd
      have key₂ : (A.map.naturality u.toLoc).inv.toNatTrans.app ((st₂.app ⟨c⟩).toFunctor.obj q.snd) =
          (b.naturality u.toLoc).inv.toNatTrans.app q.snd ≫
            (A.map.app ⟨c'⟩).toFunctor.map ((st₂.naturality u.toLoc).hom.toNatTrans.app q.snd) := by
        let IA := (Cat.Hom.toNatIso (b.naturality u.toLoc)).app q.snd
        let IB := (Cat.Hom.toNatIso (A.map.naturality u.toLoc)).app ((st₂.app ⟨c⟩).toFunctor.obj q.snd)
        show IB.inv = IA.inv ≫
          (A.map.app ⟨c'⟩).toFunctor.map ((st₂.naturality u.toLoc).hom.toNatTrans.app q.snd)
        exact ((Iso.inv_comp_eq IA).mpr ((Iso.eq_comp_inv IB).mpr H₂.symm)).symm
      change (A.map.app ⟨c'⟩).toFunctor.map ((st₁.naturality u.toLoc).hom.toNatTrans.app q.fst) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map u).obj ((C_ab_to_UU c).obj q)).iso.hom =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj q).iso.hom ≫
          (A.map.app ⟨c'⟩).toFunctor.map ((st₂.naturality u.toLoc).hom.toNatTrans.app q.snd)
      rw [twoFibreProductMap_obj_iso_hom', twoFibreProductMap_obj_iso_hom']
      change (A.map.app ⟨c'⟩).toFunctor.map ((st₁.naturality u.toLoc).hom.toNatTrans.app q.fst) ≫
          (A.map.naturality u.toLoc).hom.toNatTrans.app ((st₁.app ⟨c⟩).toFunctor.obj q.fst) ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map q.iso.hom ≫
          (A.map.naturality u.toLoc).inv.toNatTrans.app ((st₂.app ⟨c⟩).toFunctor.obj q.snd) =
        ((a.naturality u.toLoc).hom.toNatTrans.app q.fst ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map q.iso.hom ≫
          (b.naturality u.toLoc).inv.toNatTrans.app q.snd) ≫
          (A.map.app ⟨c'⟩).toFunctor.map ((st₂.naturality u.toLoc).hom.toNatTrans.app q.snd)
      rw [← Category.assoc, ← H₁, key₂]
      exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm
    · intro q q' k
      apply CategoricalPullback.hom_ext
      · exact sub_disc _ _
      · exact sub_disc _ _
  let toUU_raw_obj (c : Scheme.{u}ᵒᵖ) (y : R_ab.space.obj c) :=
    (E_UU c).inverse.obj ((C_ab_to_UU c).obj ((R_ab.equiv c).obj (mk y)))
  let toUU_raw : R_ab.space ⟶ R_UU.space :=
    { app := fun c => TypeCat.ofHom fun y => pt R_UU.space (T := c.unop) (toUU_raw_obj c y)
      naturality := by
        intro c c' u
        ext y
        let i₁ := (R_UU.naturality u).app (toUU_raw_obj c y)
        let i₂ := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map u).mapIso
          ((E_UU c).counitIso.app ((C_ab_to_UU c).obj ((R_ab.equiv c).obj (mk y))))
        let i₃ := ((hC_nat u).app ((R_ab.equiv c).obj (mk y))).symm
        let i₄ := (C_ab_to_UU c').mapIso ((R_ab.naturality u).app (mk y)).symm
        let i₅ := ((E_UU c').counitIso.app
          ((C_ab_to_UU c').obj ((R_ab.equiv c').obj (mk (R_ab.space.map u y))))).symm
        exact ((hom_eq R_UU.space ((R_UU.equiv c').preimage
          (i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ i₄ ≪≫ i₅).hom)).symm.trans (pt_map R_UU.space u.unop _)) }
  let toUU : R_ab.isomSpace ⟶ R_UU.space := equalizer.ι R_ab.toSource R_ab.toBase ≫ toUU_raw
  have htoUU_src : toUU ≫ R_UU.toSource = R_ab.isomToBase ≫ yoneda.map p₁ := by
    ext c z
    have heq := congrArg (fun φ : R_ab.isomSpace ⟶ yoneda.obj T => φ.app c z)
      (equalizer.condition R_ab.toSource R_ab.toBase)
    let y := (equalizer.ι R_ab.toSource R_ab.toBase).app c z
    have h1 : R_UU.toSource.app c (toUU_raw.app c y) =
        pt (yoneda.obj U) ((C_ab_to_UU c).obj ((R_ab.equiv c).obj (mk y))).fst :=
      hom_eq (yoneda.obj U) ((E_UU c).counitIso.app ((C_ab_to_UU c).obj ((R_ab.equiv c).obj (mk y)))).hom.fst
    change R_UU.toSource.app c (toUU_raw.app c y) = R_ab.toBase.app c y ≫ p₁
    rw [h1]
    change R_ab.toSource.app c y ≫ p₁ = R_ab.toBase.app c y ≫ p₁
    exact congrArg (· ≫ p₁) heq
  have htoUU_base : toUU ≫ R_UU.toBase = R_ab.isomToBase ≫ yoneda.map p₂ := by
    ext c z
    let y := (equalizer.ι R_ab.toSource R_ab.toBase).app c z
    have h1 : R_UU.toBase.app c (toUU_raw.app c y) =
        pt (yoneda.obj U) ((C_ab_to_UU c).obj ((R_ab.equiv c).obj (mk y))).snd :=
      hom_eq (yoneda.obj U) ((E_UU c).counitIso.app ((C_ab_to_UU c).obj ((R_ab.equiv c).obj (mk y)))).hom.snd
    exact h1
  let liftObj (c : Scheme.{u}ᵒᵖ)
      (r : CategoricalPullback (A.map.app ⟨c⟩).toFunctor (A.map.app ⟨c⟩).toFunctor) :
      CategoricalPullback (a.app ⟨c⟩).toFunctor (b.app ⟨c⟩).toFunctor :=
    let g : c.unop ⟶ T := prod.lift (pt (yoneda.obj U) r.fst) (pt (yoneda.obj U) r.snd)
    let i₁ : (st₁.app ⟨c⟩).toFunctor.obj (mk (P := yoneda.obj T) g) ≅ r.fst :=
      discIso (by change g ≫ p₁ = _; exact prod.lift_fst _ _)
    let i₂ : r.snd ≅ (st₂.app ⟨c⟩).toFunctor.obj (mk (P := yoneda.obj T) g) :=
      discIso (by change _ = g ≫ p₂; exact (prod.lift_snd _ _).symm)
    ⟨mk g, mk g, (A.map.app ⟨c⟩).toFunctor.mapIso i₁ ≪≫ r.iso ≪≫ (A.map.app ⟨c⟩).toFunctor.mapIso i₂⟩
  let fromUU_raw_obj (c : Scheme.{u}ᵒᵖ) (x : R_UU.space.obj c) :=
    (E_ab c).inverse.obj (liftObj c ((R_UU.equiv c).obj (mk x)))
  let fromUU_raw : R_UU.space ⟶ R_ab.space :=
    { app := fun c => TypeCat.ofHom fun x => pt R_ab.space (T := c.unop) (fromUU_raw_obj c x)
      naturality := by
        intro c c' u
        ext x
        let r := (R_UU.equiv c).obj (mk x)
        let r' := (R_UU.equiv c').obj (mk (R_UU.space.map u x))
        let i₁ := (R_ab.naturality u).app (fromUU_raw_obj c x)
        let i₂ := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).mapIso
          ((E_ab c).counitIso.app (liftObj c r))
        let i₅ := ((E_ab c').counitIso.app (liftObj c' r')).symm
        -- Build `iso_mid : (TauCeti.Stack.twoFiberProduct.map a b u).obj (liftObj c r) ≅ liftObj c' r'`
        have h_nat_UU := (R_UU.naturality u).app (mk x)
        have hfst_eq : pt (yoneda.obj T) ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj (liftObj c r)).fst =
            pt (yoneda.obj T) (liftObj c' r').fst := by
          apply prod.hom_ext
          · change (u.unop ≫ prod.lift _ _) ≫ p₁ = prod.lift _ _ ≫ p₁
            simp only [Category.assoc, prod.lift_fst, p₁]
            exact (hom_eq (yoneda.obj U) h_nat_UU.hom.fst).symm
          · change (u.unop ≫ prod.lift _ _) ≫ p₂ = prod.lift _ _ ≫ p₂
            simp only [Category.assoc, prod.lift_snd, p₂]
            exact (hom_eq (yoneda.obj U) h_nat_UU.hom.snd).symm
        have iso_mid : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj (liftObj c r) ≅ liftObj c' r' := by
          refine CategoricalPullback.mkIso (discIso hfst_eq) (discIso hfst_eq) ?_
          have hC_lift : (C_ab_to_UU c).obj (liftObj c r) ≅ r :=
            CategoricalPullback.mkIso
              (discIso (by change prod.lift _ _ ≫ p₁ = _; exact prod.lift_fst _ _))
              (discIso (by change prod.lift _ _ ≫ p₂ = _; exact prod.lift_snd _ _))
              (by
                change (A.map.app ⟨c⟩).toFunctor.map _ ≫ r.iso.hom =
                  ((A.map.app ⟨c⟩).toFunctor.map _ ≫ r.iso.hom ≫ (A.map.app ⟨c⟩).toFunctor.map _) ≫
                    (A.map.app ⟨c⟩).toFunctor.map _
                rw [Category.assoc, Category.assoc]
                erw [← CategoryTheory.Functor.map_comp, show _ ≫ _ = 𝟙 r.snd from sub_disc _ _,
                  CategoryTheory.Functor.map_id, Category.comp_id])
          have hC_lift' : (C_ab_to_UU c').obj (liftObj c' r') ≅ r' :=
            CategoricalPullback.mkIso
              (discIso (by change prod.lift _ _ ≫ p₁ = _; exact prod.lift_fst _ _))
              (discIso (by change prod.lift _ _ ≫ p₂ = _; exact prod.lift_snd _ _))
              (by
                change (A.map.app ⟨c'⟩).toFunctor.map _ ≫ r'.iso.hom =
                  ((A.map.app ⟨c'⟩).toFunctor.map _ ≫ r'.iso.hom ≫ (A.map.app ⟨c'⟩).toFunctor.map _) ≫
                    (A.map.app ⟨c'⟩).toFunctor.map _
                rw [Category.assoc, Category.assoc]
                erw [← CategoryTheory.Functor.map_comp, show _ ≫ _ = 𝟙 r'.snd from sub_disc _ _,
                  CategoryTheory.Functor.map_id, Category.comp_id])
          let big : (C_ab_to_UU c').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj (liftObj c r)) ≅
              (C_ab_to_UU c').obj (liftObj c' r') :=
            (hC_nat u).app (liftObj c r) ≪≫
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map u).mapIso hC_lift ≪≫
              h_nat_UU.symm ≪≫ hC_lift'.symm
          have hw := big.hom.w
          have hfst_w : big.hom.fst = (st₁.app ⟨c'⟩).toFunctor.map (discIso hfst_eq).hom :=
            sub_disc _ _
          have hsnd_w : big.hom.snd = (st₂.app ⟨c'⟩).toFunctor.map (discIso hfst_eq).hom :=
            sub_disc _ _
          rw [hfst_w, hsnd_w] at hw
          exact hw
        exact ((hom_eq R_ab.space ((R_ab.equiv c').preimage
          (i₁ ≪≫ i₂ ≪≫ iso_mid ≪≫ i₅).hom)).symm.trans (pt_map R_ab.space u.unop _)) }
  have hfromUU_eq : fromUU_raw ≫ R_ab.toSource = fromUU_raw ≫ R_ab.toBase := by
    ext c x
    have h1 := hom_eq (yoneda.obj T)
      ((E_ab c).counitIso.app (liftObj c ((R_UU.equiv c).obj (mk x)))).hom.fst
    have h2 := hom_eq (yoneda.obj T)
      ((E_ab c).counitIso.app (liftObj c ((R_UU.equiv c).obj (mk x)))).hom.snd
    exact h1.trans h2.symm
  let fromUU : R_UU.space ⟶ R_ab.isomSpace := equalizer.lift fromUU_raw hfromUU_eq
  have hto_from : toUU ≫ fromUU = 𝟙 R_ab.isomSpace := by
    apply equalizer.hom_ext
    change (toUU ≫ fromUU) ≫ equalizer.ι R_ab.toSource R_ab.toBase =
      𝟙 (equalizer R_ab.toSource R_ab.toBase) ≫ equalizer.ι R_ab.toSource R_ab.toBase
    rw [Category.id_comp]
    erw [Category.assoc, equalizer.lift_ι]
    ext c z
    let y := (equalizer.ι R_ab.toSource R_ab.toBase).app c z
    have heq_y := congrArg (fun φ : R_ab.isomSpace ⟶ yoneda.obj T => φ.app c z)
      (equalizer.condition R_ab.toSource R_ab.toBase)
    let q := (R_ab.equiv c).obj (mk y)
    let r := (R_UU.equiv c).obj (mk (toUU_raw.app c y))
    have hC_r : r ≅ (C_ab_to_UU c).obj q :=
      (E_UU c).counitIso.app ((C_ab_to_UU c).obj q)
    have hfst : pt (yoneda.obj T) (liftObj c r).fst = pt (yoneda.obj T) q.fst := by
      apply prod.hom_ext
      · change prod.lift _ _ ≫ p₁ = R_ab.toSource.app c y ≫ p₁
        rw [prod.lift_fst]
        exact hom_eq (yoneda.obj U) hC_r.hom.fst
      · change prod.lift _ _ ≫ p₂ = R_ab.toSource.app c y ≫ p₂
        rw [prod.lift_snd]
        exact (hom_eq (yoneda.obj U) hC_r.hom.snd).trans (congrArg (· ≫ p₂) heq_y.symm)
    have hsnd : pt (yoneda.obj T) (liftObj c r).snd = pt (yoneda.obj T) q.snd :=
      hfst.trans heq_y
    have hlift_q : liftObj c r ≅ q := by
      refine CategoricalPullback.mkIso (discIso hfst) (discIso hsnd) ?_
      have hw := hC_r.hom.w
      have h1 : (A.map.app ⟨c⟩).toFunctor.map ((st₁.app ⟨c⟩).toFunctor.map (discIso hfst).hom) ≫ q.iso.hom =
          ((A.map.app ⟨c⟩).toFunctor.map (discIso (by change prod.lift _ _ ≫ p₁ = _; exact prod.lift_fst _ _)).hom ≫
            r.iso.hom ≫ (A.map.app ⟨c⟩).toFunctor.map (discIso (by change _ = prod.lift _ _ ≫ p₂; exact (prod.lift_snd _ _).symm)).hom) ≫
            (A.map.app ⟨c⟩).toFunctor.map ((st₂.app ⟨c⟩).toFunctor.map (discIso hsnd).hom) := by
        simp only [Category.assoc]
        erw [← CategoryTheory.Functor.map_comp,
          show _ ≫ _ = hC_r.hom.snd from sub_disc _ _, ← hw, ← CategoryTheory.Functor.map_comp_assoc]
        exact congrArg (· ≫ q.iso.hom) (congrArg (A.map.app ⟨c⟩).toFunctor.map (sub_disc _ _))
      exact h1
    have hcomp := (E_ab c).counitIso.app (liftObj c r) ≪≫ hlift_q
    exact hom_eq R_ab.space ((R_ab.equiv c).preimage hcomp.hom)
  have hfrom_to : fromUU ≫ toUU = 𝟙 R_UU.space := by
    ext c x
    have h1 : (equalizer.ι R_ab.toSource R_ab.toBase).app c (fromUU.app c x) = fromUU_raw.app c x :=
      congrArg (fun φ : R_UU.space ⟶ R_ab.space => φ.app c x) (equalizer.lift_ι fromUU_raw hfromUU_eq)
    change toUU_raw.app c ((equalizer.ι R_ab.toSource R_ab.toBase).app c (fromUU.app c x)) = x
    rw [h1]
    let r := (R_UU.equiv c).obj (mk x)
    have hC_lift : (C_ab_to_UU c).obj (liftObj c r) ≅ r :=
      CategoricalPullback.mkIso
        (discIso (by change prod.lift _ _ ≫ p₁ = _; exact prod.lift_fst _ _))
        (discIso (by change prod.lift _ _ ≫ p₂ = _; exact prod.lift_snd _ _))
        (by
          change (A.map.app ⟨c⟩).toFunctor.map _ ≫ r.iso.hom =
            ((A.map.app ⟨c⟩).toFunctor.map _ ≫ r.iso.hom ≫ (A.map.app ⟨c⟩).toFunctor.map _) ≫
              (A.map.app ⟨c⟩).toFunctor.map _
          rw [Category.assoc, Category.assoc]
          erw [← CategoryTheory.Functor.map_comp, show _ ≫ _ = 𝟙 r.snd from sub_disc _ _,
            CategoryTheory.Functor.map_id, Category.comp_id])
    have hcomp := (E_UU c).counitIso.app ((C_ab_to_UU c).obj ((R_ab.equiv c).obj (mk (fromUU_raw.app c x)))) ≪≫
      (C_ab_to_UU c).mapIso ((E_ab c).counitIso.app (liftObj c r)) ≪≫ hC_lift
    exact hom_eq R_UU.space ((R_UU.equiv c).preimage hcomp.hom)
  let iso_diag : R_ab.isomSpace ≅ R_UU.space := ⟨toUU, fromUU, hto_from, hfrom_to⟩
  let π_UU : EtalePresentation R_UU.space :=
    ⟨π_ab.U, π_ab.a ≫ iso_diag.hom, π_ab.isEtaleAtlas.comp_iso iso_diag⟩
  let m : π_ab.U ⟶ T := yoneda.preimage (π_ab.a ≫ R_ab.isomToBase)
  let s : π_UU.U ⟶ U := m ≫ p₂
  let t : π_UU.U ⟶ U := m ≫ p₁
  have hs_eq : yoneda.map s = π_UU.a ≫ R_UU.toBase := by
    change yoneda.map (m ≫ p₂) = (π_ab.a ≫ toUU) ≫ R_UU.toBase
    rw [Functor.map_comp, Category.assoc, htoUU_base, ← Category.assoc, yoneda.map_preimage]
  have ht_eq : yoneda.map t = π_UU.a ≫ R_UU.toSource := by
    change yoneda.map (m ≫ p₁) = (π_ab.a ≫ toUU) ≫ R_UU.toSource
    rw [Functor.map_comp, Category.assoc, htoUU_src, ← Category.assoc, yoneda.map_preimage]
  have hprod_ts : prod.lift t s = m := by
    apply prod.hom_ext <;> simp [s, t, p₁, p₂]
  have _ : FormallyUnramified (prod.lift t s) := by rw [hprod_ts]; exact hunr_m
  have _ : LocallyOfFiniteType (prod.lift t s) := by rw [hprod_ts]; exact hlft_m
  have hs_smooth : Smooth s := by
    have hall := (holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
      R_UU.isAlgebraicSpace R_UU.toBase).mp ⟨π_sm, hsm_base⟩ π_UU
    have hpre : yoneda.preimage (π_UU.a ≫ R_UU.toBase) = s := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, hs_eq]
    rw [← hpre]
    exact hall
  have _ : Smooth s := hs_smooth
  -- Assemble pointwise étale charts via Child 1 + Child 2 + Child 3
  refine dm_of_pointwise_etale_charts hX A ?_
  intro u
  let L := Spec (U.residueField u)
  let cu : L ⟶ U := U.fromSpecResidueField u
  let r_diag : R_UU.space.obj (op L) :=
    pt R_UU.space (T := L) ((E_UU (op L)).inverse.obj ⟨mk cu, mk cu, Iso.refl _⟩)
  let diag_hom : yoneda.obj L ⟶ R_UU.space :=
    { app := fun c' => TypeCat.ofHom fun k => R_UU.space.map k.op r_diag
      naturality := fun c₁ c₂ k => by
        ext l
        change R_UU.space.map (k.unop ≫ l).op r_diag = R_UU.space.map k (R_UU.space.map l.op r_diag)
        rw [op_comp, Functor.map_comp]; rfl }
  have hdiag_base : diag_hom ≫ R_UU.toBase = yoneda.map cu := by
    ext c' k
    change R_UU.toBase.app c' (R_UU.space.map k.op r_diag) = k ≫ cu
    have hnat := NatTrans.naturality_apply R_UU.toBase k.op r_diag
    have h0 : R_UU.toBase.app (op L) r_diag = cu :=
      hom_eq (yoneda.obj U) ((E_UU (op L)).counitIso.app ⟨mk cu, mk cu, Iso.refl _⟩).hom.snd
    exact hnat.trans (by rw [h0]; rfl)
  let hr := π_UU.isEtaleAtlas.relativelyRepresentable
  have hsurj_diag : Surjective (hr.snd diag_hom) := π_UU.isEtaleAtlas.surjective_snd diag_hom
  obtain ⟨z₀, _⟩ := hsurj_diag.surj (IsLocalRing.closedPoint (U.residueField u))
  let fst_diag : hr.pullback diag_hom ⟶ π_UU.U := yoneda.preimage (hr.fst diag_hom)
  let w : π_UU.U := fst_diag z₀
  have hsw_u : s w = u := by
    have hcomp : fst_diag ≫ s = hr.snd diag_hom ≫ cu := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage, hs_eq, ← Category.assoc,
        hr.w diag_hom, Category.assoc, hdiag_base, ← Functor.map_comp]
    change (fst_diag ≫ s) z₀ = u
    rw [hcomp, Scheme.Hom.comp_apply]
    exact U.fromSpecResidueField_apply u _
  obtain ⟨Z, i, hi_lfp, W₀, w₀, hsw₁, het_W₀⟩ := smooth_unramified_slicing s t w
  obtain ⟨Z', hz', het_Z'⟩ := etale_locus_descent_of_smooth_atlas hX A R_UU π_UU s t hs_eq ht_eq i W₀ w₀ het_W₀
  let q' : StackInGroupoids.Hom (schemeStack Z') X :=
    ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map (Z'.ι ≫ i)) :
      (schemeStack Z').toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor) ≫ A.map :
      (schemeStack Z').toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  refine ⟨Z', q', ⟨pullback.snd t i w₀.1, hz'⟩, het_Z', ?_⟩
  -- Show `StackPoints.ofScheme q' ⟨z, hz'⟩ = StackPoints.ofScheme A.map u`
  let F := X.toSchPseudofunctor
  let z : Z' := ⟨pullback.snd t i w₀.1, hz'⟩
  let w₁ : π_UU.U := pullback.fst t i w₀.1
  have htw₁ : t w₁ = (Z'.ι ≫ i) z := by
    change t (pullback.fst t i w₀.1) = i (pullback.snd t i w₀.1)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  have hsw₁' : s w₁ = u := hsw₁.trans hsw_u
  have ofObj_nat : ∀ {V S : Scheme.{u}} (φ : StackInGroupoids.Hom (schemeStack V) X)
      (g : S ⟶ V),
      (F.map g.op.toLoc).toFunctor.obj
        ((φ.app ⟨op V⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)) ≅
        (φ.app ⟨op S⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (S ⟶ V)) from ⟨⟨g⟩⟩) := by
    intro V S φ g
    refine (Cat.Hom.toNatIso (φ.naturality g.op.toLoc)).symm.app
      (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩) ≪≫
      (φ.app ⟨op S⟩).toFunctor.mapIso (eqToIso (by
        change (⟨⟨g ≫ 𝟙 V⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ V))) = ⟨⟨g⟩⟩; simp))
  have mapCompObj : ∀ {S₁ S₂ S₃ : Scheme.{u}} (g : S₁ ⟶ S₂) (h : S₂ ⟶ S₃)
      (x : F.obj ⟨op S₃⟩),
      (F.map (g ≫ h).op.toLoc).toFunctor.obj x ≅
        (F.map g.op.toLoc).toFunctor.obj ((F.map h.op.toLoc).toFunctor.obj x) := by
    intro S₁ S₂ S₃ g h x
    exact eqToIso (by rw [op_comp, Quiver.Hom.comp_toLoc]) ≪≫
      (Cat.Hom.toNatIso (F.mapComp h.op.toLoc g.op.toLoc)).app x
  have hpt₁ : StackPoints.ofScheme q' z = StackPoints.ofScheme A.map ((Z'.ι ≫ i) z) := by
    let Z'S : Scheme.{u} := Z'
    let zS : Z'S := z
    let Lz := Spec (Z'S.residueField zS)
    let cz := Z'S.fromSpecResidueField zS
    let jz : Lz ⟶ Spec (U.residueField ((Z'.ι ≫ i) zS)) := Spec.map ((Z'.ι ≫ i).residueFieldMap zS)
    have hjz : jz ≫ U.fromSpecResidueField ((Z'.ι ≫ i) zS) = cz ≫ (Z'.ι ≫ i) :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (Z'.ι ≫ i) zS
    refine Quot.sound ⟨Lz, ⟨Z'S.residueField zS, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 Lz, jz, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (F.mapId ⟨op Lz⟩)).app _ ≪≫
      ofObj_nat q' cz ≪≫
      (A.map.app ⟨op Lz⟩).toFunctor.mapIso (discIso (P := yoneda.obj U) (b := op Lz) (by change cz ≫ (Z'.ι ≫ i) = cz ≫ (Z'.ι ≫ i); rfl)) ≪≫
      (ofObj_nat A.map (cz ≫ (Z'.ι ≫ i))).symm ≪≫
      eqToIso (by rw [← hjz]) ≪≫
      mapCompObj jz (U.fromSpecResidueField ((Z'.ι ≫ i) zS)) _
  have hpt₂ : StackPoints.ofScheme A.map (t w₁) = StackPoints.ofScheme A.map (s w₁) := by
    let Lw := Spec (π_UU.U.residueField w₁)
    let cw := π_UU.U.fromSpecResidueField w₁
    let it : Lw ⟶ Spec (U.residueField (t w₁)) := Spec.map (t.residueFieldMap w₁)
    let is_ : Lw ⟶ Spec (U.residueField (s w₁)) := Spec.map (s.residueFieldMap w₁)
    have hit : it ≫ U.fromSpecResidueField (t w₁) = cw ≫ t :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField t w₁
    have his : is_ ≫ U.fromSpecResidueField (s w₁) = cw ≫ s :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField s w₁
    let c_w := (R_UU.equiv (op Lw)).obj (mk (π_UU.a.app (op Lw) cw))
    have hcfst : pt (yoneda.obj U) c_w.fst = cw ≫ t :=
      (R_UU.toSource_app (op Lw) (π_UU.a.app (op Lw) cw)).symm.trans
        (congrArg (fun φ : yoneda.obj π_UU.U ⟶ yoneda.obj U => φ.app (op Lw) cw) ht_eq.symm)
    have hcsnd : pt (yoneda.obj U) c_w.snd = cw ≫ s :=
      (congrArg (fun φ : yoneda.obj π_UU.U ⟶ yoneda.obj U => φ.app (op Lw) cw) hs_eq).symm
    refine Quot.sound ⟨Lw, ⟨π_UU.U.residueField w₁, Field.toIsField _, ⟨Iso.refl _⟩⟩, it, is_, ⟨?_⟩⟩
    exact (mapCompObj it (U.fromSpecResidueField (t w₁)) _).symm ≪≫
      eqToIso (by rw [hit]) ≪≫
      ofObj_nat A.map (cw ≫ t) ≪≫
      (A.map.app ⟨op Lw⟩).toFunctor.mapIso (discIso (P := yoneda.obj U) (b := op Lw)
        (M := mk (cw ≫ t)) (N := c_w.fst) hcfst.symm) ≪≫
      c_w.iso ≪≫
      (A.map.app ⟨op Lw⟩).toFunctor.mapIso (discIso (P := yoneda.obj U) (b := op Lw)
        (M := c_w.snd) (N := mk (cw ≫ s)) hcsnd) ≪≫
      (ofObj_nat A.map (cw ≫ s)).symm ≪≫
      eqToIso (by rw [← his]) ≪≫
      mapCompObj is_ (U.fromSpecResidueField (s w₁)) _
  rw [hpt₁, ← htw₁, hpt₂, hsw₁']


/-- For an algebraic stack, the unramified diagonal condition is equivalent to being
Deligne–Mumford (an étale surjective atlas by a scheme). -/
@[blueprint "def.stack_layer.users.dm_realization.v1.dm_etale_atlas_criterion"]
theorem dm_etale_atlas_criterion (X : StackInGroupoids.{u}) (hX : IsAlgebraicStack X) :
    (∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) X) (R : SpaceRep a b),
      ∃ π : EtalePresentation R.isomSpace,
        FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
          LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase))) ↔
      dmFiniteTypeProperStacks.IsDeligneMumfordStack X :=
  ⟨etale_atlas_of_unramified_diagonal X hX, unramified_diagonal_of_dm X⟩

private theorem compact_points_pullback_of_finite_cover
    {X Y P : SchemePresheaf.{u}} {f : X ⟶ Y} {r : P ⟶ Y}
    {I : Type v} (S : I → Scheme.{u})
    (a : ∀ i, yoneda.obj (S i) ⟶ P) (cover : Finset I)
    (hS : ∀ i, IsAffine (S i))
    (hcover : (Set.univ : Set (Points P)) ⊆
      ⋃ i ∈ cover, Set.range (fun x : S i =>
        Points.map (a i) (schemePoint (S i) x)))
    (hcharts : ∀ i, ∃ (W : SchemePresheaf.{u}) (k : W ⟶ X)
      (q : W ⟶ yoneda.obj (S i)),
      IsPullback k q f (a i ≫ r) ∧ IsQuasiCompactHom q) :
    CompactSpace (Points (pullback f r)) := by
  classical
  let qX := pullback.fst f r
  let qP := pullback.snd f r
  have hcharts' := hcharts
  choose Wi ki qi hpb hqi using hcharts'
  let wiToQ (i : I) : Wi i ⟶ pullback f r :=
    pullback.lift (ki i) (qi i ≫ a i) (by
      calc
        ki i ≫ f = qi i ≫ (a i ≫ r) := (hpb i).w
        _ = qi i ≫ a i ≫ r := by simp [Category.assoc])
  have hwiFst (i : I) : wiToQ i ≫ qX = ki i := pullback.lift_fst _ _ _
  have hwiSnd (i : I) : wiToQ i ≫ qP = qi i ≫ a i := pullback.lift_snd _ _ _
  let qSq : CommSq qX qP f r := ⟨pullback.condition⟩
  have hQpb : IsPullback qX qP f r :=
    IsPullback.of_isLimit' qSq (pullbackIsPullback f r)
  have hcoverQ : (Set.univ : Set (Points (pullback f r))) ⊆
      ⋃ i ∈ cover, Set.range (Points.map (wiToQ i)) := by
    intro x _
    induction x using Points.ind with
    | mk a0 =>
      have hmem := hcover (Set.mem_univ (Points.map qP (Points.mk a0)))
      rcases Set.mem_iUnion.mp hmem with ⟨i, hmem⟩
      rcases Set.mem_iUnion.mp hmem with ⟨hi, hmem⟩
      rcases hmem with ⟨u, hu⟩
      have hPpt : Points.map qP (Points.mk a0) =
          Points.map (a i) (schemePoint (S i) u) := hu.symm
      let b : FieldPoint (yoneda.obj (S i)) :=
        ⟨Spec ((S i).residueField u),
          ⟨(S i).residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (S i).fromSpecResidueField u⟩
      have hPpt' : Points.map qP (Points.mk a0) = Points.map (a i) (Points.mk b) := by
        simpa only [schemePoint_eq] using hPpt
      obtain ⟨L, hL, iL, jL, eP⟩ := (points_mk_eq_iff).1
        (by simpa only [Points.map_mk] using hPpt')
      have hcompatS :
          f.app (op a0.S) (qX.app (op a0.S) a0.x) =
            r.app (op a0.S) (qP.app (op a0.S) a0.x) := by
        have hh := ConcreteCategory.congr_hom
          (NatTrans.congr_app hQpb.w (op a0.S)) a0.x
        simpa using hh
      have hcompatL :
          f.app (op L) (X.map iL.op (qX.app (op a0.S) a0.x)) =
            (a i ≫ r).app (op L) ((yoneda.obj (S i)).map jL.op b.x) := by
        calc
          _ = Y.map iL.op (f.app (op a0.S) (qX.app (op a0.S) a0.x)) := by
            simpa using (f.naturality_apply iL.op (qX.app (op a0.S) a0.x))
          _ = Y.map iL.op (r.app (op a0.S) (qP.app (op a0.S) a0.x)) :=
            congrArg (Y.map iL.op) hcompatS
          _ = r.app (op L) (P.map iL.op (qP.app (op a0.S) a0.x)) :=
            (r.naturality_apply iL.op (qP.app (op a0.S) a0.x)).symm
          _ = r.app (op L) (P.map jL.op ((a i).app (op b.S) b.x)) := by rw [eP]
          _ = (a i ≫ r).app (op L) ((yoneda.obj (S i)).map jL.op b.x) := by
            rw [← (a i).naturality_apply jL.op b.x]
            simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      obtain ⟨w, hwX, hwU⟩ :=
        ((Types.isPullback_iff _ _ _ _).1 ((hpb i).app (op L))).2.2
          (X.map iL.op (qX.app (op a0.S) a0.x))
          ((yoneda.obj (S i)).map jL.op b.x) hcompatL
      have hfst : (qX.app (op L)) ((wiToQ i).app (op L) w) =
          qX.app (op L) ((pullback f r).map iL.op a0.x) := by
        calc
          _ = (ki i).app (op L) w := by
            have hh := ConcreteCategory.congr_hom
              (NatTrans.congr_app (hwiFst i) (op L)) w
            simpa using hh
          _ = X.map iL.op (qX.app (op a0.S) a0.x) := hwX
          _ = qX.app (op L) ((pullback f r).map iL.op a0.x) :=
            (qX.naturality_apply iL.op a0.x).symm
      have hsnd : (qP.app (op L)) ((wiToQ i).app (op L) w) =
          qP.app (op L) ((pullback f r).map iL.op a0.x) := by
        calc
          _ = (qi i ≫ a i).app (op L) w := by
            have hh := ConcreteCategory.congr_hom
              (NatTrans.congr_app (hwiSnd i) (op L)) w
            simpa using hh
          _ = (a i).app (op L) ((qi i).app (op L) w) := rfl
          _ = (a i).app (op L) ((yoneda.obj (S i)).map jL.op b.x) :=
            congrArg ((a i).app (op L)) hwU
          _ = P.map jL.op ((a i).app (op b.S) b.x) := by
            exact (a i).naturality_apply jL.op b.x
          _ = P.map iL.op (qP.app (op a0.S) a0.x) := eP.symm
          _ = qP.app (op L) ((pullback f r).map iL.op a0.x) :=
            (qP.naturality_apply iL.op a0.x).symm
      have hval : (pullback f r).map iL.op a0.x = (wiToQ i).app (op L) w := by
        have hh := ((Types.isPullback_iff _ _ _ _).1 (hQpb.app (op L))).2.1
          ((wiToQ i).app (op L) w) ((pullback f r).map iL.op a0.x) ⟨hfst, hsnd⟩
        exact hh.symm
      have hpoint : Points.map (wiToQ i) (Points.mk ⟨L, hL, w⟩) = Points.mk a0 := by
        rw [Points.map_mk]
        apply Points.sound
        refine ⟨L, hL, 𝟙 L, iL, ?_⟩
        change (pullback f r).map (𝟙 L).op ((wiToQ i).app (op L) w) =
          (pullback f r).map iL.op a0.x
        simpa using hval.symm
      exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hi, ⟨Points.mk ⟨L, hL, w⟩, hpoint⟩⟩⟩
  have compact_of_iso {F G : SchemePresheaf.{u}} (e : F ≅ G)
      (hG : CompactSpace (Points G)) : CompactSpace (Points F) := by
    have ePts : Points F ≃ₜ Points G := by
      refine Homeomorph.mk ⟨Points.map e.hom, Points.map e.inv, ?_, ?_⟩
        (HodgeAtoms.Stack.pointsMap_continuous e.hom)
        (HodgeAtoms.Stack.pointsMap_continuous e.inv)
      · intro x
        rw [← pointsMap_comp, e.hom_inv_id, pointsMap_id]
      · intro x
        rw [← pointsMap_comp, e.inv_hom_id, pointsMap_id]
    letI : CompactSpace (Points G) := hG
    exact Homeomorph.compactSpace ePts.symm
  have compact_of_qc {W : SchemePresheaf.{u}} {S0 : Scheme.{u}}
      (q : W ⟶ yoneda.obj S0) (hq : IsQuasiCompactHom q) (hS0 : IsAffine S0) :
      CompactSpace (Points W) := by
    have hPB : CompactSpace (Points (pullback q (yoneda.map (𝟙 S0)))) :=
      hq S0 hS0 (𝟙 S0)
    have hsq : IsPullback (𝟙 W) q q (𝟙 (yoneda.obj S0)) := IsPullback.of_id_fst
    have e : W ≅ pullback q (yoneda.map (𝟙 S0)) := by
      simpa using hsq.isoPullback
    exact compact_of_iso e hPB
  have hcompactWi (i : I) : CompactSpace (Points (Wi i)) :=
    compact_of_qc (qi i) (hqi i) (hS i)
  have hcompactImage (i : I) : IsCompact (Set.range (Points.map (wiToQ i))) := by
    letI : CompactSpace (Points (Wi i)) := hcompactWi i
    exact isCompact_range (HodgeAtoms.Stack.pointsMap_continuous (wiToQ i))
  have hfiniteCoverCompact : IsCompact
      (⋃ i ∈ cover, Set.range (Points.map (wiToQ i))) := by
    clear hcoverQ hcover
    induction cover using Finset.induction_on with
    | empty => simp
    | @insert i cover hi ih =>
      simpa [hi] using (hcompactImage i).union ih
  have hcoverEq : (Set.univ : Set (Points (pullback f r))) =
      ⋃ i ∈ cover, Set.range (Points.map (wiToQ i)) := by
    apply Set.Subset.antisymm
    · exact hcoverQ
    · intro x hx
      exact Set.mem_univ x
  refine ⟨?_⟩
  simpa [hcoverEq] using hfiniteCoverCompact

/- Ported verbatim (statement and proof) from `quasi_comp_of_pullbacks.lean` in the
proper-composition folder, where it was proved from `points_atlas_and_space_agreement` above;
kept private here to avoid the import cycle with that file. -/
/-- If every pullback of `φ` along a morphism from a scheme has quasi-compact projection to that
scheme, then quasi-compactness of `r` implies quasi-compactness of the composite. -/
private theorem isQuasiCompactHom_comp_of_pullbacks {X Y : SchemePresheaf.{u}} {T : Scheme.{u}}
    (φ : X ⟶ Y) (r : Y ⟶ yoneda.obj T) (hX : IsAlgebraicSpace X)
    (hY : IsAlgebraicSpace Y) (hr : IsQuasiCompactHom r)
    (hφ : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ Y),
      ∃ (W : SchemePresheaf.{u}) (k : W ⟶ X) (q : W ⟶ yoneda.obj Z),
        IsPullback k q φ z ∧ IsQuasiCompactHom q) :
    IsQuasiCompactHom (φ ≫ r) := by
  have htarget :
      ∀ (V : Scheme.{u}) (_ : IsAffine V) (s : V ⟶ T),
        CompactSpace (Points (pullback (φ ≫ r) (yoneda.map s))) := by
    intro V hV s
    let P := pullback r (yoneda.map s)
    have hP : IsAlgebraicSpace P := by
      exact isAlgebraicSpace_pullback r (yoneda.map s) hY
        (IsAlgebraicSpace.yoneda_obj V) (IsAlgebraicSpace.yoneda_obj T)
    have hPcompact : CompactSpace (Points P) := by
      exact hr V hV s
    let PAlg : AlgSpace.{u} := ⟨P, hP⟩
    obtain ⟨U, p, hpEt, hpSurj⟩ := algebraicSpace_hasEtaleAtlas PAlg
    have hpSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
      refine ⟨hpEt.1, hpEt.2.1, ?_⟩
      intro Z z
      obtain ⟨R, hR⟩ := hpEt.2.2 Z z
      obtain ⟨π, hπ⟩ := hR
      refine ⟨R, π, ?_⟩
      letI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      exact inferInstance
    let A : SmoothAtlas (ofAlgSpace PAlg).toSchPseudofunctor :=
      ⟨U, p, hpSmooth, hpSurj⟩
    have hAtlasMap := points_atlas_and_space_agreement.2 A
    obtain ⟨e⟩ := points_atlas_and_space_agreement.1 PAlg
    letI : CompactSpace (Points P) := hPcompact
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace PAlg)) :=
      dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace PAlg)
    have hStackPointsCompact :
        CompactSpace (dmFiniteTypeProperStacks.points (ofAlgSpace PAlg)) :=
      Homeomorph.compactSpace e
    let f : U → dmFiniteTypeProperStacks.points (ofAlgSpace PAlg) :=
      dmFiniteTypeProperStacks.pointOfScheme (ofAlgSpace PAlg) U p
    have hfOpen : IsOpenMap f := hAtlasMap.2.1
    have hfSurj : Function.Surjective f := hAtlasMap.2.2
    have hcover : (Set.univ : Set (dmFiniteTypeProperStacks.points (ofAlgSpace PAlg))) ⊆
        ⋃ i : U.affineCover.I₀,
          Set.range (fun x : U.affineCover.X i => f (U.affineCover.f i x)) := by
      intro x _
      obtain ⟨u, rfl⟩ := hfSurj x
      let i := U.affineCover.idx u
      rcases U.affineCover.covers u with ⟨x, hx⟩
      exact Set.mem_iUnion.2 ⟨i, ⟨x, congrArg f hx⟩⟩
    obtain ⟨cover, hcover⟩ := isCompact_univ.elim_finite_subcover
      (fun i : U.affineCover.I₀ =>
        Set.range (fun x : U.affineCover.X i => f (U.affineCover.f i x)))
      (fun i => by
        have hUi : IsOpen (Set.range (U.affineCover.f i)) := by
          have : IsOpenImmersion (U.affineCover.f i) := U.affineCover.map_prop i
          exact (U.affineCover.f i).isOpenEmbedding.isOpen_range
        change IsOpen (Set.range (f ∘ U.affineCover.f i))
        rw [Set.range_comp]
        exact hfOpen _ hUi)
      hcover
    let toStack : Points P → StackPoints (ofAlgSpace PAlg) :=
      Points.lift (fun a : FieldPoint P =>
        (Quot.mk _ ⟨a.S, a.isSpecOfField,
          (show ULift.{u + 1} (Discrete (P.obj (op a.S))) from ⟨⟨a.x⟩⟩)⟩ :
          StackPoints (ofAlgSpace PAlg))) (by
        rintro a b ⟨L, hL, i, j, h⟩
        have sub : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj (.mk (op L))} (p q : M ⟶ N),
            p = q := fun p q => Subsingleton.elim p q
        exact Quot.sound ⟨L, hL, i, j, ⟨⟨homOfEq P h, homOfEq P h.symm, sub _ _, sub _ _⟩⟩⟩)
    let fromStack : StackPoints (ofAlgSpace PAlg) → Points P :=
      Quot.lift (fun a => Points.mk (⟨a.S, a.isSpecOfField, pt P a.x⟩ : FieldPoint P)) (by
        rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
        exact Points.sound ⟨L, hL, i, j, hom_eq P e.hom⟩)
    have hleft : Function.LeftInverse fromStack toStack := by
      refine Points.ind fun a => ?_
      change fromStack (toStack (Points.mk a)) = Points.mk a
      cases a
      dsimp only [toStack, fromStack]
      erw [Points.lift_mk] <;> rfl
    have schemePoint_map {S R : Scheme.{u}} (g : S ⟶ R) (x : S) :
        Points.map (yoneda.map g) (schemePoint S x) = schemePoint R (g x) := by
      simp only [schemePoint_eq, Points.map_mk]
      refine Points.sound ⟨Spec (S.residueField x),
        ⟨S.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
        Spec.map (g.residueFieldMap x), ?_⟩
      simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
        Category.id_comp]
      exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g x).symm
    have htoStack_map {S : Scheme.{u}}
        (t : StackInGroupoids.Hom (schemeStack S) (ofAlgSpace PAlg)) (y : S) :
        toStack (Points.map (homOfStrongTrans t) (schemePoint S y)) =
          StackPoints.ofScheme t y := by
      let a := homOfStrongTrans t
      simp only [schemePoint_eq, Points.map_mk]
      change toStack (Points.mk ⟨Spec (S.residueField y),
        ⟨S.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        a.app (op (Spec (S.residueField y))) (S.fromSpecResidueField y)⟩) =
        Quot.mk _ ⟨Spec (S.residueField y),
          ⟨S.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          ⟨⟨PAlg.obj.map (S.fromSpecResidueField y).op (a.app (op S) (𝟙 S))⟩⟩⟩
      have hnat := NatTrans.naturality_apply a (S.fromSpecResidueField y).op (𝟙 S)
      have hcomp : (yoneda.obj S).map (S.fromSpecResidueField y).op (𝟙 S) =
          S.fromSpecResidueField y := by
        change S.fromSpecResidueField y ≫ 𝟙 S = S.fromSpecResidueField y
        exact Category.comp_id _
      rw [hcomp] at hnat
      dsimp only [toStack]
      erw [Points.lift_mk, hnat] <;> rfl
    have points_lift_of_isPullback {W A B C : SchemePresheaf.{u}}
        {k : W ⟶ A} {q : W ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
        (h : IsPullback k q f g) (x : Points A) (y : Points B)
        (hxy : Points.map f x = Points.map g y) :
        ∃ z : Points W, Points.map k z = x ∧ Points.map q z = y := by
      obtain ⟨a, rfl⟩ := Points.exists_rep x
      obtain ⟨b, rfl⟩ := Points.exists_rep y
      obtain ⟨L, hL, i, j, e⟩ := (points_mk_eq_iff).1
        (by simpa only [Points.map_mk] using hxy)
      have e' : f.app (op L) (A.map i.op a.x) = g.app (op L) (B.map j.op b.x) := by
        simpa [NatTrans.naturality_apply] using e
      obtain ⟨z, hz₁, hz₂⟩ :=
        ((Types.isPullback_iff _ _ _ _).1 (h.app (op L))).2.2 _ _ e'
      refine ⟨Points.mk ⟨L, hL, z⟩, ?_, ?_⟩
      · rw [Points.map_mk]
        apply Points.sound
        refine ⟨L, hL, 𝟙 L, i, ?_⟩
        change A.map (𝟙 L).op (k.app (op L) z) = A.map i.op a.x
        rw [hz₁]
        simp
      · rw [Points.map_mk]
        apply Points.sound
        refine ⟨L, hL, 𝟙 L, j, ?_⟩
        change B.map (𝟙 L).op (q.app (op L) z) = B.map j.op b.x
        rw [hz₂]
        simp
    have hchart (i : U.affineCover.I₀) (x : U.affineCover.X i) :
        toStack (Points.map
          (yoneda.map (U.affineCover.f i) ≫ homOfStrongTrans p)
          (schemePoint (U.affineCover.X i) x)) = f (U.affineCover.f i x) := by
      have hpoint :
          Points.map (yoneda.map (U.affineCover.f i) ≫ homOfStrongTrans p)
              (schemePoint (U.affineCover.X i) x) =
            Points.map (homOfStrongTrans p) (schemePoint U (U.affineCover.f i x)) := by
        rw [pointsMap_comp, schemePoint_map]
      rw [hpoint]
      exact htoStack_map p (U.affineCover.f i x)
    have pointsHomeomorph {F G : SchemePresheaf.{u}} (e : F ≅ G) :
        Points F ≃ₜ Points G := by
      refine Homeomorph.mk ⟨Points.map e.hom, Points.map e.inv, ?_, ?_⟩
        (HodgeAtoms.Stack.pointsMap_continuous e.hom)
        (HodgeAtoms.Stack.pointsMap_continuous e.inv)
      · intro x
        rw [← pointsMap_comp, e.hom_inv_id, pointsMap_id]
      · intro x
        rw [← pointsMap_comp, e.inv_hom_id, pointsMap_id]
    have compact_of_iso {F G : SchemePresheaf.{u}} (e : F ≅ G)
        (hG : CompactSpace (Points G)) : CompactSpace (Points F) := by
      let ePts := pointsHomeomorph e
      letI : CompactSpace (Points G) := hG
      exact Homeomorph.compactSpace ePts.symm
    have compact_of_qc {W : SchemePresheaf.{u}} {S : Scheme.{u}}
        (q : W ⟶ yoneda.obj S) (hq : IsQuasiCompactHom q) (hS : IsAffine S) :
        CompactSpace (Points W) := by
      have hPB : CompactSpace (Points (pullback q (yoneda.map (𝟙 S)))) :=
        hq S hS (𝟙 S)
      have hsq : IsPullback (𝟙 W) q q (𝟙 (yoneda.obj S)) := IsPullback.of_id_fst
      have e : W ≅ pullback q (yoneda.map (𝟙 S)) := by
        simpa using hsq.isoPullback
      exact compact_of_iso e hPB
    let qBase := pullback.fst r (yoneda.map s)
    let qX := pullback.fst φ qBase
    let qP := pullback.snd φ qBase
    let pMap := homOfStrongTrans p
    let chartP (i : U.affineCover.I₀) :
        yoneda.obj (U.affineCover.X i) ⟶ P :=
      yoneda.map (U.affineCover.f i) ≫ pMap
    let chartToY (i : U.affineCover.I₀) :
        yoneda.obj (U.affineCover.X i) ⟶ Y := chartP i ≫ qBase
    have hcoverP : (Set.univ : Set (Points P)) ⊆
        ⋃ i ∈ cover, Set.range (fun x : U.affineCover.X i =>
          Points.map (chartP i) (schemePoint (U.affineCover.X i) x)) := by
      intro x _
      have hmem := hcover (Set.mem_univ (toStack x))
      rcases Set.mem_iUnion.mp hmem with ⟨i, hmem⟩
      rcases Set.mem_iUnion.mp hmem with ⟨hi, hmem⟩
      rcases hmem with ⟨u, hu⟩
      have hstackEq : toStack x = toStack
          (Points.map (chartP i) (schemePoint (U.affineCover.X i) u)) :=
        hu.symm.trans (hchart i u).symm
      have hpointEq : x = Points.map (chartP i)
          (schemePoint (U.affineCover.X i) u) := by
        calc
          x = fromStack (toStack x) := (hleft x).symm
          _ = fromStack (toStack
              (Points.map (chartP i) (schemePoint (U.affineCover.X i) u))) :=
            congrArg fromStack hstackEq
          _ = _ := hleft _
      exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hi, ⟨u, hpointEq.symm⟩⟩⟩
    have hQcompact : CompactSpace (Points (pullback φ qBase)) :=
      compact_points_pullback_of_finite_cover
        (S := fun i : U.affineCover.I₀ => U.affineCover.X i)
        chartP cover (fun _ => inferInstance) hcoverP (by
          intro i
          exact hφ (U.affineCover.X i) (chartToY i))
    let R := pullback (φ ≫ r) (yoneda.map s)
    let rX : R ⟶ X := pullback.fst (φ ≫ r) (yoneda.map s)
    let rV : R ⟶ yoneda.obj V := pullback.snd (φ ≫ r) (yoneda.map s)
    let pV : P ⟶ yoneda.obj V := pullback.snd r (yoneda.map s)
    let qV : pullback φ qBase ⟶ yoneda.obj V := qP ≫ pV
    have hqToRCond : qX ≫ (φ ≫ r) = qV ≫ yoneda.map s := by
      calc
        qX ≫ (φ ≫ r) = (qX ≫ φ) ≫ r := by simp [Category.assoc]
        _ = (qP ≫ qBase) ≫ r := by rw [pullback.condition]
        _ = qP ≫ (qBase ≫ r) := by simp [Category.assoc]
        _ = qP ≫ (pullback.fst r (yoneda.map s) ≫ r) := rfl
        _ = qP ≫ (pV ≫ yoneda.map s) := by rw [pullback.condition]
        _ = qV ≫ yoneda.map s := by simp [qV, Category.assoc]
    let qToR : pullback φ qBase ⟶ R :=
      pullback.lift qX qV hqToRCond
    let rToP : R ⟶ P := pullback.lift (rX ≫ φ) rV (by
      calc
        (rX ≫ φ) ≫ r = rX ≫ (φ ≫ r) := by simp [Category.assoc]
        _ = rV ≫ yoneda.map s := pullback.condition)
    have hrToPFst : rToP ≫ qBase = rX ≫ φ := by
      exact pullback.lift_fst _ _ _
    have hrToPSnd : rToP ≫ pV = rV := by
      exact pullback.lift_snd _ _ _
    have hrToQCond : rX ≫ φ = rToP ≫ qBase := hrToPFst.symm
    let rToQ : R ⟶ pullback φ qBase := pullback.lift rX rToP hrToQCond
    have hqToRFst : qToR ≫ rX = qX := pullback.lift_fst _ _ _
    have hqToRSnd : qToR ≫ rV = qV := pullback.lift_snd _ _ _
    have hrToQFst : rToQ ≫ qX = rX := pullback.lift_fst _ _ _
    have hrToQSnd : rToQ ≫ qP = rToP := pullback.lift_snd _ _ _
    have hqToP : qToR ≫ rToP = qP := by
      apply pullback.hom_ext
      · calc
          qToR ≫ rToP ≫ qBase = qToR ≫ (rToP ≫ qBase) := rfl
          _ = qToR ≫ (rX ≫ φ) := congrArg (fun k => qToR ≫ k) hrToPFst
          _ = qToR ≫ rX ≫ φ := rfl
          _ = qX ≫ φ := congrArg (fun k => k ≫ φ) hqToRFst
          _ = qP ≫ qBase := pullback.condition
      · calc
          qToR ≫ rToP ≫ pV = qToR ≫ (rToP ≫ pV) := rfl
          _ = qToR ≫ rV := congrArg (fun k => qToR ≫ k) hrToPSnd
          _ = qV := hqToRSnd
          _ = qP ≫ pV := rfl
    let e : pullback φ qBase ≅ R :=
      { hom := qToR
        inv := rToQ
        hom_inv_id := by
          apply pullback.hom_ext
          · calc
              qToR ≫ rToQ ≫ qX = qToR ≫ (rToQ ≫ qX) := rfl
              _ = qToR ≫ rX := congrArg (fun k => qToR ≫ k) hrToQFst
              _ = qX := hqToRFst
          · calc
              qToR ≫ rToQ ≫ qP = qToR ≫ (rToQ ≫ qP) := rfl
              _ = qToR ≫ rToP := congrArg (fun k => qToR ≫ k) hrToQSnd
              _ = qP := hqToP
              _ = 𝟙 _ ≫ qP := by simp
        inv_hom_id := by
          apply pullback.hom_ext
          · calc
              rToQ ≫ qToR ≫ rX = rToQ ≫ (qToR ≫ rX) := rfl
              _ = rToQ ≫ qX := congrArg (fun k => rToQ ≫ k) hqToRFst
              _ = rX := hrToQFst
              _ = 𝟙 _ ≫ rX := by simp
          · calc
              rToQ ≫ qToR ≫ rV = rToQ ≫ (qToR ≫ rV) := rfl
              _ = rToQ ≫ qV := congrArg (fun k => rToQ ≫ k) hqToRSnd
              _ = rToQ ≫ qP ≫ pV := by rfl
              _ = rToP ≫ pV := by
                calc
                  rToQ ≫ qP ≫ pV = (rToQ ≫ qP) ≫ pV := (Category.assoc _ _ _).symm
                  _ = rToP ≫ pV := congrArg (fun k => k ≫ pV) hrToQSnd
              _ = rV := hrToPSnd
              _ = 𝟙 _ ≫ rV := by simp }
    exact compact_of_iso e.symm hQcompact
  exact htarget


universe w

/-- Postcomposing with a pointwise equivalence of pseudofunctors preserves and reflects
representability with any property `P`: representations transport along
`spaceRep_transport`, with the inverse equivalence in one direction. Ported from the
private lemma in `representability_for_artin_clauses_transport.lean` (normal cone folder),
generalized from maps out of a scheme stack to an arbitrary morphism. -/
private theorem isRepresentableWith_postcomp_equivalence_iff {F G G' : SchPseudofunctor.{u}}
    (m : F ⟶ G) (eG : G ⟶ G')
    (hG : ∀ S : Scheme.{u}ᵒᵖ, (eG.app ⟨S⟩).toFunctor.IsEquivalence)
    (P : BaseHomProperty.{u}) :
    IsRepresentableWith P m ↔ IsRepresentableWith P (m ≫ eG) := by
  classical
  haveI : ∀ a, (eG.app a).toFunctor.IsEquivalence := fun a => hG a.as
  let E := eG.equivalenceOfIsEquivalence
  have hEhom : E.hom = eG := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom eG
  have hei : ∀ b : Scheme.{u}ᵒᵖ, (E.inv.app ⟨b⟩).toFunctor.IsEquivalence := by
    intro b
    have η := Iso.mk (E.counit.inv.as.app ⟨b⟩) (E.counit.hom.as.app ⟨b⟩)
      (congrArg (fun z => z.as.app ⟨b⟩) E.counit.inv_hom_id)
      (congrArg (fun z => z.as.app ⟨b⟩) E.counit.hom_inv_id)
    have ε := Iso.mk (E.unit.inv.as.app ⟨b⟩) (E.unit.hom.as.app ⟨b⟩)
      (congrArg (fun z => z.as.app ⟨b⟩) E.unit.inv_hom_id)
      (congrArg (fun z => z.as.app ⟨b⟩) E.unit.hom_inv_id)
    apply Functor.IsEquivalence.mk' (E.hom.app ⟨b⟩).toFunctor
    · simpa using CategoryTheory.Cat.Hom.toNatIso η
    · simpa using CategoryTheory.Cat.Hom.toNatIso ε
  constructor
  · rintro ⟨hF, hGv, hR⟩
    refine ⟨hF, fun T => ?_, fun T t => ?_⟩
    · have : (E.inv.app ⟨op T⟩).toFunctor.IsEquivalence := hei (op T)
      exact @isGroupoid_of_reflects_iso (G'.obj ⟨op T⟩) (G.obj ⟨op T⟩)
        inferInstance inferInstance (E.inv.app ⟨op T⟩).toFunctor inferInstance (hGv T)
    · obtain ⟨R, hP⟩ := hR T (t ≫ E.inv)
      have hk : ∀ b : Scheme.{u}ᵒᵖ, (E.hom.app ⟨b⟩).toFunctor.FullyFaithful := fun b => by
        have := hG b
        rw [hEhom]
        exact Functor.FullyFaithful.ofFullyFaithful _
      let t₀ : (schemeStack T).toSchPseudofunctor ⟶ G' := t
      rw [← hEhom]
      refine ⟨spaceRep_transport (Iso.refl _)
        (α_ t₀ E.inv E.hom ≪≫ Bicategory.whiskerLeftIso t₀ E.counit ≪≫ ρ_ t₀) hk R, ?_⟩
      rw [spaceRep_transport_toBase]
      exact hP
  · rintro ⟨hF, hGv, hR⟩
    refine ⟨hF, fun T => ?_, fun T t => ?_⟩
    · have : (eG.app ⟨op T⟩).toFunctor.IsEquivalence := hG (op T)
      exact @isGroupoid_of_reflects_iso (G.obj ⟨op T⟩) (G'.obj ⟨op T⟩)
        inferInstance inferInstance (eG.app ⟨op T⟩).toFunctor inferInstance (hGv T)
    · obtain ⟨R, hP⟩ := hR T (t ≫ eG)
      have hk : ∀ b : Scheme.{u}ᵒᵖ, (E.inv.app ⟨b⟩).toFunctor.FullyFaithful := fun b => by
        have := hei b
        exact Functor.FullyFaithful.ofFullyFaithful _
      let t₀ : (schemeStack T).toSchPseudofunctor ⟶ G := t
      refine ⟨spaceRep_transport
        (α_ m eG E.inv ≪≫ Bicategory.whiskerLeftIso m (hEhom ▸ E.unit.symm) ≪≫ ρ_ m)
        (α_ t₀ eG E.inv ≪≫ Bicategory.whiskerLeftIso t₀ (hEhom ▸ E.unit.symm) ≪≫ ρ_ t₀) hk R, ?_⟩
      rw [spaceRep_transport_toBase]
      exact hP

/-- Precomposing with a pointwise equivalence of pseudofunctors preserves and reflects
representability with any property: forward is `IsRepresentableWith.comp_equivalence` for the
bicategory equivalence assembled from the pointwise equivalences (TauCeti), backward is the
same applied to the inverse equivalence followed by transport along the counit isomorphism. -/
private theorem isRepresentableWith_precomp_equivalence_iff {F' F G : SchPseudofunctor.{u}}
    (eF : F' ⟶ F) (hF : ∀ S : Scheme.{u}ᵒᵖ, (eF.app ⟨S⟩).toFunctor.IsEquivalence)
    (m : F ⟶ G) (P : BaseHomProperty.{u}) :
    IsRepresentableWith P (eF ≫ m) ↔ IsRepresentableWith P m := by
  haveI : ∀ a, (eF.app a).toFunctor.IsEquivalence := fun a => hF a.as
  let E := eF.equivalenceOfIsEquivalence
  constructor
  · intro h
    have h2 := IsRepresentableWith.comp_equivalence E.symm h
    refine isRepresentableWith_of_iso ?_ h2
    exact (Bicategory.associator E.inv E.hom m).symm ≪≫
      Bicategory.whiskerRightIso E.counit m ≪≫ Bicategory.leftUnitor m
  · intro h
    have h2 := IsRepresentableWith.comp_equivalence E h
    rwa [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h2

/-- Pulling back a diagonal along a pullback square pastes: for a pullback square
`k, p, φ, g` in presheaves and `a` into the self-pullback of `p`, the pullback of the diagonal
of `p` along `a` is isomorphic to the pullback of the diagonal of `φ` along the induced map.
Generalization (arbitrary presheaves) of the local `dg` pasting inside
`qcqs_stack_morphism_stability` below. -/
private noncomputable def pullback_diagonal_of_isPullback {W X Y Z : SchemePresheaf.{u}}
    {k : W ⟶ X} {p : W ⟶ Z} {φ : X ⟶ Y} {g : Z ⟶ Y} (hk : IsPullback k p φ g)
    {A : SchemePresheaf.{u}} (a : A ⟶ pullback p p) :
    pullback (pullback.diagonal p) a ≅ pullback (pullback.diagonal φ)
      (a ≫ pullback.map p p φ φ k k g hk.w.symm hk.w.symm) := by
  have cart : IsPullback k (pullback.diagonal p) (pullback.diagonal φ)
      (pullback.map p p φ φ k k g hk.w.symm hk.w.symm) := by
    have e₁ : pullback.map p p φ φ k k g hk.w.symm hk.w.symm ≫ pullback.fst _ _ =
        pullback.fst p p ≫ k := pullback.lift_fst _ _ _
    have e₂ : pullback.map p p φ φ k k g hk.w.symm hk.w.symm ≫ pullback.snd _ _ =
        pullback.snd p p ≫ k := pullback.lift_snd _ _ _
    refine ⟨⟨by apply pullback.hom_ext <;> simp [e₁, e₂]⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun c => c.snd ≫ pullback.fst p p) ?_ ?_ ?_⟩⟩
    · intro c
      simpa [e₁] using (c.condition =≫ pullback.fst _ _).symm
    · intro c
      have h₁ := c.condition =≫ pullback.fst _ _
      have h₂ := c.condition =≫ pullback.snd _ _
      simp [e₁, e₂] at h₁ h₂
      apply pullback.hom_ext
      · simp
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
        apply hk.hom_ext
        · rw [Category.assoc, Category.assoc, ← h₁, ← h₂]
        · simp [pullback.condition]
    · intro c l _ h₂
      rw [← h₂]
      simp
  exact ((IsPullback.of_hasPullback _ a).paste_horiz cart).isoPullback

/-- If `r` is quasi-separated and every pullback of `φ : X ⟶ Y` along a morphism from a
representable presheaf is quasi-separated, then the composite `φ ≫ r` is quasi-separated.
The proof adapts `isQuasiCompactHom_comp_of_pullbacks` above: on an affine test for the
diagonal of the composite, the relevant pullback of the diagonal of `r` has compact points
and an étale atlas by a scheme; finitely many affine charts cover it, and on each chart
quasi-separatedness of the pulled-back `φ` makes the diagonal pullback quasi-compact. -/
private theorem isQuasiSeparatedHom_comp_of_pullbacks {X Y : SchemePresheaf.{u}} {T : Scheme.{u}}
    (φ : X ⟶ Y) (r : Y ⟶ yoneda.obj T) (hX : IsAlgebraicSpace X)
    (hY : IsAlgebraicSpace Y)
    (hr : dmFiniteTypeProperStacks.IsQuasiSeparatedHom r)
    (hφ : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ Y),
      ∃ (W : SchemePresheaf.{u}) (k : W ⟶ X) (q : W ⟶ yoneda.obj Z),
        IsPullback k q φ z ∧ dmFiniteTypeProperStacks.IsQuasiSeparatedHom q) :
    dmFiniteTypeProperStacks.IsQuasiSeparatedHom (φ ≫ r) := by
  have hr' : ∀ (V : Scheme.{u}) (_ : IsAffine V) (a : yoneda.obj V ⟶ pullback r r),
      IsQuasiCompactHom (pullback.snd (pullback.diagonal r) a) := hr
  have pointsHomeomorph {F G : SchemePresheaf.{u}} (e : F ≅ G) :
      Points F ≃ₜ Points G := by
    refine Homeomorph.mk ⟨Points.map e.hom, Points.map e.inv, ?_, ?_⟩
      (HodgeAtoms.Stack.pointsMap_continuous e.hom)
      (HodgeAtoms.Stack.pointsMap_continuous e.inv)
    · intro x
      rw [← pointsMap_comp, e.hom_inv_id, pointsMap_id]
    · intro x
      rw [← pointsMap_comp, e.inv_hom_id, pointsMap_id]
  have compact_of_iso {F G : SchemePresheaf.{u}} (e : F ≅ G)
      (hG : CompactSpace (Points G)) : CompactSpace (Points F) := by
    let ePts := pointsHomeomorph e
    letI : CompactSpace (Points G) := hG
    exact Homeomorph.compactSpace ePts.symm
  have compact_of_qc {W : SchemePresheaf.{u}} {S : Scheme.{u}}
      (q : W ⟶ yoneda.obj S) (hq : IsQuasiCompactHom q) (hS : IsAffine S) :
      CompactSpace (Points W) := by
    have hPB : CompactSpace (Points (pullback q (yoneda.map (𝟙 S)))) :=
      hq S hS (𝟙 S)
    have hsq : IsPullback (𝟙 W) q q (𝟙 (yoneda.obj S)) := IsPullback.of_id_fst
    have e : W ≅ pullback q (yoneda.map (𝟙 S)) := by
      simpa using hsq.isoPullback
    exact compact_of_iso e hPB
  intro V hV a W hW s
  let aW : yoneda.obj W ⟶ pullback (φ ≫ r) (φ ≫ r) := yoneda.map s ≫ a
  let aY : yoneda.obj W ⟶ pullback r r :=
    pullback.lift (aW ≫ pullback.fst (φ ≫ r) (φ ≫ r) ≫ φ)
      (aW ≫ pullback.snd (φ ≫ r) (φ ≫ r) ≫ φ) (by
        have h := congrArg (aW ≫ ·)
          (pullback.condition (f := φ ≫ r) (g := φ ≫ r))
        simpa [Category.assoc] using h)
  let D : SchemePresheaf.{u} := pullback (pullback.diagonal r) aY
  let Dproj : D ⟶ yoneda.obj W := pullback.snd (pullback.diagonal r) aY
  let yD : D ⟶ Y := pullback.fst (pullback.diagonal r) aY
  have hyDf : yD = Dproj ≫ aY ≫ pullback.fst r r := by
    have h := congrArg (· ≫ pullback.fst r r)
      (pullback.condition (f := pullback.diagonal r) (g := aY))
    simpa [yD, Dproj] using h
  have hyDs : yD = Dproj ≫ aY ≫ pullback.snd r r := by
    have h := congrArg (· ≫ pullback.snd r r)
      (pullback.condition (f := pullback.diagonal r) (g := aY))
    simpa [yD, Dproj] using h
  have hDqc : IsQuasiCompactHom Dproj := hr' W hW aY
  have hDcompact : CompactSpace (Points D) := compact_of_qc Dproj hDqc hW
  have hDalg : IsAlgebraicSpace D := by
    have hpb : IsAlgebraicSpace (pullback r r) :=
      isAlgebraicSpace_pullback r r hY hY (IsAlgebraicSpace.yoneda_obj T)
    exact isAlgebraicSpace_pullback (pullback.diagonal r) aY hY
      (IsAlgebraicSpace.yoneda_obj W) hpb
  let b : D ⟶ pullback φ φ :=
    pullback.lift (Dproj ≫ aW ≫ pullback.fst (φ ≫ r) (φ ≫ r))
      (Dproj ≫ aW ≫ pullback.snd (φ ≫ r) (φ ≫ r)) (by
        have hf : (Dproj ≫ aW ≫ pullback.fst (φ ≫ r) (φ ≫ r)) ≫ φ = yD := by
          have h1 : aY ≫ pullback.fst r r =
              aW ≫ pullback.fst (φ ≫ r) (φ ≫ r) ≫ φ := pullback.lift_fst _ _ _
          calc (Dproj ≫ aW ≫ pullback.fst (φ ≫ r) (φ ≫ r)) ≫ φ
              = Dproj ≫ (aY ≫ pullback.fst r r) := by simp [Category.assoc, h1]
            _ = yD := by rw [← hyDf]
        have hs : (Dproj ≫ aW ≫ pullback.snd (φ ≫ r) (φ ≫ r)) ≫ φ = yD := by
          have h1 : aY ≫ pullback.snd r r =
              aW ≫ pullback.snd (φ ≫ r) (φ ≫ r) ≫ φ := pullback.lift_snd _ _ _
          calc (Dproj ≫ aW ≫ pullback.snd (φ ≫ r) (φ ≫ r)) ≫ φ
              = Dproj ≫ (aY ≫ pullback.snd r r) := by simp [Category.assoc, h1]
            _ = yD := by rw [← hyDs]
        rw [hf, hs])
  have hb_fst : b ≫ pullback.fst φ φ =
      Dproj ≫ aW ≫ pullback.fst (φ ≫ r) (φ ≫ r) := pullback.lift_fst _ _ _
  have hb_snd : b ≫ pullback.snd φ φ =
      Dproj ≫ aW ≫ pullback.snd (φ ≫ r) (φ ≫ r) := pullback.lift_snd _ _ _
  have hb_fstφ : b ≫ pullback.fst φ φ ≫ φ = yD := by
    have h1 : aY ≫ pullback.fst r r =
        aW ≫ pullback.fst (φ ≫ r) (φ ≫ r) ≫ φ := pullback.lift_fst _ _ _
    calc b ≫ pullback.fst φ φ ≫ φ = (b ≫ pullback.fst φ φ) ≫ φ :=
          (Category.assoc _ _ _).symm
      _ = (Dproj ≫ aW ≫ pullback.fst (φ ≫ r) (φ ≫ r)) ≫ φ := by rw [hb_fst]
      _ = Dproj ≫ (aY ≫ pullback.fst r r) := by simp [Category.assoc, h1]
      _ = yD := by rw [← hyDf]
  have hb_sndφ : b ≫ pullback.snd φ φ ≫ φ = yD := by
    have h1 : aY ≫ pullback.snd r r =
        aW ≫ pullback.snd (φ ≫ r) (φ ≫ r) ≫ φ := pullback.lift_snd _ _ _
    calc b ≫ pullback.snd φ φ ≫ φ = (b ≫ pullback.snd φ φ) ≫ φ :=
          (Category.assoc _ _ _).symm
      _ = (Dproj ≫ aW ≫ pullback.snd (φ ≫ r) (φ ≫ r)) ≫ φ := by rw [hb_snd]
      _ = Dproj ≫ (aY ≫ pullback.snd r r) := by simp [Category.assoc, h1]
      _ = yD := by rw [← hyDs]
  -- Étale atlas of `D` and a finite subcover of its (compact) points space, adapted from
  -- `isQuasiCompactHom_comp_of_pullbacks` above with `P := D`.
  let DAlg : AlgSpace.{u} := ⟨D, hDalg⟩
  obtain ⟨U, p, hpEt, hpSurj⟩ := algebraicSpace_hasEtaleAtlas DAlg
  have hpSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    refine ⟨hpEt.1, hpEt.2.1, ?_⟩
    intro Z z
    obtain ⟨R, hR⟩ := hpEt.2.2 Z z
    obtain ⟨π, hπ⟩ := hR
    refine ⟨R, π, ?_⟩
    letI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact inferInstance
  let A : SmoothAtlas (ofAlgSpace DAlg).toSchPseudofunctor :=
    ⟨U, p, hpSmooth, hpSurj⟩
  have hAtlasMap := points_atlas_and_space_agreement.2 A
  obtain ⟨eD⟩ := points_atlas_and_space_agreement.1 DAlg
  letI : CompactSpace (Points D) := hDcompact
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace DAlg)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace DAlg)
  have hStackPointsCompact :
      CompactSpace (dmFiniteTypeProperStacks.points (ofAlgSpace DAlg)) :=
    Homeomorph.compactSpace eD
  let fU : U → dmFiniteTypeProperStacks.points (ofAlgSpace DAlg) :=
    dmFiniteTypeProperStacks.pointOfScheme (ofAlgSpace DAlg) U p
  have hfOpen : IsOpenMap fU := hAtlasMap.2.1
  have hfSurj : Function.Surjective fU := hAtlasMap.2.2
  have hcover : (Set.univ : Set (dmFiniteTypeProperStacks.points (ofAlgSpace DAlg))) ⊆
      ⋃ i : U.affineCover.I₀,
        Set.range (fun x : U.affineCover.X i => fU (U.affineCover.f i x)) := by
    intro x _
    obtain ⟨u, rfl⟩ := hfSurj x
    let i := U.affineCover.idx u
    rcases U.affineCover.covers u with ⟨x, hx⟩
    exact Set.mem_iUnion.2 ⟨i, ⟨x, congrArg fU hx⟩⟩
  obtain ⟨cover, hcover⟩ := isCompact_univ.elim_finite_subcover
    (fun i : U.affineCover.I₀ =>
      Set.range (fun x : U.affineCover.X i => fU (U.affineCover.f i x)))
    (fun i => by
      have hUi : IsOpen (Set.range (U.affineCover.f i)) := by
        have : IsOpenImmersion (U.affineCover.f i) := U.affineCover.map_prop i
        exact (U.affineCover.f i).isOpenEmbedding.isOpen_range
      change IsOpen (Set.range (fU ∘ U.affineCover.f i))
      rw [Set.range_comp]
      exact hfOpen _ hUi)
    hcover
  let toStack : Points D → StackPoints (ofAlgSpace DAlg) :=
    Points.lift (fun a : FieldPoint D =>
      (Quot.mk _ ⟨a.S, a.isSpecOfField,
        (show ULift.{u + 1} (Discrete (D.obj (op a.S))) from ⟨⟨a.x⟩⟩)⟩ :
        StackPoints (ofAlgSpace DAlg))) (by
      rintro a b ⟨L, hL, i, j, h⟩
      have sub : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} D).obj (.mk (op L))} (p q : M ⟶ N),
          p = q := fun p q => Subsingleton.elim p q
      exact Quot.sound ⟨L, hL, i, j, ⟨⟨homOfEq D h, homOfEq D h.symm, sub _ _, sub _ _⟩⟩⟩)
  let fromStack : StackPoints (ofAlgSpace DAlg) → Points D :=
    Quot.lift (fun a => Points.mk (⟨a.S, a.isSpecOfField, pt D a.x⟩ : FieldPoint D)) (by
      rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
      exact Points.sound ⟨L, hL, i, j, hom_eq D e.hom⟩)
  have hleft : Function.LeftInverse fromStack toStack := by
    refine Points.ind fun a => ?_
    change fromStack (toStack (Points.mk a)) = Points.mk a
    cases a
    dsimp only [toStack, fromStack]
    erw [Points.lift_mk] <;> rfl
  have schemePoint_map {S R : Scheme.{u}} (g : S ⟶ R) (x : S) :
      Points.map (yoneda.map g) (schemePoint S x) = schemePoint R (g x) := by
    simp only [schemePoint_eq, Points.map_mk]
    refine Points.sound ⟨Spec (S.residueField x),
      ⟨S.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      Spec.map (g.residueFieldMap x), ?_⟩
    simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
      Category.id_comp]
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g x).symm
  have htoStack_map {S : Scheme.{u}}
      (t : StackInGroupoids.Hom (schemeStack S) (ofAlgSpace DAlg)) (y : S) :
      toStack (Points.map (homOfStrongTrans t) (schemePoint S y)) =
        StackPoints.ofScheme t y := by
    let a := homOfStrongTrans t
    simp only [schemePoint_eq, Points.map_mk]
    change toStack (Points.mk ⟨Spec (S.residueField y),
      ⟨S.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      a.app (op (Spec (S.residueField y))) (S.fromSpecResidueField y)⟩) =
      Quot.mk _ ⟨Spec (S.residueField y),
        ⟨S.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        ⟨⟨DAlg.obj.map (S.fromSpecResidueField y).op (a.app (op S) (𝟙 S))⟩⟩⟩
    have hnat := NatTrans.naturality_apply a (S.fromSpecResidueField y).op (𝟙 S)
    have hcomp : (yoneda.obj S).map (S.fromSpecResidueField y).op (𝟙 S) =
        S.fromSpecResidueField y := by
      change S.fromSpecResidueField y ≫ 𝟙 S = S.fromSpecResidueField y
      exact Category.comp_id _
    rw [hcomp] at hnat
    dsimp only [toStack]
    erw [Points.lift_mk, hnat] <;> rfl
  have hchart (i : U.affineCover.I₀) (x : U.affineCover.X i) :
      toStack (Points.map
        (yoneda.map (U.affineCover.f i) ≫ homOfStrongTrans p)
        (schemePoint (U.affineCover.X i) x)) = fU (U.affineCover.f i x) := by
    have hpoint :
        Points.map (yoneda.map (U.affineCover.f i) ≫ homOfStrongTrans p)
            (schemePoint (U.affineCover.X i) x) =
          Points.map (homOfStrongTrans p) (schemePoint U (U.affineCover.f i x)) := by
      rw [pointsMap_comp, schemePoint_map]
    rw [hpoint]
    exact htoStack_map p (U.affineCover.f i x)
  let chartP (i : U.affineCover.I₀) :
      yoneda.obj (U.affineCover.X i) ⟶ D :=
    yoneda.map (U.affineCover.f i) ≫ homOfStrongTrans p
  have hcoverP : (Set.univ : Set (Points D)) ⊆
      ⋃ i ∈ cover, Set.range (fun x : U.affineCover.X i =>
        Points.map (chartP i) (schemePoint (U.affineCover.X i) x)) := by
    intro x _
    have hmem := hcover (Set.mem_univ (toStack x))
    rcases Set.mem_iUnion.mp hmem with ⟨i, hmem⟩
    rcases Set.mem_iUnion.mp hmem with ⟨hi, hmem⟩
    rcases hmem with ⟨u, hu⟩
    have hstackEq : toStack x = toStack
        (Points.map (chartP i) (schemePoint (U.affineCover.X i) u)) :=
      hu.symm.trans (hchart i u).symm
    have hpointEq : x = Points.map (chartP i)
        (schemePoint (U.affineCover.X i) u) := by
      calc
        x = fromStack (toStack x) := (hleft x).symm
        _ = fromStack (toStack
            (Points.map (chartP i) (schemePoint (U.affineCover.X i) u))) :=
          congrArg fromStack hstackEq
        _ = _ := hleft _
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hi, ⟨u, hpointEq.symm⟩⟩⟩
  have hQcompact : CompactSpace (Points (pullback (pullback.diagonal φ) b)) :=
    compact_points_pullback_of_finite_cover
      (S := fun i : U.affineCover.I₀ => U.affineCover.X i)
      chartP cover (fun _ => inferInstance) hcoverP (by
        intro i
        let zi : yoneda.obj (U.affineCover.X i) ⟶ pullback φ φ := chartP i ≫ b
        have hzif : zi ≫ pullback.fst φ φ ≫ φ = chartP i ≫ yD := by
          calc zi ≫ pullback.fst φ φ ≫ φ = chartP i ≫ (b ≫ pullback.fst φ φ ≫ φ) := by
                simp [zi, Category.assoc]
            _ = chartP i ≫ yD := by rw [hb_fstφ]
        have hzIs : zi ≫ pullback.snd φ φ ≫ φ = chartP i ≫ yD := by
          calc zi ≫ pullback.snd φ φ ≫ φ = chartP i ≫ (b ≫ pullback.snd φ φ ≫ φ) := by
                simp [zi, Category.assoc]
            _ = chartP i ≫ yD := by rw [hb_sndφ]
        obtain ⟨Wφ, kφ, qφ, hpbφ, hQSφ⟩ :=
          hφ (U.affineCover.X i) (zi ≫ pullback.fst φ φ ≫ φ)
        let l1 : yoneda.obj (U.affineCover.X i) ⟶ Wφ :=
          hpbφ.lift (zi ≫ pullback.fst φ φ) (𝟙 _) (by simp)
        let l2 : yoneda.obj (U.affineCover.X i) ⟶ Wφ :=
          hpbφ.lift (zi ≫ pullback.snd φ φ) (𝟙 _) (by
            simp only [Category.id_comp]
            rw [Category.assoc, hzIs, hzif])
        let pairφ : yoneda.obj (U.affineCover.X i) ⟶ pullback qφ qφ :=
          pullback.lift l1 l2 (by simp [l1, l2])
        have hQSφ' : ∀ (V' : Scheme.{u}) (_ : IsAffine V')
            (a' : yoneda.obj V' ⟶ pullback qφ qφ),
            IsQuasiCompactHom (pullback.snd (pullback.diagonal qφ) a') := hQSφ
        have hQCφ := hQSφ' _ inferInstance pairφ
        refine ⟨pullback (pullback.diagonal φ) zi, pullback.fst _ _, pullback.snd _ _,
          IsPullback.of_hasPullback _ _, ?_⟩
        intro V' hV' s'
        have e1 : pullback (pullback.snd (pullback.diagonal φ) zi) (yoneda.map s') ≅
            pullback (pullback.diagonal φ) (yoneda.map s' ≫ zi) :=
          pullbackLeftPullbackSndIso _ zi (yoneda.map s')
        have hmapEq : yoneda.map s' ≫ zi =
            (yoneda.map s' ≫ pairφ) ≫ pullback.map qφ qφ φ φ kφ kφ
              (zi ≫ pullback.fst φ φ ≫ φ) hpbφ.w.symm hpbφ.w.symm := by
          apply pullback.hom_ext
          · simp [pairφ, l1, zi]
          · simp [pairφ, l2, zi]
        have e2 : pullback (pullback.diagonal φ) (yoneda.map s' ≫ zi) ≅
            pullback (pullback.diagonal φ)
              ((yoneda.map s' ≫ pairφ) ≫ pullback.map qφ qφ φ φ kφ kφ
                (zi ≫ pullback.fst φ φ ≫ φ) hpbφ.w.symm hpbφ.w.symm) :=
          pullback.congrHom rfl hmapEq
        have e3 : pullback (pullback.diagonal φ)
              ((yoneda.map s' ≫ pairφ) ≫ pullback.map qφ qφ φ φ kφ kφ
                (zi ≫ pullback.fst φ φ ≫ φ) hpbφ.w.symm hpbφ.w.symm) ≅
            pullback (pullback.diagonal qφ) (yoneda.map s' ≫ pairφ) :=
          (pullback_diagonal_of_isPullback hpbφ (yoneda.map s' ≫ pairφ)).symm
        have e4 : pullback (pullback.diagonal qφ) (yoneda.map s' ≫ pairφ) ≅
            pullback (pullback.snd (pullback.diagonal qφ) pairφ) (yoneda.map s') :=
          (pullbackLeftPullbackSndIso _ pairφ (yoneda.map s')).symm
        exact compact_of_iso (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4) (hQCφ V' hV' s'))
  -- Identify `pullback (diagonal φ) b` with `pullback (diagonal (φ ≫ r)) aW`.
  have haY_fst : aY ≫ pullback.fst r r =
      aW ≫ pullback.fst (φ ≫ r) (φ ≫ r) ≫ φ := pullback.lift_fst _ _ _
  have haY_snd : aY ≫ pullback.snd r r =
      aW ≫ pullback.snd (φ ≫ r) (φ ≫ r) ≫ φ := pullback.lift_snd _ _ _
  have hCond1 : pullback.fst (pullback.diagonal φ) b ≫ pullback.diagonal φ =
      pullback.snd (pullback.diagonal φ) b ≫ b := pullback.condition
  have hCond2 : pullback.fst (pullback.diagonal (φ ≫ r)) aW ≫
        pullback.diagonal (φ ≫ r) =
      pullback.snd (pullback.diagonal (φ ≫ r)) aW ≫ aW := pullback.condition
  have hE2 : CompactSpace (Points (pullback (pullback.diagonal (φ ≫ r)) aW)) := by
    refine compact_of_iso ?_ hQcompact
    let f1 : pullback (pullback.diagonal φ) b ⟶
        pullback (pullback.diagonal (φ ≫ r)) aW :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Dproj) (by
        apply pullback.hom_ext
        · simp only [Category.assoc, ← hb_fst, pullback.diagonal_fst, Category.comp_id]
          calc pullback.fst _ _
              = (pullback.fst _ _ ≫ pullback.diagonal φ) ≫ pullback.fst φ φ := by simp
            _ = pullback.snd _ _ ≫ b ≫ pullback.fst φ φ := by
                rw [hCond1, Category.assoc]
        · simp only [Category.assoc, ← hb_snd, pullback.diagonal_snd, Category.comp_id]
          calc pullback.fst _ _
              = (pullback.fst _ _ ≫ pullback.diagonal φ) ≫ pullback.snd φ φ := by simp
            _ = pullback.snd _ _ ≫ b ≫ pullback.snd φ φ := by
                rw [hCond1, Category.assoc])
    let dLift : pullback (pullback.diagonal (φ ≫ r)) aW ⟶ D :=
      pullback.lift (pullback.fst _ _ ≫ φ) (pullback.snd _ _) (by
        apply pullback.hom_ext
        · simp only [Category.assoc, haY_fst, pullback.diagonal_fst, Category.comp_id]
          calc pullback.fst _ _ ≫ φ
              = (pullback.fst _ _ ≫ pullback.diagonal (φ ≫ r)) ≫
                  pullback.fst (φ ≫ r) (φ ≫ r) ≫ φ := by simp [Category.assoc]
            _ = pullback.snd _ _ ≫ aW ≫ pullback.fst (φ ≫ r) (φ ≫ r) ≫ φ := by
                rw [hCond2]; simp [Category.assoc]
        · simp only [Category.assoc, haY_snd, pullback.diagonal_snd, Category.comp_id]
          calc pullback.fst _ _ ≫ φ
              = (pullback.fst _ _ ≫ pullback.diagonal (φ ≫ r)) ≫
                  pullback.snd (φ ≫ r) (φ ≫ r) ≫ φ := by simp [Category.assoc]
            _ = pullback.snd _ _ ≫ aW ≫ pullback.snd (φ ≫ r) (φ ≫ r) ≫ φ := by
                rw [hCond2]; simp [Category.assoc])
    have hdLift_fst : dLift ≫ pullback.fst (pullback.diagonal r) aY =
        pullback.fst _ _ ≫ φ := pullback.lift_fst _ _ _
    have hdLift_snd : dLift ≫ pullback.snd (pullback.diagonal r) aY =
        pullback.snd _ _ := pullback.lift_snd _ _ _
    let f2 : pullback (pullback.diagonal (φ ≫ r)) aW ⟶
        pullback (pullback.diagonal φ) b :=
      pullback.lift (pullback.fst _ _) dLift (by
        apply pullback.hom_ext
        · simp only [Category.assoc, hb_fst, reassoc_of% hdLift_snd, Dproj]
          calc pullback.fst _ _ ≫ pullback.diagonal φ ≫ pullback.fst φ φ
              = pullback.fst _ _ := by simp
            _ = (pullback.fst _ _ ≫ pullback.diagonal (φ ≫ r)) ≫
                  pullback.fst (φ ≫ r) (φ ≫ r) := by simp
            _ = pullback.snd _ _ ≫ aW ≫ pullback.fst (φ ≫ r) (φ ≫ r) := by
                rw [hCond2, Category.assoc]
        · simp only [Category.assoc, hb_snd, reassoc_of% hdLift_snd, Dproj]
          calc pullback.fst _ _ ≫ pullback.diagonal φ ≫ pullback.snd φ φ
              = pullback.fst _ _ := by simp
            _ = (pullback.fst _ _ ≫ pullback.diagonal (φ ≫ r)) ≫
                  pullback.snd (φ ≫ r) (φ ≫ r) := by simp
            _ = pullback.snd _ _ ≫ aW ≫ pullback.snd (φ ≫ r) (φ ≫ r) := by
                rw [hCond2, Category.assoc])
    have hf1_fst : f1 ≫ pullback.fst (pullback.diagonal (φ ≫ r)) aW =
        pullback.fst (pullback.diagonal φ) b := pullback.lift_fst _ _ _
    have hf1_snd : f1 ≫ pullback.snd (pullback.diagonal (φ ≫ r)) aW =
        pullback.snd (pullback.diagonal φ) b ≫ Dproj := pullback.lift_snd _ _ _
    have hf2_fst : f2 ≫ pullback.fst (pullback.diagonal φ) b =
        pullback.fst (pullback.diagonal (φ ≫ r)) aW := pullback.lift_fst _ _ _
    have hf2_snd : f2 ≫ pullback.snd (pullback.diagonal φ) b = dLift :=
      pullback.lift_snd _ _ _
    have hfstφ : pullback.fst (pullback.diagonal φ) b ≫ φ =
        pullback.snd (pullback.diagonal φ) b ≫
          pullback.fst (pullback.diagonal r) aY := by
      calc pullback.fst _ _ ≫ φ
          = (pullback.fst _ _ ≫ pullback.diagonal φ) ≫ pullback.snd φ φ ≫ φ := by
            simp [Category.assoc]
        _ = pullback.snd _ _ ≫ pullback.fst (pullback.diagonal r) aY := by
            rw [hCond1]; simp [Category.assoc, hb_sndφ, yD]
    refine ⟨f2, f1, ?_, ?_⟩
    · apply pullback.hom_ext <;>
        simp [Category.assoc, hf1_fst, hf1_snd, hf2_fst, reassoc_of% hf2_snd, hdLift_snd, Dproj]
    · apply pullback.hom_ext
      · simp [Category.assoc, hf2_fst, hf1_fst, reassoc_of% hf1_fst]
      · exact pullback.hom_ext
          (by simp [Category.assoc, reassoc_of% hf2_snd, hdLift_fst,
            reassoc_of% hf1_fst, hfstφ])
          (by simp [Category.assoc, reassoc_of% hf2_snd, hdLift_snd, hf1_snd, Dproj])
  have e1 : pullback (pullback.snd (pullback.diagonal (φ ≫ r)) a) (yoneda.map s) ≅
      pullback (pullback.diagonal (φ ≫ r)) aW :=
    pullbackLeftPullbackSndIso _ a (yoneda.map s)
  exact compact_of_iso e1 hE2

/-- Quasi-compact and quasi-separated morphisms of pseudofunctors are invariant under equivalence
of source and target and stable under composition; on the projections `X ⟶ h_T` that test them,
quasi-separatedness is stable under base change, both notions descend along fppf covers of
`T`, and quasi-separatedness does not depend on the representing algebraic space. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.qcqs_stack_morphism_stability"]
theorem qcqs_stack_morphism_stability :
    (∀ {F F' G G' : SchPseudofunctor.{u}} (eF : F' ⟶ F) (eG : G ⟶ G')
      (_ : ∀ S : Scheme.{u}ᵒᵖ, (eF.app ⟨S⟩).toFunctor.IsEquivalence)
      (_ : ∀ S : Scheme.{u}ᵒᵖ, (eG.app ⟨S⟩).toFunctor.IsEquivalence)
      (m : F ⟶ G),
      (dmFiniteTypeProperStacks.IsQuasiCompactStackHom m ↔
        dmFiniteTypeProperStacks.IsQuasiCompactStackHom (eF ≫ m ≫ eG)) ∧
      (dmFiniteTypeProperStacks.IsQuasiSeparatedStackHom m ↔
        dmFiniteTypeProperStacks.IsQuasiSeparatedStackHom (eF ≫ m ≫ eG))) ∧
    (∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H),
      dmFiniteTypeProperStacks.IsQuasiCompactStackHom f →
        dmFiniteTypeProperStacks.IsQuasiCompactStackHom g →
          dmFiniteTypeProperStacks.IsQuasiCompactStackHom (f ≫ g)) ∧
    (∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H),
      dmFiniteTypeProperStacks.IsQuasiSeparatedStackHom f →
        dmFiniteTypeProperStacks.IsQuasiSeparatedStackHom g →
          dmFiniteTypeProperStacks.IsQuasiSeparatedStackHom (f ≫ g)) ∧
    (∀ {X : SchemePresheaf.{u}} {T T' : Scheme.{u}} (q : X ⟶ yoneda.obj T) (s : T' ⟶ T),
      dmFiniteTypeProperStacks.IsQuasiSeparatedHom q →
        dmFiniteTypeProperStacks.IsQuasiSeparatedHom (pullback.snd q (yoneda.map s))) ∧
    (∀ {X : SchemePresheaf.{u}} {U T : Scheme.{u}} (q : X ⟶ yoneda.obj T) (v : U ⟶ T),
      Flat v → Surjective v → LocallyOfFinitePresentation v →
      IsQuasiCompactHom (pullback.snd q (yoneda.map v)) → IsQuasiCompactHom q) ∧
    (∀ {X : SchemePresheaf.{u}} {U T : Scheme.{u}} (q : X ⟶ yoneda.obj T) (v : U ⟶ T),
      Flat v → Surjective v → LocallyOfFinitePresentation v →
      dmFiniteTypeProperStacks.IsQuasiSeparatedHom (pullback.snd q (yoneda.map v)) →
      dmFiniteTypeProperStacks.IsQuasiSeparatedHom q) ∧
    (∀ {F G : SchPseudofunctor.{u}} {f : F ⟶ G} {T : Scheme.{u}}
      {t : (schemeStack T).toSchPseudofunctor ⟶ G} (R R' : SpaceRep f t),
      dmFiniteTypeProperStacks.IsQuasiSeparatedHom R.toBase ↔
        dmFiniteTypeProperStacks.IsQuasiSeparatedHom R'.toBase) := by
  classical
  have pcomp : ∀ {A B C : SchemePresheaf.{u}} (φ : A ⟶ B) (ψ : B ⟶ C)
      (x : Points A), Points.map (φ ≫ ψ) x = Points.map ψ (Points.map φ x) :=
    fun φ ψ x => pointsMap_comp φ ψ x
  have pid : ∀ (A : SchemePresheaf.{u}) (x : Points A), Points.map (𝟙 A) x = x :=
    fun A x => pointsMap_id A x
  have pcont : ∀ {A B : SchemePresheaf.{u}} (φ : A ⟶ B), Continuous (Points.map φ) := by
    intro A B φ
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    have hcomp : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
        fun y => Points.map (u ≫ φ) (schemePoint U y) :=
      funext fun y => (pcomp u φ _).symm
    rw [hcomp]
    exact continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
  have compactIso {A B : SchemePresheaf.{u}} (e : A ≅ B) :
      CompactSpace (Points A) ↔ CompactSpace (Points B) := by
    let h : Points A ≃ₜ Points B :=
      Homeomorph.mk ⟨Points.map e.hom, Points.map e.inv,
        fun x => by rw [← pcomp, e.hom_inv_id, pid],
        fun x => by rw [← pcomp, e.inv_hom_id, pid]⟩ (pcont e.hom) (pcont e.inv)
    exact ⟨fun hA => @Homeomorph.compactSpace _ _ _ _ hA h,
      fun hB => @Homeomorph.compactSpace _ _ _ _ hB h.symm⟩
  have dg : ∀ {T T' : Scheme.{u}} {X P : SchemePresheaf.{u}}
      {p : P ⟶ yoneda.obj T'} {k : P ⟶ X} {φ : X ⟶ yoneda.obj T}
      {g : yoneda.obj T' ⟶ yoneda.obj T} (hk : IsPullback k p φ g)
      {A : SchemePresheaf.{u}} (a : A ⟶ pullback p p),
      pullback (pullback.diagonal p) a ≅ pullback (pullback.diagonal φ)
        (a ≫ pullback.map p p φ φ k k g hk.w.symm hk.w.symm) := by
    intro T T' X P p k φ g hk A a
    have cart : IsPullback k (pullback.diagonal p) (pullback.diagonal φ)
        (pullback.map p p φ φ k k g hk.w.symm hk.w.symm) := by
      have e₁ : pullback.map p p φ φ k k g hk.w.symm hk.w.symm ≫ pullback.fst _ _ =
          pullback.fst p p ≫ k := pullback.lift_fst _ _ _
      have e₂ : pullback.map p p φ φ k k g hk.w.symm hk.w.symm ≫ pullback.snd _ _ =
          pullback.snd p p ≫ k := pullback.lift_snd _ _ _
      refine ⟨⟨by apply pullback.hom_ext <;> simp [e₁, e₂]⟩,
        ⟨PullbackCone.IsLimit.mk _ (fun c => c.snd ≫ pullback.fst p p) ?_ ?_ ?_⟩⟩
      · intro c
        simpa [e₁] using (c.condition =≫ pullback.fst _ _).symm
      · intro c
        have h₁ := c.condition =≫ pullback.fst _ _
        have h₂ := c.condition =≫ pullback.snd _ _
        simp [e₁, e₂] at h₁ h₂
        apply pullback.hom_ext
        · simp
        · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
          apply hk.hom_ext
          · rw [Category.assoc, Category.assoc, ← h₁, ← h₂]
          · simp [pullback.condition]
      · intro c l _ h₂
        rw [← h₂]
        simp
    exact ((IsPullback.of_hasPullback _ a).paste_horiz cart).isoPullback
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F F' G G' eF eG hF hG m
    refine ⟨?_, ?_⟩
    · exact (isRepresentableWith_postcomp_equivalence_iff m eG hG IsQuasiCompactHom).trans
        (isRepresentableWith_precomp_equivalence_iff eF hF (m ≫ eG) IsQuasiCompactHom).symm
    · change IsRepresentableWith dmFiniteTypeProperStacks.IsQuasiSeparatedHom m ↔
        IsRepresentableWith dmFiniteTypeProperStacks.IsQuasiSeparatedHom (eF ≫ m ≫ eG)
      exact (isRepresentableWith_postcomp_equivalence_iff m eG hG
        dmFiniteTypeProperStacks.IsQuasiSeparatedHom).trans
        (isRepresentableWith_precomp_equivalence_iff eF hF (m ≫ eG)
          dmFiniteTypeProperStacks.IsQuasiSeparatedHom).symm
  · intro F G H f g hf hg
    have hfTrue : IsRepresentableWith (fun _ _ _ => True) f := by
      refine ⟨hf.1, hf.2.1, fun T t => ?_⟩
      obtain ⟨R, -⟩ := hf.2.2 T t
      exact ⟨R, trivial⟩
    refine ⟨hf.1, hg.2.1, fun T t => ?_⟩
    obtain ⟨Rg, hRg⟩ := hg.2.2 T t
    obtain ⟨Q⟩ := compositeRepresentation_of_representable f g hfTrue T t Rg
    let φ : Q.space ⟶ Rg.space :=
      { app := fun b => TypeCat.ofHom fun x =>
          Rg.pointOf ((compFibreToBase f g t b).obj (Q.objOf x))
        naturality := by
          intro b b' v
          apply ConcreteCategory.hom_ext
          intro x
          change Rg.pointOf ((compFibreToBase f g t b').obj (Q.objOf (Q.space.map v x))) =
            Rg.space.map v (Rg.pointOf ((compFibreToBase f g t b).obj (Q.objOf x)))
          rw [← Rg.pointOf_restrict]
          apply (Rg.pointOf_eq_iff).2
          exact ⟨(compFibreToBase f g t b').mapIso ((Q.naturality v).app
            (show ULift.{u + 1} (Discrete (Q.space.obj b)) from ⟨⟨x⟩⟩)) ≪≫
            compFibreToBaseRestrict.{u, u + 1} f g t v (Q.objOf x)⟩ }
    have hfact : Q.toBase = φ ≫ Rg.toBase := by
      ext b x
      obtain ⟨e⟩ := (Rg.pointOf_eq_iff
        (c := Rg.objOf (Rg.pointOf ((compFibreToBase f g t b).obj (Q.objOf x))))
        (d := (compFibreToBase f g t b).obj (Q.objOf x))).1 (Rg.pointOf_objOf _)
      exact (hom_eq (yoneda.obj T) e.hom.snd).symm
    have hφ : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ Rg.space),
        ∃ (W : SchemePresheaf.{u}) (k : W ⟶ Q.space) (q : W ⟶ yoneda.obj Z),
          IsPullback k q φ z ∧ IsQuasiCompactHom q := by
      intro Z z
      let x₀ : Rg.space.obj (op Z) := z.app (op Z) (𝟙 Z)
      let c₀ := Rg.objOf x₀
      obtain ⟨S, hS⟩ := hf.2.2 Z (pointTrans G Z c₀.fst)
      have hzs : ∀ (b : Scheme.{u}ᵒᵖ) (s : b.unop ⟶ Z),
          z.app b s = Rg.space.map (show op Z ⟶ b from s.op) x₀ := fun b s => by
        have h := NatTrans.naturality_apply z (show op Z ⟶ b from s.op)
          (show (yoneda.obj Z).obj (op Z) from 𝟙 Z)
        refine Eq.trans ?_ h
        exact congrArg (z.app b) (Category.comp_id s).symm
      let k : S.space ⟶ Q.space :=
        { app := fun b => TypeCat.ofHom fun y =>
            Q.pointOf (baseChangeToComp f g t c₀ (S.objOf y))
          naturality := by
            intro b b' v
            apply ConcreteCategory.hom_ext
            intro y
            change Q.pointOf (baseChangeToComp f g t c₀ (S.objOf (S.space.map v y))) =
              Q.space.map v (Q.pointOf (baseChangeToComp f g t c₀ (S.objOf y)))
            rw [← Q.pointOf_restrict]
            apply (Q.pointOf_eq_iff).2
            obtain ⟨e₂⟩ := baseChangeToComp_iso c₀ (show
              S.objOf (S.space.map v y) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
                f (pointTrans G Z c₀.fst) v).obj (S.objOf y) from (S.naturality v).app
              (show ULift.{u + 1} (Discrete (S.space.obj b)) from ⟨⟨y⟩⟩))
            obtain ⟨e₃⟩ := baseChangeToComp_restrict f g t c₀ v (S.objOf y)
            exact ⟨e₂ ≪≫ e₃⟩ }
      refine ⟨S.space, k, S.toBase, ?_, hS⟩
      apply IsPullback.of_forall_isPullback_app
      intro b
      rw [Types.isPullback_iff]
      refine ⟨?_, ?_, ?_⟩
      · apply ConcreteCategory.hom_ext
        intro y
        change Rg.pointOf ((compFibreToBase f g t b).obj
            (Q.objOf (Q.pointOf (baseChangeToComp f g t c₀ (S.objOf y))))) =
          z.app b (pt (yoneda.obj Z) (T := b.unop) (S.objOf y).snd)
        rw [hzs, ← Rg.pointOf_objOf (x := x₀), ← Rg.pointOf_restrict]
        obtain ⟨e⟩ := compFibreToBase_baseChangeToComp c₀ (S.objOf y)
        obtain ⟨ec⟩ := (Q.pointOf_eq_iff
          (c := Q.objOf (Q.pointOf (baseChangeToComp f g t c₀ (S.objOf y))))
          (d := baseChangeToComp f g t c₀ (S.objOf y))).1 (Q.pointOf_objOf _)
        exact (Rg.pointOf_eq_iff).2
          ⟨(compFibreToBase f g t b).mapIso ec ≪≫ e⟩
      · rintro y y' ⟨h₁, h₂⟩
        obtain ⟨e⟩ := (Q.pointOf_eq_iff).1 h₁
        obtain ⟨e'⟩ := baseChangeToComp_reflect Rg hf.2.1 c₀ h₂ e
        have h3 := (S.pointOf_eq_iff).2 ⟨e'⟩
        exact (S.pointOf_objOf y).symm.trans (h3.trans (S.pointOf_objOf y'))
      · intro ξ s hξs
        have h₀ : Rg.pointOf ((compFibreToBase f g t b).obj (Q.objOf ξ)) =
            Rg.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t
              (show op Z ⟶ b from s.op)).obj c₀) := by
          rw [Rg.pointOf_restrict, Rg.pointOf_objOf, ← hzs]
          exact hξs
        obtain ⟨e⟩ := (Rg.pointOf_eq_iff).1 h₀
        obtain ⟨d, hd, ⟨i⟩⟩ := exists_baseChangeToComp_iso c₀ (Q.objOf ξ) s e
        obtain ⟨j⟩ := (S.pointOf_eq_iff (c := S.objOf (S.pointOf d)) (d := d)).1
          (S.pointOf_objOf _)
        refine ⟨S.pointOf d, ?_, ?_⟩
        · obtain ⟨j'⟩ := baseChangeToComp_iso c₀ j
          exact ((Q.pointOf_eq_iff).2 ⟨j' ≪≫ i⟩).trans (Q.pointOf_objOf ξ)
        · exact (hom_eq (yoneda.obj Z) (T := b.unop) j.hom.snd).trans hd
    have hcompQC : IsQuasiCompactHom (φ ≫ Rg.toBase) :=
      isQuasiCompactHom_comp_of_pullbacks φ Rg.toBase Q.isAlgebraicSpace
        Rg.isAlgebraicSpace hRg hφ
    rw [← hfact] at hcompQC
    exact ⟨Q, hcompQC⟩
  · intro F G H f g hf hg
    have hfTrue : IsRepresentableWith (fun _ _ _ => True) f := by
      refine ⟨hf.1, hf.2.1, fun T t => ?_⟩
      obtain ⟨R, -⟩ := hf.2.2 T t
      exact ⟨R, trivial⟩
    refine ⟨hf.1, hg.2.1, fun T t => ?_⟩
    obtain ⟨Rg, hRg⟩ := hg.2.2 T t
    obtain ⟨Q⟩ := compositeRepresentation_of_representable f g hfTrue T t Rg
    let φ : Q.space ⟶ Rg.space :=
      { app := fun b => TypeCat.ofHom fun x =>
          Rg.pointOf ((compFibreToBase f g t b).obj (Q.objOf x))
        naturality := by
          intro b b' v
          apply ConcreteCategory.hom_ext
          intro x
          change Rg.pointOf ((compFibreToBase f g t b').obj (Q.objOf (Q.space.map v x))) =
            Rg.space.map v (Rg.pointOf ((compFibreToBase f g t b).obj (Q.objOf x)))
          rw [← Rg.pointOf_restrict]
          apply (Rg.pointOf_eq_iff).2
          exact ⟨(compFibreToBase f g t b').mapIso ((Q.naturality v).app
            (show ULift.{u + 1} (Discrete (Q.space.obj b)) from ⟨⟨x⟩⟩)) ≪≫
            compFibreToBaseRestrict.{u, u + 1} f g t v (Q.objOf x)⟩ }
    have hfact : Q.toBase = φ ≫ Rg.toBase := by
      ext b x
      obtain ⟨e⟩ := (Rg.pointOf_eq_iff
        (c := Rg.objOf (Rg.pointOf ((compFibreToBase f g t b).obj (Q.objOf x))))
        (d := (compFibreToBase f g t b).obj (Q.objOf x))).1 (Rg.pointOf_objOf _)
      exact (hom_eq (yoneda.obj T) e.hom.snd).symm
    have hφ : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ Rg.space),
        ∃ (W : SchemePresheaf.{u}) (k : W ⟶ Q.space) (q : W ⟶ yoneda.obj Z),
          IsPullback k q φ z ∧ dmFiniteTypeProperStacks.IsQuasiSeparatedHom q := by
      intro Z z
      let x₀ : Rg.space.obj (op Z) := z.app (op Z) (𝟙 Z)
      let c₀ := Rg.objOf x₀
      obtain ⟨S, hS⟩ := hf.2.2 Z (pointTrans G Z c₀.fst)
      have hzs : ∀ (b : Scheme.{u}ᵒᵖ) (s : b.unop ⟶ Z),
          z.app b s = Rg.space.map (show op Z ⟶ b from s.op) x₀ := fun b s => by
        have h := NatTrans.naturality_apply z (show op Z ⟶ b from s.op)
          (show (yoneda.obj Z).obj (op Z) from 𝟙 Z)
        refine Eq.trans ?_ h
        exact congrArg (z.app b) (Category.comp_id s).symm
      let k : S.space ⟶ Q.space :=
        { app := fun b => TypeCat.ofHom fun y =>
            Q.pointOf (baseChangeToComp f g t c₀ (S.objOf y))
          naturality := by
            intro b b' v
            apply ConcreteCategory.hom_ext
            intro y
            change Q.pointOf (baseChangeToComp f g t c₀ (S.objOf (S.space.map v y))) =
              Q.space.map v (Q.pointOf (baseChangeToComp f g t c₀ (S.objOf y)))
            rw [← Q.pointOf_restrict]
            apply (Q.pointOf_eq_iff).2
            obtain ⟨e₂⟩ := baseChangeToComp_iso c₀ (show
              S.objOf (S.space.map v y) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
                f (pointTrans G Z c₀.fst) v).obj (S.objOf y) from (S.naturality v).app
              (show ULift.{u + 1} (Discrete (S.space.obj b)) from ⟨⟨y⟩⟩))
            obtain ⟨e₃⟩ := baseChangeToComp_restrict f g t c₀ v (S.objOf y)
            exact ⟨e₂ ≪≫ e₃⟩ }
      refine ⟨S.space, k, S.toBase, ?_, hS⟩
      apply IsPullback.of_forall_isPullback_app
      intro b
      rw [Types.isPullback_iff]
      refine ⟨?_, ?_, ?_⟩
      · apply ConcreteCategory.hom_ext
        intro y
        change Rg.pointOf ((compFibreToBase f g t b).obj
            (Q.objOf (Q.pointOf (baseChangeToComp f g t c₀ (S.objOf y))))) =
          z.app b (pt (yoneda.obj Z) (T := b.unop) (S.objOf y).snd)
        rw [hzs, ← Rg.pointOf_objOf (x := x₀), ← Rg.pointOf_restrict]
        obtain ⟨e⟩ := compFibreToBase_baseChangeToComp c₀ (S.objOf y)
        obtain ⟨ec⟩ := (Q.pointOf_eq_iff
          (c := Q.objOf (Q.pointOf (baseChangeToComp f g t c₀ (S.objOf y))))
          (d := baseChangeToComp f g t c₀ (S.objOf y))).1 (Q.pointOf_objOf _)
        exact (Rg.pointOf_eq_iff).2
          ⟨(compFibreToBase f g t b).mapIso ec ≪≫ e⟩
      · rintro y y' ⟨h₁, h₂⟩
        obtain ⟨e⟩ := (Q.pointOf_eq_iff).1 h₁
        obtain ⟨e'⟩ := baseChangeToComp_reflect Rg hf.2.1 c₀ h₂ e
        have h3 := (S.pointOf_eq_iff).2 ⟨e'⟩
        exact (S.pointOf_objOf y).symm.trans (h3.trans (S.pointOf_objOf y'))
      · intro ξ s hξs
        have h₀ : Rg.pointOf ((compFibreToBase f g t b).obj (Q.objOf ξ)) =
            Rg.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t
              (show op Z ⟶ b from s.op)).obj c₀) := by
          rw [Rg.pointOf_restrict, Rg.pointOf_objOf, ← hzs]
          exact hξs
        obtain ⟨e⟩ := (Rg.pointOf_eq_iff).1 h₀
        obtain ⟨d, hd, ⟨i⟩⟩ := exists_baseChangeToComp_iso c₀ (Q.objOf ξ) s e
        obtain ⟨j⟩ := (S.pointOf_eq_iff (c := S.objOf (S.pointOf d)) (d := d)).1
          (S.pointOf_objOf _)
        refine ⟨S.pointOf d, ?_, ?_⟩
        · obtain ⟨j'⟩ := baseChangeToComp_iso c₀ j
          exact ((Q.pointOf_eq_iff).2 ⟨j' ≪≫ i⟩).trans (Q.pointOf_objOf ξ)
        · exact (hom_eq (yoneda.obj Z) (T := b.unop) j.hom.snd).trans hd
    have hcompQS : dmFiniteTypeProperStacks.IsQuasiSeparatedHom (φ ≫ Rg.toBase) :=
      isQuasiSeparatedHom_comp_of_pullbacks φ Rg.toBase Q.isAlgebraicSpace
        Rg.isAlgebraicSpace hRg hφ
    rw [← hfact] at hcompQS
    exact ⟨Q, hcompQS⟩
  · intro X T T' q s hq
    change ∀ (V : Scheme.{u}) (_ : IsAffine V)
        (a : yoneda.obj V ⟶ pullback (pullback.snd q (yoneda.map s))
          (pullback.snd q (yoneda.map s))),
      IsQuasiCompactHom (pullback.snd
        (pullback.diagonal (pullback.snd q (yoneda.map s))) a)
    change ∀ (V : Scheme.{u}) (_ : IsAffine V) (a : yoneda.obj V ⟶ pullback q q),
      IsQuasiCompactHom (pullback.snd (pullback.diagonal q) a) at hq
    intro V hV a W hW r
    have hk : IsPullback (pullback.fst q (yoneda.map s))
        (pullback.snd q (yoneda.map s)) q (yoneda.map s) :=
      IsPullback.of_hasPullback _ _
    have hqc := hq V hV (a ≫ pullback.map _ _ q q (pullback.fst q (yoneda.map s))
      (pullback.fst q (yoneda.map s)) (yoneda.map s) hk.w.symm hk.w.symm) W hW r
    refine (compactIso ?_).mpr hqc
    exact (pullbackLeftPullbackSndIso _ a (yoneda.map r)).trans
      ((dg hk (yoneda.map r ≫ a)).trans ((pullback.congrHom rfl
        (Category.assoc _ _ _)).trans
          (pullbackLeftPullbackSndIso _ _ (yoneda.map r)).symm))
  · intro X U T q v hflat hsurj hlfp hqU
    intro V hV s
    letI := hflat
    letI := hsurj
    letI := hlfp
    haveI : UniversallyOpen (pullback.fst s v) := UniversallyOpen.of_flat _
    let 𝒱 := (pullback s v).affineCover
    have hopen : ∀ i, IsOpen (Set.range (𝒱.f i ≫ pullback.fst s v)) := by
      intro i
      haveI : IsOpenImmersion (𝒱.f i) := 𝒱.map_prop i
      have hrange : Set.range (𝒱.f i ≫ pullback.fst s v) =
          pullback.fst s v '' Set.range (𝒱.f i) := by
        ext x
        simp [Scheme.Hom.comp_apply]
      rw [hrange]
      exact (pullback.fst s v).isOpenMap _ (𝒱.f i).isOpenEmbedding.isOpen_range
    have hcoverV : (Set.univ : Set V) ⊆ ⋃ i, Set.range (𝒱.f i ≫ pullback.fst s v) := by
      intro u _
      obtain ⟨u', hu'⟩ := (inferInstance : Surjective (pullback.fst s v)).surj u
      obtain ⟨i, u'', hu''⟩ := 𝒱.exists_eq u'
      exact Set.mem_iUnion.mpr ⟨i, ⟨u'', by rw [Scheme.Hom.comp_apply, hu'', hu']⟩⟩
    obtain ⟨cover, hcoverfin⟩ := isCompact_univ.elim_finite_subcover _ hopen hcoverV
    have hpoint : ∀ x : Points (yoneda.obj V), ∃ u : V, x = schemePoint V u := by
      intro x
      induction x using Points.ind with
      | mk a0 =>
        obtain ⟨K, hK, ⟨e⟩⟩ := a0.isSpecOfField
        let _ := hK.toField
        obtain ⟨d⟩ : Nonempty a0.S := ⟨e.inv (Classical.arbitrary _)⟩
        let f : a0.S ⟶ V := a0.x
        refine ⟨f d, ?_⟩
        rw [schemePoint_eq]
        apply Points.sound
        refine ⟨Spec (a0.S.residueField d), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          a0.S.fromSpecResidueField d, Spec.map (f.residueFieldMap d), ?_⟩
        simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
          Category.id_comp]
        exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f d).symm
    apply compact_points_pullback_of_finite_cover
      (S := fun i : 𝒱.I₀ => 𝒱.X i)
      (a := fun i => yoneda.map (𝒱.f i ≫ pullback.fst s v)) cover (fun i => inferInstance)
    · intro x _
      obtain ⟨u, rfl⟩ := hpoint x
      have hu := hcoverfin (Set.mem_univ u)
      rcases Set.mem_iUnion.mp hu with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨hi2, hw⟩
      rcases hw with ⟨w, hw⟩
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi2, ⟨w, ?_⟩⟩⟩
      show Points.map (yoneda.map (𝒱.f i ≫ pullback.fst s v)) (schemePoint (𝒱.X i) w) =
        schemePoint V u
      rw [schemePoint_map, hw]
    · intro i
      have hcond : yoneda.map (𝒱.f i ≫ pullback.fst s v) ≫ yoneda.map s =
          yoneda.map (𝒱.f i ≫ pullback.snd s v) ≫ yoneda.map v := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        rw [Category.assoc, Category.assoc, pullback.condition]
      refine ⟨pullback (pullback.snd q (yoneda.map v)) (yoneda.map (𝒱.f i ≫ pullback.snd s v)),
        pullback.fst (pullback.snd q (yoneda.map v)) (yoneda.map (𝒱.f i ≫ pullback.snd s v)) ≫
          pullback.fst q (yoneda.map v),
        pullback.snd (pullback.snd q (yoneda.map v)) (yoneda.map (𝒱.f i ≫ pullback.snd s v)), ?_, ?_⟩
      · rw [hcond]
        refine ⟨CommSq.mk (by
          calc (pullback.fst _ _ ≫ pullback.fst q (yoneda.map v)) ≫ q
              = pullback.fst _ _ ≫ (pullback.fst q (yoneda.map v) ≫ q) := by
                rw [Category.assoc]
            _ = pullback.fst _ _ ≫ (pullback.snd q (yoneda.map v) ≫ yoneda.map v) := by
                rw [pullback.condition]
            _ = (pullback.fst _ _ ≫ pullback.snd q (yoneda.map v)) ≫ yoneda.map v := by
                rw [Category.assoc]
            _ = (pullback.snd _ _ ≫ yoneda.map (𝒱.f i ≫ pullback.snd s v)) ≫
                yoneda.map v := by rw [pullback.condition]
            _ = pullback.snd _ _ ≫ (yoneda.map (𝒱.f i ≫ pullback.snd s v) ≫
                yoneda.map v) := by rw [Category.assoc]), ?_⟩
        refine ⟨PullbackCone.IsLimit.mk _ (fun c => (pullback.lift
          (pullback.lift c.fst (c.snd ≫ yoneda.map (𝒱.f i ≫ pullback.snd s v)) ?_) c.snd ?_ :
          c.pt ⟶ pullback (pullback.snd q (yoneda.map v))
            (yoneda.map (𝒱.f i ≫ pullback.snd s v)))) ?_ ?_ ?_⟩
        · simp only [Category.assoc]
          exact c.condition
        · exact pullback.lift_snd _ _ _
        · intro c
          simp [Category.assoc, pullback.lift_fst]
        · intro c
          exact pullback.lift_snd _ _ _
        · intro c l h1 h2
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · simp [Category.assoc, pullback.lift_fst, h1]
            · refine Eq.trans (b := c.snd ≫ yoneda.map (𝒱.f i ≫ pullback.snd s v)) ?_ ?_
              · calc l ≫ pullback.fst _ _ ≫ pullback.snd q (yoneda.map v)
                    = l ≫ pullback.snd _ _ ≫ yoneda.map (𝒱.f i ≫ pullback.snd s v) := by
                      rw [pullback.condition]
                  _ = c.snd ≫ yoneda.map (𝒱.f i ≫ pullback.snd s v) := by
                      rw [← Category.assoc, h2]
              · simp [Category.assoc, pullback.lift_fst, pullback.lift_snd]
          · exact h2.trans (pullback.lift_snd _ _ _).symm
      · intro Z hZ t
        have hcomp := hqU Z hZ (t ≫ 𝒱.f i ≫ pullback.snd s v)
        refine (compactIso ?_).mpr hcomp
        exact (pullbackLeftPullbackSndIso _ _ _).trans
          (pullback.congrHom rfl (yoneda.map_comp _ _).symm)
  · intro X U T q v hflat hsurj hlfp hqU
    change ∀ (V : Scheme.{u}) (_ : IsAffine V) (a : yoneda.obj V ⟶ pullback q q),
      IsQuasiCompactHom (pullback.snd (pullback.diagonal q) a)
    change ∀ (V : Scheme.{u}) (_ : IsAffine V)
        (a : yoneda.obj V ⟶ pullback (pullback.snd q (yoneda.map v))
          (pullback.snd q (yoneda.map v))),
      IsQuasiCompactHom (pullback.snd (pullback.diagonal (pullback.snd q (yoneda.map v))) a)
      at hqU
    intro V hV a W hW r
    letI := hflat
    letI := hsurj
    letI := hlfp
    let σ : V ⟶ T := yoneda.preimage (a ≫ pullback.fst q q ≫ q)
    have hσ : yoneda.map σ = a ≫ pullback.fst q q ≫ q := yoneda.map_preimage _
    have hσ2 : a ≫ pullback.snd q q ≫ q = yoneda.map σ := by
      rw [hσ]
      calc a ≫ pullback.snd q q ≫ q = a ≫ (pullback.snd q q ≫ q) := rfl
        _ = a ≫ (pullback.fst q q ≫ q) := by rw [pullback.condition]
        _ = a ≫ pullback.fst q q ≫ q := rfl
    haveI : Flat (pullback.fst σ v) := by infer_instance
    haveI : Surjective (pullback.fst σ v) := by infer_instance
    haveI : UniversallyOpen (pullback.fst σ v) := UniversallyOpen.of_flat _
    haveI : Flat (pullback.fst r (pullback.fst σ v)) := by infer_instance
    haveI : Surjective (pullback.fst r (pullback.fst σ v)) := by infer_instance
    haveI : UniversallyOpen (pullback.fst r (pullback.fst σ v)) := UniversallyOpen.of_flat _
    let 𝒱 := (pullback r (pullback.fst σ v)).affineCover
    have hopen : ∀ i, IsOpen (Set.range (𝒱.f i ≫ pullback.fst r (pullback.fst σ v))) := by
      intro i
      haveI : IsOpenImmersion (𝒱.f i) := 𝒱.map_prop i
      have hrange : Set.range (𝒱.f i ≫ pullback.fst r (pullback.fst σ v)) =
          pullback.fst r (pullback.fst σ v) '' Set.range (𝒱.f i) := by
        ext x
        simp
      rw [hrange]
      exact (pullback.fst r (pullback.fst σ v)).isOpenMap _
        (𝒱.f i).isOpenEmbedding.isOpen_range
    have hcoverW : (Set.univ : Set W) ⊆
        ⋃ i, Set.range (𝒱.f i ≫ pullback.fst r (pullback.fst σ v)) := by
      intro u _
      obtain ⟨u', hu'⟩ := (inferInstance : Surjective (pullback.fst r (pullback.fst σ v))).surj u
      obtain ⟨i, u'', hu''⟩ := 𝒱.exists_eq u'
      exact Set.mem_iUnion.mpr ⟨i, ⟨u'', by rw [Scheme.Hom.comp_apply, hu'', hu']⟩⟩
    obtain ⟨cover, hcoverfin⟩ := isCompact_univ.elim_finite_subcover _ hopen hcoverW
    have hpoint : ∀ x : Points (yoneda.obj W), ∃ u : W, x = schemePoint W u := by
      intro x
      induction x using Points.ind with
      | mk a0 =>
        obtain ⟨K, hK, ⟨e⟩⟩ := a0.isSpecOfField
        let _ := hK.toField
        obtain ⟨d⟩ : Nonempty a0.S := ⟨e.inv (Classical.arbitrary _)⟩
        let f : a0.S ⟶ W := a0.x
        refine ⟨f d, ?_⟩
        rw [schemePoint_eq]
        apply Points.sound
        refine ⟨Spec (a0.S.residueField d), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          a0.S.fromSpecResidueField d, Spec.map (f.residueFieldMap d), ?_⟩
        simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
          Category.id_comp]
        exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f d).symm
    let comp1U : yoneda.obj (pullback σ v) ⟶ pullback q (yoneda.map v) :=
      pullback.lift (yoneda.map (pullback.fst σ v) ≫ a ≫ pullback.fst q q)
        (yoneda.map (pullback.snd σ v)) (by
          calc (yoneda.map (pullback.fst σ v) ≫ a ≫ pullback.fst q q) ≫ q
              = yoneda.map (pullback.fst σ v) ≫ yoneda.map σ := by
                simp only [Category.assoc]
                rw [← hσ]
            _ = yoneda.map (pullback.snd σ v) ≫ yoneda.map v := by
                rw [← Functor.map_comp, ← Functor.map_comp]
                congr 1
                exact pullback.condition)
    let comp2U : yoneda.obj (pullback σ v) ⟶ pullback q (yoneda.map v) :=
      pullback.lift (yoneda.map (pullback.fst σ v) ≫ a ≫ pullback.snd q q)
        (yoneda.map (pullback.snd σ v)) (by
          calc (yoneda.map (pullback.fst σ v) ≫ a ≫ pullback.snd q q) ≫ q
              = yoneda.map (pullback.fst σ v) ≫ yoneda.map σ := by
                simp only [Category.assoc]
                rw [hσ2]
            _ = yoneda.map (pullback.snd σ v) ≫ yoneda.map v := by
                rw [← Functor.map_comp, ← Functor.map_comp]
                congr 1
                exact pullback.condition)
    let aU : yoneda.obj (pullback σ v) ⟶
        pullback (pullback.snd q (yoneda.map v)) (pullback.snd q (yoneda.map v)) :=
      pullback.lift comp1U comp2U (by simp [comp1U, comp2U, pullback.lift_snd])
    apply compact_points_pullback_of_finite_cover
      (S := fun i : 𝒱.I₀ => 𝒱.X i)
      (a := fun i => yoneda.map (𝒱.f i ≫ pullback.fst r (pullback.fst σ v))) cover
      (fun i => inferInstance)
    · intro x _
      obtain ⟨u, rfl⟩ := hpoint x
      have hu := hcoverfin (Set.mem_univ u)
      rcases Set.mem_iUnion.mp hu with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨hi2, hw⟩
      rcases hw with ⟨w, hw⟩
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi2, ⟨w, ?_⟩⟩⟩
      show Points.map (yoneda.map (𝒱.f i ≫ pullback.fst r (pullback.fst σ v)))
          (schemePoint (𝒱.X i) w) = schemePoint W u
      rw [schemePoint_map, hw]
    · intro i
      let a_chart : yoneda.obj (𝒱.X i) ⟶
          pullback (pullback.snd q (yoneda.map v)) (pullback.snd q (yoneda.map v)) :=
        yoneda.map (𝒱.f i ≫ pullback.snd r (pullback.fst σ v)) ≫ aU
      have hsch : (𝒱.f i ≫ pullback.snd r (pullback.fst σ v)) ≫ pullback.fst σ v =
          (𝒱.f i ≫ pullback.fst r (pullback.fst σ v)) ≫ r := by
        rw [Category.assoc, Category.assoc, pullback.condition]
      have hschY : yoneda.map (𝒱.f i≫pullback.fst r (pullback.fst σ v))≫yoneda.map r =
          yoneda.map (𝒱.f i≫pullback.snd r (pullback.fst σ v))≫
            yoneda.map (pullback.fst σ v) := by
        rw [← Functor.map_comp, ← Functor.map_comp, hsch]
      have h1 : ∀ {A : SchemePresheaf.{u}} (c : A ⟶ pullback (pullback.diagonal q) a),
          c≫pullback.fst (pullback.diagonal q) a =
            c≫pullback.snd (pullback.diagonal q) a≫a≫pullback.fst q q := by
        intro A c
        calc c≫pullback.fst (pullback.diagonal q) a
            = c≫(pullback.fst (pullback.diagonal q) a≫pullback.diagonal q)≫
                pullback.fst q q := by simp
          _ = c≫(pullback.snd (pullback.diagonal q) a≫a)≫pullback.fst q q := by
              rw [pullback.condition]
          _ = c≫pullback.snd (pullback.diagonal q) a≫a≫pullback.fst q q := by
              simp only [Category.assoc]
      have h1s : ∀ {A : SchemePresheaf.{u}} (c : A ⟶ pullback (pullback.diagonal q) a),
          c≫pullback.fst (pullback.diagonal q) a =
            c≫pullback.snd (pullback.diagonal q) a≫a≫pullback.snd q q := by
        intro A c
        calc c≫pullback.fst (pullback.diagonal q) a
            = c≫(pullback.fst (pullback.diagonal q) a≫pullback.diagonal q)≫
                pullback.snd q q := by simp
          _ = c≫(pullback.snd (pullback.diagonal q) a≫a)≫pullback.snd q q := by
              rw [pullback.condition]
          _ = c≫pullback.snd (pullback.diagonal q) a≫a≫pullback.snd q q := by
              simp only [Category.assoc]
      refine ⟨pullback (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart,
        pullback.lift (pullback.fst (pullback.diagonal (pullback.snd q (yoneda.map v)))
            a_chart ≫ pullback.fst q (yoneda.map v))
          (pullback.snd (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
            yoneda.map ((𝒱.f i ≫ pullback.fst r (pullback.fst σ v)) ≫ r)) ?_,
        pullback.snd (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart, ?_,
        hqU (𝒱.X i) inferInstance a_chart⟩
      · apply pullback.hom_ext
        · calc ((pullback.fst (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
                pullback.fst q (yoneda.map v)) ≫ pullback.diagonal q) ≫ pullback.fst q q
              = pullback.fst (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
                  pullback.fst q (yoneda.map v) := by simp
            _ = pullback.snd (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
                  a_chart ≫ pullback.fst (pullback.snd q (yoneda.map v))
                    (pullback.snd q (yoneda.map v)) ≫ pullback.fst q (yoneda.map v) := by
                rw [← Category.assoc, ← pullback.condition]
                simp
            _ = pullback.snd (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
                  yoneda.map (𝒱.f i ≫ pullback.snd r (pullback.fst σ v)) ≫
                    yoneda.map (pullback.fst σ v) ≫ a ≫ pullback.fst q q := by
                simp [a_chart, aU, comp1U, Category.assoc, pullback.lift_fst]
            _ = pullback.snd (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
                  (yoneda.map (𝒱.f i ≫ pullback.snd r (pullback.fst σ v)) ≫
                    yoneda.map (pullback.fst σ v)) ≫ a ≫ pullback.fst q q := by
                simp only [Category.assoc]
            _ = pullback.snd (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
                  yoneda.map ((𝒱.f i ≫ pullback.fst r (pullback.fst σ v)) ≫ r) ≫
                    a ≫ pullback.fst q q := by
                rw [← Functor.map_comp, hsch]
            _ = (pullback.snd (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
                  yoneda.map ((𝒱.f i ≫ pullback.fst r (pullback.fst σ v)) ≫ r)) ≫
                  a ≫ pullback.fst q q := by
                simp only [Category.assoc]
        · calc ((pullback.fst (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
                pullback.fst q (yoneda.map v)) ≫ pullback.diagonal q) ≫ pullback.snd q q
              = pullback.fst (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
                  pullback.fst q (yoneda.map v) := by simp
            _ = pullback.snd (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
                  a_chart ≫ pullback.snd (pullback.snd q (yoneda.map v))
                    (pullback.snd q (yoneda.map v)) ≫ pullback.fst q (yoneda.map v) := by
                rw [← Category.assoc, ← pullback.condition]
                simp
            _ = pullback.snd (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
                  yoneda.map (𝒱.f i ≫ pullback.snd r (pullback.fst σ v)) ≫
                    yoneda.map (pullback.fst σ v) ≫ a ≫ pullback.snd q q := by
                simp [a_chart, aU, comp2U, Category.assoc, pullback.lift_snd, pullback.lift_fst]
            _ = pullback.snd (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
                  (yoneda.map (𝒱.f i ≫ pullback.snd r (pullback.fst σ v)) ≫
                    yoneda.map (pullback.fst σ v)) ≫ a ≫ pullback.snd q q := by
                simp only [Category.assoc]
            _ = pullback.snd (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
                  yoneda.map ((𝒱.f i ≫ pullback.fst r (pullback.fst σ v)) ≫ r) ≫
                    a ≫ pullback.snd q q := by
                rw [← Functor.map_comp, hsch]
            _ = (pullback.snd (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart ≫
                  yoneda.map ((𝒱.f i ≫ pullback.fst r (pullback.fst σ v)) ≫ r)) ≫
                  a ≫ pullback.snd q q := by
                simp only [Category.assoc]
      · refine ⟨CommSq.mk (by simp [pullback.lift_snd]), ?_⟩
        refine ⟨PullbackCone.IsLimit.mk _ (fun c => (pullback.lift
          (pullback.lift (c.fst≫pullback.fst (pullback.diagonal q) a)
            (c.snd≫yoneda.map (𝒱.f i≫pullback.snd r (pullback.fst σ v))≫
              yoneda.map (pullback.snd σ v)) ?_) c.snd ?_ :
          c.pt ⟶ pullback (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart))
          ?_ ?_ ?_⟩
        · calc (c.fst≫pullback.fst (pullback.diagonal q) a)≫q
              = (c.fst≫pullback.snd (pullback.diagonal q) a)≫yoneda.map σ := by
                have hh := congrArg (·≫q) (h1 c.fst)
                refine hh.trans ?_
                simp only [Category.assoc]
                rw [← hσ]
            _ = c.snd≫yoneda.map (𝒱.f i≫pullback.fst r (pullback.fst σ v))≫
                  yoneda.map r≫yoneda.map σ := by
                have hh := congrArg (·≫yoneda.map σ) c.condition
                simpa only [Category.assoc] using hh
            _ = (c.snd≫yoneda.map (𝒱.f i≫pullback.snd r (pullback.fst σ v))≫
                  yoneda.map (pullback.snd σ v))≫yoneda.map v := by
                have hhsch : (𝒱.f i≫pullback.fst r (pullback.fst σ v))≫r≫σ =
                    (𝒱.f i≫pullback.snd r (pullback.fst σ v))≫pullback.snd σ v≫v := by
                  have e1 : pullback.fst r (pullback.fst σ v)≫r =
                      pullback.snd r (pullback.fst σ v)≫pullback.fst σ v :=
                    pullback.condition
                  have e2 : pullback.fst σ v≫σ = pullback.snd σ v≫v :=
                    pullback.condition
                  calc (𝒱.f i≫pullback.fst r (pullback.fst σ v))≫r≫σ
                      = 𝒱.f i≫(pullback.fst r (pullback.fst σ v)≫r)≫σ := by
                        simp only [Category.assoc]
                    _ = 𝒱.f i≫(pullback.snd r (pullback.fst σ v)≫pullback.fst σ v)≫σ := by
                        rw [e1]
                    _ = (𝒱.f i≫pullback.snd r (pullback.fst σ v))≫pullback.snd σ v≫v := by
                        simp only [Category.assoc, e2]
                have hh : yoneda.map (𝒱.f i≫pullback.fst r (pullback.fst σ v))≫
                      yoneda.map r≫yoneda.map σ =
                    yoneda.map (𝒱.f i≫pullback.snd r (pullback.fst σ v))≫
                      yoneda.map (pullback.snd σ v)≫yoneda.map v := by
                  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
                    ← Functor.map_comp, hhsch]
                simpa only [Category.assoc] using congrArg (c.snd≫·) hh
        · apply pullback.hom_ext
          · apply pullback.hom_ext
            · simp only [Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
                pullback.diagonal_snd, Category.comp_id]
              calc c.fst≫pullback.fst (pullback.diagonal q) a
                  = c.fst≫pullback.snd (pullback.diagonal q) a≫a≫pullback.fst q q := h1 c.fst
                _ = c.snd≫yoneda.map (𝒱.f i≫pullback.fst r (pullback.fst σ v))≫
                      yoneda.map r≫a≫pullback.fst q q := by
                    have hh := congrArg (·≫a≫pullback.fst q q) c.condition
                    simpa only [Category.assoc] using hh
                _ = (c.snd≫yoneda.map (𝒱.f i≫pullback.snd r (pullback.fst σ v))≫comp1U)≫
                      pullback.fst q (yoneda.map v) := by
                    have hh := congrArg (fun k => c.snd≫k≫a≫pullback.fst q q) hschY
                    simpa only [Category.assoc, pullback.lift_fst, yoneda.map_comp, comp1U] using hh
              simp [a_chart, aU, Category.assoc]
            · simp [Category.assoc, pullback.lift_snd, pullback.lift_fst, a_chart, aU, comp1U, comp2U]
          · apply pullback.hom_ext
            · simp [Category.assoc, pullback.lift_fst, pullback.lift_snd,
                pullback.condition, pullback.diagonal_fst, pullback.diagonal_snd, c.condition, yoneda.map_comp, hschY, a_chart, aU, comp1U, comp2U]
              calc c.fst≫pullback.fst (pullback.diagonal q) a
                  = c.fst≫pullback.snd (pullback.diagonal q) a≫a≫pullback.snd q q :=
                    h1s c.fst
                _ = c.snd≫yoneda.map (𝒱.f i≫pullback.fst r (pullback.fst σ v))≫
                      yoneda.map r≫a≫pullback.snd q q := by
                    have hh := congrArg (·≫a≫pullback.snd q q) c.condition
                    simpa only [Category.assoc] using hh
                _ = c.snd≫yoneda.map (𝒱.f i)≫yoneda.map (pullback.snd r (pullback.fst σ v))≫
                      yoneda.map (pullback.fst σ v)≫a≫pullback.snd q q := by
                    have hh := congrArg (fun k => c.snd≫k≫a≫pullback.snd q q) hschY
                    simpa only [Category.assoc, yoneda.map_comp] using hh
            · simp [Category.assoc, pullback.lift_snd, pullback.lift_fst, a_chart, aU, comp1U, comp2U]
        · intro c
          apply pullback.hom_ext <;>
            simp [Category.assoc, pullback.lift_fst, pullback.lift_snd, c.condition,
              yoneda.map_comp]
        · intro c
          exact pullback.lift_snd _ _ _
        · intro c l h1l h2l
          have e2 : l≫pullback.fst (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart≫
                pullback.snd q (yoneda.map v) =
              l≫pullback.snd (pullback.diagonal (pullback.snd q (yoneda.map v))) a_chart≫
                a_chart≫pullback.snd (pullback.snd q (yoneda.map v))
                  (pullback.snd q (yoneda.map v))≫pullback.snd q (yoneda.map v) := by
            have hh := congrArg (·≫pullback.snd (pullback.snd q (yoneda.map v))
              (pullback.snd q (yoneda.map v))≫pullback.snd q (yoneda.map v))
              (pullback.condition (f := pullback.diagonal (pullback.snd q (yoneda.map v)))
                (g := a_chart))
            simp only [Category.assoc, pullback.diagonal_snd, pullback.diagonal_snd_assoc, Category.comp_id] at hh
            exact congrArg (fun k => l≫k) hh
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · have hh := congrArg (·≫pullback.fst (pullback.diagonal q) a) h1l
              simp only [Category.assoc, pullback.lift_fst] at hh
              refine hh.trans ?_
              simp only [Category.assoc, pullback.lift_fst, comp1U, aU, a_chart]
            · refine Eq.trans e2 ?_
              rw [← Category.assoc, h2l]
              simp [a_chart, aU, comp2U, Category.assoc, pullback.lift_fst, pullback.lift_snd]
          · exact h2l.trans (pullback.lift_snd _ _ _).symm
  · intro F G f T t R R'
    exact representation_qs_independence R R'

/-- Quasi-compactness of a morphism to a representable presheaf transfers along an isomorphism
of presheaves over the base scheme. -/
private theorem isQuasiCompactHom_of_iso_over {X Y : SchemePresheaf.{u}} {T : Scheme.{u}}
    {q : X ⟶ yoneda.obj T} {q' : Y ⟶ yoneda.obj T} (e : X ≅ Y) (he : e.hom ≫ q' = q)
    (hq' : IsQuasiCompactHom q') : IsQuasiCompactHom q := by
  have pcomp : ∀ {A B C : SchemePresheaf.{u}} (φ : A ⟶ B) (ψ : B ⟶ C)
      (x : Points A), Points.map (φ ≫ ψ) x = Points.map ψ (Points.map φ x) :=
    fun φ ψ x => pointsMap_comp φ ψ x
  have pid : ∀ (A : SchemePresheaf.{u}) (x : Points A), Points.map (𝟙 A) x = x :=
    fun A x => pointsMap_id A x
  have pcont : ∀ {A B : SchemePresheaf.{u}} (φ : A ⟶ B), Continuous (Points.map φ) := by
    intro A B φ
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    have hcomp : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
        fun y => Points.map (u ≫ φ) (schemePoint U y) :=
      funext fun y => (pcomp u φ _).symm
    rw [hcomp]
    exact continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
  have compactIso {A B : SchemePresheaf.{u}} (d : A ≅ B) :
      CompactSpace (Points A) ↔ CompactSpace (Points B) := by
    let H : Points A ≃ₜ Points B :=
      Homeomorph.mk
        ⟨Points.map d.hom, Points.map d.inv,
          fun x => by rw [← pcomp, d.hom_inv_id, pid],
          fun x => by rw [← pcomp, d.inv_hom_id, pid]⟩
        (pcont d.hom) (pcont d.inv)
    exact ⟨fun hA => @Homeomorph.compactSpace _ _ _ _ hA H,
      fun hB => @Homeomorph.compactSpace _ _ _ _ hB H.symm⟩
  change ∀ (V : Scheme.{u}) (_ : IsAffine V) (s : V ⟶ T),
    CompactSpace (Points (pullback q' (yoneda.map s))) at hq'
  change ∀ (V : Scheme.{u}) (_ : IsAffine V) (s : V ⟶ T),
    CompactSpace (Points (pullback q (yoneda.map s)))
  intro V hV s
  have D : pullback q (yoneda.map s) ≅ pullback q' (yoneda.map s) := asIso
    (pullback.map q (yoneda.map s) q' (yoneda.map s) e.hom (𝟙 _) (𝟙 _)
      (by simpa using he.symm) (by simp))
  exact (compactIso D).mpr (hq' V hV s)

/-- Quasi-separatedness of a morphism to a representable presheaf transfers along an isomorphism
of presheaves over the base scheme. Ported from `representation_qs_independence`. -/
private theorem isQuasiSeparatedHom_of_iso_over {X Y : SchemePresheaf.{u}} {T : Scheme.{u}}
    {q : X ⟶ yoneda.obj T} {q' : Y ⟶ yoneda.obj T} (e : X ≅ Y) (he : e.hom ≫ q' = q)
    (hq' : dmFiniteTypeProperStacks.IsQuasiSeparatedHom q') :
    dmFiniteTypeProperStacks.IsQuasiSeparatedHom q := by
  have pcomp : ∀ {A B C : SchemePresheaf.{u}} (φ : A ⟶ B) (ψ : B ⟶ C)
      (x : Points A), Points.map (φ ≫ ψ) x = Points.map ψ (Points.map φ x) :=
    fun φ ψ x => pointsMap_comp φ ψ x
  have pid : ∀ (A : SchemePresheaf.{u}) (x : Points A), Points.map (𝟙 A) x = x :=
    fun A x => pointsMap_id A x
  have pcont : ∀ {A B : SchemePresheaf.{u}} (φ : A ⟶ B), Continuous (Points.map φ) := by
    intro A B φ
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    have hcomp : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
        fun y => Points.map (u ≫ φ) (schemePoint U y) :=
      funext fun y => (pcomp u φ _).symm
    rw [hcomp]
    exact continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
  have compactIso {A B : SchemePresheaf.{u}} (d : A ≅ B) :
      CompactSpace (Points A) ↔ CompactSpace (Points B) := by
    let H : Points A ≃ₜ Points B :=
      Homeomorph.mk
        ⟨Points.map d.hom, Points.map d.inv,
          fun x => by rw [← pcomp, d.hom_inv_id, pid],
          fun x => by rw [← pcomp, d.inv_hom_id, pid]⟩
        (pcont d.hom) (pcont d.inv)
    exact ⟨fun hA => @Homeomorph.compactSpace _ _ _ _ hA H,
      fun hB => @Homeomorph.compactSpace _ _ _ _ hB H.symm⟩
  have qsIso {X Y : SchemePresheaf.{u}} {B : Scheme.{u}}
      (q : X ⟶ yoneda.obj B) (q' : Y ⟶ yoneda.obj B)
      (d : X ≅ Y) (hd : d.hom ≫ q' = q)
      (hq : dmFiniteTypeProperStacks.IsQuasiSeparatedHom q) :
      dmFiniteTypeProperStacks.IsQuasiSeparatedHom q' := by
    change ∀ (S : Scheme.{u}) (_ : IsAffine S) (s : yoneda.obj S ⟶ pullback q q),
      IsQuasiCompactHom (pullback.snd (pullback.diagonal q) s) at hq
    change ∀ (S : Scheme.{u}) (_ : IsAffine S) (s : yoneda.obj S ⟶ pullback q' q'),
      IsQuasiCompactHom (pullback.snd (pullback.diagonal q') s)
    intro S hS s
    let D : pullback q q ≅ pullback q' q' := asIso
      (pullback.map q q q' q' d.hom d.hom (𝟙 _)
        (by simpa using hd.symm) (by simpa using hd.symm))
    have hDfst : D.hom ≫ pullback.fst q' q' = pullback.fst q q ≫ d.hom := by
      simp [D, pullback.map]
    have hDsnd : D.hom ≫ pullback.snd q' q' = pullback.snd q q ≫ d.hom := by
      simp [D, pullback.map]
    have hdiag : pullback.diagonal q ≫ D.hom = d.hom ≫ pullback.diagonal q' := by
      apply pullback.hom_ext
      · simp only [Category.assoc, hDfst, pullback.diagonal_fst,
          pullback.diagonal_fst_assoc, Category.comp_id]
      · simp only [Category.assoc, hDsnd, pullback.diagonal_snd,
          pullback.diagonal_snd_assoc, Category.comp_id]
    let s' : yoneda.obj S ⟶ pullback q q := s ≫ D.inv
    let E : pullback (pullback.diagonal q) s' ≅ pullback (pullback.diagonal q') s := asIso
      (pullback.map (pullback.diagonal q) s' (pullback.diagonal q') s
        d.hom (𝟙 _) D.hom hdiag (by simp [s']))
    have hE : E.hom ≫ pullback.snd (pullback.diagonal q') s =
        pullback.snd (pullback.diagonal q) s' := by
      simp [E, pullback.map]
    intro S' hS' r
    let E' :
        pullback (pullback.snd (pullback.diagonal q) s') (yoneda.map r) ≅
        pullback (pullback.snd (pullback.diagonal q') s) (yoneda.map r) := asIso
      (pullback.map (pullback.snd (pullback.diagonal q) s') (yoneda.map r)
        (pullback.snd (pullback.diagonal q') s) (yoneda.map r)
        E.hom (𝟙 _) (𝟙 _) (by simpa using hE.symm) (by simp))
    exact (compactIso E').mp (hq S hS s' S' hS' r)
  exact qsIso q' q e.symm
    (by rw [Iso.symm_hom, ← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]) hq'

/-- At every scheme test, the functor of TauCeti's lift to the 2-fibre product for a
2-cartesian square is an equivalence, namely the equivalence of `Q.isEquivalence`. -/
private theorem twoFiberProduct_lift_app_isEquivalence {F G H : SchPseudofunctor.{u}}
    (f : F ⟶ G) (g : H ⟶ G) (Q : TwoCartesianSquare f g) (b : Scheme.{u}ᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f g Q.fst Q.snd Q.comm).app ⟨b⟩).toFunctor.IsEquivalence := by
  haveI := Q.isEquivalence b
  let Φ := ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
    (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor (Q.apex.obj ⟨b⟩)).obj
    { fst := (Q.fst.app ⟨b⟩).toFunctor, snd := (Q.snd.app ⟨b⟩).toFunctor,
      iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Q.comm ⟨b⟩) })
  have hfun : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f g Q.fst Q.snd Q.comm).app ⟨b⟩).toFunctor = Φ := by
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun X Y φ => ?_)
    · have hiso : TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f g Q.fst Q.snd Q.comm { as := b } x =
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Q.comm { as := b })).app x := by
        ext
        simp only [TauCeti.Stack.twoFiberProduct.liftIso_hom]
        exact (congrArg (fun m => m.toNatTrans.app x) (Pseudofunctor.StrongTrans.isoApp_hom Q.comm ⟨b⟩)).symm
      change (TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} f g Q.fst Q.snd Q.comm { as := b }).obj x = _
      simp only [Φ, TauCeti.Stack.twoFiberProduct.liftApp]
      rw [CategoricalPullback.mk.injEq]
      exact ⟨rfl, rfl, heq_of_eq hiso⟩
    · have hobX : (TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} f g Q.fst Q.snd Q.comm { as := b }).obj X =
          Φ.obj X := by
        have hiso : TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f g Q.fst Q.snd Q.comm { as := b } X =
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Q.comm { as := b })).app X := by
          ext
          simp only [TauCeti.Stack.twoFiberProduct.liftIso_hom]
          exact (congrArg (fun m => m.toNatTrans.app X) (Pseudofunctor.StrongTrans.isoApp_hom Q.comm ⟨b⟩)).symm
        simp only [Φ, TauCeti.Stack.twoFiberProduct.liftApp]
        rw [CategoricalPullback.mk.injEq]
        exact ⟨rfl, rfl, heq_of_eq hiso⟩
      have hobY : (TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} f g Q.fst Q.snd Q.comm { as := b }).obj Y =
          Φ.obj Y := by
        have hiso : TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f g Q.fst Q.snd Q.comm { as := b } Y =
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Q.comm { as := b })).app Y := by
          ext
          simp only [TauCeti.Stack.twoFiberProduct.liftIso_hom]
          exact (congrArg (fun m => m.toNatTrans.app Y) (Pseudofunctor.StrongTrans.isoApp_hom Q.comm ⟨b⟩)).symm
        simp only [Φ, TauCeti.Stack.twoFiberProduct.liftApp]
        rw [CategoricalPullback.mk.injEq]
        exact ⟨rfl, rfl, heq_of_eq hiso⟩
      change (TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} f g Q.fst Q.snd Q.comm { as := b }).map φ =
        eqToHom hobX ≫ Φ.map φ ≫ eqToHom hobY.symm
      have eqFst : ∀ {A B : CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor}
          (h : A = B), (CategoryTheory.eqToHom h).fst =
            CategoryTheory.eqToHom (congrArg CategoricalPullback.fst h) :=
        fun h => by cases h; rfl
      have eqSnd : ∀ {A B : CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor}
          (h : A = B), (CategoryTheory.eqToHom h).snd =
            CategoryTheory.eqToHom (congrArg CategoricalPullback.snd h) :=
        fun h => by cases h; rfl
      apply CategoricalPullback.hom_ext
      · simp only [TauCeti.Stack.twoFiberProduct.liftApp_map_fst,
          CategoricalPullback.comp_fst, eqFst,
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_fst]
        have hfstX : (((TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} f g Q.fst Q.snd Q.comm { as := b }).obj X).fst = (Φ.obj X).fst) := congrArg CategoricalPullback.fst hobX
        have hfstY : (((TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} f g Q.fst Q.snd Q.comm { as := b }).obj Y).fst = (Φ.obj Y).fst) := congrArg CategoricalPullback.fst hobY
        change (Q.fst.app ⟨b⟩).toFunctor.map φ =
          𝟙 _ ≫ (Q.fst.app ⟨b⟩).toFunctor.map φ ≫ 𝟙 _
        simp
      · simp only [TauCeti.Stack.twoFiberProduct.liftApp_map_snd,
          CategoricalPullback.comp_snd, eqSnd,
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_snd]
        have hsndX : (((TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} f g Q.fst Q.snd Q.comm { as := b }).obj X).snd = (Φ.obj X).snd) := congrArg CategoricalPullback.snd hobX
        have hsndY : (((TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} f g Q.fst Q.snd Q.comm { as := b }).obj Y).snd = (Φ.obj Y).snd) := congrArg CategoricalPullback.snd hobY
        change (Q.snd.app ⟨b⟩).toFunctor.map φ =
          𝟙 _ ≫ (Q.snd.app ⟨b⟩).toFunctor.map φ ≫ 𝟙 _
        simp
  rw [hfun]
  exact inferInstanceAs (Φ.IsEquivalence)

/-- The structure isomorphism of the restriction of an object `(x, y, e)` of the 2-fibre product:
`e` transported by the naturality isomorphisms of `f` and `g`. -/
private theorem twoFibreProductMap_obj_iso_hom {F G H : SchPseudofunctor.{u}} (f : F ⟶ G)
    (g : H ⟶ G) {a b : Scheme.{u}ᵒᵖ} (u : a ⟶ b)
    (x : CategoricalPullback (f.app ⟨a⟩).toFunctor (g.app ⟨a⟩).toFunctor) :
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj x).iso.hom =
      (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫ (G.map u.toLoc).toFunctor.map x.iso.hom ≫
        (g.naturality u.toLoc).inv.toNatTrans.app x.snd := by
  rfl

/-- Representing the restriction of `t : h_T ⟶ G` to a scheme `S` along `s : S ⟶ T` agrees,
over `S`, with the presheaf pullback along `h_s` of the representing projection for `t`. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.representation_base_change_iso"]
theorem qcqs_representation_base_change_iso {F G : SchPseudofunctor.{u}}
    (_hF : IsGroupoidValued F) (_hG : IsGroupoidValued G) (f : F ⟶ G)
    {T S : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor ⟶ G) (s : S ⟶ T)
    (R : SpaceRep f t)
    (R' : SpaceRep f
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s) :
        (schemeStack S).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫ t : (schemeStack S).toSchPseudofunctor ⟶ _)) :
    ∃ e : pullback R.toBase (yoneda.map s) ≅ R'.space,
      e.hom ≫ R'.toBase = pullback.snd R.toBase (yoneda.map s) := by
  classical
  let st : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)
  let ts := st ≫ t
  -- the change of the second leg along `st`, on categorical pullbacks
  let C : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback (f.app ⟨b⟩).toFunctor (ts.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun x => ⟨x.fst, (st.app ⟨b⟩).toFunctor.obj x.snd, x.iso⟩
      map := fun k => ⟨k.fst, (st.app ⟨b⟩).toFunctor.map k.snd, k.w⟩ }
  have hc : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f ts u ⋙ C b' ≅ C b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u := by
    intro b b' u
    have sub' : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj (.mk (op b'.unop))}
        (p q : M ⟶ N), p = q := fun p q => Subsingleton.elim p q
    refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _)
      ((Cat.Hom.toNatIso (st.naturality u.toLoc)).app x.snd) ?_) ?_
    · have H := Pseudofunctor.StrongTrans.comp_naturality_hom_app st t u.toLoc x.snd
      have key : (t.naturality u.toLoc).inv.toNatTrans.app ((st.app ⟨b⟩).toFunctor.obj x.snd) =
          (ts.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
            (t.app ⟨b'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app x.snd) := by
        have H' : (ts.naturality u.toLoc).hom.toNatTrans.app x.snd =
            (t.app ⟨b'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
              (t.naturality u.toLoc).hom.toNatTrans.app ((st.app ⟨b⟩).toFunctor.obj x.snd) := H
        let IA := (Cat.Hom.toNatIso (ts.naturality u.toLoc)).app x.snd
        let IB := (Cat.Hom.toNatIso (t.naturality u.toLoc)).app ((st.app ⟨b⟩).toFunctor.obj x.snd)
        show IB.inv = IA.inv ≫
          (t.app ⟨b'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app x.snd)
        exact ((Iso.inv_comp_eq IA).mpr ((Iso.eq_comp_inv IB).mpr H'.symm)).symm
      change (f.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).obj ((C b).obj x)).iso.hom =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f ts u).obj x).iso.hom ≫
          (t.app ⟨b'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app x.snd)
      rw [twoFibreProductMap_obj_iso_hom, twoFibreProductMap_obj_iso_hom,
        CategoryTheory.Functor.map_id]
      refine (Category.id_comp _).trans ?_
      change _ ≫ _ ≫ (t.naturality u.toLoc).inv.toNatTrans.app ((st.app ⟨b⟩).toFunctor.obj x.snd) = _
      rw [key]
      exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm
    · intro x x' k
      apply CategoricalPullback.hom_ext
      · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
        erw [Category.comp_id, Category.id_comp]
        rfl
      · exact sub' _ _
  have hR : ∀ b, (R.equiv b).IsEquivalence := R.isEquivalence
  have hR' : ∀ b, (R'.equiv b).IsEquivalence := R'.isEquivalence
  let E (b : Scheme.{u}ᵒᵖ) := (R.equiv b).asEquivalence
  let mk : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, P.obj b →
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
  let k₀ (b : Scheme.{u}ᵒᵖ) (x : R'.space.obj b) :=
    (E b).inverse.obj ((C b).obj ((R'.equiv b).obj (mk x)))
  let k : R'.space ⟶ R.space :=
    { app := fun b => TypeCat.ofHom fun x => pt R.space (T := b.unop) (k₀ b x)
      naturality := by
        intro b b' u
        ext x
        let i₁ := (R.naturality u).app (k₀ b x)
        let i₂ := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).mapIso
          ((E b).counitIso.app ((C b).obj ((R'.equiv b).obj (mk x))))
        let i₃ := ((hc u).app ((R'.equiv b).obj (mk x))).symm
        let i₄ := (C b').mapIso ((R'.naturality u).app (mk x)).symm
        let i₅ := ((E b').counitIso.app
          ((C b').obj ((R'.equiv b').obj (mk (R'.space.map u x))))).symm
        exact ((hom_eq R.space ((R.equiv b').preimage
          (i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ i₄ ≪≫ i₅).hom)).symm.trans (pt_map R.space u.unop _)) }
  have hk : k ≫ R.toBase = R'.toBase ≫ yoneda.map s := by
    ext b x
    exact hom_eq (yoneda.obj T)
      ((E b).counitIso.app ((C b).obj ((R'.equiv b).obj (mk x)))).hom.snd
  have hpoint : ∀ b : Scheme.{u}ᵒᵖ,
      IsPullback (k.app b) (R'.toBase.app b) (R.toBase.app b) ((yoneda.map s).app b) := by
    intro b
    rw [Types.isPullback_iff]
    refine ⟨congr_app hk b, ?_, ?_⟩
    · rintro x y ⟨h₁, h₂⟩
      change pt R.space (T := b.unop) (k₀ b x) = pt R.space (T := b.unop) (k₀ b y) at h₁
      let m := ((E b).counitIso.app ((C b).obj ((R'.equiv b).obj (mk x)))).inv ≫
        (R.equiv b).map (homOfEq R.space h₁) ≫
        ((E b).counitIso.app ((C b).obj ((R'.equiv b).obj (mk y)))).hom
      let n : (R'.equiv b).obj (mk x) ⟶ (R'.equiv b).obj (mk y) :=
        { fst := m.fst
          snd := homOfEq (yoneda.obj S) (T := b.unop) h₂
          w := by
            have hm := m.w
            have hs : (st.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj S) (T := b.unop) h₂) =
                m.snd :=
              (fun {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj (.mk (op b.unop))}
                (p q : M ⟶ N) => Subsingleton.elim p q) _ _
            change _ = _ ≫ (t.app ⟨b⟩).toFunctor.map
              ((st.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj S) (T := b.unop) h₂))
            rw [hs]
            exact hm }
      exact hom_eq R'.space ((R'.equiv b).preimage n)
    · intro x y hxy
      let c₀ := (R.equiv b).obj (mk x)
      let v : c₀.snd ⟶ (st.app ⟨b⟩).toFunctor.obj (mk y) := homOfEq (yoneda.obj T) hxy
      let v' : (st.app ⟨b⟩).toFunctor.obj (mk y) ⟶ c₀.snd :=
        homOfEq (yoneda.obj T) hxy.symm
      have sub : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj (.mk (op b.unop))}
          (p q : M ⟶ N), p = q := fun p q => Subsingleton.elim p q
      let e : (t.app ⟨b⟩).toFunctor.obj c₀.snd ≅
          (t.app ⟨b⟩).toFunctor.obj ((st.app ⟨b⟩).toFunctor.obj (mk y)) :=
        { hom := (t.app ⟨b⟩).toFunctor.map v
          inv := (t.app ⟨b⟩).toFunctor.map v'
          hom_inv_id := by
            rw [← CategoryTheory.Functor.map_comp]
            exact (congrArg (t.app ⟨b⟩).toFunctor.map (sub _ _)).trans (CategoryTheory.Functor.map_id _ _)
          inv_hom_id := by
            rw [← CategoryTheory.Functor.map_comp]
            exact (congrArg (t.app ⟨b⟩).toFunctor.map (sub _ _)).trans (CategoryTheory.Functor.map_id _ _) }
      let c : CategoricalPullback (f.app ⟨b⟩).toFunctor (ts.app ⟨b⟩).toFunctor :=
        ⟨c₀.fst, mk y, c₀.iso ≪≫ e⟩
      let x' := (R'.equiv b).asEquivalence.inverse.obj c
      let i := (R'.equiv b).asEquivalence.counitIso.app c
      let back : (C b).obj c ⟶ c₀ :=
        { fst := 𝟙 _
          snd := v'
          w := by
            change (f.app ⟨b⟩).toFunctor.map (𝟙 c₀.fst) ≫ c₀.iso.hom =
              (c₀.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map v) ≫ (t.app ⟨b⟩).toFunctor.map v'
            have hvv : (t.app ⟨b⟩).toFunctor.map v ≫ (t.app ⟨b⟩).toFunctor.map v' = 𝟙 _ :=
              e.hom_inv_id
            rw [Category.assoc, hvv, CategoryTheory.Functor.map_id, Category.id_comp,
              Category.comp_id] }
      let m := ((E b).counitIso.app ((C b).obj ((R'.equiv b).obj x'))).hom ≫
        (C b).map i.hom ≫ back
      exact ⟨pt R'.space (T := b.unop) x', hom_eq R.space ((R.equiv b).preimage m),
        hom_eq (yoneda.obj S) i.hom.snd⟩
  have hcart : IsPullback k R'.toBase R.toBase (yoneda.map s) :=
    IsPullback.of_forall_isPullback_app hpoint
  exact ⟨hcart.isoPullback.symm, hcart.isoPullback_inv_snd⟩

/-- Descent core for clause (b) of `qcqs_base_change_fppf_local`: over a test `t`, a
representation with property `P` of the base change `Q.snd` gives a representation of `f`
over the pullback test along a scheme cover `w` that is flat, surjective and locally of
finite presentation, with property `P`. -/
private theorem qcqs_base_change_core {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
    (Q : TwoCartesianSquare f g)
    (hfTrue : IsRepresentableWith (fun _ _ _ => True) f)
    (hgFlat : IsRepresentableWith (HoldsViaSome @Flat) g)
    (hgSurj : IsRepresentableWith (HoldsViaSome @Surjective) g)
    (hgLFP : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) g)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor ⟶ G)
    (P : BaseHomProperty.{u}) (hPQ : IsRepresentableWith P Q.snd)
    (htransfer : ∀ {S : Scheme.{u}} {X Y : SchemePresheaf.{u}} {qX : X ⟶ yoneda.obj S}
      {qY : Y ⟶ yoneda.obj S} (e : X ≅ Y), e.hom ≫ qY = qX → P qY → P qX) :
    ∃ (Rf : SpaceRep f t) (U : Scheme.{u}) (w : U ⟶ T),
      Flat w ∧ Surjective w ∧ LocallyOfFinitePresentation w ∧
      ∃ Rf2 : SpaceRep f ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map w) :
        (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫ t),
        P Rf2.toBase := by
  obtain ⟨Rf, -⟩ := hfTrue.2.2 T t
  obtain ⟨RgFlat, hRgFlat⟩ := hgFlat.2.2 T t
  obtain ⟨RgSurj, hRgSurj⟩ := hgSurj.2.2 T t
  obtain ⟨RgLFP, hRgLFP⟩ := hgLFP.2.2 T t
  have htr : ∀ {P' : MorphismProperty Scheme.{u}} {X Y : SchemePresheaf.{u}}
      {qX : X ⟶ yoneda.obj T} {qY : Y ⟶ yoneda.obj T} (e : X ≅ Y) (he : e.hom ≫ qY = qX),
      HoldsViaSome P' qY → HoldsViaSome P' qX := by
    intro P' X Y qX qY e he h
    obtain ⟨π, hπ⟩ := h
    have h2 : (π.a ≫ e.inv) ≫ qX = π.a ≫ qY := by
      calc (π.a ≫ e.inv) ≫ qX = π.a ≫ (e.inv ≫ qX) := Category.assoc _ _ _
        _ = π.a ≫ ((e.inv ≫ e.hom) ≫ qY) := by
            rw [← he, Category.assoc e.inv e.hom qY]
        _ = π.a ≫ qY := by rw [e.inv_hom_id, Category.id_comp]
    let π' : EtalePresentation X :=
      { U := π.U, a := π.a ≫ e.inv, isEtaleAtlas := π.isEtaleAtlas.comp_iso e.symm }
    refine ⟨π', ?_⟩
    show P' (yoneda.preimage ((π.a ≫ e.inv) ≫ qX))
    rw [h2]; exact hπ
  obtain ⟨eS, heS⟩ := space_representation_iso_over_base RgFlat RgSurj
  obtain ⟨eL, heL⟩ := space_representation_iso_over_base RgFlat RgLFP
  have hSurj' : HoldsViaSome @Surjective RgFlat.toBase := htr eS heS hRgSurj
  have hLfp' : HoldsViaSome @LocallyOfFinitePresentation RgFlat.toBase := htr eL heL hRgLFP
  obtain ⟨U0, a0, ha0⟩ := RgFlat.isAlgebraicSpace.exists_etaleAtlas
  let π : EtalePresentation RgFlat.space := ⟨U0, a0, ha0⟩
  let v : U0 ⟶ T := yoneda.preimage (π.a ≫ RgFlat.toBase)
  have hvflat : Flat v :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inl rfl)))
      RgFlat.isAlgebraicSpace RgFlat.toBase).mp hRgFlat π
  have hvsurj : Surjective v :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
      RgFlat.isAlgebraicSpace RgFlat.toBase).mp hSurj' π
  have hvlpf : LocallyOfFinitePresentation v :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      RgFlat.isAlgebraicSpace RgFlat.toBase).mp hLfp' π
  have hπv : π.a ≫ RgFlat.toBase = yoneda.map v := (yoneda.map_preimage _).symm
  have e1 : (CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫
        RgFlat.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.snd g t) ≅
      CategoryTheory.Pseudofunctor.ofPresheafMap (π.a ≫ RgFlat.toBase) := by
    refine Pseudofunctor.StrongTrans.isoMk (fun b => ?_) ?_
    · exact Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (by rfl)) (by
        intro x y k
        exact (fun {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj
            (.mk (op b.as.unop))} (p q : M ⟶ N) => Subsingleton.elim p q) _ _))
    · intro a b f'
      ext x
      first
        | exact (fun {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj
            (.mk (op a.as.unop))} (p q : M ⟶ N) => Subsingleton.elim p q) _ _
        | apply Discrete.hom_eq
        | exact (fun {M N : (schemeStack T).toSchPseudofunctor.obj a} (p q : M ⟶ N) =>
            Subsingleton.elim p q) _ _
  have isoHS : ((CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫ RgFlat.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst g t) ≫ g) ≅ ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map v) :
      (schemeStack U0).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫ t) := by
    have s1 : ((CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫ RgFlat.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst g t) ≫ g) ≅
        CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫ ((RgFlat.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst g t) ≫ g) :=
      Bicategory.associator _ _ _
    have s2 : CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫ ((RgFlat.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst g t) ≫ g) ≅
        CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫ (RgFlat.bicategoricalEquivalence.hom ≫ (TauCeti.Stack.twoFiberProduct.fst g t ≫ g)) :=
      Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _)
    have s3 : CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫ (RgFlat.bicategoricalEquivalence.hom ≫ (TauCeti.Stack.twoFiberProduct.fst g t ≫ g)) ≅
        CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫ (RgFlat.bicategoricalEquivalence.hom ≫ (TauCeti.Stack.twoFiberProduct.snd g t ≫ t)) :=
      Bicategory.whiskerLeftIso _
        (Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso g t))
    have s4 : CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫ (RgFlat.bicategoricalEquivalence.hom ≫ (TauCeti.Stack.twoFiberProduct.snd g t ≫ t)) ≅
        CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫ ((RgFlat.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.snd g t) ≫ t) :=
      Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _).symm
    have s5 : CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫ ((RgFlat.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.snd g t) ≫ t) ≅
        (CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫ (RgFlat.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.snd g t)) ≫ t :=
      (Bicategory.associator _ _ _).symm
    have s6 : (CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫ (RgFlat.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.snd g t)) ≫ t ≅
        CategoryTheory.Pseudofunctor.ofPresheafMap (π.a ≫ RgFlat.toBase) ≫ t :=
      Bicategory.whiskerRightIso e1 t
    have s7 : CategoryTheory.Pseudofunctor.ofPresheafMap (π.a ≫ RgFlat.toBase) ≫ t ≅
        ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map v) :
      (schemeStack U0).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫ t) := by
      rw [hπv]
      exact Iso.refl _
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
  have hcan : IsRepresentableWith P (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) :=
    (isRepresentableWith_precomp_equivalence_iff
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f g Q.fst Q.snd Q.comm)
      (fun b => twoFiberProduct_lift_app_isEquivalence f g Q b)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) P).mp
      (isRepresentableWith_of_iso
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f g Q.fst Q.snd Q.comm).symm hPQ)
  obtain ⟨Rcan, hRcan⟩ := hcan.2.2 U0 (CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫
      RgFlat.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst g t)
  obtain ⟨E, hNat, hSnd⟩ := dmPullbackProjectionFiberEquiv.{u + 1, u, u + 1, u} f g (CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫
      RgFlat.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst g t)
  obtain ⟨Rf1, hsig1⟩ := dmPullbackProjectionSpaceRepTransportSymm f g (CategoryTheory.Pseudofunctor.ofPresheafMap π.a ≫
      RgFlat.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst g t) E hNat hSnd Rcan
  have hRf1 : P Rf1.toBase :=
    (congrArg (fun s : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj U0 => P s.2) hsig1).symm ▸ hRcan
  obtain ⟨Rf2, ei, hei⟩ := spaceRep_of_modification hfTrue.2.1 isoHS.symm.hom.as Rf1
  have hRf2 : P Rf2.toBase := htransfer ei hei.symm hRf1
  exact ⟨Rf, U0, v, hvflat, hvsurj, hvlpf, Rf2, hRf2⟩

/-- Quasi-compact and quasi-separated morphisms of pseudofunctors are stable under base change
along any morphism of groupoid-valued pseudofunctors, and for a morphism representable by
algebraic spaces they descend along a base change that is representable by algebraic spaces,
flat, surjective and locally of finite presentation (locality on the target for the fppf
topology). -/
@[blueprint "def.stack_layer.users.dm_realization.v1.qcqs_base_change_fppf_local"]
theorem qcqs_base_change_fppf_local {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
    (Q : TwoCartesianSquare f g) :
    ((dmFiniteTypeProperStacks.IsQuasiCompactStackHom f →
        dmFiniteTypeProperStacks.IsQuasiCompactStackHom Q.snd) ∧
      (dmFiniteTypeProperStacks.IsQuasiSeparatedStackHom f →
        dmFiniteTypeProperStacks.IsQuasiSeparatedStackHom Q.snd)) ∧
    (IsRepresentableWith (fun _ _ _ => True) f →
      IsRepresentableWith (HoldsViaSome @Flat) g →
      IsRepresentableWith (HoldsViaSome @Surjective) g →
      IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) g →
      (dmFiniteTypeProperStacks.IsQuasiCompactStackHom Q.snd →
        dmFiniteTypeProperStacks.IsQuasiCompactStackHom f) ∧
      (dmFiniteTypeProperStacks.IsQuasiSeparatedStackHom Q.snd →
        dmFiniteTypeProperStacks.IsQuasiSeparatedStackHom f)) := by
  classical
  -- (a) Base change: a representation of `f` over `t ≫ g` is, by
  -- `dmPullbackProjectionSpaceRep`, a representation of the canonical second projection
  -- over `t` with the same space and projection; `Q.snd` is the canonical second projection
  -- precomposed with the comparison equivalence `θ` from the apex (TauCeti's lift, whose
  -- fibre functors are the equivalence in `Q.isEquivalence`), so representability transfers
  -- by precomposition invariance and `liftCompSnd`.
  let θ : Q.apex ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f g :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f g Q.fst Q.snd Q.comm
  have key : ∀ (P : BaseHomProperty.{u}), IsRepresentableWith P f →
      IsRepresentableWith P Q.snd := by
    intro P hf
    have hψ : ∀ b : Scheme.{u}ᵒᵖ,
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f g Q.fst Q.snd Q.comm).app ⟨b⟩ |>.toFunctor.IsEquivalence :=
      fun b => twoFiberProduct_lift_app_isEquivalence f g Q b
    have hcan : IsRepresentableWith P (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) := by
      refine ⟨fun T => ?_, Q.isGroupoidValued_base, fun T t => ?_⟩
      · haveI := hf.1 T
        haveI := Q.isGroupoidValued_base T
        show IsGroupoid (CategoricalPullback (f.app ⟨op T⟩).toFunctor (g.app ⟨op T⟩).toFunctor)
        infer_instance
      · obtain ⟨R, hP⟩ := hf.2.2 T (t.vcomp g)
        obtain ⟨R', hsig⟩ := dmPullbackProjectionSpaceRep f g t R
        exact ⟨R', (congrArg (fun s : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj T => P s.2) hsig).symm ▸ hP⟩
    have hpre := (isRepresentableWith_precomp_equivalence_iff
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f g Q.fst Q.snd Q.comm) hψ
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) P).mpr hcan
    exact isRepresentableWith_of_iso
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f g Q.fst Q.snd Q.comm) hpre
  refine ⟨⟨key IsQuasiCompactHom, key dmFiniteTypeProperStacks.IsQuasiSeparatedHom⟩, ?_⟩
  intro hfTrue hgFlat hgSurj hgLFP
  -- (b) Descent: over a test `t : h_T ⟶ G`, a representation `Rg` of `g` has, on some étale
  -- presentation of its space, a scheme cover `v : U ⟶ T` that is flat, surjective and of
  -- locally finite presentation at once (presentation-independence of the three properties,
  -- transferred to one representation via the isomorphisms over `T`). The presentation gives
  -- a point `tH : h_U ⟶ H` through `g` whose composite with `g` is isomorphic to `t` pulled
  -- back along `v`; a representation of `Q.snd` over `tH` with the property gives, through
  -- the canonical second projection and the reverse pullback-projection transport, a
  -- representation of `f` over that pullback with the property. Representation independence
  -- and `qcqs_representation_base_change_iso` turn it into quasi-compactness (resp.
  -- quasi-separatedness) of the base change of a representation of `f` along `v`, and the
  -- single-map descent clauses of `qcqs_stack_morphism_stability` conclude.
  refine ⟨?_, ?_⟩
  · intro hQCQ
    change IsRepresentableWith IsQuasiCompactHom f
    refine ⟨hfTrue.1, hfTrue.2.1, fun T t => ?_⟩
    obtain ⟨Rf, U, v, hvf, hvs, hvl, Rf2, hRf2⟩ :=
      qcqs_base_change_core f g Q hfTrue hgFlat hgSurj hgLFP T t IsQuasiCompactHom hQCQ (fun e he h => isQuasiCompactHom_of_iso_over e he h)
    obtain ⟨RfU, -⟩ := hfTrue.2.2 U
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map v) :
        (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫ t :
        (schemeStack U).toSchPseudofunctor ⟶ G)
    obtain ⟨e0, he0⟩ := space_representation_iso_over_base RfU Rf2
    have hRfU : IsQuasiCompactHom RfU.toBase := isQuasiCompactHom_of_iso_over e0 he0 hRf2
    obtain ⟨ef, hef⟩ := qcqs_representation_base_change_iso hfTrue.1 hfTrue.2.1 f t v Rf RfU
    have hpb : IsQuasiCompactHom (pullback.snd Rf.toBase (yoneda.map v)) :=
      isQuasiCompactHom_of_iso_over ef hef hRfU
    exact ⟨Rf, qcqs_stack_morphism_stability.2.2.2.2.1 Rf.toBase v hvf hvs hvl hpb⟩
  · intro hQSQ
    change IsRepresentableWith dmFiniteTypeProperStacks.IsQuasiSeparatedHom f
    refine ⟨hfTrue.1, hfTrue.2.1, fun T t => ?_⟩
    obtain ⟨Rf, U, v, hvf, hvs, hvl, Rf2, hRf2⟩ :=
      qcqs_base_change_core f g Q hfTrue hgFlat hgSurj hgLFP T t dmFiniteTypeProperStacks.IsQuasiSeparatedHom hQSQ
        (fun e he h => isQuasiSeparatedHom_of_iso_over e he h)
    obtain ⟨RfU, -⟩ := hfTrue.2.2 U
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map v) :
        (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫ t :
        (schemeStack U).toSchPseudofunctor ⟶ G)
    have hRfU : dmFiniteTypeProperStacks.IsQuasiSeparatedHom RfU.toBase :=
      (representation_qs_independence Rf2 RfU).mp hRf2
    obtain ⟨ef, hef⟩ := qcqs_representation_base_change_iso hfTrue.1 hfTrue.2.1 f t v Rf RfU
    have hpb : dmFiniteTypeProperStacks.IsQuasiSeparatedHom
        (pullback.snd Rf.toBase (yoneda.map v)) :=
      isQuasiSeparatedHom_of_iso_over ef hef hRfU
    exact ⟨Rf, qcqs_stack_morphism_stability.2.2.2.2.2.1 Rf.toBase v hvf hvs hvl hpb⟩

/-- For a morphism representable by algebraic spaces, quasi-compactness and quasi-separatedness
may be tested on affine schemes `T` only. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.qcqs_affine_base_criterion"]
theorem qcqs_affine_base_criterion {F G : SchPseudofunctor.{u}} (f : F ⟶ G)
    (hf : IsRepresentableWith (fun _ _ _ => True) f) :
    (dmFiniteTypeProperStacks.IsQuasiCompactStackHom f ↔
      ∀ (T : Scheme.{u}) (_ : IsAffine T) (t : (schemeStack T).toSchPseudofunctor ⟶ G),
        ∃ R : SpaceRep f t, IsQuasiCompactHom R.toBase) ∧
    (dmFiniteTypeProperStacks.IsQuasiSeparatedStackHom f ↔
      ∀ (T : Scheme.{u}) (_ : IsAffine T) (t : (schemeStack T).toSchPseudofunctor ⟶ G),
        ∃ R : SpaceRep f t,
          dmFiniteTypeProperStacks.IsQuasiSeparatedHom R.toBase) := by
  classical
  have pcomp : ∀ {A B C : SchemePresheaf.{u}} (φ : A ⟶ B) (ψ : B ⟶ C) (x : Points A),
      Points.map (φ ≫ ψ) x = Points.map ψ (Points.map φ x) := by
    exact pointsMap_comp
  have pid : ∀ (A : SchemePresheaf.{u}) (x : Points A), Points.map (𝟙 A) x = x := by
    exact pointsMap_id
  have pcont : ∀ {A B : SchemePresheaf.{u}} (φ : A ⟶ B), Continuous (Points.map φ) := by
    intro A B φ
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    have h : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
        fun y => Points.map (u ≫ φ) (schemePoint U y) :=
      funext fun y => (pcomp u φ _).symm
    rw [h]
    exact continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
  have compactIso {A B : SchemePresheaf.{u}} (e : A ≅ B) :
      CompactSpace (Points A) ↔ CompactSpace (Points B) := by
    let h : Points A ≃ₜ Points B :=
      Homeomorph.mk ⟨Points.map e.hom, Points.map e.inv,
        fun x => by rw [← pcomp, e.hom_inv_id, pid],
        fun x => by rw [← pcomp, e.inv_hom_id, pid]⟩ (pcont e.hom) (pcont e.inv)
    exact ⟨fun hA => @Homeomorph.compactSpace _ _ _ _ hA h,
      fun hB => @Homeomorph.compactSpace _ _ _ _ hB h.symm⟩
  have compactSelf {X : SchemePresheaf.{u}} {T : Scheme.{u}} (q : X ⟶ yoneda.obj T)
      (hT : IsAffine T) (hq : IsQuasiCompactHom q) : CompactSpace (Points X) := by
    have h := hq T hT (𝟙 T)
    have e : pullback q (yoneda.map (𝟙 T)) ≅ X :=
      (pullback.congrHom rfl (yoneda.map_id T)).trans (asIso (pullback.fst q (𝟙 _)))
    exact (compactIso e).mp h
  have diagonalTest {X Y A D : SchemePresheaf.{u}}
      (q : X ⟶ A) (p : Y ⟶ D) (k : Y ⟶ X) (z : D ⟶ A)
      (h : IsPullback k p q z) (a : D ⟶ pullback q q)
      (ha : a ≫ pullback.fst q q ≫ q = z) :
      ∃ b : D ⟶ pullback p p,
        Nonempty (pullback (pullback.diagonal q) a ≅ pullback (pullback.diagonal p) b) := by
    let l₁ : D ⟶ Y := h.lift (a ≫ pullback.fst q q) (𝟙 D) (by simpa using ha)
    have ha₂ : a ≫ pullback.snd q q ≫ q = z := by
      rw [← pullback.condition, ha]
    let l₂ : D ⟶ Y := h.lift (a ≫ pullback.snd q q) (𝟙 D) (by simpa using ha₂)
    let b : D ⟶ pullback p p := pullback.lift l₁ l₂ (by simp [l₁, l₂])
    let V := pullback (pullback.diagonal q) a
    let W := pullback (pullback.diagonal p) b
    let u : V ⟶ X := pullback.fst _ _
    let v : V ⟶ D := pullback.snd _ _
    have huv₁ : u = v ≫ a ≫ pullback.fst q q := by
      have hw := congrArg (fun m => m ≫ pullback.fst q q)
        (pullback.condition (f := pullback.diagonal q) (g := a))
      simpa [u, v, Category.assoc] using hw
    have huv₂ : u = v ≫ a ≫ pullback.snd q q := by
      have hw := congrArg (fun m => m ≫ pullback.snd q q)
        (pullback.condition (f := pullback.diagonal q) (g := a))
      simpa [u, v, Category.assoc] using hw
    let d : V ⟶ Y := h.lift u v (by rw [huv₁, Category.assoc, Category.assoc, ha])
    have hd₁ : d = v ≫ l₁ := by
      apply h.hom_ext <;> simp [d, l₁, huv₁, Category.assoc]
    have hd₂ : d = v ≫ l₂ := by
      apply h.hom_ext <;> simp [d, l₂, huv₂, Category.assoc]
    let forward : V ⟶ W := pullback.lift d v (by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id,
          b, pullback.lift_fst]
        exact hd₁
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id,
          b, pullback.lift_snd]
        exact hd₂)
    let backward : W ⟶ V := pullback.lift (pullback.fst _ _ ≫ k) (pullback.snd _ _) (by
      apply pullback.hom_ext
      · have hw := congrArg (fun m => m ≫ pullback.fst p p ≫ k)
          (pullback.condition (f := pullback.diagonal p) (g := b))
        simpa [b, l₁, Category.assoc, pullback.lift_fst_assoc] using hw
      · have hw := congrArg (fun m => m ≫ pullback.snd p p ≫ k)
          (pullback.condition (f := pullback.diagonal p) (g := b))
        simpa [b, l₂, Category.assoc, pullback.lift_snd_assoc] using hw)
    refine ⟨b, ⟨⟨forward, backward, ?_, ?_⟩⟩⟩
    · apply (cancel_mono (pullback.snd (pullback.diagonal q) a)).1
      simp [forward, backward, v, Category.assoc]
    · apply (cancel_mono (pullback.snd (pullback.diagonal p) b)).1
      simp [forward, backward, v, Category.assoc]
  rcases hf with ⟨hF, hG, hrep⟩
  constructor
  · constructor
    · intro h T _ t
      exact h.2.2 T t
    · intro h
      change IsRepresentableWith IsQuasiCompactHom f
      refine ⟨hF, hG, ?_⟩
      intro T t
      obtain ⟨R, _⟩ := hrep T t
      refine ⟨R, ?_⟩
      intro S hS s
      obtain ⟨R', hR'⟩ := h S hS
        ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s) :
          (schemeStack S).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫ t : (schemeStack S).toSchPseudofunctor ⟶ _)
      obtain ⟨e, _⟩ := qcqs_representation_base_change_iso hF hG f t s R R'
      exact (compactIso e).mpr (compactSelf R'.toBase hS hR')
  · constructor
    · intro h T _ t
      exact h.2.2 T t
    · intro h
      change IsRepresentableWith dmFiniteTypeProperStacks.IsQuasiSeparatedHom f
      refine ⟨hF, hG, ?_⟩
      intro T t
      obtain ⟨R, _⟩ := hrep T t
      refine ⟨R, ?_⟩
      change ∀ (S : Scheme.{u}) (_ : IsAffine S)
        (a : yoneda.obj S ⟶ pullback R.toBase R.toBase),
        IsQuasiCompactHom (pullback.snd (pullback.diagonal R.toBase) a)
      intro S _ a S' hS' s
      let a' := yoneda.map s ≫ a
      obtain ⟨r, hr⟩ := yoneda.map_surjective (a' ≫ pullback.fst _ _ ≫ R.toBase)
      obtain ⟨R', hR'⟩ := h S' hS'
        ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map r) :
          (schemeStack S').toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ≫ t : (schemeStack S').toSchPseudofunctor ⟶ _)
      obtain ⟨e, he⟩ := qcqs_representation_base_change_iso hF hG f t r R R'
      let k : R'.space ⟶ R.space := e.inv ≫ pullback.fst R.toBase (yoneda.map r)
      have hk : IsPullback k R'.toBase R.toBase (yoneda.map r) := by
        apply IsPullback.of_iso_pullback
          (i := e.symm) (w₁ := rfl)
        · constructor
          dsimp [k]
          rw [Category.assoc, pullback.condition, ← he]
          simp
        · rw [← he]
          simp
      obtain ⟨b, ⟨d⟩⟩ := diagonalTest R.toBase R'.toBase k (yoneda.map r) hk a' hr.symm
      have hb : IsQuasiCompactHom (pullback.snd (pullback.diagonal R'.toBase) b) :=
        hR' S' hS' b
      have hc : CompactSpace (Points (pullback (pullback.diagonal R.toBase) a')) :=
        (compactIso d).mpr (compactSelf _ hS' hb)
      let en := pullbackLeftPullbackSndIso (pullback.diagonal R.toBase) a (yoneda.map s)
      exact (compactIso en).mpr hc

end HodgeAtoms.Stack
