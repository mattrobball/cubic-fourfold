module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import Mathlib.AlgebraicGeometry.Properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.is_normal_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.whole_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.closed_chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.stalk_dim_one
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed.spaceRep_fibFactor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comm_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comm_iso.api

@[expose] public section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma subDisc {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (m n : x ⟶ y) :
    m = n := by
  rcases m with ⟨hm⟩; rcases n with ⟨hn⟩; rfl

private lemma eqOfDiscHom {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (m : x ⟶ y) :
    x = y := by
  rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
  obtain rfl : x = y := Discrete.eq_of_hom m; rfl

private lemma specField_nonempty {S : Scheme.{u}} (hS : IsSpecOfField S) : Nonempty S := by
  rcases hS with ⟨R, hR, ⟨eS⟩⟩
  let _ : Field R := hR.toField
  exact ⟨eS.inv ⟨⊥, Ideal.isPrime_bot⟩⟩

private lemma ofScheme_vcomp_schemeStackMap {Z : StackInGroupoids.{u}} {S T : Scheme.{u}}
    (g : S ⟶ T) (t : StackInGroupoids.Hom (schemeStack T) Z) (s : S) :
    StackPoints.ofScheme ((HodgeAtoms.schemeStackMap g).vcomp t) s =
      StackPoints.ofScheme t (g.base s) := by
  let Ks : Scheme.{u} := Spec (S.residueField s)
  let cs : Ks ⟶ S := S.fromSpecResidueField s
  let r : Ks ⟶ Spec (T.residueField (g.base s)) := Spec.map (g.residueFieldMap s)
  have hr : r ≫ T.fromSpecResidueField (g.base s) = cs ≫ g :=
    g.SpecMap_residueFieldMap_fromSpecResidueField s
  refine Quot.sound ⟨Ks, ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 Ks, r, ⟨?_⟩⟩
  let ZF := Z.toSchPseudofunctor
  have i1 : (ZF.map (𝟙 Ks).op.toLoc).toFunctor.obj
        ((ZF.map cs.op.toLoc).toFunctor.obj
          ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S ≫ g))))) ≅
      (ZF.map cs.op.toLoc).toFunctor.obj
        ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g))) :=
    (Cat.Hom.toNatIso (ZF.mapId ⟨op Ks⟩)).app _ ≪≫
      (ZF.map cs.op.toLoc).toFunctor.mapIso
        (eqToIso (congrArg (t.app ⟨op S⟩).toFunctor.obj
          (congrArg (fun m => ULift.up (Discrete.mk m)) (Category.id_comp g))))
  have htNat : (t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g)) ≅
      (ZF.map g.op.toLoc).toFunctor.obj
        ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) := by
    have hcid : ((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T))) = ULift.up (Discrete.mk g) := by
      change ULift.up (Discrete.mk (g ≫ 𝟙 T)) = ULift.up (Discrete.mk g)
      rw [Category.comp_id]
    exact eqToIso (congrArg (t.app ⟨op S⟩).toFunctor.obj hcid.symm) ≪≫
      (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).app _
  have i2 : (ZF.map cs.op.toLoc).toFunctor.obj
        ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g))) ≅
      (ZF.map (cs ≫ g).op.toLoc).toFunctor.obj
        ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) :=
    (ZF.map cs.op.toLoc).toFunctor.mapIso htNat ≪≫
      ((Cat.Hom.toNatIso (ZF.mapComp g.op.toLoc cs.op.toLoc)).app _).symm
  have i3 : (ZF.map (cs ≫ g).op.toLoc).toFunctor.obj
        ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
      (ZF.map r.op.toLoc).toFunctor.obj
        ((ZF.map (T.fromSpecResidueField (g.base s)).op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) :=
    eqToIso (congrArg (fun m : Ks ⟶ T =>
      (ZF.map m.op.toLoc).toFunctor.obj
        ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) hr.symm) ≪≫
      (Cat.Hom.toNatIso (ZF.mapComp (T.fromSpecResidueField (g.base s)).op.toLoc r.op.toLoc)).app _
  exact i1 ≪≫ i2 ≪≫ i3

private lemma irreducibleSpace_of_wholeIntegral {K : Type u} [Field K]
    {Z : StackOver (Spec (.of K))} (ZW : IntegralClosedSubstack Z)
    (hZW : ZW.W.objects.prop = ⊤) :
    @IrreducibleSpace (StackPoints Z.X) (StackPoints.instTopologicalSpace Z.X) := by
  have hsurj : Function.Surjective ZW.W.pointsMap := by
    intro q
    refine Quot.inductionOn q fun a => ?_
    have hmem : ZW.W.objects.prop ⟨op a.S⟩ a.x := by rw [hZW]; trivial
    exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hmem⟩⟩, rfl⟩
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points ZW.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology ZW.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z.X) :=
    dmFiniteTypeProperStacks.pointsTopology Z.X
  have _ : IrreducibleSpace (dmFiniteTypeProperStacks.points ZW.W.toStack) := ZW.irreducible
  exact hsurj.irreducibleSpace ZW.W.pointsMap_embedding.continuous

/-- Step 2a: Base change of a representable property `P` of `a₀ : h_{U₀} ⟶ Y` along `pL : X ⟶ Y`
when `X ×_Y h_{U₀}` is represented by a scheme `U'₀`. -/
private lemma spaceRep_fst_representableWith {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space)
    (P : BaseHomProperty.{u}) (haP : IsRepresentableWith P a₀) :
    IsRepresentableWith P
      ((HodgeAtoms.Stack.ofPresheafHom e₀.hom :
          (schemeStack U'₀).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
        R₀.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀) := by
  let e₀PS : (schemeStack U'₀).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space :=
    HodgeAtoms.Stack.ofPresheafHom e₀.hom
  let q₀ : StackInGroupoids.Hom (schemeStack U'₀) X :=
    e₀PS ≫ R₀.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
  refine ⟨(schemeStack U'₀).isGroupoid, X.isGroupoid, ?_⟩
  intro T t
  obtain ⟨Q, hQ⟩ := haP.2.2 T (t.vcomp pL)
  let e₀InvPS : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space ⟶
      (schemeStack U'₀).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom e₀.inv
  let eEquiv (b : Scheme.{u}ᵒᵖ) :
      CategoryTheory.Equivalence.{u, u} ((schemeStack U'₀).toSchPseudofunctor.obj ⟨b⟩)
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space).obj ⟨b⟩) :=
    CategoryTheory.Equivalence.mk
      (e₀PS.app ⟨b⟩).toFunctor
      (e₀InvPS.app ⟨b⟩).toFunctor
      (NatIso.ofComponents
        (fun x => eqToIso (by
          cases x with | up x => cases x with | mk x =>
          change ULift.up (Discrete.mk x) =
            ULift.up (Discrete.mk (e₀.inv.app b (e₀.hom.app b x)))
          have h := congrArg (fun φ : yoneda.obj U'₀ ⟶ yoneda.obj U'₀ => φ.app b x) e₀.hom_inv_id
          exact congrArg (fun y => ULift.up (Discrete.mk y)) h.symm))
        (fun _ => subDisc _ _))
      (NatIso.ofComponents
        (fun x => eqToIso (by
          cases x with | up x => cases x with | mk x =>
          change ULift.up (Discrete.mk (e₀.hom.app b (e₀.inv.app b x))) =
            ULift.up (Discrete.mk x)
          have h := congrArg (fun φ : R₀.space ⟶ R₀.space => φ.app b x) e₀.inv_hom_id
          exact congrArg (fun y => ULift.up (Discrete.mk y)) h))
        (fun _ => subDisc _ _))
  let E' (b : Scheme.{u}ᵒᵖ) :
      CategoryTheory.Equivalence.{u, u} ((schemeStack U'₀).toSchPseudofunctor.obj ⟨b⟩)
        (CategoricalPullback (pL.app ⟨b⟩).toFunctor (a₀.app ⟨b⟩).toFunctor) :=
    (eEquiv b).trans (letI := R₀.isEquivalence b; (R₀.equiv b).asEquivalence)
  let Φ (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a₀.app ⟨b⟩).toFunctor ((t.vcomp pL).app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (q₀.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun z =>
        let pz : CategoricalPullback (pL.app ⟨b⟩).toFunctor (a₀.app ⟨b⟩).toFunctor :=
          CategoricalPullback.mk ((t.app ⟨b⟩).toFunctor.obj z.snd) z.fst z.iso.symm
        CategoricalPullback.mk ((E' b).inverse.obj pz) z.snd
          ((CategoricalPullback.π₁ _ _).mapIso ((E' b).counitIso.app pz))
      map := fun {z₁ z₂} m =>
        let pz₁ : CategoricalPullback (pL.app ⟨b⟩).toFunctor (a₀.app ⟨b⟩).toFunctor :=
          CategoricalPullback.mk ((t.app ⟨b⟩).toFunctor.obj z₁.snd) z₁.fst z₁.iso.symm
        let pz₂ : CategoricalPullback (pL.app ⟨b⟩).toFunctor (a₀.app ⟨b⟩).toFunctor :=
          CategoricalPullback.mk ((t.app ⟨b⟩).toFunctor.obj z₂.snd) z₂.fst z₂.iso.symm
        let pm : pz₁ ⟶ pz₂ :=
          { fst := (t.app ⟨b⟩).toFunctor.map m.snd, snd := m.fst, w := m.w' }
        { fst := (E' b).inverse.map pm
          snd := m.snd
          w := congrArg CategoricalPullback.Hom.fst ((E' b).counit.naturality pm) }
      map_id := fun _ => CategoricalPullback.hom_ext (subDisc _ _) rfl
      map_comp := fun _ _ => CategoricalPullback.hom_ext (subDisc _ _) rfl }
  let Ψ (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (q₀.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (a₀.app ⟨b⟩).toFunctor ((t.vcomp pL).app ⟨b⟩).toFunctor :=
    { obj := fun w =>
        let rwObj := (E' b).functor.obj w.fst
        CategoricalPullback.mk rwObj.snd w.snd
          (rwObj.iso.symm ≪≫ (pL.app ⟨b⟩).toFunctor.mapIso w.iso)
      map := fun {w₁ w₂} m =>
        { fst := ((E' b).functor.map m.fst).snd
          snd := m.snd
          w := by
            have hm := ((E' b).functor.map m.fst).w'
            have hw := m.w
            change (a₀.app ⟨b⟩).toFunctor.map ((E' b).functor.map m.fst).snd ≫
                  (((E' b).functor.obj w₂.fst).iso.inv ≫
                    (pL.app ⟨b⟩).toFunctor.map w₂.iso.hom) =
                (((E' b).functor.obj w₁.fst).iso.inv ≫
                  (pL.app ⟨b⟩).toFunctor.map w₁.iso.hom) ≫
                  (pL.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd)
            rw [← Category.assoc, hm, Category.assoc]
            erw [← CategoryTheory.Functor.map_comp, hw, CategoryTheory.Functor.map_comp,
              Category.assoc] }
      map_id := fun _ => by apply CategoricalPullback.hom_ext; simp; rfl
      map_comp := fun _ _ => by apply CategoricalPullback.hom_ext; simp; rfl }
  let ΦEquiv (b : Scheme.{u}ᵒᵖ) :
      CategoryTheory.Equivalence.{u, u}
        (CategoricalPullback (a₀.app ⟨b⟩).toFunctor ((t.vcomp pL).app ⟨b⟩).toFunctor)
        (CategoricalPullback (q₀.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) := by
    refine CategoryTheory.Equivalence.mk (Φ b) (Ψ b) ?_ ?_
    · refine NatIso.ofComponents (fun z => ?_) (fun {z₁ z₂} m => ?_)
      · let pz : CategoricalPullback (pL.app ⟨b⟩).toFunctor (a₀.app ⟨b⟩).toFunctor :=
          CategoricalPullback.mk ((t.app ⟨b⟩).toFunctor.obj z.snd) z.fst z.iso.symm
        let εz := (E' b).counitIso.app pz
        exact CategoricalPullback.mkIso ((CategoricalPullback.π₂ _ _).mapIso εz).symm
          (Iso.refl z.snd) (by
            have hw := εz.inv.w'
            change (a₀.app ⟨b⟩).toFunctor.map εz.inv.snd ≫
                ((E' b).functor.obj ((E' b).inverse.obj pz)).iso.inv =
              z.iso.hom ≫ (pL.app ⟨b⟩).toFunctor.map εz.inv.fst at hw
            change (a₀.app ⟨b⟩).toFunctor.map εz.inv.snd ≫
                (((E' b).functor.obj ((E' b).inverse.obj pz)).iso.inv ≫
                  (pL.app ⟨b⟩).toFunctor.map εz.hom.fst) =
              z.iso.hom ≫ ((t.vcomp pL).app ⟨b⟩).toFunctor.map (𝟙 z.snd)
            rw [CategoryTheory.Functor.map_id, Category.comp_id]
            have hinv : εz.inv.fst ≫ εz.hom.fst = 𝟙 _ := by simp
            rw [← Category.assoc, hw]
            erw [Category.assoc, ← CategoryTheory.Functor.map_comp,
              hinv, CategoryTheory.Functor.map_id, Category.comp_id])
      · apply CategoricalPullback.hom_ext
        · let pz₁ : CategoricalPullback (pL.app ⟨b⟩).toFunctor (a₀.app ⟨b⟩).toFunctor :=
            CategoricalPullback.mk ((t.app ⟨b⟩).toFunctor.obj z₁.snd) z₁.fst z₁.iso.symm
          let pz₂ : CategoricalPullback (pL.app ⟨b⟩).toFunctor (a₀.app ⟨b⟩).toFunctor :=
            CategoricalPullback.mk ((t.app ⟨b⟩).toFunctor.obj z₂.snd) z₂.fst z₂.iso.symm
          let pm : pz₁ ⟶ pz₂ :=
            { fst := (t.app ⟨b⟩).toFunctor.map m.snd, snd := m.fst, w := m.w' }
          exact congrArg CategoricalPullback.Hom.snd ((E' b).counitIso.inv.naturality pm)
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · refine NatIso.ofComponents (fun w => ?_) (fun {w₁ w₂} m => ?_)
      · let rwObj := (E' b).functor.obj w.fst
        let pz : CategoricalPullback (pL.app ⟨b⟩).toFunctor (a₀.app ⟨b⟩).toFunctor :=
          CategoricalPullback.mk ((t.app ⟨b⟩).toFunctor.obj w.snd) rwObj.snd
            (rwObj.iso.symm ≪≫ (pL.app ⟨b⟩).toFunctor.mapIso w.iso).symm
        let γ : rwObj ≅ pz :=
          CategoricalPullback.mkIso w.iso (Iso.refl rwObj.snd) (by
            change (pL.app ⟨b⟩).toFunctor.map w.iso.hom ≫
                ((pL.app ⟨b⟩).toFunctor.map w.iso.inv ≫ rwObj.iso.hom) =
              rwObj.iso.hom ≫ (a₀.app ⟨b⟩).toFunctor.map (𝟙 rwObj.snd)
            rw [CategoryTheory.Functor.map_id, Category.comp_id]
            erw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
              CategoryTheory.Functor.map_id, Category.id_comp])
        let α : (E' b).inverse.obj pz ≅ w.fst :=
          ((E' b).inverse.mapIso γ.symm) ≪≫ ((E' b).unitIso.app w.fst).symm
        exact CategoricalPullback.mkIso α (Iso.refl w.snd) (by
          have hnat := congrArg CategoricalPullback.Hom.fst ((E' b).counit.naturality γ.inv)
          change ((E' b).functor.map ((E' b).inverse.map γ.inv ≫ (E' b).unitIso.inv.app w.fst)).fst ≫
              w.iso.hom =
            ((E' b).counit.app pz).fst ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 w.snd)
          erw [CategoryTheory.Functor.map_id, Category.comp_id, CategoryTheory.Functor.map_comp,
            CategoricalPullback.comp_fst, Category.assoc]
          change ((E' b).functor.map ((E' b).inverse.map γ.inv)).fst ≫
              ((E' b).functor.map ((E' b).unitIso.inv.app w.fst)).fst ≫ w.iso.hom =
            ((E' b).counit.app pz).fst
          have hinv : ((E' b).functor.map ((E' b).unitIso.inv.app w.fst)).fst =
              ((E' b).counit.app rwObj).fst := by
            have h1 := congrArg CategoricalPullback.Hom.fst ((E' b).functor_unitIso_comp w.fst)
            have h2 := congrArg (fun g =>
              ((E' b).functor.map ((E' b).unitIso.inv.app w.fst)).fst ≫ g) h1
            change ((E' b).functor.map ((E' b).unitIso.inv.app w.fst)).fst ≫
                ((E' b).functor.map ((E' b).unitIso.hom.app w.fst)).fst ≫
                  ((E' b).counit.app rwObj).fst =
              ((E' b).functor.map ((E' b).unitIso.inv.app w.fst)).fst ≫ 𝟙 _ at h2
            rw [Category.comp_id, ← Category.assoc] at h2
            have hcancel : ((E' b).functor.map ((E' b).unitIso.inv.app w.fst)).fst ≫
                ((E' b).functor.map ((E' b).unitIso.hom.app w.fst)).fst = 𝟙 _ :=
              congrArg CategoricalPullback.Hom.fst
                (by rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
                    CategoryTheory.Functor.map_id] :
                  (E' b).functor.map ((E' b).unitIso.inv.app w.fst) ≫
                    (E' b).functor.map ((E' b).unitIso.hom.app w.fst) = 𝟙 _)
            rw [hcancel, Category.id_comp] at h2
            exact h2.symm
          rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at hnat
          rw [hinv]
          erw [← Category.assoc, hnat, Category.assoc]
          change ((E' b).counit.app pz).fst ≫ w.iso.inv ≫ w.iso.hom = _
          rw [Iso.inv_hom_id, Category.comp_id])
      · exact CategoricalPullback.hom_ext (subDisc _ _)
          ((Category.comp_id _).trans (Category.id_comp _).symm)
  let Q' : SpaceRep q₀ t :=
    { space := Q.space
      isAlgebraicSpace := Q.isAlgebraicSpace
      equiv := fun b => Q.equiv b ⋙ Φ b
      isEquivalence := fun b =>
        ((letI := Q.isEquivalence b; (Q.equiv b).asEquivalence).trans
          (ΦEquiv b)).isEquivalence_functor
      naturality := fun {b b'} m => by
        refine NatIso.ofComponents (fun x => ?_) (fun {x y} k => ?_)
        · let w := (Φ b).obj ((Q.equiv b).obj x)
          let η (u : (schemeStack U'₀).toSchPseudofunctor.obj ⟨b⟩) :
              (E' b').functor.obj (((schemeStack U'₀).toSchPseudofunctor.map m.toLoc).toFunctor.obj u) ≅
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pL a₀ m).obj ((E' b).functor.obj u) :=
            (R₀.equiv b').mapIso ((Cat.Hom.toNatIso (e₀PS.naturality m.toLoc)).app u) ≪≫
              (R₀.naturality m).app ((e₀PS.app ⟨b⟩).toFunctor.obj u)
          have hstep3 :
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₀ (t.vcomp pL) m).obj ((Ψ b).obj w) ≅
                (Ψ b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₀ t m).obj w) := by
            refine CategoricalPullback.mkIso
              ((CategoricalPullback.π₂ _ _).mapIso (η w.fst)).symm (Iso.refl _) ?_
            have hηw := (η w.fst).inv.w'
            have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a₀ (t.vcomp pL) m ((Ψ b).obj w)
            have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} q₀ t m w
            have h3 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} pL a₀ m ((E' b).functor.obj w.fst)
            have hqnat : (η w.fst).inv.fst ≫
                (Cat.Hom.toNatIso (q₀.naturality m.toLoc)).hom.app w.fst = 𝟙 _ := by
              have hhom : (Cat.Hom.toNatIso (q₀.naturality m.toLoc)).hom.app w.fst =
                  (η w.fst).hom.fst := by
                dsimp only [q₀, η, Iso.trans_hom, Functor.mapIso_hom]
                rw [Cat.Hom.toNatIso_hom,
                  Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
                  Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
                simp only [Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
                change (𝟙 _ ≫ ((R₀.equiv b').map ((e₀PS.naturality m.toLoc).hom.toNatTrans.app w.fst)).fst ≫
                  𝟙 _ ≫ (𝟙 _ ≫ ((R₀.naturality m).hom.app ((e₀PS.app ⟨b⟩).toFunctor.obj w.fst)).fst ≫
                    𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) = _
                simp only [Category.id_comp, Category.comp_id]; rfl
              rw [hhom]
              exact congrArg CategoricalPullback.Hom.fst (η w.fst).inv_hom_id
            change (a₀.app ⟨b'⟩).toFunctor.map (η w.fst).inv.snd ≫
                (((E' b').functor.obj
                  (((schemeStack U'₀).toSchPseudofunctor.map m.toLoc).toFunctor.obj w.fst)).iso.inv ≫
                  (pL.app ⟨b'⟩).toFunctor.map
                    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₀ t m).obj w).iso.hom) =
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₀ (t.vcomp pL) m).obj ((Ψ b).obj w)).iso.hom ≫
                ((t.vcomp pL).app ⟨b'⟩).toFunctor.map (𝟙 _)
            rw [CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc, hηw,
              Category.assoc]
            erw [← CategoryTheory.Functor.map_comp, h2, ← Category.assoc, hqnat,
              Category.id_comp, h1]
            have h3inv : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pL a₀ m).obj
                ((E' b).functor.obj w.fst)).iso.inv =
                (Cat.Hom.toNatIso (a₀.naturality m.toLoc)).hom.app ((E' b).functor.obj w.fst).snd ≫
                  (Y.toSchPseudofunctor.map m.toLoc).toFunctor.map
                    ((E' b).functor.obj w.fst).iso.inv ≫
                  (Cat.Hom.toNatIso (pL.naturality m.toLoc)).inv.app
                    ((E' b).functor.obj w.fst).fst := by
              apply (cancel_epi ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pL a₀ m).obj
                ((E' b).functor.obj w.fst)).iso.hom).mp
              rw [Iso.hom_inv_id]; erw [h3]
              simp only [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv]
              have ha_id : (a₀.naturality m.toLoc).inv.toNatTrans.app ((E' b).functor.obj w.fst).snd ≫
                  (a₀.naturality m.toLoc).hom.toNatTrans.app ((E' b).functor.obj w.fst).snd = 𝟙 _ :=
                Cat.Hom.inv_hom_id_toNatTrans_app _ _
              have hp_id : (pL.naturality m.toLoc).hom.toNatTrans.app ((E' b).functor.obj w.fst).fst ≫
                  (pL.naturality m.toLoc).inv.toNatTrans.app ((E' b).functor.obj w.fst).fst = 𝟙 _ :=
                Cat.Hom.hom_inv_id_toNatTrans_app _ _
              erw [Category.assoc, Category.assoc,
                ← Category.assoc ((a₀.naturality m.toLoc).inv.toNatTrans.app _), ha_id,
                Category.id_comp, ← Category.assoc ((Y.toSchPseudofunctor.map m.toLoc).toFunctor.map _),
                ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
                CategoryTheory.Functor.map_id, Category.id_comp, hp_id]
              rfl
            erw [h3inv, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
            have hpnat := (Cat.Hom.toNatIso (pL.naturality m.toLoc)).inv.naturality w.iso.hom
            dsimp at hpnat
            erw [← Category.assoc ((Cat.Hom.toNatIso (pL.naturality m.toLoc)).inv.app _),
              ← hpnat, Category.assoc,
              ← Category.assoc ((Y.toSchPseudofunctor.map m.toLoc).toFunctor.map _),
              ← CategoryTheory.Functor.map_comp]
            have hvcomp : ((t.vcomp pL).naturality m.toLoc).inv.toNatTrans.app w.snd =
                (pL.naturality m.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj w.snd) ≫
                  (pL.app ⟨b'⟩).toFunctor.map ((t.naturality m.toLoc).inv.toNatTrans.app w.snd) := by
              simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
                Oplax.StrongTrans.vcomp_naturality_inv,
                Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
              change 𝟙 _ ≫ (pL.naturality m.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj w.snd) ≫
                𝟙 _ ≫ (pL.app ⟨b'⟩).toFunctor.map ((t.naturality m.toLoc).inv.toNatTrans.app w.snd) ≫ 𝟙 _ = _
              simp only [Category.id_comp, Category.comp_id]
            erw [hvcomp]; rfl
          let hA : (Q.equiv b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q.space).map m.toLoc).toFunctor.obj x) ≅
              (Ψ b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₀ t m).obj w) :=
            (Q.naturality m).app x ≪≫
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₀ (t.vcomp pL) m).mapIso
                ((ΦEquiv b).unitIso.app ((Q.equiv b).obj x)) ≪≫ hstep3
          exact (Φ b').mapIso hA ≪≫
            (ΦEquiv b').counitIso.app ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q₀ t m).obj w)
        · obtain rfl := eqOfDiscHom k
          rw [subDisc k (𝟙 x), CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id] }
  have hQ'toBase : Q'.toBase = Q.toBase := rfl
  exact ⟨Q', hQ'toBase.symm ▸ hQ⟩

/-- Transparent componentwise natural isomorphism of a 2-isomorphism between strong transformations.
Unlike `Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)`, its `.hom` and `.inv` are
definitionally `(e.hom.as.app b).toNatTrans` and `(e.inv.as.app b).toNatTrans`. -/
private noncomputable def strongTrans_isoApp {F G : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {α β : F ⟶ G} (e : α ≅ β) (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (α.app b).toFunctor ≅ (β.app b).toFunctor :=
  { hom := (e.hom.as.app b).toNatTrans
    inv := (e.inv.as.app b).toNatTrans
    hom_inv_id := by
      ext x
      exact congrArg (fun m => (m.as.app b).toNatTrans.app x) e.hom_inv_id
    inv_hom_id := by
      ext x
      exact congrArg (fun m => (m.as.app b).toNatTrans.app x) e.inv_hom_id }

private lemma spaceRep_commIso_naturality_app {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space)
    {b b' : Scheme.{u}ᵒᵖ} (m : b ⟶ b') (x : b.unop ⟶ U'₀) :
    let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
    let q₀ : (schemeStack U'₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
        (schemeStack U'₀).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
      R₀.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
    let comm₀ := spaceRep_commIso pL a₀ R₀ e₀
    (pL.app ⟨b'⟩).toFunctor.map ((q₀.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x⟩⟩) ≫
      (pL.naturality m.toLoc).hom.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩) ≫
      (Y.toSchPseudofunctor.map m.toLoc).toFunctor.map
        ((comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩) =
    (comm₀.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x⟩⟩ ≫
      (a₀.app ⟨b'⟩).toFunctor.map (eqToHom (by
        change (⟨⟨(m.unop ≫ x) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U₀))) =
          ⟨⟨m.unop ≫ x ≫ h₀⟩⟩
        rw [Category.assoc])) ≫
      (a₀.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x ≫ h₀⟩⟩ := by
  intro h₀ q₀ comm₀
  have h := congrArg (fun f => f.toNatTrans.app
    (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U'₀)))) (comm₀.hom.as.naturality m.toLoc)
  simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
    Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv] at h
  change (((comm₀.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x⟩⟩ ≫
      𝟙 _ ≫ (a₀.app ⟨b'⟩).toFunctor.map (eqToHom (by
        change (⟨⟨(m.unop ≫ x) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U₀))) =
          ⟨⟨m.unop ≫ x ≫ h₀⟩⟩
        rw [Category.assoc])) ≫
      𝟙 _ ≫ (a₀.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x ≫ h₀⟩⟩ ≫ 𝟙 _)) =
    ((𝟙 _ ≫ (pL.app ⟨b'⟩).toFunctor.map ((q₀.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x⟩⟩) ≫
      𝟙 _ ≫ (pL.naturality m.toLoc).hom.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩) ≫ 𝟙 _) ≫
      (Y.toSchPseudofunctor.map m.toLoc).toFunctor.map ((comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩)) at h
  simp only [Category.id_comp, Category.comp_id, Category.assoc] at h
  exact h.symm

private lemma spaceRep_commIso_eq {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space)
    {b : Scheme.{u}ᵒᵖ} {x₁ x₂ : b.unop ⟶ U'₀} :
    let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
    let q₀ : StackInGroupoids.Hom (schemeStack U'₀) X :=
      (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
        (schemeStack U'₀).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
      R₀.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
    let comm₀ := spaceRep_commIso pL a₀ R₀ e₀
    ∀ (α : (q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x₁⟩⟩ ⟶ (q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x₂⟩⟩)
      (hx : x₁ ≫ h₀ = x₂ ≫ h₀),
      (pL.app ⟨b⟩).toFunctor.map α ≫ (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x₂⟩⟩ =
        (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x₁⟩⟩ ≫
          (a₀.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) hx)) →
      x₁ = x₂ := by
  intro h₀ q₀ comm₀ α hx hα
  have _ : (R₀.equiv b).IsEquivalence := R₀.isEquivalence b
  have hh₀_yoneda : e₀.hom ≫ R₀.toBase = yoneda.map h₀ := (yoneda.map_preimage _).symm
  have hcomm₀_app : ∀ x : b.unop ⟶ U'₀, ((R₀.equiv b).obj ⟨⟨e₀.hom.app b x⟩⟩).snd = ⟨⟨x ≫ h₀⟩⟩ := fun x =>
    pt_injective (congrArg (fun φ : yoneda.obj U'₀ ⟶ yoneda.obj U₀ => φ.app b x) hh₀_yoneda)
  let z₁ := (R₀.equiv b).obj ⟨⟨e₀.hom.app b x₁⟩⟩
  let z₂ := (R₀.equiv b).obj ⟨⟨e₀.hom.app b x₂⟩⟩
  have hz_snd : z₁.snd = z₂.snd :=
    (hcomm₀_app x₁).trans ((congrArg (fun m => ULift.up (Discrete.mk m)) hx).trans (hcomm₀_app x₂).symm)
  have hm_w : (pL.app ⟨b⟩).toFunctor.map α ≫ z₂.iso.hom =
      z₁.iso.hom ≫ (a₀.app ⟨b⟩).toFunctor.map (eqToHom hz_snd) := by
    rw [spaceRep_commIso_hom_app pL a₀ R₀ e₀ b x₁, spaceRep_commIso_hom_app pL a₀ R₀ e₀ b x₂] at hα
    apply (cancel_mono ((a₀.app ⟨b⟩).toFunctor.map (eqToHom (hcomm₀_app x₂)))).mp
    erw [Category.assoc, hα, Category.assoc, Category.assoc,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 2; exact subDisc _ _
  let m : z₁ ⟶ z₂ := { fst := α, snd := eqToHom hz_snd, w := hm_w }
  have hEqR : e₀.hom.app b x₁ = e₀.hom.app b x₂ := Discrete.eq_of_hom ((R₀.equiv b).preimage m)
  have h1 := congrArg (e₀.inv.app b) hEqR
  have h2 : e₀.inv.app b (e₀.hom.app b x₁) = x₁ :=
    congrArg (fun φ : yoneda.obj U'₀ ⟶ yoneda.obj U'₀ => φ.app b x₁) e₀.hom_inv_id
  have h3 : e₀.inv.app b (e₀.hom.app b x₂) = x₂ :=
    congrArg (fun φ : yoneda.obj U'₀ ⟶ yoneda.obj U'₀ => φ.app b x₂) e₀.hom_inv_id
  exact h2.symm.trans (h1.trans h3)

private lemma spaceRep_commIso_aut {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space)
    {b : Scheme.{u}ᵒᵖ} {x : b.unop ⟶ U'₀} :
    let q₀ : StackInGroupoids.Hom (schemeStack U'₀) X :=
      (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
        (schemeStack U'₀).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
      R₀.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
    let comm₀ := spaceRep_commIso pL a₀ R₀ e₀
    ∀ (α : (q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩ ⟶ (q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩),
      (pL.app ⟨b⟩).toFunctor.map α ≫ (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩ =
        (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩ →
      α = 𝟙 _ := by
  intro q₀ comm₀ α hα
  have _ : (R₀.equiv b).IsEquivalence := R₀.isEquivalence b
  let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
  have hh₀_yoneda : e₀.hom ≫ R₀.toBase = yoneda.map h₀ := (yoneda.map_preimage _).symm
  have hcomm₀_app : ((R₀.equiv b).obj ⟨⟨e₀.hom.app b x⟩⟩).snd = ⟨⟨x ≫ h₀⟩⟩ :=
    pt_injective (congrArg (fun φ : yoneda.obj U'₀ ⟶ yoneda.obj U₀ => φ.app b x) hh₀_yoneda)
  let z := (R₀.equiv b).obj ⟨⟨e₀.hom.app b x⟩⟩
  have hm_w : (pL.app ⟨b⟩).toFunctor.map α ≫ z.iso.hom = z.iso.hom ≫ (a₀.app ⟨b⟩).toFunctor.map (𝟙 z.snd) := by
    rw [spaceRep_commIso_hom_app pL a₀ R₀ e₀ b x] at hα
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (cancel_mono ((a₀.app ⟨b⟩).toFunctor.map (eqToHom hcomm₀_app))).mp
      (by erw [Category.assoc]; exact hα)
  let m : z ⟶ z := { fst := α, snd := 𝟙 _, w := hm_w }
  have hmPre : (R₀.equiv b).preimage m = 𝟙 _ := subDisc _ _
  have hm_id : m = 𝟙 z := by
    rw [← (R₀.equiv b).map_preimage m, hmPre]
    erw [CategoryTheory.Functor.map_id]
  exact congrArg CategoricalPullback.Hom.fst hm_id

/-- Helper: `p₁ ≫ pL ≅ p₂ ≫ pL` for the two projections `W = U'₀ ×_{U₀} U'₀ ⟶ U'₀`. -/
private noncomputable def spaceRep_diag_hcompIso {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space) :
    let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
    let q₀ : (schemeStack U'₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
        (schemeStack U'₀).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
      R₀.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
    let W : Scheme.{u} := Limits.pullback h₀ h₀
    let p₁ : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      (HodgeAtoms.schemeStackMap (Limits.pullback.fst h₀ h₀) :
        (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫ q₀
    let p₂ : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      (HodgeAtoms.schemeStackMap (Limits.pullback.snd h₀ h₀) :
        (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫ q₀
    p₁ ≫ pL ≅ p₂ ≫ pL := by
  intro h₀ q₀ W p₁ p₂
  let comm₀ := spaceRep_commIso pL a₀ R₀ e₀
  refine Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (NatIso.ofComponents
      (fun w =>
        (((strongTrans_isoApp comm₀ b)).app
            ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩) ≪≫
          (a₀.app b).toFunctor.mapIso (eqToIso (by
            change (⟨⟨(w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ :
                ULift.{u + 1} (Discrete (b.as.unop ⟶ U₀))) =
              ⟨⟨(w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩
            rw [Category.assoc, Category.assoc, Limits.pullback.condition])) ≪≫
          (((strongTrans_isoApp comm₀ b)).app
            ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩).symm)
      (fun {x y} k => by
        obtain rfl := eqOfDiscHom k
        rw [subDisc k (𝟙 x)]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]))) ?_
  intro b b' m
  rcases b with ⟨b₀⟩; rcases b' with ⟨b'₀⟩; rcases m with ⟨m₀⟩
  apply Cat.Hom₂.ext
  ext w
  simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
    Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
  have hfst_assoc : (⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.fst h₀ h₀⟩⟩ :
      ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) = ⟨⟨m₀.unop ≫ w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩ := by
    rw [Category.assoc]
  have hsnd_assoc : (⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.snd h₀ h₀⟩⟩ :
      ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) = ⟨⟨m₀.unop ≫ w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩ := by
    rw [Category.assoc]
  have hcond_b : (⟨⟨(w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ :
      ULift.{u + 1} (Discrete (b₀.unop ⟶ U₀))) = ⟨⟨(w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩ := by
    rw [Category.assoc, Category.assoc, Limits.pullback.condition]
  have hcond_b' : (⟨⟨((m₀.unop ≫ w.down.as) ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ :
      ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) = ⟨⟨((m₀.unop ≫ w.down.as) ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩ := by
    congr 2; simp only [Category.assoc, Limits.pullback.condition]
  change ((((comm₀.hom.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.fst h₀ h₀⟩⟩ ≫
        (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hcond_b') ≫
        (comm₀.inv.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.snd h₀ h₀⟩⟩) ≫
      𝟙 _ ≫ (pL.app ⟨b'₀⟩).toFunctor.map (𝟙 _ ≫ (q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hsnd_assoc) ≫
        𝟙 _ ≫ (q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩ ≫ 𝟙 _) ≫
      𝟙 _ ≫ (pL.naturality m₀.toLoc).hom.toNatTrans.app ((q₀.app ⟨b₀⟩).toFunctor.obj ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩) ≫ 𝟙 _)) =
    ((𝟙 _ ≫ (pL.app ⟨b'₀⟩).toFunctor.map (𝟙 _ ≫ (q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hfst_assoc) ≫
        𝟙 _ ≫ (q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩ ≫ 𝟙 _) ≫
      𝟙 _ ≫ (pL.naturality m₀.toLoc).hom.toNatTrans.app ((q₀.app ⟨b₀⟩).toFunctor.obj ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩) ≫ 𝟙 _) ≫
      (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩ ≫
          (a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hcond_b) ≫
          (comm₀.inv.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩))
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  have hmap1 : (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hsnd_assoc) ≫
        (q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩) =
      (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hsnd_assoc)) ≫
      (pL.app ⟨b'₀⟩).toFunctor.map
        ((q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩) :=
    CategoryTheory.Functor.map_comp _ _ _
  have hmap2 : (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hfst_assoc) ≫
        (q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩) =
      (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hfst_assoc)) ≫
      (pL.app ⟨b'₀⟩).toFunctor.map
        ((q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩) :=
    CategoryTheory.Functor.map_comp _ _ _
  have hmapY : (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩ ≫
          (a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hcond_b) ≫
          (comm₀.inv.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩) =
      (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩) ≫
      (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hcond_b)) ≫
      (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        ((comm₀.inv.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩) :=
    (CategoryTheory.Functor.map_comp (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor _ _).trans
      (congrArg (_ ≫ ·)
        (CategoryTheory.Functor.map_comp (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor _ _))
  erw [Category.comp_id, Category.comp_id, hmap1, hmap2, hmapY]
  simp only [Category.assoc]
  have hc1 := spaceRep_commIso_naturality_app pL a₀ R₀ e₀ m₀ (w.down.as ≫ Limits.pullback.fst h₀ h₀)
  have hc2 := spaceRep_commIso_naturality_app pL a₀ R₀ e₀ m₀ (w.down.as ≫ Limits.pullback.snd h₀ h₀)
  have hnat_c1 := ((strongTrans_isoApp comm₀ ⟨b'₀⟩)).hom.naturality
    (eqToHom (by
      change (⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.fst h₀ h₀⟩⟩ :
          ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) =
        ⟨⟨m₀.unop ≫ w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩
      rw [Category.assoc]))
  have hnat_c2 := ((strongTrans_isoApp comm₀ ⟨b'₀⟩)).inv.naturality
    (eqToHom (by
      change (⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.snd h₀ h₀⟩⟩ :
          ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) =
        ⟨⟨m₀.unop ≫ w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩
      rw [Category.assoc]))
  have hnat_a := (Cat.Hom.toNatIso (a₀.naturality m₀.toLoc)).hom.naturality
    (eqToHom (by
      change (⟨⟨(w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ :
          ULift.{u + 1} (Discrete (b₀.unop ⟶ U₀))) =
        ⟨⟨(w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩
      rw [Category.assoc, Category.assoc, Limits.pullback.condition]))
  apply (cancel_mono ((Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
    ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩))).mp
  have hcancel_b : (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        ((comm₀.inv.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩) ≫
      (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩) = 𝟙 _ := by
    erw [← CategoryTheory.Functor.map_comp,
      ((strongTrans_isoApp comm₀ ⟨b₀⟩)).inv_hom_id_app,
      CategoryTheory.Functor.map_id]
  have hcancel_b' : (comm₀.inv.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨m₀.unop ≫ w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩ ≫
      (comm₀.hom.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨m₀.unop ≫ w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩ = 𝟙 _ :=
    ((strongTrans_isoApp comm₀ ⟨b'₀⟩)).inv_hom_id_app _
  have hR_cancel : ((pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hfst_assoc)) ≫
        (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩) ≫
        (pL.naturality m₀.toLoc).hom.toNatTrans.app ((q₀.app ⟨b₀⟩).toFunctor.obj ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩) ≫
        (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩) ≫
        (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hcond_b)) ≫
        (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((comm₀.inv.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩)) ≫
      (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩) =
    (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hfst_assoc)) ≫
      (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩) ≫
      (pL.naturality m₀.toLoc).hom.toNatTrans.app ((q₀.app ⟨b₀⟩).toFunctor.obj ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩) ≫
      (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩) ≫
      (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hcond_b)) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcancel_b).trans (Category.comp_id _))))))))))
  have hL_assoc :
      ((comm₀.hom.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.fst h₀ h₀⟩⟩ ≫
        ((a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hcond_b') ≫
          (comm₀.inv.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.snd h₀ h₀⟩⟩) ≫
        ((pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hsnd_assoc)) ≫
          (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩)) ≫
        (pL.naturality m₀.toLoc).hom.toNatTrans.app ((q₀.app ⟨b₀⟩).toFunctor.obj ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩)) ≫
      (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩) =
      (comm₀.hom.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.fst h₀ h₀⟩⟩ ≫
        ((a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hcond_b') ≫
          (comm₀.inv.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.snd h₀ h₀⟩⟩) ≫
        (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hsnd_assoc)) ≫
        ((pL.app ⟨b'₀⟩).toFunctor.map ((q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩) ≫
          (pL.naturality m₀.toLoc).hom.toNatTrans.app ((q₀.app ⟨b₀⟩).toFunctor.obj ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩) ≫
          (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩)) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (Category.assoc _ _ _)))))
  have hc1' : (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩) ≫
        (pL.naturality m₀.toLoc).hom.toNatTrans.app ((q₀.app ⟨b₀⟩).toFunctor.obj ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩) ≫
        (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩) ≫
        (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hcond_b)) =
      (comm₀.hom.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨m₀.unop ≫ w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩ ≫
        (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
          change (⟨⟨(m₀.unop ≫ w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ :
              ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
            ⟨⟨m₀.unop ≫ (w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩
          rw [Category.assoc])) ≫
        (a₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ ≫
        (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hcond_b)) := by
    have := congrArg (· ≫ (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hcond_b))) hc1
    exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
      (this.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  erw [hL_assoc, hR_cancel, hc1', hc2]
  have hRHS_step :
      (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hfst_assoc)) ≫
        (comm₀.hom.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨m₀.unop ≫ w.down.as ≫ Limits.pullback.fst h₀ h₀⟩⟩ ≫
        (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
          change (⟨⟨(m₀.unop ≫ w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ :
              ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
            ⟨⟨m₀.unop ≫ (w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩
          rw [Category.assoc])) ≫
        (a₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ ≫
        (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hcond_b)) =
      (comm₀.hom.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.fst h₀ h₀⟩⟩ ≫
        ((a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
          change (⟨⟨((m₀.unop ≫ w.down.as) ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ :
              ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
            ⟨⟨(m₀.unop ≫ w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩
          simp only [Category.assoc])) ≫
        (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
          change (⟨⟨(m₀.unop ≫ w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ :
              ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
            ⟨⟨m₀.unop ≫ (w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩
          rw [Category.assoc])) ≫
        (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
          change (⟨⟨m₀.unop ≫ (w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ :
              ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
            ⟨⟨m₀.unop ≫ (w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩
          rw [Category.assoc, Category.assoc, Limits.pullback.condition]))) ≫
        (a₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩ := by
    dsimp at hnat_a
    have h2 :
        (a₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ ≫
          (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hcond_b)) =
        (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
          change (⟨⟨m₀.unop ≫ (w.down.as ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ :
              ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
            ⟨⟨m₀.unop ≫ (w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩
          rw [Category.assoc, Category.assoc, Limits.pullback.condition])) ≫
          (a₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩ :=
      hnat_a.symm
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hnat_c1)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h2)).trans
          ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))))
  have hLHS_step :
      (comm₀.hom.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.fst h₀ h₀⟩⟩ ≫
        ((a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hcond_b') ≫
          (comm₀.inv.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.snd h₀ h₀⟩⟩) ≫
        (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hsnd_assoc)) ≫
        (comm₀.hom.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨m₀.unop ≫ w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩ ≫
        (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
          change (⟨⟨(m₀.unop ≫ w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩ :
              ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
            ⟨⟨m₀.unop ≫ (w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩
          simp only [Category.assoc])) ≫
        (a₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩ =
      (comm₀.hom.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.fst h₀ h₀⟩⟩ ≫
        ((a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hcond_b') ≫
        (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
          change (⟨⟨((m₀.unop ≫ w.down.as) ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩ :
              ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
            ⟨⟨(m₀.unop ≫ w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩
          simp only [Category.assoc])) ≫
        (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
          change (⟨⟨(m₀.unop ≫ w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩ :
              ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
            ⟨⟨m₀.unop ≫ (w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩
          simp only [Category.assoc]))) ≫
        (a₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩ := by
    refine congrArg (_ ≫ ·) ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_ |>.trans (Category.assoc _ _ _).symm)
    have hc :
        (comm₀.inv.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨(m₀.unop ≫ w.down.as) ≫ Limits.pullback.snd h₀ h₀⟩⟩ ≫
          ((pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hsnd_assoc)) ≫
            (comm₀.hom.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨m₀.unop ≫ w.down.as ≫ Limits.pullback.snd h₀ h₀⟩⟩) =
        (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
          change (⟨⟨((m₀.unop ≫ w.down.as) ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩ :
              ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
            ⟨⟨(m₀.unop ≫ w.down.as ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩
          simp only [Category.assoc])) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hnat_c2.symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcancel_b').trans (Category.comp_id _))))
    exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hc))).trans (Category.assoc _ _ _).symm
  erw [hLHS_step, hRHS_step]
  refine congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)
  repeat erw [← CategoryTheory.Functor.map_comp]
  exact congrArg (a₀.app ⟨b'₀⟩).toFunctor.map (subDisc _ _)

private lemma spaceRep_diag_hcompIso_app {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space)
    (b : Scheme.{u}ᵒᵖ) (w : b.unop ⟶ Limits.pullback (yoneda.preimage (e₀.hom ≫ R₀.toBase))
      (yoneda.preimage (e₀.hom ≫ R₀.toBase))) :
    let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
    let comm₀ := spaceRep_commIso pL a₀ R₀ e₀
    (((spaceRep_diag_hcompIso pL a₀ R₀ e₀).hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨w⟩⟩) =
      (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨w ≫ Limits.pullback.fst h₀ h₀⟩⟩ ≫
        (a₀.app ⟨b⟩).toFunctor.map
          (eqToHom (by
            change (⟨⟨(w ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ :
                ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
              ⟨⟨(w ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩
            rw [Category.assoc, Category.assoc, Limits.pullback.condition])) ≫
        (comm₀.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨w ≫ Limits.pullback.snd h₀ h₀⟩⟩ :=
  rfl

/-- Helper: `diag ≫ (π ≫ q₀) ≅ q₀` whenever `diag ≫ π = 𝟙`. -/
private noncomputable def spaceRep_diag_to_p {X : StackInGroupoids.{u}}
    {U₀ U'₀ : Scheme.{u}} (h₀ : U'₀ ⟶ U₀)
    (q₀ : (schemeStack U'₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (π : Limits.pullback h₀ h₀ ⟶ U'₀)
    (hπ : Limits.pullback.diagonal h₀ ≫ π = 𝟙 U'₀) :
    (HodgeAtoms.schemeStackMap (Limits.pullback.diagonal h₀) :
        (schemeStack U'₀).toSchPseudofunctor ⟶
          (schemeStack (Limits.pullback h₀ h₀)).toSchPseudofunctor) ≫
      ((HodgeAtoms.schemeStackMap π :
          (schemeStack (Limits.pullback h₀ h₀)).toSchPseudofunctor ⟶
            (schemeStack U'₀).toSchPseudofunctor) ≫ q₀) ≅ q₀ := by
  refine Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => (q₀.app b).toFunctor.mapIso (eqToIso (by
        rcases x with ⟨⟨x⟩⟩
        change ULift.up (Discrete.mk ((x ≫ Limits.pullback.diagonal h₀) ≫ π)) =
          ULift.up (Discrete.mk x)
        rw [Category.assoc, hπ, Category.comp_id])))
      (fun {x y} k => by
        obtain rfl := eqOfDiscHom k
        rw [subDisc k (𝟙 x)]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]))) ?_
  intro b b' m
  rcases b with ⟨b₀⟩; rcases b' with ⟨b'₀⟩; rcases m with ⟨m₀⟩
  apply Cat.Hom₂.ext
  ext x
  simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
    Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
  have heq_b' : (⟨⟨((m₀.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀) ≫ π⟩⟩ :
      ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) = ⟨⟨m₀.unop ≫ x.down.as⟩⟩ := by
    congr 2; simp only [Category.assoc, hπ, Category.comp_id]
  have heq_a1 : (⟨⟨((m₀.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀) ≫ π⟩⟩ :
      ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) =
      ⟨⟨(m₀.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀) ≫ π⟩⟩ := by
    congr 2
  have heq_a2 : (⟨⟨(m₀.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀) ≫ π⟩⟩ :
      ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) =
      ⟨⟨m₀.unop ≫ (x.down.as ≫ Limits.pullback.diagonal h₀) ≫ π⟩⟩ := by
    congr 2
  have heq_b : (⟨⟨(x.down.as ≫ Limits.pullback.diagonal h₀) ≫ π⟩⟩ :
      ULift.{u + 1} (Discrete (b₀.unop ⟶ U'₀))) = x := by
    rcases x with ⟨⟨x⟩⟩
    change ULift.up (Discrete.mk ((x ≫ Limits.pullback.diagonal h₀) ≫ π)) = ULift.up (Discrete.mk x)
    rw [Category.assoc, hπ, Category.comp_id]
  change ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom heq_b') ≫ (q₀.naturality m₀.toLoc).hom.toNatTrans.app x) =
    (𝟙 _ ≫ (q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom heq_a1) ≫
      𝟙 _ ≫ (𝟙 _ ≫ (q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom heq_a2) ≫
        𝟙 _ ≫ (q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(x.down.as ≫ Limits.pullback.diagonal h₀) ≫ π⟩⟩ ≫ 𝟙 _) ≫ 𝟙 _) ≫
    (X.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((q₀.app ⟨b₀⟩).toFunctor.map (eqToHom heq_b))
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  have hnat_q := (Cat.Hom.toNatIso (q₀.naturality m₀.toLoc)).hom.naturality
    (eqToHom (by
      change (⟨⟨(x.down.as ≫ Limits.pullback.diagonal h₀) ≫ π⟩⟩ :
          ULift.{u + 1} (Discrete (b₀.unop ⟶ U'₀))) = x
      rcases x with ⟨⟨x⟩⟩
      change ULift.up (Discrete.mk ((x ≫ Limits.pullback.diagonal h₀) ≫ π)) = ULift.up (Discrete.mk x)
      rw [Category.assoc, hπ, Category.comp_id]))
  change (q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
        change (⟨⟨m₀.unop ≫ (x.down.as ≫ Limits.pullback.diagonal h₀) ≫ π⟩⟩ :
            ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) = ⟨⟨m₀.unop ≫ x.down.as⟩⟩
        congr 2; simp only [Category.assoc, hπ, Category.comp_id])) ≫
      (q₀.naturality m₀.toLoc).hom.toNatTrans.app x =
    (q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(x.down.as ≫ Limits.pullback.diagonal h₀) ≫ π⟩⟩ ≫
      (X.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((q₀.app ⟨b₀⟩).toFunctor.map (eqToHom heq_b)) at hnat_q
  have hid : (q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(x.down.as ≫ Limits.pullback.diagonal h₀) ≫ π⟩⟩ ≫
      𝟙 ((q₀.app ⟨b₀⟩ ≫ X.toSchPseudofunctor.map m₀.toLoc).toFunctor.obj
        ⟨⟨(x.down.as ≫ Limits.pullback.diagonal h₀) ≫ π⟩⟩) =
      (q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(x.down.as ≫ Limits.pullback.diagonal h₀) ≫ π⟩⟩ :=
    Category.comp_id _
  erw [hid, ← hnat_q, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp]
  congr 2; exact subDisc _ _

private lemma spaceRep_diag_to_p_inv_app {X : StackInGroupoids.{u}}
    {U₀ U'₀ : Scheme.{u}} (h₀ : U'₀ ⟶ U₀)
    (q₀ : (schemeStack U'₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (π : Limits.pullback h₀ h₀ ⟶ U'₀)
    (hπ : Limits.pullback.diagonal h₀ ≫ π = 𝟙 U'₀)
    (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U'₀) :
    ((spaceRep_diag_to_p h₀ q₀ π hπ).inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩ =
      (q₀.app ⟨b⟩).toFunctor.map (eqToHom (by
        change (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U'₀))) =
          ⟨⟨(x ≫ Limits.pullback.diagonal h₀) ≫ π⟩⟩
        rw [Category.assoc, hπ, Category.comp_id])) :=
  rfl

/-- Helper: coherence of the fiberwise comparison isomorphism `θ` for the relative diagonal. -/
private lemma spaceRep_diag_theta_coh {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space)
    (δ : X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} pL pL)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL ≅ 𝟙 X.toSchPseudofunctor)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL ≅ 𝟙 X.toSchPseudofunctor)
    (hδ_compat : eA.hom ▷ pL = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL) pL).hom ≫
      δ ◁ (twoFibreProductComm.{u, u + 1} pL pL).hom ≫
        (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL) pL).inv ≫ eB.hom ▷ pL)
    (t : (schemeStack (Limits.pullback (yoneda.preimage (e₀.hom ≫ R₀.toBase))
          (yoneda.preimage (e₀.hom ≫ R₀.toBase)))).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} pL pL)
    (ht₁ : t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL ≅
      (HodgeAtoms.schemeStackMap (Limits.pullback.fst (yoneda.preimage (e₀.hom ≫ R₀.toBase))
          (yoneda.preimage (e₀.hom ≫ R₀.toBase))) :
        (schemeStack _).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫
      ((HodgeAtoms.Stack.ofPresheafHom e₀.hom :
          (schemeStack U'₀).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
        R₀.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀))
    (ht₂ : t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL ≅
      (HodgeAtoms.schemeStackMap (Limits.pullback.snd (yoneda.preimage (e₀.hom ≫ R₀.toBase))
          (yoneda.preimage (e₀.hom ≫ R₀.toBase))) :
        (schemeStack _).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫
      ((HodgeAtoms.Stack.ofPresheafHom e₀.hom :
          (schemeStack U'₀).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
        R₀.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀))
    (ht_coh : ht₁.hom ▷ pL ≫ (spaceRep_diag_hcompIso pL a₀ R₀ e₀).hom =
      (α_ t (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL) pL).hom ≫
        t ◁ (twoFibreProductComm.{u, u + 1} pL pL).hom ≫
        (α_ t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL) pL).inv ≫ ht₂.hom ▷ pL)
    (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U'₀) :
    let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
    let q₀ : (schemeStack U'₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
        (schemeStack U'₀).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
      R₀.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
    let diag_to_p₁ := spaceRep_diag_to_p h₀ q₀ (Limits.pullback.fst h₀ h₀) (Limits.pullback.diagonal_fst h₀)
    let diag_to_p₂ := spaceRep_diag_to_p h₀ q₀ (Limits.pullback.snd h₀ h₀) (Limits.pullback.diagonal_snd h₀)
    let θ_fst := ((strongTrans_isoApp eA ⟨b⟩)).app
        ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩) ≪≫
      (((strongTrans_isoApp diag_to_p₁ ⟨b⟩)).app ⟨⟨x⟩⟩).symm ≪≫
      (((strongTrans_isoApp ht₁ ⟨b⟩)).app
        ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩).symm
    let θ_snd := ((strongTrans_isoApp eB ⟨b⟩)).app
        ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩) ≪≫
      (((strongTrans_isoApp diag_to_p₂ ⟨b⟩)).app ⟨⟨x⟩⟩).symm ≪≫
      (((strongTrans_isoApp ht₂ ⟨b⟩)).app
        ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩).symm
    (pL.app ⟨b⟩).toFunctor.map θ_fst.hom ≫
        ((t.app ⟨b⟩).toFunctor.obj ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩).iso.hom =
      ((δ.app ⟨b⟩).toFunctor.obj ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩)).iso.hom ≫
        (pL.app ⟨b⟩).toFunctor.map θ_snd.hom := by
  intro h₀ q₀ diag_to_p₁ diag_to_p₂ θ_fst θ_snd
  let comm₀ := spaceRep_commIso pL a₀ R₀ e₀
  let hcomp_iso := spaceRep_diag_hcompIso pL a₀ R₀ e₀
  have h1' : (pL.app ⟨b⟩).toFunctor.map ((eA.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩)) =
      ((δ.app ⟨b⟩).toFunctor.obj ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩)).iso.hom ≫
        (pL.app ⟨b⟩).toFunctor.map ((eB.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩)) := by
    have h1 := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩)) hδ_compat
    simp [twoFibreProductComm, Bicategory.whiskerLeft, Bicategory.whiskerRight] at h1
    exact h1
  have h2' : (pL.app ⟨b⟩).toFunctor.map ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩) ≫
        ((hcomp_iso.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩) =
      ((t.app ⟨b⟩).toFunctor.obj ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩).iso.hom ≫
        (pL.app ⟨b⟩).toFunctor.map ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩) := by
    have h2 := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app
      (⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ Limits.pullback h₀ h₀)))) ht_coh
    simp [twoFibreProductComm, Bicategory.whiskerLeft, Bicategory.whiskerRight] at h2
    exact h2
  have hdiag_comm :
      (pL.app ⟨b⟩).toFunctor.map ((diag_to_p₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩) ≫
        ((hcomp_iso.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩) =
      (pL.app ⟨b⟩).toFunctor.map ((diag_to_p₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩) := by
    rw [spaceRep_diag_to_p_inv_app, spaceRep_diag_to_p_inv_app,
      spaceRep_diag_hcompIso_app pL a₀ R₀ e₀ b (x ≫ Limits.pullback.diagonal h₀)]
    erw [← Category.assoc]
    have hx_fst_u : (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U'₀))) =
        ⟨⟨(x ≫ Limits.pullback.diagonal h₀) ≫ Limits.pullback.fst h₀ h₀⟩⟩ := by
      congr 2; simp only [Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id]
    have hx_snd_u : (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U'₀))) =
        ⟨⟨(x ≫ Limits.pullback.diagonal h₀) ≫ Limits.pullback.snd h₀ h₀⟩⟩ := by
      congr 2; simp only [Category.assoc, Limits.pullback.diagonal_snd, Category.comp_id]
    have hx_fst_h : (⟨⟨x ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
        ⟨⟨((x ≫ Limits.pullback.diagonal h₀) ≫ Limits.pullback.fst h₀ h₀) ≫ h₀⟩⟩ := by
      congr 2; simp only [Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id]
    have hx_snd_h : (⟨⟨x ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
        ⟨⟨((x ≫ Limits.pullback.diagonal h₀) ≫ Limits.pullback.snd h₀ h₀) ≫ h₀⟩⟩ := by
      congr 2; simp only [Category.assoc, Limits.pullback.diagonal_snd, Category.comp_id]
    have hnat1 := ((strongTrans_isoApp comm₀ ⟨b⟩)).hom.naturality (eqToHom hx_fst_u)
    have hnat2' := ((strongTrans_isoApp comm₀ ⟨b⟩)).inv.naturality (eqToHom hx_snd_u)
    change (pL.app ⟨b⟩).toFunctor.map ((q₀.app ⟨b⟩).toFunctor.map (eqToHom hx_fst_u)) ≫
        (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨(x ≫ Limits.pullback.diagonal h₀) ≫ Limits.pullback.fst h₀ h₀⟩⟩ =
      (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩ ≫ (a₀.app ⟨b⟩).toFunctor.map (eqToHom hx_fst_h) at hnat1
    change (a₀.app ⟨b⟩).toFunctor.map (eqToHom hx_snd_h) ≫
        (comm₀.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨(x ≫ Limits.pullback.diagonal h₀) ≫ Limits.pullback.snd h₀ h₀⟩⟩ =
      (comm₀.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩ ≫
        (pL.app ⟨b⟩).toFunctor.map ((q₀.app ⟨b⟩).toFunctor.map (eqToHom hx_snd_u)) at hnat2'
    erw [hnat1]
    erw [Category.assoc, ← Category.assoc ((a₀.app ⟨b⟩).toFunctor.map _),
      ← CategoryTheory.Functor.map_comp]
    have hdisc_eq :
        (eqToHom hx_fst_h ≫
          eqToHom (by
            congr 2; simp only [Category.assoc, Limits.pullback.condition])) =
        eqToHom hx_snd_h := eqToHom_trans _ _
    erw [hdisc_eq, hnat2', ← Category.assoc]
    have hcancel : (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩ ≫
        (comm₀.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩ = 𝟙 _ :=
      ((strongTrans_isoApp comm₀ ⟨b⟩)).hom_inv_id_app ⟨⟨x⟩⟩
    exact (congrArg (· ≫ (pL.app ⟨b⟩).toFunctor.map ((q₀.app ⟨b⟩).toFunctor.map (eqToHom hx_snd_u)))
      hcancel).trans (Category.id_comp _)
  dsimp only [θ_fst, θ_snd, Iso.trans_hom, Iso.symm_hom]
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have hht1_inv : (pL.app ⟨b⟩).toFunctor.map
      ((ht₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩) ≫
      ((t.app ⟨b⟩).toFunctor.obj ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩).iso.hom =
    ((hcomp_iso.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩) ≫
      (pL.app ⟨b⟩).toFunctor.map
        ((ht₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩) := by
    have hcancel1 : (pL.app ⟨b⟩).toFunctor.map
        ((ht₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩) ≫
        (pL.app ⟨b⟩).toFunctor.map
          ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩) = 𝟙 _ := by
      have hc : (ht₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
          (ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩ = 𝟙 _ :=
        ((strongTrans_isoApp ht₁ ⟨b⟩)).inv_hom_id_app _
      erw [← CategoryTheory.Functor.map_comp, hc, CategoryTheory.Functor.map_id]
    have hcancel2 : (pL.app ⟨b⟩).toFunctor.map
        ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩) ≫
        (pL.app ⟨b⟩).toFunctor.map
          ((ht₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩) = 𝟙 _ := by
      have hc : (ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
          (ht₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩ = 𝟙 _ :=
        ((strongTrans_isoApp ht₂ ⟨b⟩)).hom_inv_id_app _
      erw [← CategoryTheory.Functor.map_comp, hc, CategoryTheory.Functor.map_id]
    have h2a := congrArg ((pL.app ⟨b⟩).toFunctor.map
      ((ht₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩) ≫ · ≫
      (pL.app ⟨b⟩).toFunctor.map
        ((ht₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩)) h2'
    have hL := (Category.assoc
      ((pL.app ⟨b⟩).toFunctor.map ((ht₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩))
      ((pL.app ⟨b⟩).toFunctor.map ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩) ≫
        (hcomp_iso.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩)
      ((pL.app ⟨b⟩).toFunctor.map ((ht₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩))).symm.trans
      (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcancel1).trans (Category.id_comp _))))
    have hR := congrArg ((pL.app ⟨b⟩).toFunctor.map
        ((ht₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩) ≫ ·)
      ((Category.assoc
        (((t.app ⟨b⟩).toFunctor.obj ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩).iso.hom)
        ((pL.app ⟨b⟩).toFunctor.map ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩))
        ((pL.app ⟨b⟩).toFunctor.map ((ht₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩))).trans
        ((congrArg (_ ≫ ·) hcancel2).trans (Category.comp_id _)))
    exact hR.symm.trans (h2a.symm.trans hL)
  erw [Category.assoc, Category.assoc, hht1_inv,
    ← Category.assoc ((pL.app ⟨b⟩).toFunctor.map ((diag_to_p₁.inv.as.app ⟨b⟩).toNatTrans.app _)),
    hdiag_comm, ← Category.assoc ((pL.app ⟨b⟩).toFunctor.map ((eA.hom.as.app ⟨b⟩).toNatTrans.app _)),
    h1', Category.assoc, Category.assoc]
  rfl

/-- Helper: fiberwise equivalence showing `U'₀` represents `X ×_{X ×_Y X} (U'₀ ×_{U₀} U'₀)`. -/
private lemma spaceRep_diag_isEquivalence {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space)
    (δ : X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} pL pL)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL ≅ 𝟙 X.toSchPseudofunctor)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL ≅ 𝟙 X.toSchPseudofunctor)
    (hδ_compat : eA.hom ▷ pL = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL) pL).hom ≫
      δ ◁ (twoFibreProductComm.{u, u + 1} pL pL).hom ≫
        (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL) pL).inv ≫ eB.hom ▷ pL)
    (t : (schemeStack (Limits.pullback (yoneda.preimage (e₀.hom ≫ R₀.toBase))
          (yoneda.preimage (e₀.hom ≫ R₀.toBase)))).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} pL pL)
    (ht₁ : t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL ≅
      (HodgeAtoms.schemeStackMap (Limits.pullback.fst (yoneda.preimage (e₀.hom ≫ R₀.toBase))
          (yoneda.preimage (e₀.hom ≫ R₀.toBase))) :
        (schemeStack _).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫
      ((HodgeAtoms.Stack.ofPresheafHom e₀.hom :
          (schemeStack U'₀).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
        R₀.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀))
    (ht₂ : t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL ≅
      (HodgeAtoms.schemeStackMap (Limits.pullback.snd (yoneda.preimage (e₀.hom ≫ R₀.toBase))
          (yoneda.preimage (e₀.hom ≫ R₀.toBase))) :
        (schemeStack _).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫
      ((HodgeAtoms.Stack.ofPresheafHom e₀.hom :
          (schemeStack U'₀).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
        R₀.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀))
    (ht_coh : ht₁.hom ▷ pL ≫ (spaceRep_diag_hcompIso pL a₀ R₀ e₀).hom =
      (α_ t (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL) pL).hom ≫
        t ◁ (twoFibreProductComm.{u, u + 1} pL pL).hom ≫
        (α_ t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL) pL).inv ≫ ht₂.hom ▷ pL)
    (b : Scheme.{u}ᵒᵖ) :
    let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
    let q₀ : (schemeStack U'₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
        (schemeStack U'₀).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
      R₀.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
    let diag_to_p₁ := spaceRep_diag_to_p h₀ q₀ (Limits.pullback.fst h₀ h₀) (Limits.pullback.diagonal_fst h₀)
    let diag_to_p₂ := spaceRep_diag_to_p h₀ q₀ (Limits.pullback.snd h₀ h₀) (Limits.pullback.diagonal_snd h₀)
    let θ_fst (x : b.unop ⟶ U'₀) := ((strongTrans_isoApp eA ⟨b⟩)).app
        ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩) ≪≫
      (((strongTrans_isoApp diag_to_p₁ ⟨b⟩)).app ⟨⟨x⟩⟩).symm ≪≫
      (((strongTrans_isoApp ht₁ ⟨b⟩)).app
        ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩).symm
    let θ_snd (x : b.unop ⟶ U'₀) := ((strongTrans_isoApp eB ⟨b⟩)).app
        ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩) ≪≫
      (((strongTrans_isoApp diag_to_p₂ ⟨b⟩)).app ⟨⟨x⟩⟩).symm ≪≫
      (((strongTrans_isoApp ht₂ ⟨b⟩)).app
        ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩).symm
    ({ obj := fun x =>
        { fst := (q₀.app ⟨b⟩).toFunctor.obj x
          snd := ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩
          iso := CategoricalPullback.mkIso (θ_fst x.down.as) (θ_snd x.down.as)
            (spaceRep_diag_theta_coh pL a₀ R₀ e₀ δ eA eB hδ_compat t ht₁ ht₂ ht_coh b x.down.as) }
       map := fun {x y} m => by obtain rfl := eqOfDiscHom m; exact 𝟙 _
       map_id := fun _ => rfl
       map_comp := fun {x y z} m n => by
         obtain rfl := eqOfDiscHom m; obtain rfl := eqOfDiscHom n; simp } :
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U'₀)).obj ⟨b⟩ ⥤
        Limits.CategoricalPullback (δ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).IsEquivalence := by
  intro h₀ q₀ diag_to_p₁ diag_to_p₂ θ_fst θ_snd
  let comm₀ := spaceRep_commIso pL a₀ R₀ e₀
  let hcomp_iso := spaceRep_diag_hcompIso pL a₀ R₀ e₀
  let W : Scheme.{u} := Limits.pullback h₀ h₀
  let p₁ : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap (Limits.pullback.fst h₀ h₀) :
      (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫ q₀
  have hδ_coh_app : ∀ (z : X.toSchPseudofunctor.obj ⟨b⟩),
      (pL.app ⟨b⟩).toFunctor.map ((eA.hom.as.app ⟨b⟩).toNatTrans.app z) =
        ((δ.app ⟨b⟩).toFunctor.obj z).iso.hom ≫
          (pL.app ⟨b⟩).toFunctor.map ((eB.hom.as.app ⟨b⟩).toNatTrans.app z) := by
    intro z
    have h1 := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z) hδ_compat
    simp [twoFibreProductComm, Bicategory.whiskerLeft, Bicategory.whiskerRight] at h1
    exact h1
  have ht_coh_app : ∀ (w : b.unop ⟶ W),
      (pL.app ⟨b⟩).toFunctor.map ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨w⟩⟩) ≫
          ((hcomp_iso.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨w⟩⟩) =
        ((t.app ⟨b⟩).toFunctor.obj ⟨⟨w⟩⟩).iso.hom ≫
          (pL.app ⟨b⟩).toFunctor.map ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨w⟩⟩) := by
    intro w
    have h2 := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app
      (⟨⟨w⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))) ht_coh
    simp [twoFibreProductComm, Bicategory.whiskerLeft, Bicategory.whiskerRight] at h2
    exact h2
  refine
    { faithful := ⟨fun _ => subDisc _ _⟩
      full := ⟨fun {x y} k => by
        have hdiag_eq : x.down.as ≫ Limits.pullback.diagonal h₀ =
            y.down.as ≫ Limits.pullback.diagonal h₀ :=
          congrArg (fun z => z.down.as) (eqOfDiscHom k.snd)
        have hxy_as : x.down.as = y.down.as := by
          have h1 := congrArg (· ≫ Limits.pullback.fst h₀ h₀) hdiag_eq
          simpa [Category.assoc] using h1
        have hxy : x = y := by
          cases x with | up x => cases y with | up y =>
          cases x with | mk x => cases y with | mk y =>
          exact congrArg (fun z => ULift.up (Discrete.mk z)) hxy_as
        subst hxy
        have hksnd : k.snd = 𝟙 _ := subDisc _ _
        have hkw := k.w
        rw [hksnd, CategoryTheory.Functor.map_id, Category.comp_id] at hkw
        have hfst_w : ((δ.app ⟨b⟩).toFunctor.map k.fst).fst ≫ (θ_fst x.down.as).hom =
            (θ_fst x.down.as).hom := congrArg CategoricalPullback.Hom.fst hkw
        have hnatA := ((strongTrans_isoApp eA ⟨b⟩)).hom.naturality k.fst
        have hkfst_id : k.fst = 𝟙 _ := by
          have h1 : ((δ.app ⟨b⟩).toFunctor.map k.fst).fst = 𝟙 _ := by
            have := congrArg (· ≫ (θ_fst x.down.as).inv) hfst_w
            erw [Category.assoc, (θ_fst x.down.as).hom_inv_id, Category.comp_id] at this
            exact this
          change ((δ.app ⟨b⟩).toFunctor.map k.fst).fst ≫ (eA.hom.as.app ⟨b⟩).toNatTrans.app _ =
            (eA.hom.as.app ⟨b⟩).toNatTrans.app _ ≫ k.fst at hnatA
          have hnatA' : (eA.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x) =
              (eA.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x) ≫ k.fst :=
            (Category.id_comp _).symm.trans ((congrArg (· ≫ _) h1.symm).trans hnatA)
          have := congrArg ((eA.inv.as.app ⟨b⟩).toNatTrans.app _ ≫ ·) hnatA'
          have hce : (eA.inv.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x) ≫
              (eA.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x) = 𝟙 _ :=
            ((strongTrans_isoApp eA ⟨b⟩)).inv_hom_id_app _
          erw [← Category.assoc, hce, Category.id_comp] at this
          exact this.symm
        exact ⟨𝟙 x, CategoricalPullback.hom_ext hkfst_id.symm hksnd.symm⟩⟩
      essSurj := ⟨fun c => by
        rcases c with ⟨z, ⟨⟨w⟩⟩, e⟩
        let u₁ : b.unop ⟶ U'₀ := w ≫ Limits.pullback.fst h₀ h₀
        let u₂ : b.unop ⟶ U'₀ := w ≫ Limits.pullback.snd h₀ h₀
        have hu_eq : u₁ ≫ h₀ = u₂ ≫ h₀ := by
          simp [u₁, u₂, Category.assoc, Limits.pullback.condition]
        let iso₁ : z ≅ (q₀.app ⟨b⟩).toFunctor.obj ⟨⟨u₁⟩⟩ :=
          (((strongTrans_isoApp eA ⟨b⟩)).app z).symm ≪≫
            (CategoricalPullback.π₁ _ _).mapIso e ≪≫
            ((strongTrans_isoApp ht₁ ⟨b⟩)).app ⟨⟨w⟩⟩
        let iso₂ : z ≅ (q₀.app ⟨b⟩).toFunctor.obj ⟨⟨u₂⟩⟩ :=
          (((strongTrans_isoApp eB ⟨b⟩)).app z).symm ≪≫
            (CategoricalPullback.π₂ _ _).mapIso e ≪≫
            ((strongTrans_isoApp ht₂ ⟨b⟩)).app ⟨⟨w⟩⟩
        let α : (q₀.app ⟨b⟩).toFunctor.obj ⟨⟨u₁⟩⟩ ≅ (q₀.app ⟨b⟩).toFunctor.obj ⟨⟨u₂⟩⟩ :=
          iso₁.symm ≪≫ iso₂
        have hα_compat :
            (pL.app ⟨b⟩).toFunctor.map α.hom ≫ (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨u₂⟩⟩ =
              (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨u₁⟩⟩ ≫
                (a₀.app ⟨b⟩).toFunctor.map
                  (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) hu_eq)) := by
          have he_w : (pL.app ⟨b⟩).toFunctor.map e.hom.fst ≫
                ((t.app ⟨b⟩).toFunctor.obj ⟨⟨w⟩⟩).iso.hom =
              ((δ.app ⟨b⟩).toFunctor.obj z).iso.hom ≫
                (pL.app ⟨b⟩).toFunctor.map e.hom.snd := e.hom.w
          have hpα : (pL.app ⟨b⟩).toFunctor.map iso₁.hom ≫
                ((hcomp_iso.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨w⟩⟩) =
              (pL.app ⟨b⟩).toFunctor.map iso₂.hom := by
            dsimp only [iso₁, iso₂, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
            erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
              CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
            have hδ' : (pL.app ⟨b⟩).toFunctor.map ((eA.inv.as.app ⟨b⟩).toNatTrans.app z) ≫
                ((δ.app ⟨b⟩).toFunctor.obj z).iso.hom =
                (pL.app ⟨b⟩).toFunctor.map ((eB.inv.as.app ⟨b⟩).toNatTrans.app z) := by
              have h := congrArg ((pL.app ⟨b⟩).toFunctor.map ((eA.inv.as.app ⟨b⟩).toNatTrans.app z) ≫ · ≫
                (pL.app ⟨b⟩).toFunctor.map ((eB.inv.as.app ⟨b⟩).toNatTrans.app z)) (hδ_coh_app z)
              have hcA : (pL.app ⟨b⟩).toFunctor.map ((eA.inv.as.app ⟨b⟩).toNatTrans.app z) ≫
                  (pL.app ⟨b⟩).toFunctor.map ((eA.hom.as.app ⟨b⟩).toNatTrans.app z) = 𝟙 _ := by
                have hc : (eA.inv.as.app ⟨b⟩).toNatTrans.app z ≫ (eA.hom.as.app ⟨b⟩).toNatTrans.app z = 𝟙 _ :=
                  ((strongTrans_isoApp eA ⟨b⟩)).inv_hom_id_app z
                erw [← CategoryTheory.Functor.map_comp, hc, CategoryTheory.Functor.map_id]
              have hcB : (pL.app ⟨b⟩).toFunctor.map ((eB.hom.as.app ⟨b⟩).toNatTrans.app z) ≫
                  (pL.app ⟨b⟩).toFunctor.map ((eB.inv.as.app ⟨b⟩).toNatTrans.app z) = 𝟙 _ := by
                have hc : (eB.hom.as.app ⟨b⟩).toNatTrans.app z ≫ (eB.inv.as.app ⟨b⟩).toNatTrans.app z = 𝟙 _ :=
                  ((strongTrans_isoApp eB ⟨b⟩)).hom_inv_id_app z
                erw [← CategoryTheory.Functor.map_comp, hc, CategoryTheory.Functor.map_id]
              erw [← Category.assoc ((pL.app ⟨b⟩).toFunctor.map ((eA.inv.as.app ⟨b⟩).toNatTrans.app z)),
                hcA, Category.id_comp, Category.assoc, hcB, Category.comp_id] at h
              exact h.symm
            erw [Category.assoc, Category.assoc, ht_coh_app w,
              ← Category.assoc ((pL.app ⟨b⟩).toFunctor.map e.hom.fst),
              he_w, Category.assoc,
              ← Category.assoc ((pL.app ⟨b⟩).toFunctor.map ((eA.inv.as.app ⟨b⟩).toNatTrans.app z)),
              hδ']
            rfl
          have hpα' : (pL.app ⟨b⟩).toFunctor.map α.hom =
              ((hcomp_iso.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨w⟩⟩) := by
            dsimp only [α, Iso.trans_hom, Iso.symm_hom]
            erw [CategoryTheory.Functor.map_comp, ← hpα, ← Category.assoc,
              ← CategoryTheory.Functor.map_comp, iso₁.inv_hom_id,
              CategoryTheory.Functor.map_id, Category.id_comp]
          rw [hpα', spaceRep_diag_hcompIso_app pL a₀ R₀ e₀ b w]
          have hc : (comm₀.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨u₂⟩⟩ ≫
              (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨u₂⟩⟩ = 𝟙 _ :=
            ((strongTrans_isoApp comm₀ ⟨b⟩)).inv_hom_id_app ⟨⟨u₂⟩⟩
          exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans (Category.comp_id _)))).trans rfl)
        have hu12 : u₁ = u₂ := spaceRep_commIso_eq pL a₀ R₀ e₀ α.hom hu_eq hα_compat
        have hw_diag : u₁ ≫ Limits.pullback.diagonal h₀ = w := by
          apply Limits.pullback.hom_ext
          · simp [u₁]
          · simp [u₁, hu12, u₂]
        have hiso₁_w : (δ.app ⟨b⟩).toFunctor.map iso₁.inv ≫ e.hom =
            (CategoricalPullback.mkIso (θ_fst u₁) (θ_snd u₁)
              (spaceRep_diag_theta_coh pL a₀ R₀ e₀ δ eA eB hδ_compat t ht₁ ht₂ ht_coh b u₁)).hom ≫
              (t.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) hw_diag)) := by
          have hfst_check :
              ((δ.app ⟨b⟩).toFunctor.map iso₁.inv).fst ≫ e.hom.fst =
                (θ_fst u₁).hom ≫ ((t.app ⟨b⟩).toFunctor.map
                  (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) hw_diag))).fst := by
            have hnatA := ((strongTrans_isoApp eA ⟨b⟩)).hom.naturality iso₁.inv
            have hnatT1 := ((strongTrans_isoApp ht₁ ⟨b⟩)).hom.naturality
              (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) hw_diag))
            apply (cancel_mono ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨w⟩⟩)).mp
            erw [Category.assoc, Category.assoc]
            dsimp only [θ_fst, Iso.trans_hom, Iso.symm_hom]
            erw [Category.assoc, Category.assoc, hnatT1,
              ← Category.assoc ((ht₁.inv.as.app ⟨b⟩).toNatTrans.app _),
              ((strongTrans_isoApp ht₁ ⟨b⟩)).inv_hom_id_app,
              Category.id_comp]
            have hd1 : (diag_to_p₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨u₁⟩⟩ ≫
                (p₁.app ⟨b⟩).toFunctor.map
                  (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) hw_diag)) = 𝟙 _ := by
              rw [spaceRep_diag_to_p_inv_app]
              exact (CategoryTheory.Functor.map_comp (q₀.app ⟨b⟩).toFunctor _ _).symm.trans
                ((congrArg (q₀.app ⟨b⟩).toFunctor.map (subDisc _ _)).trans
                  (CategoryTheory.Functor.map_id (q₀.app ⟨b⟩).toFunctor _))
            erw [hd1, Category.comp_id]
            have hL' : ((δ.app ⟨b⟩).toFunctor.map iso₁.inv).fst =
                (eA.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨u₁⟩⟩) ≫
                  iso₁.inv ≫ (eA.inv.as.app ⟨b⟩).toNatTrans.app z := by
              have h1 := congrArg (· ≫ (eA.inv.as.app ⟨b⟩).toNatTrans.app z) hnatA
              have hce : (eA.hom.as.app ⟨b⟩).toNatTrans.app z ≫
                  (eA.inv.as.app ⟨b⟩).toNatTrans.app z = 𝟙 _ :=
                ((strongTrans_isoApp eA ⟨b⟩)).hom_inv_id_app z
              erw [Category.assoc, hce, Category.comp_id, Category.assoc] at h1
              exact h1
            erw [hL', Category.assoc, Category.assoc]
            have hc1 : iso₁.inv ≫ ((eA.inv.as.app ⟨b⟩).toNatTrans.app z ≫
                e.hom.fst ≫ (ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨w⟩⟩) = 𝟙 _ :=
              iso₁.inv_hom_id
            erw [hc1, Category.comp_id]
            rfl
          have hsnd_check :
              ((δ.app ⟨b⟩).toFunctor.map iso₁.inv).snd ≫ e.hom.snd =
                (θ_snd u₁).hom ≫ ((t.app ⟨b⟩).toFunctor.map
                  (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) hw_diag))).snd := by
            have hα_id_gen : ∀ {v₁ v₂ : b.unop ⟶ U'₀}
                (β : (q₀.app ⟨b⟩).toFunctor.obj ⟨⟨v₁⟩⟩ ⟶ (q₀.app ⟨b⟩).toFunctor.obj ⟨⟨v₂⟩⟩)
                (heq : v₁ = v₂)
                (hv : v₁ ≫ h₀ = v₂ ≫ h₀),
                (pL.app ⟨b⟩).toFunctor.map β ≫ (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v₂⟩⟩ =
                  (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨v₁⟩⟩ ≫
                    (a₀.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) hv)) →
                β = eqToHom (by rw [heq]) := by
              rintro v₁ _ β rfl hv hβ
              exact spaceRep_commIso_aut pL a₀ R₀ e₀ β (by
                erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] at hβ
                exact hβ)
            have hα_id : α.hom = eqToHom (by rw [hu12]) :=
              hα_id_gen α.hom hu12 hu_eq hα_compat
            have hnatB := ((strongTrans_isoApp eB ⟨b⟩)).hom.naturality iso₁.inv
            have hnatT2 := ((strongTrans_isoApp ht₂ ⟨b⟩)).hom.naturality
              (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) hw_diag))
            apply (cancel_mono ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨w⟩⟩)).mp
            erw [Category.assoc, Category.assoc]
            dsimp only [θ_snd, Iso.trans_hom, Iso.symm_hom]
            erw [Category.assoc, Category.assoc, hnatT2,
              ← Category.assoc ((ht₂.inv.as.app ⟨b⟩).toNatTrans.app _),
              ((strongTrans_isoApp ht₂ ⟨b⟩)).inv_hom_id_app,
              Category.id_comp]
            have hL' : ((δ.app ⟨b⟩).toFunctor.map iso₁.inv).snd =
                (eB.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨u₁⟩⟩) ≫
                  iso₁.inv ≫ (eB.inv.as.app ⟨b⟩).toNatTrans.app z := by
              have h1 := congrArg (· ≫ (eB.inv.as.app ⟨b⟩).toNatTrans.app z) hnatB
              have hce : (eB.hom.as.app ⟨b⟩).toNatTrans.app z ≫
                  (eB.inv.as.app ⟨b⟩).toNatTrans.app z = 𝟙 _ :=
                ((strongTrans_isoApp eB ⟨b⟩)).hom_inv_id_app z
              erw [Category.assoc, hce, Category.comp_id, Category.assoc] at h1
              exact h1
            erw [hL', Category.assoc, Category.assoc]
            have hc2 : iso₁.inv ≫ ((eB.inv.as.app ⟨b⟩).toNatTrans.app z ≫
                e.hom.snd ≫ (ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨w⟩⟩) = α.hom := rfl
            erw [hc2, hα_id]
            congr 1
            have hinv2 := spaceRep_diag_to_p_inv_app h₀ q₀ (Limits.pullback.snd h₀ h₀)
              (Limits.pullback.diagonal_snd h₀) b u₁
            have hinv2' : ((strongTrans_isoApp diag_to_p₂ ⟨b⟩).app ⟨⟨u₁⟩⟩).symm.hom =
                (q₀.app ⟨b⟩).toFunctor.map (eqToHom (by
                  change (⟨⟨u₁⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U'₀))) =
                    ⟨⟨(u₁ ≫ Limits.pullback.diagonal h₀) ≫ Limits.pullback.snd h₀ h₀⟩⟩
                  simp [Category.assoc])) := hinv2
            rw [hinv2']
            exact (eqToHom_map (q₀.app ⟨b⟩).toFunctor
              (by rw [hu12] : (⟨⟨u₁⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U'₀))) = ⟨⟨u₂⟩⟩)).symm.trans
              ((congrArg (q₀.app ⟨b⟩).toFunctor.map (subDisc _ _)).trans
                (CategoryTheory.Functor.map_comp (q₀.app ⟨b⟩).toFunctor _ _))
          exact CategoricalPullback.hom_ext hfst_check hsnd_check
        exact ⟨⟨⟨u₁⟩⟩, ⟨CategoricalPullback.mkIso iso₁.symm
          (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hw_diag)) hiso₁_w⟩⟩⟩ }

/-- Helper: naturality of the fiberwise equivalence for the relative diagonal (first component). -/
private lemma spaceRep_diag_nat_fst {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space)
    (δ : X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} pL pL)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL ≅ 𝟙 X.toSchPseudofunctor)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL ≅ 𝟙 X.toSchPseudofunctor)
    (hδ_compat : eA.hom ▷ pL = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL) pL).hom ≫
      δ ◁ (twoFibreProductComm.{u, u + 1} pL pL).hom ≫
        (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL) pL).inv ≫ eB.hom ▷ pL)
    (t : (schemeStack (Limits.pullback (yoneda.preimage (e₀.hom ≫ R₀.toBase))
          (yoneda.preimage (e₀.hom ≫ R₀.toBase)))).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} pL pL)
    (ht₁ : t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL ≅
      (HodgeAtoms.schemeStackMap (Limits.pullback.fst (yoneda.preimage (e₀.hom ≫ R₀.toBase))
          (yoneda.preimage (e₀.hom ≫ R₀.toBase))) :
        (schemeStack _).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫
      ((HodgeAtoms.Stack.ofPresheafHom e₀.hom :
          (schemeStack U'₀).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
        R₀.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀))
    (ht₂ : t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL ≅
      (HodgeAtoms.schemeStackMap (Limits.pullback.snd (yoneda.preimage (e₀.hom ≫ R₀.toBase))
          (yoneda.preimage (e₀.hom ≫ R₀.toBase))) :
        (schemeStack _).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫
      ((HodgeAtoms.Stack.ofPresheafHom e₀.hom :
          (schemeStack U'₀).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
        R₀.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀))
    (ht_coh : ht₁.hom ▷ pL ≫ (spaceRep_diag_hcompIso pL a₀ R₀ e₀).hom =
      (α_ t (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL) pL).hom ≫
        t ◁ (twoFibreProductComm.{u, u + 1} pL pL).hom ≫
        (α_ t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL) pL).inv ≫ ht₂.hom ▷ pL)
    {b b' : Scheme.{u}ᵒᵖ} (m : b ⟶ b') (x : ULift.{u + 1} (Discrete (b.unop ⟶ U'₀))) :
    let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
    let q₀ : (schemeStack U'₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
        (schemeStack U'₀).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
      R₀.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
    let diag_to_p₁ := spaceRep_diag_to_p h₀ q₀ (Limits.pullback.fst h₀ h₀) (Limits.pullback.diagonal_fst h₀)
    let diag_to_p₂ := spaceRep_diag_to_p h₀ q₀ (Limits.pullback.snd h₀ h₀) (Limits.pullback.diagonal_snd h₀)
    let θ_fst (c : Scheme.{u}ᵒᵖ) (z : c.unop ⟶ U'₀) :=
      ((strongTrans_isoApp eA ⟨c⟩)).app
        ((q₀.app ⟨c⟩).toFunctor.obj ⟨⟨z⟩⟩) ≪≫
      (((strongTrans_isoApp diag_to_p₁ ⟨c⟩)).app ⟨⟨z⟩⟩).symm ≪≫
      (((strongTrans_isoApp ht₁ ⟨c⟩)).app
        ⟨⟨z ≫ Limits.pullback.diagonal h₀⟩⟩).symm
    let θ_snd (c : Scheme.{u}ᵒᵖ) (z : c.unop ⟶ U'₀) :=
      ((strongTrans_isoApp eB ⟨c⟩)).app
        ((q₀.app ⟨c⟩).toFunctor.obj ⟨⟨z⟩⟩) ≪≫
      (((strongTrans_isoApp diag_to_p₂ ⟨c⟩)).app ⟨⟨z⟩⟩).symm ≪≫
      (((strongTrans_isoApp ht₂ ⟨c⟩)).app
        ⟨⟨z ≫ Limits.pullback.diagonal h₀⟩⟩).symm
    let obj_b : Limits.CategoricalPullback (δ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { fst := (q₀.app ⟨b⟩).toFunctor.obj x
        snd := ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩
        iso := CategoricalPullback.mkIso (θ_fst b x.down.as) (θ_snd b x.down.as)
          (spaceRep_diag_theta_coh pL a₀ R₀ e₀ δ eA eB hδ_compat t ht₁ ht₂ ht_coh b x.down.as) }
    ((δ.app ⟨b'⟩).toFunctor.map ((Cat.Hom.toNatIso (q₀.naturality m.toLoc)).app x).hom).fst ≫
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} δ t).map m.toLoc).toFunctor.obj obj_b).iso.hom.fst =
      (θ_fst b' (m.unop ≫ x.down.as)).hom ≫
        ((t.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
          (Category.assoc m.unop x.down.as (Limits.pullback.diagonal h₀))))).fst := by
  intro h₀ q₀ diag_to_p₁ diag_to_p₂ θ_fst θ_snd obj_b
  let W : Scheme.{u} := Limits.pullback h₀ h₀
  let p₁ : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap (Limits.pullback.fst h₀ h₀) :
      (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫ q₀
  let qNat := (Cat.Hom.toNatIso (q₀.naturality m.toLoc)).app x
  let wEq : (m.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀ =
      m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀ := Category.assoc _ _ _
  have hA := congrArg (fun f => f.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x))
    (eA.hom.as.naturality m.toLoc)
  have hD := congrArg (fun f => f.toNatTrans.app x) (diag_to_p₁.inv.as.naturality m.toLoc)
  have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} δ t m obj_b
  have hδnat := ((strongTrans_isoApp eA ⟨b'⟩)).hom.naturality qNat.hom
  apply (cancel_mono ((ht₁.hom.as.app ⟨b'⟩).toNatTrans.app
    ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩)).mp
  have hfst_map := congrArg CategoricalPullback.Hom.fst h1
  erw [hfst_map]
  dsimp only [obj_b, θ_fst, Iso.trans_hom, Iso.symm_hom, qNat]
  have hT' : ((t.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩).fst ≫
      (ht₁.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
    (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
      ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩) ≫
      (p₁.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ := by
    have h := congrArg (fun f => f.toNatTrans.app
      (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W))))
      (ht₁.hom.as.naturality m.toLoc)
    have h' : ((t.naturality m.toLoc).hom.toNatTrans.app
          (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))).fst ≫
        (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
          ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩) =
        (ht₁.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
          (p₁.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ := by
      simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
        Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv] at h
      change (ht₁.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
          (p₁.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
        (𝟙 _ ≫ ((t.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩).fst ≫
          𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
          ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩) at h
      simp only [Category.id_comp, Category.comp_id] at h
      exact h.symm
    have hcT : ((t.naturality m.toLoc).inv.toNatTrans.app
          (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))).fst ≫
        ((t.naturality m.toLoc).hom.toNatTrans.app
          (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))).fst = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.fst
        (Cat.Hom.inv_hom_id_toNatTrans_app (t.naturality m.toLoc) ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩)
    have hcP : (p₁.naturality m.toLoc).hom.toNatTrans.app
          (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W))) ≫
        (p₁.naturality m.toLoc).inv.toNatTrans.app _ = 𝟙 _ :=
      Cat.Hom.hom_inv_id_toNatTrans_app _ _
    have hstep1 : ((t.naturality m.toLoc).inv.toNatTrans.app
            (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))).fst ≫
          (ht₁.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
        ((t.naturality m.toLoc).inv.toNatTrans.app
            (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))).fst ≫
          ((ht₁.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
            (p₁.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩) ≫
          (p₁.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ :=
      congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans
        ((congrArg (_ ≫ ·) hcP.symm).trans (Category.assoc _ _ _).symm))
    exact hstep1.trans ((congrArg (_ ≫ ·) (congrArg (· ≫ _) h'.symm)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcT).trans (Category.id_comp _))))))
  have hA' : ((δ.naturality m.toLoc).hom.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x)).fst ≫
      (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
        ((eA.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x)) =
      (eA.hom.as.app ⟨b'⟩).toNatTrans.app
        ((X.toSchPseudofunctor.map m.toLoc).toFunctor.obj ((q₀.app ⟨b⟩).toFunctor.obj x)) := by
    simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
      Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom,
      Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      eqToIso_refl, Iso.refl_hom, Iso.refl_inv] at hA
    change (eA.hom.as.app ⟨b'⟩).toNatTrans.app
          ((X.toSchPseudofunctor.map m.toLoc).toFunctor.obj ((q₀.app ⟨b⟩).toFunctor.obj x)) ≫
          (𝟙 _ ≫ 𝟙 _) =
      (𝟙 _ ≫ ((δ.naturality m.toLoc).hom.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x)).fst ≫
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
      (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
        ((eA.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x)) at hA
    simp only [Category.id_comp, Category.comp_id] at hA
    exact hA.symm
  have hD' : (diag_to_p₁.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as⟩⟩ ≫
      (p₁.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq)) ≫
      (p₁.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
    (q₀.naturality m.toLoc).hom.toNatTrans.app x ≫
      (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
        ((diag_to_p₁.inv.as.app ⟨b⟩).toNatTrans.app x) := by
    simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
      Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv] at hD
    change (diag_to_p₁.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as⟩⟩ ≫
        𝟙 _ ≫ (p₁.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq)) ≫
        𝟙 _ ≫ (p₁.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ ≫ 𝟙 _ =
      (q₀.naturality m.toLoc).hom.toNatTrans.app x ≫
        (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
          ((diag_to_p₁.inv.as.app ⟨b⟩).toNatTrans.app x) at hD
    erw [Category.id_comp, Category.id_comp, Category.comp_id] at hD
    exact hD
  have hnatT1_eq := ((strongTrans_isoApp ht₁ ⟨b'⟩)).hom.naturality
    (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq))
  change ((t.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq))).fst ≫
      (ht₁.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
    (ht₁.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨(m.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
      (p₁.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq)) at hnatT1_eq
  have hcT1' : (ht₁.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨(m.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
      (ht₁.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨(m.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀⟩⟩ = 𝟙 _ :=
    ((strongTrans_isoApp ht₁ ⟨b'⟩)).inv_hom_id_app _
  have hRHS1 : (ht₁.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨(m.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
        ((t.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq))).fst ≫
      (ht₁.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
      (p₁.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq)) :=
    (congrArg (_ ≫ ·) hnatT1_eq).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcT1').trans (Category.id_comp _)))
  have hR1_assoc :
      ((((strongTrans_isoApp eA ⟨b'⟩).app ((q₀.app ⟨b'⟩).toFunctor.obj ⟨⟨m.unop ≫ x.down.as⟩⟩)).hom ≫
          (((strongTrans_isoApp diag_to_p₁ ⟨b'⟩).app ⟨⟨m.unop ≫ x.down.as⟩⟩).symm ≪≫
            ((strongTrans_isoApp ht₁ ⟨b'⟩).app ⟨⟨(m.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀⟩⟩).symm).hom) ≫
        ((t.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq))).fst) ≫
      (ht₁.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
      ((eA.hom.as.app ⟨b'⟩).toNatTrans.app ((q₀.app ⟨b'⟩).toFunctor.obj ⟨⟨m.unop ≫ x.down.as⟩⟩) ≫
        (diag_to_p₁.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as⟩⟩) ≫
      ((ht₁.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨(m.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
        ((t.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq))).fst ≫
        (ht₁.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩) := by
    change (((_ ≫ (_ ≫ _)) ≫ _) ≫ _) = _
    exact (Category.assoc _ _ _).trans
      ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _))
  have hL1_assoc :
      (((δ.app ⟨b'⟩).toFunctor.map ((Cat.Hom.toNatIso (q₀.naturality m.toLoc)).app x).hom).fst ≫
          ((δ.naturality m.toLoc).hom.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x) ≫
            ((TauCeti.Stack.twoFiberProduct.{u + 1, u} pL pL).map m.toLoc).toFunctor.map
              (CategoricalPullback.mkIso (θ_fst b x.down.as) (θ_snd b x.down.as)
                (spaceRep_diag_theta_coh pL a₀ R₀ e₀ δ eA eB hδ_compat t ht₁ ht₂ ht_coh b x.down.as)).hom ≫
            (t.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩).fst) ≫
        (ht₁.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
      ((δ.app ⟨b'⟩).toFunctor.map ((Cat.Hom.toNatIso (q₀.naturality m.toLoc)).app x).hom).fst ≫
        ((δ.naturality m.toLoc).hom.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x)).fst ≫
        (X.toSchPseudofunctor.map m.toLoc).toFunctor.map (θ_fst b x.down.as).hom ≫
        (((t.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩).fst ≫
          (ht₁.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩) := by
    change ((_ ≫ (_ ≫ _ ≫ _)) ≫ _) = _
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  erw [hR1_assoc, hRHS1, hL1_assoc, hT']
  erw [← Category.assoc ((X.toSchPseudofunctor.map m.toLoc).toFunctor.map _),
    ← CategoryTheory.Functor.map_comp]
  have hhc : (ht₁.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
      (ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ = 𝟙 _ :=
    ((strongTrans_isoApp ht₁ ⟨b⟩)).inv_hom_id_app _
  have hθ1_cancel : (θ_fst b x.down.as).hom ≫
      (ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
      (eA.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x) ≫
        (diag_to_p₁.inv.as.app ⟨b⟩).toNatTrans.app x := by
    change (_ ≫ (_ ≫ _)) ≫ _ = _
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hhc).trans (Category.comp_id _))))
  erw [hθ1_cancel, CategoryTheory.Functor.map_comp (X.toSchPseudofunctor.map m.toLoc).toFunctor]
  have hStep1 :
      ((δ.naturality m.toLoc).hom.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x)).fst ≫
        (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
          ((eA.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x)) ≫
        (X.toSchPseudofunctor.map m.toLoc).toFunctor.map ((diag_to_p₁.inv.as.app ⟨b⟩).toNatTrans.app x) =
      (eA.hom.as.app ⟨b'⟩).toNatTrans.app
        ((X.toSchPseudofunctor.map m.toLoc).toFunctor.obj ((q₀.app ⟨b⟩).toFunctor.obj x)) ≫
        (X.toSchPseudofunctor.map m.toLoc).toFunctor.map ((diag_to_p₁.inv.as.app ⟨b⟩).toNatTrans.app x) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hA')
  have hD'' : (diag_to_p₁.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as⟩⟩ ≫
      (p₁.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq)) =
    (q₀.naturality m.toLoc).hom.toNatTrans.app x ≫
      (X.toSchPseudofunctor.map m.toLoc).toFunctor.map ((diag_to_p₁.inv.as.app ⟨b⟩).toNatTrans.app x) ≫
      (p₁.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ := by
    have hD1 := congrArg (· ≫ (p₁.naturality m.toLoc).inv.toNatTrans.app
        ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩) hD'
    have hcP : (p₁.naturality m.toLoc).hom.toNatTrans.app
          (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W))) ≫
        (p₁.naturality m.toLoc).inv.toNatTrans.app _ = 𝟙 _ :=
      Cat.Hom.hom_inv_id_toNatTrans_app _ _
    have hD1_L := (Category.assoc
      ((diag_to_p₁.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as⟩⟩)
      ((p₁.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq)) ≫
        (p₁.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩)
      ((p₁.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩)).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcP).trans (Category.comp_id _))))
    exact hD1_L.symm.trans (hD1.trans (Category.assoc _ _ _))
  exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hStep1).trans (Category.assoc _ _ _)))).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hδnat).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) hD''.symm).trans (Category.assoc _ _ _).symm))))

/-- Helper: naturality of the fiberwise equivalence for the relative diagonal (second component). -/
private lemma spaceRep_diag_nat_snd {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space)
    (δ : X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} pL pL)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL ≅ 𝟙 X.toSchPseudofunctor)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL ≅ 𝟙 X.toSchPseudofunctor)
    (hδ_compat : eA.hom ▷ pL = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL) pL).hom ≫
      δ ◁ (twoFibreProductComm.{u, u + 1} pL pL).hom ≫
        (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL) pL).inv ≫ eB.hom ▷ pL)
    (t : (schemeStack (Limits.pullback (yoneda.preimage (e₀.hom ≫ R₀.toBase))
          (yoneda.preimage (e₀.hom ≫ R₀.toBase)))).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} pL pL)
    (ht₁ : t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL ≅
      (HodgeAtoms.schemeStackMap (Limits.pullback.fst (yoneda.preimage (e₀.hom ≫ R₀.toBase))
          (yoneda.preimage (e₀.hom ≫ R₀.toBase))) :
        (schemeStack _).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫
      ((HodgeAtoms.Stack.ofPresheafHom e₀.hom :
          (schemeStack U'₀).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
        R₀.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀))
    (ht₂ : t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL ≅
      (HodgeAtoms.schemeStackMap (Limits.pullback.snd (yoneda.preimage (e₀.hom ≫ R₀.toBase))
          (yoneda.preimage (e₀.hom ≫ R₀.toBase))) :
        (schemeStack _).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫
      ((HodgeAtoms.Stack.ofPresheafHom e₀.hom :
          (schemeStack U'₀).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
        R₀.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀))
    (ht_coh : ht₁.hom ▷ pL ≫ (spaceRep_diag_hcompIso pL a₀ R₀ e₀).hom =
      (α_ t (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL) pL).hom ≫
        t ◁ (twoFibreProductComm.{u, u + 1} pL pL).hom ≫
        (α_ t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL) pL).inv ≫ ht₂.hom ▷ pL)
    {b b' : Scheme.{u}ᵒᵖ} (m : b ⟶ b') (x : ULift.{u + 1} (Discrete (b.unop ⟶ U'₀))) :
    let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
    let q₀ : (schemeStack U'₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
        (schemeStack U'₀).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
      R₀.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
    let diag_to_p₁ := spaceRep_diag_to_p h₀ q₀ (Limits.pullback.fst h₀ h₀) (Limits.pullback.diagonal_fst h₀)
    let diag_to_p₂ := spaceRep_diag_to_p h₀ q₀ (Limits.pullback.snd h₀ h₀) (Limits.pullback.diagonal_snd h₀)
    let θ_fst (c : Scheme.{u}ᵒᵖ) (z : c.unop ⟶ U'₀) :=
      ((strongTrans_isoApp eA ⟨c⟩)).app
        ((q₀.app ⟨c⟩).toFunctor.obj ⟨⟨z⟩⟩) ≪≫
      (((strongTrans_isoApp diag_to_p₁ ⟨c⟩)).app ⟨⟨z⟩⟩).symm ≪≫
      (((strongTrans_isoApp ht₁ ⟨c⟩)).app
        ⟨⟨z ≫ Limits.pullback.diagonal h₀⟩⟩).symm
    let θ_snd (c : Scheme.{u}ᵒᵖ) (z : c.unop ⟶ U'₀) :=
      ((strongTrans_isoApp eB ⟨c⟩)).app
        ((q₀.app ⟨c⟩).toFunctor.obj ⟨⟨z⟩⟩) ≪≫
      (((strongTrans_isoApp diag_to_p₂ ⟨c⟩)).app ⟨⟨z⟩⟩).symm ≪≫
      (((strongTrans_isoApp ht₂ ⟨c⟩)).app
        ⟨⟨z ≫ Limits.pullback.diagonal h₀⟩⟩).symm
    let obj_b : Limits.CategoricalPullback (δ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { fst := (q₀.app ⟨b⟩).toFunctor.obj x
        snd := ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩
        iso := CategoricalPullback.mkIso (θ_fst b x.down.as) (θ_snd b x.down.as)
          (spaceRep_diag_theta_coh pL a₀ R₀ e₀ δ eA eB hδ_compat t ht₁ ht₂ ht_coh b x.down.as) }
    ((δ.app ⟨b'⟩).toFunctor.map ((Cat.Hom.toNatIso (q₀.naturality m.toLoc)).app x).hom).snd ≫
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} δ t).map m.toLoc).toFunctor.obj obj_b).iso.hom.snd =
      (θ_snd b' (m.unop ≫ x.down.as)).hom ≫
        ((t.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
          (Category.assoc m.unop x.down.as (Limits.pullback.diagonal h₀))))).snd := by
  intro h₀ q₀ diag_to_p₁ diag_to_p₂ θ_fst θ_snd obj_b
  let W : Scheme.{u} := Limits.pullback h₀ h₀
  let p₂ : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap (Limits.pullback.snd h₀ h₀) :
      (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫ q₀
  let qNat := (Cat.Hom.toNatIso (q₀.naturality m.toLoc)).app x
  let wEq : (m.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀ =
      m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀ := Category.assoc _ _ _
  have hB := congrArg (fun f => f.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x))
    (eB.hom.as.naturality m.toLoc)
  have hD := congrArg (fun f => f.toNatTrans.app x) (diag_to_p₂.inv.as.naturality m.toLoc)
  have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} δ t m obj_b
  have hδnat := ((strongTrans_isoApp eB ⟨b'⟩)).hom.naturality qNat.hom
  apply (cancel_mono ((ht₂.hom.as.app ⟨b'⟩).toNatTrans.app
    ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩)).mp
  have hsnd_map := congrArg CategoricalPullback.Hom.snd h1
  erw [hsnd_map]
  dsimp only [obj_b, θ_snd, Iso.trans_hom, Iso.symm_hom, qNat]
  have hT' : ((t.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩).snd ≫
      (ht₂.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
    (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
      ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩) ≫
      (p₂.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ := by
    have h := congrArg (fun f => f.toNatTrans.app
      (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W))))
      (ht₂.hom.as.naturality m.toLoc)
    have h' : ((t.naturality m.toLoc).hom.toNatTrans.app
          (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))).snd ≫
        (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
          ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩) =
        (ht₂.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
          (p₂.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ := by
      simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
        Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv] at h
      change (ht₂.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
          (p₂.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
        (𝟙 _ ≫ ((t.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩).snd ≫
          𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
          ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩) at h
      simp only [Category.id_comp, Category.comp_id] at h
      exact h.symm
    have hcT : ((t.naturality m.toLoc).inv.toNatTrans.app
          (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))).snd ≫
        ((t.naturality m.toLoc).hom.toNatTrans.app
          (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))).snd = 𝟙 _ :=
      congrArg CategoricalPullback.Hom.snd
        (Cat.Hom.inv_hom_id_toNatTrans_app (t.naturality m.toLoc) ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩)
    have hcP : (p₂.naturality m.toLoc).hom.toNatTrans.app
          (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W))) ≫
        (p₂.naturality m.toLoc).inv.toNatTrans.app _ = 𝟙 _ :=
      Cat.Hom.hom_inv_id_toNatTrans_app _ _
    have hstep1 : ((t.naturality m.toLoc).inv.toNatTrans.app
            (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))).snd ≫
          (ht₂.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
        ((t.naturality m.toLoc).inv.toNatTrans.app
            (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))).snd ≫
          ((ht₂.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
            (p₂.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩) ≫
          (p₂.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ :=
      congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans
        ((congrArg (_ ≫ ·) hcP.symm).trans (Category.assoc _ _ _).symm))
    exact hstep1.trans ((congrArg (_ ≫ ·) (congrArg (· ≫ _) h'.symm)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcT).trans (Category.id_comp _))))))
  have hB' : ((δ.naturality m.toLoc).hom.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x)).snd ≫
      (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
        ((eB.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x)) =
      (eB.hom.as.app ⟨b'⟩).toNatTrans.app
        ((X.toSchPseudofunctor.map m.toLoc).toFunctor.obj ((q₀.app ⟨b⟩).toFunctor.obj x)) := by
    simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
      Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom,
      Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      eqToIso_refl, Iso.refl_hom, Iso.refl_inv] at hB
    change (eB.hom.as.app ⟨b'⟩).toNatTrans.app
          ((X.toSchPseudofunctor.map m.toLoc).toFunctor.obj ((q₀.app ⟨b⟩).toFunctor.obj x)) ≫
          (𝟙 _ ≫ 𝟙 _) =
      (𝟙 _ ≫ ((δ.naturality m.toLoc).hom.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x)).snd ≫
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
      (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
        ((eB.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x)) at hB
    simp only [Category.id_comp, Category.comp_id] at hB
    exact hB.symm
  have hD' : (diag_to_p₂.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as⟩⟩ ≫
      (p₂.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq)) ≫
      (p₂.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
    (q₀.naturality m.toLoc).hom.toNatTrans.app x ≫
      (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
        ((diag_to_p₂.inv.as.app ⟨b⟩).toNatTrans.app x) := by
    simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
      Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv] at hD
    change (diag_to_p₂.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as⟩⟩ ≫
        𝟙 _ ≫ (p₂.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq)) ≫
        𝟙 _ ≫ (p₂.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ ≫ 𝟙 _ =
      (q₀.naturality m.toLoc).hom.toNatTrans.app x ≫
        (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
          ((diag_to_p₂.inv.as.app ⟨b⟩).toNatTrans.app x) at hD
    erw [Category.id_comp, Category.id_comp, Category.comp_id] at hD
    exact hD
  have hnatT2_eq := ((strongTrans_isoApp ht₂ ⟨b'⟩)).hom.naturality
    (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq))
  change ((t.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq))).snd ≫
      (ht₂.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
    (ht₂.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨(m.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
      (p₂.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq)) at hnatT2_eq
  have hcT2' : (ht₂.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨(m.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
      (ht₂.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨(m.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀⟩⟩ = 𝟙 _ :=
    ((strongTrans_isoApp ht₂ ⟨b'⟩)).inv_hom_id_app _
  have hRHS2 : (ht₂.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨(m.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
        ((t.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq))).snd ≫
      (ht₂.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
      (p₂.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq)) :=
    (congrArg (_ ≫ ·) hnatT2_eq).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcT2').trans (Category.id_comp _)))
  have hR2_assoc :
      ((((strongTrans_isoApp eB ⟨b'⟩).app ((q₀.app ⟨b'⟩).toFunctor.obj ⟨⟨m.unop ≫ x.down.as⟩⟩)).hom ≫
          (((strongTrans_isoApp diag_to_p₂ ⟨b'⟩).app ⟨⟨m.unop ≫ x.down.as⟩⟩).symm ≪≫
            ((strongTrans_isoApp ht₂ ⟨b'⟩).app ⟨⟨(m.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀⟩⟩).symm).hom) ≫
        ((t.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq))).snd) ≫
      (ht₂.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
      ((eB.hom.as.app ⟨b'⟩).toNatTrans.app ((q₀.app ⟨b'⟩).toFunctor.obj ⟨⟨m.unop ≫ x.down.as⟩⟩) ≫
        (diag_to_p₂.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as⟩⟩) ≫
      ((ht₂.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨(m.unop ≫ x.down.as) ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
        ((t.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq))).snd ≫
        (ht₂.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩) := by
    change (((_ ≫ (_ ≫ _)) ≫ _) ≫ _) = _
    exact (Category.assoc _ _ _).trans
      ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _))
  have hL2_assoc :
      (((δ.app ⟨b'⟩).toFunctor.map ((Cat.Hom.toNatIso (q₀.naturality m.toLoc)).app x).hom).snd ≫
          ((δ.naturality m.toLoc).hom.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x) ≫
            ((TauCeti.Stack.twoFiberProduct.{u + 1, u} pL pL).map m.toLoc).toFunctor.map
              (CategoricalPullback.mkIso (θ_fst b x.down.as) (θ_snd b x.down.as)
                (spaceRep_diag_theta_coh pL a₀ R₀ e₀ δ eA eB hδ_compat t ht₁ ht₂ ht_coh b x.down.as)).hom ≫
            (t.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩).snd) ≫
        (ht₂.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
      ((δ.app ⟨b'⟩).toFunctor.map ((Cat.Hom.toNatIso (q₀.naturality m.toLoc)).app x).hom).snd ≫
        ((δ.naturality m.toLoc).hom.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x)).snd ≫
        (X.toSchPseudofunctor.map m.toLoc).toFunctor.map (θ_snd b x.down.as).hom ≫
        (((t.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩).snd ≫
          (ht₂.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩) := by
    change ((_ ≫ (_ ≫ _ ≫ _)) ≫ _) = _
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  erw [hR2_assoc, hRHS2, hL2_assoc, hT']
  erw [← Category.assoc ((X.toSchPseudofunctor.map m.toLoc).toFunctor.map _),
    ← CategoryTheory.Functor.map_comp]
  have hhc : (ht₂.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ ≫
      (ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ = 𝟙 _ :=
    ((strongTrans_isoApp ht₂ ⟨b⟩)).inv_hom_id_app _
  have hθ2_cancel : (θ_snd b x.down.as).hom ≫
      (ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ =
      (eB.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x) ≫
        (diag_to_p₂.inv.as.app ⟨b⟩).toNatTrans.app x := by
    change (_ ≫ (_ ≫ _)) ≫ _ = _
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hhc).trans (Category.comp_id _))))
  erw [hθ2_cancel, CategoryTheory.Functor.map_comp (X.toSchPseudofunctor.map m.toLoc).toFunctor]
  have hStep2 :
      ((δ.naturality m.toLoc).hom.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x)).snd ≫
        (X.toSchPseudofunctor.map m.toLoc).toFunctor.map
          ((eB.hom.as.app ⟨b⟩).toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj x)) ≫
        (X.toSchPseudofunctor.map m.toLoc).toFunctor.map ((diag_to_p₂.inv.as.app ⟨b⟩).toNatTrans.app x) =
      (eB.hom.as.app ⟨b'⟩).toNatTrans.app
        ((X.toSchPseudofunctor.map m.toLoc).toFunctor.obj ((q₀.app ⟨b⟩).toFunctor.obj x)) ≫
        (X.toSchPseudofunctor.map m.toLoc).toFunctor.map ((diag_to_p₂.inv.as.app ⟨b⟩).toNatTrans.app x) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hB')
  have hD'' : (diag_to_p₂.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as⟩⟩ ≫
      (p₂.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq)) =
    (q₀.naturality m.toLoc).hom.toNatTrans.app x ≫
      (X.toSchPseudofunctor.map m.toLoc).toFunctor.map ((diag_to_p₂.inv.as.app ⟨b⟩).toNatTrans.app x) ≫
      (p₂.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ := by
    have hD1 := congrArg (· ≫ (p₂.naturality m.toLoc).inv.toNatTrans.app
        ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩) hD'
    have hcP : (p₂.naturality m.toLoc).hom.toNatTrans.app
          (⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W))) ≫
        (p₂.naturality m.toLoc).inv.toNatTrans.app _ = 𝟙 _ :=
      Cat.Hom.hom_inv_id_toNatTrans_app _ _
    have hD1_L := (Category.assoc
      ((diag_to_p₂.inv.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as⟩⟩)
      ((p₂.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) wEq)) ≫
        (p₂.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩)
      ((p₂.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩)).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcP).trans (Category.comp_id _))))
    exact hD1_L.symm.trans (hD1.trans (Category.assoc _ _ _))
  exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hStep2).trans (Category.assoc _ _ _)))).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hδnat).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) hD''.symm).trans (Category.assoc _ _ _).symm))))

/-- Step 2b Part 1: Separatedness of the scheme base change `h₀ : U'₀ ⟶ U₀` from properness of the
relative diagonal `δ : X ⟶ X ×_Y X`. -/
private lemma spaceRep_isSeparated {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space)
    (hDiag : ∃ (δ : X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} pL pL)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL ≅ 𝟙 X.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL ≅ 𝟙 X.toSchPseudofunctor),
      eA.hom ▷ pL = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL pL) pL).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} pL pL).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL pL) pL).inv ≫ eB.hom ▷ pL ∧
      IsProperStack δ) :
    IsSeparated (yoneda.preimage (e₀.hom ≫ R₀.toBase)) := by
  let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
  let q₀ : (schemeStack U'₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
      (schemeStack U'₀).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
    R₀.bicategoricalEquivalence.hom ≫
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
  obtain ⟨δ, eA, eB, hδ_compat, hδ⟩ := hDiag
  change IsRepresentableWith IsProperHom δ at hδ
  let W : Scheme.{u} := Limits.pullback h₀ h₀
  let p₁ : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap (Limits.pullback.fst h₀ h₀) :
      (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫ q₀
  let p₂ : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap (Limits.pullback.snd h₀ h₀) :
      (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U'₀).toSchPseudofunctor) ≫ q₀
  obtain ⟨t, ht₁, ht₂, ht_coh⟩ :=
    (twoFibreProduct_universal.{u, u + 1} pL pL (schemeStack W).toSchPseudofunctor).1 p₁ p₂
      (spaceRep_diag_hcompIso pL a₀ R₀ e₀)
  obtain ⟨R, hR⟩ := hδ.2.2 W t
  let diag_to_p₁ := spaceRep_diag_to_p h₀ q₀ (Limits.pullback.fst h₀ h₀) (Limits.pullback.diagonal_fst h₀)
  let diag_to_p₂ := spaceRep_diag_to_p h₀ q₀ (Limits.pullback.snd h₀ h₀) (Limits.pullback.diagonal_snd h₀)
  let θ_fst (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U'₀) :=
    ((strongTrans_isoApp eA ⟨b⟩)).app
      ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩) ≪≫
    (((strongTrans_isoApp diag_to_p₁ ⟨b⟩)).app ⟨⟨x⟩⟩).symm ≪≫
    (((strongTrans_isoApp ht₁ ⟨b⟩)).app
      ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩).symm
  let θ_snd (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U'₀) :=
    ((strongTrans_isoApp eB ⟨b⟩)).app
      ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩) ≪≫
    (((strongTrans_isoApp diag_to_p₂ ⟨b⟩)).app ⟨⟨x⟩⟩).symm ≪≫
    (((strongTrans_isoApp ht₂ ⟨b⟩)).app
      ⟨⟨x ≫ Limits.pullback.diagonal h₀⟩⟩).symm
  let equivU'₀ (b : Scheme.{u}ᵒᵖ) :
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U'₀)).obj ⟨b⟩ ⥤
        Limits.CategoricalPullback (δ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun x =>
        { fst := (q₀.app ⟨b⟩).toFunctor.obj x
          snd := ⟨⟨x.down.as ≫ Limits.pullback.diagonal h₀⟩⟩
          iso := CategoricalPullback.mkIso (θ_fst b x.down.as) (θ_snd b x.down.as)
            (spaceRep_diag_theta_coh pL a₀ R₀ e₀ δ eA eB hδ_compat t ht₁ ht₂ ht_coh b x.down.as) }
      map := fun {x y} m => by obtain rfl := eqOfDiscHom m; exact 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun {x y z} m n => by
        obtain rfl := eqOfDiscHom m; obtain rfl := eqOfDiscHom n; simp }
  let R_U'₀ : SpaceRep δ t :=
    { space := yoneda.obj U'₀
      isAlgebraicSpace := (AlgSpace.ofScheme.obj U'₀).2
      equiv := equivU'₀
      isEquivalence := fun b =>
        spaceRep_diag_isEquivalence pL a₀ R₀ e₀ δ eA eB hδ_compat t ht₁ ht₂ ht_coh b
      naturality := fun {b b'} m => NatIso.ofComponents
        (fun x => CategoricalPullback.mkIso
          ((Cat.Hom.toNatIso (q₀.naturality m.toLoc)).app x)
          (eqToIso (congrArg (fun z => ULift.up (Discrete.mk z))
            (Category.assoc m.unop x.down.as (Limits.pullback.diagonal h₀))))
          (CategoricalPullback.hom_ext
            (spaceRep_diag_nat_fst pL a₀ R₀ e₀ δ eA eB hδ_compat t ht₁ ht₂ ht_coh m x)
            (spaceRep_diag_nat_snd pL a₀ R₀ e₀ δ eA eB hδ_compat t ht₁ ht₂ ht_coh m x)))
        (fun {x y} k => by
          obtain rfl := eqOfDiscHom k
          rw [subDisc k (𝟙 x), CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          exact (Category.id_comp _).trans (Category.comp_id _).symm) }
  have hRU'₀_toBase : R_U'₀.toBase = yoneda.map (Limits.pullback.diagonal h₀) := by ext b x; rfl
  have hProperHom : IsProperHom (yoneda.map (Limits.pullback.diagonal h₀)) := by
    rw [← hRU'₀_toBase]
    exact (representation_invariance (P := IsProperHom)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) R R_U'₀).mp hR
  have hProperDiag : IsProper (Limits.pullback.diagonal h₀) :=
    (scheme_agreement (Limits.pullback.diagonal h₀)).2.2.2.2.2.2.2.2.mp hProperHom
  have hUCDiag : UniversallyClosed (Limits.pullback.diagonal h₀) :=
    (isProper_iff (Limits.pullback.diagonal h₀)).mp hProperDiag |>.2.1
  have hClosedMapDiag : IsClosedMap (Limits.pullback.diagonal h₀) :=
    (universallyClosed_iff (Limits.pullback.diagonal h₀)).mp hUCDiag
      (𝟙 U'₀) (𝟙 W) (Limits.pullback.diagonal h₀) (IsPullback.of_id_snd)
  have hImmDiag : IsImmersion (Limits.pullback.diagonal h₀) := inferInstance
  have hPreDiag : IsPreimmersion (Limits.pullback.diagonal h₀) := hImmDiag.toIsPreimmersion
  have hSurjDiag : SurjectiveOnStalks (Limits.pullback.diagonal h₀) := hPreDiag.toSurjectiveOnStalks
  have hClosedImmDiag : AlgebraicGeometry.IsClosedImmersion (Limits.pullback.diagonal h₀) := by
    rw [isClosedImmersion_iff]
    exact ⟨hSurjDiag, ⟨hPreDiag.isEmbedding, hClosedMapDiag.isClosed_range⟩⟩
  exact ⟨hClosedImmDiag⟩

/-- Step 2b Part 2: Universal closedness of `h₀ : U'₀ ⟶ U₀`. -/
private lemma spaceRep_universallyClosed {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space)
    (hClosed : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack pL t))
        (dmFiniteTypeProperStacks.pointsTopology (schemeStack T))
        (Classical.choose (points_map_continuous (X := twoFibreProductStack pL t)
          (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL t)))) :
    UniversallyClosed (yoneda.preimage (e₀.hom ≫ R₀.toBase)) := by
  let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
  have hh₀_yoneda : e₀.hom ≫ R₀.toBase = yoneda.map h₀ := (yoneda.map_preimage _).symm
  have hcomm₀_app : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U'₀),
      ((R₀.equiv b).obj ⟨⟨e₀.hom.app b x⟩⟩).snd = ⟨⟨x ≫ h₀⟩⟩ := fun b x =>
    pt_injective (congrArg (fun φ : yoneda.obj U'₀ ⟶ yoneda.obj U₀ => φ.app b x) hh₀_yoneda)
  let q₀ : StackInGroupoids.Hom (schemeStack U'₀) X :=
    (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
      (schemeStack U'₀).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
    R₀.bicategoricalEquivalence.hom ≫
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
  let comm₀ := spaceRep_commIso pL a₀ R₀ e₀
  rw [universallyClosed_iff]
  intro X' Y' i₁ i₂ f' hpb
  let t : (schemeStack Y').toSchPseudofunctor ⟶ Y.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap i₂).vcomp a₀
  let equivX (b : Scheme.{u}ᵒᵖ) :
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj X')).obj ⟨b⟩ ⥤
        Limits.CategoricalPullback (pL.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun x =>
        { fst := (q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x.down.as ≫ i₁⟩⟩
          snd := ⟨⟨x.down.as ≫ f'⟩⟩
          iso := ((strongTrans_isoApp comm₀ ⟨b⟩)).app ⟨⟨x.down.as ≫ i₁⟩⟩ ≪≫
            (a₀.app ⟨b⟩).toFunctor.mapIso (eqToIso (by
              change (⟨⟨(x.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
                ⟨⟨(x.down.as ≫ f') ≫ i₂⟩⟩
              rw [Category.assoc, Category.assoc, ← hpb.w])) }
      map := fun {x y} m => by obtain rfl := eqOfDiscHom m; exact 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun {x y z} m n => by
        obtain rfl := eqOfDiscHom m; obtain rfl := eqOfDiscHom n; simp }
  have hequivX : ∀ b, (equivX b).IsEquivalence := fun b =>
    { faithful := ⟨fun _ => subDisc _ _⟩
      full := ⟨fun {x y} k => by
        have h2 : x.down.as ≫ f' = y.down.as ≫ f' :=
          congrArg (fun z => z.down.as) (eqOfDiscHom k.snd)
        have hx_h₀ : (x.down.as ≫ i₁) ≫ h₀ = (y.down.as ≫ i₁) ≫ h₀ := by
          rw [Category.assoc, ← hpb.w, ← Category.assoc, h2, Category.assoc, hpb.w, Category.assoc]
        have hkw := k.w
        have hα : (pL.app ⟨b⟩).toFunctor.map k.fst ≫
              (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨y.down.as ≫ i₁⟩⟩ =
            (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ i₁⟩⟩ ≫
              (a₀.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) hx_h₀)) := by
          dsimp only [equivX, Iso.trans_hom, Functor.mapIso_hom] at hkw
          apply (cancel_mono ((a₀.app ⟨b⟩).toFunctor.map
            (eqToHom (by
              change (⟨⟨(y.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
                ⟨⟨(y.down.as ≫ f') ≫ i₂⟩⟩
              rw [Category.assoc, Category.assoc, ← hpb.w])))).mp
          have hkw' : (pL.app ⟨b⟩).toFunctor.map k.fst ≫
                ((comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨y.down.as ≫ i₁⟩⟩ ≫
                  (a₀.app ⟨b⟩).toFunctor.map (eqToHom (by
                    change (⟨⟨(y.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
                      ⟨⟨(y.down.as ≫ f') ≫ i₂⟩⟩
                    rw [Category.assoc, Category.assoc, ← hpb.w]))) =
              ((comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ i₁⟩⟩ ≫
                (a₀.app ⟨b⟩).toFunctor.map (eqToHom (by
                  change (⟨⟨(x.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
                    ⟨⟨(x.down.as ≫ f') ≫ i₂⟩⟩
                  rw [Category.assoc, Category.assoc, ← hpb.w]))) ≫
                (t.app ⟨b⟩).toFunctor.map k.snd := hkw
          refine (Category.assoc _ _ _).trans (hkw'.trans ?_)
          refine (Category.assoc _ _ _).trans
            ((congrArg ((comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ i₁⟩⟩ ≫ ·) ?_).trans
              (Category.assoc _ _ _).symm)
          refine (CategoryTheory.Functor.map_comp (a₀.app ⟨b⟩).toFunctor _ _).symm.trans ?_
          exact (congrArg (a₀.app ⟨b⟩).toFunctor.map (subDisc _ _)).trans
            (CategoryTheory.Functor.map_comp (a₀.app ⟨b⟩).toFunctor _ _)
        have h1 : x.down.as ≫ i₁ = y.down.as ≫ i₁ :=
          spaceRep_commIso_eq pL a₀ R₀ e₀ k.fst hx_h₀ hα
        have hxy : x = y := by
          rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
          have : x = y := hpb.hom_ext h2 h1
          subst this; rfl
        subst hxy
        have hkfst : k.fst = 𝟙 _ := spaceRep_commIso_aut pL a₀ R₀ e₀ k.fst (by
          erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] at hα
          exact hα)
        exact ⟨𝟙 x, CategoricalPullback.hom_ext hkfst.symm (subDisc _ _)⟩⟩
      essSurj := ⟨fun c => by
        rcases c with ⟨z, ⟨⟨y⟩⟩, e⟩
        have _ : (R₀.equiv b).IsEquivalence := R₀.isEquivalence b
        let c₀ : CategoricalPullback (pL.app ⟨b⟩).toFunctor (a₀.app ⟨b⟩).toFunctor :=
          CategoricalPullback.mk z ⟨⟨y ≫ i₂⟩⟩ e
        let r := (R₀.equiv b).asEquivalence.inverse.obj c₀
        let u : b.unop ⟶ U'₀ := e₀.inv.app b r.down.as
        have hu_h₀ : u ≫ h₀ = y ≫ i₂ := by
          have h1 : u ≫ h₀ = (e₀.hom ≫ R₀.toBase).app b u := by rw [hh₀_yoneda]; rfl
          have h2 : e₀.hom.app b u = r.down.as :=
            congrArg (fun φ : R₀.space ⟶ R₀.space => φ.app b r.down.as) e₀.inv_hom_id
          have h3 : R₀.toBase.app b r.down.as = y ≫ i₂ :=
            hom_eq (yoneda.obj U₀) ((R₀.equiv b).asEquivalence.counitIso.app c₀).hom.snd
          rw [h1]; change R₀.toBase.app b (e₀.hom.app b u) = _; rw [h2, h3]
        let x : b.unop ⟶ X' := hpb.lift y u hu_h₀.symm
        have hxi₁ : x ≫ i₁ = u := hpb.lift_snd y u hu_h₀.symm
        have hxf' : x ≫ f' = y := hpb.lift_fst y u hu_h₀.symm
        have h2 : e₀.hom.app b (x ≫ i₁) = r.down.as := by
          rw [hxi₁]
          exact congrArg (fun φ : R₀.space ⟶ R₀.space => φ.app b r.down.as) e₀.inv_hom_id
        let ε := (R₀.equiv b).asEquivalence.counitIso.app c₀
        let α : (q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x ≫ i₁⟩⟩ ≅ z :=
          eqToIso (congrArg (fun m => ((R₀.equiv b).obj ⟨⟨m⟩⟩).fst) h2) ≪≫
            (CategoricalPullback.π₁ _ _).mapIso ε
        refine ⟨⟨⟨x⟩⟩, ⟨CategoricalPullback.mkIso α
          (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hxf')) ?_⟩⟩
        have hεw := ε.hom.w
        have hL : (pL.app ⟨b⟩).toFunctor.map α.hom ≫ e.hom =
            ((R₀.equiv b).obj ⟨⟨e₀.hom.app b (x ≫ i₁)⟩⟩).iso.hom ≫
              (a₀.app ⟨b⟩).toFunctor.map (eqToHom (by rw [hcomm₀_app b (x ≫ i₁), hxi₁, hu_h₀]; rfl)) := by
          dsimp only [α, Iso.trans_hom, Functor.mapIso_hom]
          erw [CategoryTheory.Functor.map_comp, Category.assoc, hεw]
          have hsubst : ∀ {s₁ s₂ : R₀.space.obj b} (hs : s₁ = s₂),
              (pL.app ⟨b⟩).toFunctor.map
                  (eqToHom (congrArg (fun m => ((R₀.equiv b).obj ⟨⟨m⟩⟩).fst) hs)) ≫
                ((R₀.equiv b).obj ⟨⟨s₂⟩⟩).iso.hom =
              ((R₀.equiv b).obj ⟨⟨s₁⟩⟩).iso.hom ≫
                (a₀.app ⟨b⟩).toFunctor.map
                  (eqToHom (congrArg (fun m => ((R₀.equiv b).obj ⟨⟨m⟩⟩).snd) hs)) := by
            rintro s₁ _ rfl; simp
          erw [← Category.assoc, hsubst h2, Category.assoc, ← CategoryTheory.Functor.map_comp]
          congr 2; exact subDisc _ _
        have hEqvIso : ((equivX b).obj ⟨⟨x⟩⟩).iso.hom =
            (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ i₁⟩⟩ ≫
              (a₀.app ⟨b⟩).toFunctor.map (eqToHom (by
                change (⟨⟨(x ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
                  ⟨⟨(x ≫ f') ≫ i₂⟩⟩
                rw [Category.assoc, Category.assoc, ← hpb.w])) := rfl
        refine hL.trans ?_
        rw [hEqvIso, spaceRep_commIso_hom_app pL a₀ R₀ e₀ b (x ≫ i₁)]
        refine (congrArg (((R₀.equiv b).obj ⟨⟨e₀.hom.app b (x ≫ i₁)⟩⟩).iso.hom ≫ ·) ?_).trans
          ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm)
        have hmap3 : ∀ {u₁ u₂ u₃ u₄ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))}
            (f₁ : u₁ ⟶ u₂) (f₂ : u₂ ⟶ u₃) (f₃ : u₃ ⟶ u₄),
            (a₀.app ⟨b⟩).toFunctor.map (f₁ ≫ f₂ ≫ f₃) =
              (a₀.app ⟨b⟩).toFunctor.map f₁ ≫ (a₀.app ⟨b⟩).toFunctor.map f₂ ≫
                (a₀.app ⟨b⟩).toFunctor.map f₃ := fun f₁ f₂ f₃ =>
          (CategoryTheory.Functor.map_comp (a₀.app ⟨b⟩).toFunctor _ _).trans
            (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp (a₀.app ⟨b⟩).toFunctor _ _))
        exact (congrArg (a₀.app ⟨b⟩).toFunctor.map (subDisc _ _)).trans (hmap3 _ _ _)⟩ }
  let RX : SpaceRep pL t :=
    { space := yoneda.obj X'
      isAlgebraicSpace := (AlgSpace.ofScheme.obj X').2
      equiv := equivX
      isEquivalence := hequivX
      naturality := fun {b b'} m => NatIso.ofComponents
        (fun x => by
          let qNat : (q₀.app ⟨b'⟩).toFunctor.obj ⟨⟨(m.unop ≫ x.down.as) ≫ i₁⟩⟩ ≅
              (X.toSchPseudofunctor.map m.toLoc).toFunctor.obj
                ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x.down.as ≫ i₁⟩⟩) :=
            (q₀.app ⟨b'⟩).toFunctor.mapIso (eqToIso (by
              change (⟨⟨(m.unop ≫ x.down.as) ≫ i₁⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U'₀))) =
                ⟨⟨m.unop ≫ x.down.as ≫ i₁⟩⟩
              rw [Category.assoc])) ≪≫
              (Cat.Hom.toNatIso (q₀.naturality m.toLoc)).app ⟨⟨x.down.as ≫ i₁⟩⟩
          refine CategoricalPullback.mkIso qNat
            (eqToIso (by
              change (⟨⟨(m.unop ≫ x.down.as) ≫ f'⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ Y'))) =
                ⟨⟨m.unop ≫ x.down.as ≫ f'⟩⟩
              rw [Category.assoc])) ?_
          have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} pL t m ((equivX b).obj x)
          have hcnat' := spaceRep_commIso_naturality_app pL a₀ R₀ e₀ m (x.down.as ≫ i₁)
          erw [h1]
          have hqNat_map : (pL.app ⟨b'⟩).toFunctor.map qNat.hom =
              (pL.app ⟨b'⟩).toFunctor.map ((q₀.app ⟨b'⟩).toFunctor.map (eqToHom (by
                change (⟨⟨(m.unop ≫ x.down.as) ≫ i₁⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U'₀))) =
                  ⟨⟨m.unop ≫ x.down.as ≫ i₁⟩⟩
                rw [Category.assoc]))) ≫
              (pL.app ⟨b'⟩).toFunctor.map
                ((q₀.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ i₁⟩⟩) := by
            dsimp only [qNat, Iso.trans_hom, Functor.mapIso_hom]
            exact CategoryTheory.Functor.map_comp _ _ _
          have hY_map : (Y.toSchPseudofunctor.map m.toLoc).toFunctor.map ((equivX b).obj x).iso.hom =
              (Y.toSchPseudofunctor.map m.toLoc).toFunctor.map
                ((comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ i₁⟩⟩) ≫
              (Y.toSchPseudofunctor.map m.toLoc).toFunctor.map
                ((a₀.app ⟨b⟩).toFunctor.map (eqToHom (by
                  change (⟨⟨(x.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
                    ⟨⟨(x.down.as ≫ f') ≫ i₂⟩⟩
                  rw [Category.assoc, Category.assoc, ← hpb.w]))) := by
            change (Y.toSchPseudofunctor.map m.toLoc).toFunctor.map
                ((comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ i₁⟩⟩ ≫
                  (a₀.app ⟨b⟩).toFunctor.map (eqToHom (by
                    change (⟨⟨(x.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
                      ⟨⟨(x.down.as ≫ f') ≫ i₂⟩⟩
                    rw [Category.assoc, Category.assoc, ← hpb.w]))) = _
            exact CategoryTheory.Functor.map_comp _ _ _
          change (pL.app ⟨b'⟩).toFunctor.map ((q₀.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ i₁⟩⟩) ≫
              (pL.naturality m.toLoc).hom.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x.down.as ≫ i₁⟩⟩) ≫
              (Y.toSchPseudofunctor.map m.toLoc).toFunctor.map
                ((comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ i₁⟩⟩) = _ at hcnat'
          erw [hqNat_map, hY_map, Category.assoc]
          have hnat_c := ((strongTrans_isoApp comm₀ ⟨b'⟩)).hom.naturality
            (eqToHom (by
              change (⟨⟨(m.unop ≫ x.down.as) ≫ i₁⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U'₀))) =
                ⟨⟨m.unop ≫ x.down.as ≫ i₁⟩⟩
              rw [Category.assoc]))
          have hnat_a := (Cat.Hom.toNatIso (a₀.naturality m.toLoc)).hom.naturality
            (eqToHom (by
              change (⟨⟨(x.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
                ⟨⟨(x.down.as ≫ f') ≫ i₂⟩⟩
              rw [Category.assoc, Category.assoc, ← hpb.w]))
          have ht_inv : (t.naturality m.toLoc).inv.toNatTrans.app ⟨⟨x.down.as ≫ f'⟩⟩ =
              (a₀.naturality m.toLoc).inv.toNatTrans.app ⟨⟨(x.down.as ≫ f') ≫ i₂⟩⟩ ≫
                (a₀.app ⟨b'⟩).toFunctor.map (eqToHom (by
                  change (⟨⟨m.unop ≫ (x.down.as ≫ f') ≫ i₂⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U₀))) =
                    ⟨⟨(m.unop ≫ x.down.as ≫ f') ≫ i₂⟩⟩
                  congr 2)) := by
            let a₀' : (schemeStack U₀).toSchPseudofunctor ⟶ Y.toSchPseudofunctor := a₀
            change (((HodgeAtoms.schemeStackMap i₂ : (schemeStack Y').toSchPseudofunctor ⟶
                (schemeStack U₀).toSchPseudofunctor) ≫ a₀').naturality m.toLoc).inv.toNatTrans.app
                (⟨⟨x.down.as ≫ f'⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ Y'))) = _
            rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_inv]
            simp only [Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
            change 𝟙 _ ≫ (a₀.naturality m.toLoc).inv.toNatTrans.app ⟨⟨(x.down.as ≫ f') ≫ i₂⟩⟩ ≫
                𝟙 _ ≫ (a₀.app ⟨b'⟩).toFunctor.map (eqToHom (by
                  change (⟨⟨m.unop ≫ (x.down.as ≫ f') ≫ i₂⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U₀))) =
                    ⟨⟨(m.unop ≫ x.down.as ≫ f') ≫ i₂⟩⟩
                  congr 2)) ≫ 𝟙 _ = _
            simp only [Category.id_comp, Category.comp_id]
            rfl
          have hcnat'' : (pL.app ⟨b'⟩).toFunctor.map ((q₀.naturality m.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ i₁⟩⟩) ≫
                (pL.naturality m.toLoc).hom.toNatTrans.app ((q₀.app ⟨b⟩).toFunctor.obj ⟨⟨x.down.as ≫ i₁⟩⟩) ≫
                (Y.toSchPseudofunctor.map m.toLoc).toFunctor.map
                  ((comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ i₁⟩⟩) ≫
                (Y.toSchPseudofunctor.map m.toLoc).toFunctor.map
                  ((a₀.app ⟨b⟩).toFunctor.map (eqToHom (by
                    change (⟨⟨(x.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
                      ⟨⟨(x.down.as ≫ f') ≫ i₂⟩⟩
                    rw [Category.assoc, Category.assoc, ← hpb.w]))) =
              (comm₀.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ i₁⟩⟩ ≫
                (a₀.app ⟨b'⟩).toFunctor.map (eqToHom (by
                  change (⟨⟨(m.unop ≫ x.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U₀))) =
                    ⟨⟨m.unop ≫ (x.down.as ≫ i₁) ≫ h₀⟩⟩
                  rw [Category.assoc])) ≫
                (a₀.naturality m.toLoc).hom.toNatTrans.app ⟨⟨(x.down.as ≫ i₁) ≫ h₀⟩⟩ ≫
                (Y.toSchPseudofunctor.map m.toLoc).toFunctor.map
                  ((a₀.app ⟨b⟩).toFunctor.map (eqToHom (by
                    change (⟨⟨(x.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
                      ⟨⟨(x.down.as ≫ f') ≫ i₂⟩⟩
                    rw [Category.assoc, Category.assoc, ← hpb.w]))) := by
            have := congrArg (· ≫ (Y.toSchPseudofunctor.map m.toLoc).toFunctor.map
              ((a₀.app ⟨b⟩).toFunctor.map (eqToHom (by
                change (⟨⟨(x.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
                  ⟨⟨(x.down.as ≫ f') ≫ i₂⟩⟩
                rw [Category.assoc, Category.assoc, ← hpb.w])))) hcnat'
            exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
              (this.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
          erw [← Category.assoc ((pL.naturality m.toLoc).hom.toNatTrans.app _),
            ← Category.assoc ((pL.app ⟨b'⟩).toFunctor.map ((q₀.naturality m.toLoc).hom.toNatTrans.app _)),
            hcnat'']
          dsimp at hnat_a
          erw [← hnat_a, ht_inv]
          have hmid_cancel :
              ((comm₀.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ i₁⟩⟩ ≫
                (a₀.app ⟨b'⟩).toFunctor.map (eqToHom (by
                  change (⟨⟨(m.unop ≫ x.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U₀))) =
                    ⟨⟨m.unop ≫ (x.down.as ≫ i₁) ≫ h₀⟩⟩
                  rw [Category.assoc])) ≫
                (a₀.app ⟨b'⟩).toFunctor.map (eqToHom (by
                  change (⟨⟨m.unop ≫ (x.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U₀))) =
                    ⟨⟨m.unop ≫ (x.down.as ≫ f') ≫ i₂⟩⟩
                  rw [Category.assoc, Category.assoc, ← hpb.w])) ≫
                (a₀.naturality m.toLoc).hom.toNatTrans.app ⟨⟨(x.down.as ≫ f') ≫ i₂⟩⟩) ≫
              ((a₀.naturality m.toLoc).inv.toNatTrans.app ⟨⟨(x.down.as ≫ f') ≫ i₂⟩⟩ ≫
                (a₀.app ⟨b'⟩).toFunctor.map (eqToHom (by
                  change (⟨⟨m.unop ≫ (x.down.as ≫ f') ≫ i₂⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U₀))) =
                    ⟨⟨(m.unop ≫ x.down.as ≫ f') ≫ i₂⟩⟩
                  congr 2))) =
              (comm₀.hom.as.app ⟨b'⟩).toNatTrans.app ⟨⟨m.unop ≫ x.down.as ≫ i₁⟩⟩ ≫
                (a₀.app ⟨b'⟩).toFunctor.map (eqToHom (by
                  change (⟨⟨(m.unop ≫ x.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U₀))) =
                    ⟨⟨m.unop ≫ (x.down.as ≫ i₁) ≫ h₀⟩⟩
                  rw [Category.assoc])) ≫
                (a₀.app ⟨b'⟩).toFunctor.map (eqToHom (by
                  change (⟨⟨m.unop ≫ (x.down.as ≫ i₁) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U₀))) =
                    ⟨⟨m.unop ≫ (x.down.as ≫ f') ≫ i₂⟩⟩
                  rw [Category.assoc, Category.assoc, ← hpb.w])) ≫
                (a₀.app ⟨b'⟩).toFunctor.map (eqToHom (by
                  change (⟨⟨m.unop ≫ (x.down.as ≫ f') ≫ i₂⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U₀))) =
                    ⟨⟨(m.unop ≫ x.down.as ≫ f') ≫ i₂⟩⟩
                  congr 2)) :=
            (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                  ((Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ _) (Cat.Hom.hom_inv_id_toNatTrans_app (a₀.naturality m.toLoc) _)).trans
                      (Category.id_comp _))))))))
          erw [hmid_cancel, ← Category.assoc ((pL.app ⟨b'⟩).toFunctor.map ((q₀.app ⟨b'⟩).toFunctor.map _)),
            hnat_c]
          refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
          change (a₀.app ⟨b'⟩).toFunctor.map _ ≫ (a₀.app ⟨b'⟩).toFunctor.map _ ≫
              (a₀.app ⟨b'⟩).toFunctor.map _ ≫ (a₀.app ⟨b'⟩).toFunctor.map _ =
            (a₀.app ⟨b'⟩).toFunctor.map _ ≫ (a₀.app ⟨b'⟩).toFunctor.map _
          repeat erw [← CategoryTheory.Functor.map_comp]
          exact congrArg (a₀.app ⟨b'⟩).toFunctor.map (subDisc _ _))
        (fun {x y} k => by
          obtain rfl := eqOfDiscHom k
          rw [subDisc k (𝟙 x), CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          exact (Category.id_comp _).trans (Category.comp_id _).symm) }
  have hRX_toBase : RX.toBase = yoneda.map f' := by ext b x; rfl
  obtain ⟨ψ, eY, hfac⟩ :=
    spaceRep_fibFactor pL Y' t RX X' (Iso.refl _) f' (by simp [hRX_toBase])
  have hcl := hClosed Y' t
  change IsClosedMap (Classical.choose (points_map_continuous
    (X := twoFibreProductStack pL t) (Y := schemeStack Y')
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL t)) :
      StackPoints (twoFibreProductStack pL t) → StackPoints (schemeStack Y')) at hcl
  rw [hfac] at hcl
  have hcomp : (f' : X' → Y') = eY.symm ∘ (eY ∘ f' ∘ ψ.symm) ∘ ψ := by ext x; simp
  change IsClosedMap (f' : X' → Y')
  rw [hcomp]
  exact eY.symm.isClosedMap.comp (hcl.comp ψ.isClosedMap)

/-- Step 3b: 2-Cartesian square on an open restriction `O_i ⊆ U₀`. -/
private lemma spaceRep_open_isTwoCartesian {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space) (Oi : U₀.Opens) :
    let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
    let q₀ : StackInGroupoids.Hom (schemeStack U'₀) X :=
      (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
        (schemeStack U'₀).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
      R₀.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
    HodgeAtoms.Stack.IsTwoCartesian
      ((HodgeAtoms.schemeStackMap (h₀ ⁻¹ᵁ Oi).ι).vcomp q₀)
      (HodgeAtoms.schemeStackMap (h₀ ∣_ Oi))
      pL
      ((HodgeAtoms.schemeStackMap Oi.ι).vcomp a₀) := by
  intro h₀ q₀
  have hh₀_yoneda : e₀.hom ≫ R₀.toBase = yoneda.map h₀ := (yoneda.map_preimage _).symm
  have hcomm₀_app : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U'₀),
      ((R₀.equiv b).obj ⟨⟨e₀.hom.app b x⟩⟩).snd = ⟨⟨x ≫ h₀⟩⟩ := fun b x =>
    pt_injective (congrArg (fun φ : yoneda.obj U'₀ ⟶ yoneda.obj U₀ => φ.app b x) hh₀_yoneda)
  let comm₀ := spaceRep_commIso pL a₀ R₀ e₀
  let O'i := h₀ ⁻¹ᵁ Oi
  let hi := h₀ ∣_ Oi
  let ai : StackInGroupoids.Hom (schemeStack Oi.toScheme) Y :=
    (HodgeAtoms.schemeStackMap Oi.ι).vcomp a₀
  let qi : StackInGroupoids.Hom (schemeStack O'i.toScheme) X :=
    (HodgeAtoms.schemeStackMap O'i.ι).vcomp q₀
  have hpb_i : IsPullback O'i.ι hi h₀ Oi.ι := (isPullback_morphismRestrict h₀ Oi).flip
  let comm_i :
      (show (schemeStack O'i.toScheme).toSchPseudofunctor ⟶ X.toSchPseudofunctor from qi) ≫
        (show X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from pL) ≅
      (HodgeAtoms.schemeStackMap hi :
        (schemeStack O'i.toScheme).toSchPseudofunctor ⟶ (schemeStack Oi.toScheme).toSchPseudofunctor) ≫
        (show (schemeStack Oi.toScheme).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from ai) := by
    refine Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x =>
          (((strongTrans_isoApp comm₀ b)).app ⟨⟨x.down.as ≫ O'i.ι⟩⟩) ≪≫
            (a₀.app b).toFunctor.mapIso (eqToIso (by
              change (⟨⟨(x.down.as ≫ O'i.ι) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.as.unop ⟶ U₀))) =
                ⟨⟨(x.down.as ≫ hi) ≫ Oi.ι⟩⟩
              rw [Category.assoc, Category.assoc, hpb_i.w])))
        (fun {x y} k => by
          obtain rfl := eqOfDiscHom k
          rw [subDisc k (𝟙 x)]
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]))) ?_
    intro b b' m
    rcases b with ⟨b₀⟩; rcases b' with ⟨b'₀⟩; rcases m with ⟨m₀⟩
    apply Cat.Hom₂.ext
    ext x
    simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
      Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
    have hpb_b' : (⟨⟨((m₀.unop ≫ x.down.as) ≫ O'i.ι) ≫ h₀⟩⟩ :
        ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) = ⟨⟨((m₀.unop ≫ x.down.as) ≫ hi) ≫ Oi.ι⟩⟩ := by
      congr 2; simp only [Category.assoc, hpb_i.w]
    have hhi_assoc : (⟨⟨(m₀.unop ≫ x.down.as) ≫ hi⟩⟩ :
        ULift.{u + 1} (Discrete (b'₀.unop ⟶ Oi.toScheme))) = ⟨⟨m₀.unop ≫ x.down.as ≫ hi⟩⟩ := by
      rw [Category.assoc]
    have hpb_b : (⟨⟨(x.down.as ≫ O'i.ι) ≫ h₀⟩⟩ :
        ULift.{u + 1} (Discrete (b₀.unop ⟶ U₀))) = ⟨⟨(x.down.as ≫ hi) ≫ Oi.ι⟩⟩ := by
      rw [Category.assoc, Category.assoc, hpb_i.w]
    change ((((comm₀.hom.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨(m₀.unop ≫ x.down.as) ≫ O'i.ι⟩⟩ ≫
          (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom hpb_b')) ≫
        𝟙 _ ≫ (ai.app ⟨b'₀⟩).toFunctor.map (eqToHom hhi_assoc) ≫
        𝟙 _ ≫ (ai.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ hi⟩⟩ ≫ 𝟙 _)) =
      ((𝟙 _ ≫ (pL.app ⟨b'₀⟩).toFunctor.map ((qi.naturality m₀.toLoc).hom.toNatTrans.app x) ≫
        𝟙 _ ≫ (pL.naturality m₀.toLoc).hom.toNatTrans.app ((qi.app ⟨b₀⟩).toFunctor.obj x) ≫ 𝟙 _) ≫
        (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
          ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩ ≫
            (a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hpb_b)))
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
    have hqi_nat : (qi.naturality m₀.toLoc).hom.toNatTrans.app x =
        (q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
          change (⟨⟨(m₀.unop ≫ x.down.as) ≫ O'i.ι⟩⟩ : ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) =
            ⟨⟨m₀.unop ≫ x.down.as ≫ O'i.ι⟩⟩
          rw [Category.assoc])) ≫
        (q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩ := by
      have hgen : ∀ (g : (schemeStack U'₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor),
          (((HodgeAtoms.schemeStackMap O'i.ι : (schemeStack O'i.toScheme).toSchPseudofunctor ⟶
              (schemeStack U'₀).toSchPseudofunctor) ≫ g).naturality m₀.toLoc).hom.toNatTrans.app x =
          (g.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
            change (⟨⟨(m₀.unop ≫ x.down.as) ≫ O'i.ι⟩⟩ : ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) =
              ⟨⟨m₀.unop ≫ x.down.as ≫ O'i.ι⟩⟩
            rw [Category.assoc])) ≫
          (g.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩ := fun g => by
        rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
        simp only [Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
        change 𝟙 _ ≫ (g.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
              change (⟨⟨(m₀.unop ≫ x.down.as) ≫ O'i.ι⟩⟩ : ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) =
                ⟨⟨m₀.unop ≫ x.down.as ≫ O'i.ι⟩⟩
              rw [Category.assoc])) ≫
            𝟙 _ ≫ (g.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩ ≫ 𝟙 _ = _
        simp only [Category.id_comp, Category.comp_id]
        rfl
      exact hgen q₀
    have hai_nat : (ai.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ hi⟩⟩ =
        (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
          change (⟨⟨(m₀.unop ≫ x.down.as ≫ hi) ≫ Oi.ι⟩⟩ : ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
            ⟨⟨m₀.unop ≫ (x.down.as ≫ hi) ≫ Oi.ι⟩⟩
          rw [Category.assoc])) ≫
        (a₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(x.down.as ≫ hi) ≫ Oi.ι⟩⟩ := by
      have hgen : ∀ (g : (schemeStack U₀).toSchPseudofunctor ⟶ Y.toSchPseudofunctor),
          (((HodgeAtoms.schemeStackMap Oi.ι : (schemeStack Oi.toScheme).toSchPseudofunctor ⟶
              (schemeStack U₀).toSchPseudofunctor) ≫ g).naturality m₀.toLoc).hom.toNatTrans.app
              (⟨⟨x.down.as ≫ hi⟩⟩ : ULift.{u + 1} (Discrete (b₀.unop ⟶ Oi.toScheme))) =
          (g.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
            change (⟨⟨(m₀.unop ≫ x.down.as ≫ hi) ≫ Oi.ι⟩⟩ : ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
              ⟨⟨m₀.unop ≫ (x.down.as ≫ hi) ≫ Oi.ι⟩⟩
            rw [Category.assoc])) ≫
          (g.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(x.down.as ≫ hi) ≫ Oi.ι⟩⟩ := fun g => by
        rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
        simp only [Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
        change 𝟙 _ ≫ (g.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
              change (⟨⟨(m₀.unop ≫ x.down.as ≫ hi) ≫ Oi.ι⟩⟩ : ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
                ⟨⟨m₀.unop ≫ (x.down.as ≫ hi) ≫ Oi.ι⟩⟩
              rw [Category.assoc])) ≫
            𝟙 _ ≫ (g.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(x.down.as ≫ hi) ≫ Oi.ι⟩⟩ ≫ 𝟙 _ = _
        simp only [Category.id_comp, Category.comp_id]
        rfl
      exact hgen a₀
    rw [hqi_nat, hai_nat]
    have hmap_qi : (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
          change (⟨⟨(m₀.unop ≫ x.down.as) ≫ O'i.ι⟩⟩ : ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) =
            ⟨⟨m₀.unop ≫ x.down.as ≫ O'i.ι⟩⟩
          rw [Category.assoc])) ≫
        (q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩) =
      (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
          change (⟨⟨(m₀.unop ≫ x.down.as) ≫ O'i.ι⟩⟩ : ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) =
            ⟨⟨m₀.unop ≫ x.down.as ≫ O'i.ι⟩⟩
          rw [Category.assoc]))) ≫
      (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩) :=
      CategoryTheory.Functor.map_comp _ _ _
    have hmap_Y : (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩ ≫
          (a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hpb_b)) =
      (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩) ≫
      (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hpb_b)) :=
      CategoryTheory.Functor.map_comp _ _ _
    erw [Category.comp_id, hmap_qi, hmap_Y]
    have hcnat := spaceRep_commIso_naturality_app pL a₀ R₀ e₀ m₀ (x.down.as ≫ O'i.ι)
    have hnat_c := ((strongTrans_isoApp comm₀ ⟨b'₀⟩)).hom.naturality
      (eqToHom (by
        change (⟨⟨(m₀.unop ≫ x.down.as) ≫ O'i.ι⟩⟩ : ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) =
          ⟨⟨m₀.unop ≫ x.down.as ≫ O'i.ι⟩⟩
        rw [Category.assoc]))
    have hnat_a := (Cat.Hom.toNatIso (a₀.naturality m₀.toLoc)).hom.naturality
      (eqToHom (by
        change (⟨⟨(x.down.as ≫ O'i.ι) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b₀.unop ⟶ U₀))) =
          ⟨⟨(x.down.as ≫ hi) ≫ Oi.ι⟩⟩
        rw [Category.assoc, Category.assoc, hpb_i.w]))
    have hcnat' : (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩) ≫
          (pL.naturality m₀.toLoc).hom.toNatTrans.app ((q₀.app ⟨b₀⟩).toFunctor.obj ⟨⟨x.down.as ≫ O'i.ι⟩⟩) ≫
          (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
            ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩) ≫
          (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hpb_b)) =
        (comm₀.hom.as.app ⟨b'₀⟩).toNatTrans.app ⟨⟨m₀.unop ≫ x.down.as ≫ O'i.ι⟩⟩ ≫
          (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
            change (⟨⟨(m₀.unop ≫ x.down.as ≫ O'i.ι) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
              ⟨⟨m₀.unop ≫ (x.down.as ≫ O'i.ι) ≫ h₀⟩⟩
            rw [Category.assoc])) ≫
          (a₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨(x.down.as ≫ O'i.ι) ≫ h₀⟩⟩ ≫
          (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hpb_b)) := by
      have := congrArg (· ≫ (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hpb_b))) hcnat
      exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
        (this.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
    have hR_assoc : ((pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
            change (⟨⟨(m₀.unop ≫ x.down.as) ≫ O'i.ι⟩⟩ : ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) =
              ⟨⟨m₀.unop ≫ x.down.as ≫ O'i.ι⟩⟩
            rw [Category.assoc]))) ≫
          (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩)) ≫
        (pL.naturality m₀.toLoc).hom.toNatTrans.app ((qi.app ⟨b₀⟩).toFunctor.obj x) ≫
        (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩) ≫
        (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hpb_b)) =
      (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
            change (⟨⟨(m₀.unop ≫ x.down.as) ≫ O'i.ι⟩⟩ : ULift.{u + 1} (Discrete (b'₀.unop ⟶ U'₀))) =
              ⟨⟨m₀.unop ≫ x.down.as ≫ O'i.ι⟩⟩
            rw [Category.assoc]))) ≫
        (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩) ≫
        (pL.naturality m₀.toLoc).hom.toNatTrans.app ((qi.app ⟨b₀⟩).toFunctor.obj x) ≫
        (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((comm₀.hom.as.app ⟨b₀⟩).toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩) ≫
        (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom hpb_b)) :=
      Category.assoc _ _ _
    erw [hR_assoc, hcnat']
    erw [← Category.assoc ((pL.app ⟨b'₀⟩).toFunctor.map ((q₀.app ⟨b'₀⟩).toFunctor.map _)), hnat_c]
    dsimp at hnat_a
    erw [← hnat_a]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ _) ?_).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
    change (a₀.app ⟨b'₀⟩).toFunctor.map _ ≫ ((a₀.app ⟨b'₀⟩).toFunctor.map _ ≫
        (a₀.app ⟨b'₀⟩).toFunctor.map _) =
      (a₀.app ⟨b'₀⟩).toFunctor.map _ ≫ ((a₀.app ⟨b'₀⟩).toFunctor.map _ ≫
        (a₀.app ⟨b'₀⟩).toFunctor.map _)
    repeat erw [← CategoryTheory.Functor.map_comp]
    exact congrArg (a₀.app ⟨b'₀⟩).toFunctor.map (subDisc _ _)
  refine ⟨{
    isGroupoidValued_source := X.isGroupoid
    isGroupoidValued_target := Y.isGroupoid
    isGroupoidValued_base := (schemeStack Oi.toScheme).isGroupoid
    apex := (schemeStack O'i.toScheme).toSchPseudofunctor
    fst := qi
    snd := HodgeAtoms.schemeStackMap hi
    comm := comm_i
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  have hcomm_i_app : ∀ x : b.unop ⟶ O'i.toScheme,
      (comm_i.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩ =
        (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x ≫ O'i.ι⟩⟩ ≫
          (a₀.app ⟨b⟩).toFunctor.map (eqToHom (by
            change (⟨⟨(x ≫ O'i.ι) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
              ⟨⟨(x ≫ hi) ≫ Oi.ι⟩⟩
            rw [Category.assoc, Category.assoc, hpb_i.w])) := fun _ => rfl
  have hcomm_i_iso : ∀ z : ULift.{u + 1} (Discrete (b.unop ⟶ O'i.toScheme)),
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm_i ⟨b⟩)).app z).hom =
        (comm_i.hom.as.app ⟨b⟩).toNatTrans.app z := fun z => by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm_i ⟨b⟩)).hom.app z = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  refine
    { faithful := ⟨fun _ => subDisc _ _⟩
      full := ⟨fun {x y} k => by
        have h2 : x.down.as ≫ hi = y.down.as ≫ hi :=
          congrArg (fun z => z.down.as) (eqOfDiscHom k.snd)
        have hx_h₀ : (x.down.as ≫ O'i.ι) ≫ h₀ = (y.down.as ≫ O'i.ι) ≫ h₀ := by
          rw [Category.assoc, hpb_i.w, ← Category.assoc, h2, Category.assoc, ← hpb_i.w, Category.assoc]
        have hkw := k.w
        have hα : (pL.app ⟨b⟩).toFunctor.map k.fst ≫
              (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨y.down.as ≫ O'i.ι⟩⟩ =
            (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩ ≫
              (a₀.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) hx_h₀)) := by
          erw [hcomm_i_iso x, hcomm_i_iso y] at hkw
          erw [hcomm_i_app x.down.as, hcomm_i_app y.down.as] at hkw
          apply (cancel_mono ((a₀.app ⟨b⟩).toFunctor.map (eqToHom (by
            change (⟨⟨(y.down.as ≫ O'i.ι) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))) =
              ⟨⟨(y.down.as ≫ hi) ≫ Oi.ι⟩⟩
            rw [Category.assoc, Category.assoc, hpb_i.w])))).mp
          refine (Category.assoc _ _ _).trans (hkw.trans ?_)
          refine (Category.assoc _ _ _).trans
            ((congrArg ((comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as ≫ O'i.ι⟩⟩ ≫ ·) ?_).trans
              (Category.assoc _ _ _).symm)
          refine (CategoryTheory.Functor.map_comp (a₀.app ⟨b⟩).toFunctor _ _).symm.trans ?_
          exact (congrArg (a₀.app ⟨b⟩).toFunctor.map (subDisc _ _)).trans
            (CategoryTheory.Functor.map_comp (a₀.app ⟨b⟩).toFunctor _ _)
        have h1 : x.down.as ≫ O'i.ι = y.down.as ≫ O'i.ι :=
          spaceRep_commIso_eq pL a₀ R₀ e₀ k.fst hx_h₀ hα
        have hxy : x = y := by
          rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
          have : x = y := hpb_i.hom_ext h1 h2
          subst this; rfl
        subst hxy
        have hkfst : k.fst = 𝟙 _ := spaceRep_commIso_aut pL a₀ R₀ e₀ k.fst (by
          erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] at hα
          exact hα)
        refine ⟨𝟙 x, CategoricalPullback.hom_ext ?_ (subDisc _ _)⟩
        change (qi.app ⟨b⟩).toFunctor.map (𝟙 x) = k.fst
        exact (CategoryTheory.Functor.map_id (qi.app ⟨b⟩).toFunctor x).trans hkfst.symm⟩
      essSurj := ⟨fun c => by
        rcases c with ⟨z, ⟨⟨y⟩⟩, e⟩
        have _ : (R₀.equiv b).IsEquivalence := R₀.isEquivalence b
        let c₀ : CategoricalPullback (pL.app ⟨b⟩).toFunctor (a₀.app ⟨b⟩).toFunctor :=
          CategoricalPullback.mk z ⟨⟨y ≫ Oi.ι⟩⟩ e
        let r := (R₀.equiv b).asEquivalence.inverse.obj c₀
        let u : b.unop ⟶ U'₀ := e₀.inv.app b r.down.as
        have hu_h₀ : u ≫ h₀ = y ≫ Oi.ι := by
          have h1 : u ≫ h₀ = (e₀.hom ≫ R₀.toBase).app b u := by rw [hh₀_yoneda]; rfl
          have h2 : e₀.hom.app b u = r.down.as :=
            congrArg (fun φ : R₀.space ⟶ R₀.space => φ.app b r.down.as) e₀.inv_hom_id
          have h3 : R₀.toBase.app b r.down.as = y ≫ Oi.ι :=
            hom_eq (yoneda.obj U₀) ((R₀.equiv b).asEquivalence.counitIso.app c₀).hom.snd
          rw [h1]; change R₀.toBase.app b (e₀.hom.app b u) = _; rw [h2, h3]
        let x : b.unop ⟶ O'i.toScheme := hpb_i.lift u y hu_h₀
        have hxi : x ≫ O'i.ι = u := hpb_i.lift_fst u y hu_h₀
        have hxh : x ≫ hi = y := hpb_i.lift_snd u y hu_h₀
        have h2 : e₀.hom.app b (x ≫ O'i.ι) = r.down.as := by
          rw [hxi]; exact congrArg (fun φ : R₀.space ⟶ R₀.space => φ.app b r.down.as) e₀.inv_hom_id
        let ε := (R₀.equiv b).asEquivalence.counitIso.app c₀
        let α : (qi.app ⟨b⟩).toFunctor.obj ⟨⟨x⟩⟩ ≅ z :=
          eqToIso (congrArg (fun m => ((R₀.equiv b).obj ⟨⟨m⟩⟩).fst) h2) ≪≫
            (CategoricalPullback.π₁ _ _).mapIso ε
        refine ⟨⟨⟨x⟩⟩, ⟨CategoricalPullback.mkIso α
          (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hxh)) ?_⟩⟩
        have hεw := ε.hom.w
        have hL : (pL.app ⟨b⟩).toFunctor.map α.hom ≫ e.hom =
            ((R₀.equiv b).obj ⟨⟨e₀.hom.app b (x ≫ O'i.ι)⟩⟩).iso.hom ≫
              (a₀.app ⟨b⟩).toFunctor.map (eqToHom (by rw [hcomm₀_app b (x ≫ O'i.ι), hxi, hu_h₀]; rfl)) := by
          dsimp only [α, Iso.trans_hom, Functor.mapIso_hom]
          erw [CategoryTheory.Functor.map_comp, Category.assoc, hεw]
          have hsubst : ∀ {s₁ s₂ : R₀.space.obj b} (hs : s₁ = s₂),
              (pL.app ⟨b⟩).toFunctor.map
                  (eqToHom (congrArg (fun m => ((R₀.equiv b).obj ⟨⟨m⟩⟩).fst) hs)) ≫
                ((R₀.equiv b).obj ⟨⟨s₂⟩⟩).iso.hom =
              ((R₀.equiv b).obj ⟨⟨s₁⟩⟩).iso.hom ≫
                (a₀.app ⟨b⟩).toFunctor.map
                  (eqToHom (congrArg (fun m => ((R₀.equiv b).obj ⟨⟨m⟩⟩).snd) hs)) := by
            rintro s₁ _ rfl; simp
          erw [← Category.assoc, hsubst h2, Category.assoc, ← CategoryTheory.Functor.map_comp]
          congr 2; exact subDisc _ _
        erw [hcomm_i_iso ⟨⟨x⟩⟩]
        refine hL.trans ?_
        rw [hcomm_i_app x, spaceRep_commIso_hom_app pL a₀ R₀ e₀ b (x ≫ O'i.ι)]
        refine (congrArg (((R₀.equiv b).obj ⟨⟨e₀.hom.app b (x ≫ O'i.ι)⟩⟩).iso.hom ≫ ·) ?_).trans
          ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm)
        have hmap3 : ∀ {u₁ u₂ u₃ u₄ : ULift.{u + 1} (Discrete (b.unop ⟶ U₀))}
            (f₁ : u₁ ⟶ u₂) (f₂ : u₂ ⟶ u₃) (f₃ : u₃ ⟶ u₄),
            (a₀.app ⟨b⟩).toFunctor.map (f₁ ≫ f₂ ≫ f₃) =
              (a₀.app ⟨b⟩).toFunctor.map f₁ ≫ (a₀.app ⟨b⟩).toFunctor.map f₂ ≫
                (a₀.app ⟨b⟩).toFunctor.map f₃ := fun f₁ f₂ f₃ =>
          (CategoryTheory.Functor.map_comp (a₀.app ⟨b⟩).toFunctor _ _).trans
            (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp (a₀.app ⟨b⟩).toFunctor _ _))
        exact (congrArg (a₀.app ⟨b⟩).toFunctor.map (subDisc _ _)).trans (hmap3 _ _ _)⟩ }

/-- Whole-chart case of `spaceRep_open_isTwoCartesian`: a scheme representation
`e₀` of a `SpaceRep` gives a 2-Cartesian square on the whole chart. -/
theorem spaceRep_isTwoCartesian {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space) :
    let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
    let q₀ : StackInGroupoids.Hom (schemeStack U'₀) X :=
      (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
        (schemeStack U'₀).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
      R₀.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
    HodgeAtoms.Stack.IsTwoCartesian q₀ (HodgeAtoms.schemeStackMap h₀) pL a₀ := by
  intro h₀ q₀
  have hh₀_yoneda : e₀.hom ≫ R₀.toBase = yoneda.map h₀ := (yoneda.map_preimage _).symm
  let comm₀ := spaceRep_commIso pL a₀ R₀ e₀
  refine ⟨{
    isGroupoidValued_source := X.isGroupoid
    isGroupoidValued_target := Y.isGroupoid
    isGroupoidValued_base := (schemeStack U₀).isGroupoid
    apex := (schemeStack U'₀).toSchPseudofunctor
    fst := q₀
    snd := HodgeAtoms.schemeStackMap h₀
    comm := comm₀
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  have hcomm₀_app : ∀ x : b.unop ⟶ U'₀,
      ((R₀.equiv b).obj ⟨⟨e₀.hom.app b x⟩⟩).snd = ⟨⟨x ≫ h₀⟩⟩ := fun x =>
    pt_injective (congrArg (fun φ : yoneda.obj U'₀ ⟶ yoneda.obj U₀ => φ.app b x) hh₀_yoneda)
  have hcomm_iso : ∀ z : ULift.{u + 1} (Discrete (b.unop ⟶ U'₀)),
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm₀ ⟨b⟩)).app z).hom =
        (comm₀.hom.as.app ⟨b⟩).toNatTrans.app z := fun z => by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm₀ ⟨b⟩)).hom.app z = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  refine
    { faithful := ⟨fun _ => subDisc _ _⟩
      full := ⟨fun {x y} k => by
        have hx_h₀ : x.down.as ≫ h₀ = y.down.as ≫ h₀ :=
          congrArg (fun z => z.down.as) (eqOfDiscHom k.snd)
        have hkw := k.w
        have hα : (pL.app ⟨b⟩).toFunctor.map k.fst ≫
              (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨y.down.as⟩⟩ =
            (comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as⟩⟩ ≫
              (a₀.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) hx_h₀)) := by
          erw [hcomm_iso x, hcomm_iso y] at hkw
          refine hkw.trans (congrArg ((comm₀.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x.down.as⟩⟩ ≫ ·) ?_)
          exact congrArg (a₀.app ⟨b⟩).toFunctor.map (subDisc _ _)
        have h1 : x.down.as = y.down.as :=
          spaceRep_commIso_eq pL a₀ R₀ e₀ k.fst hx_h₀ hα
        have hxy : x = y := by
          rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
          have : x = y := h1
          subst this; rfl
        subst hxy
        have hkfst : k.fst = 𝟙 _ := spaceRep_commIso_aut pL a₀ R₀ e₀ k.fst (by
          erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] at hα
          exact hα)
        refine ⟨𝟙 x, CategoricalPullback.hom_ext ?_ (subDisc _ _)⟩
        change (q₀.app ⟨b⟩).toFunctor.map (𝟙 x) = k.fst
        exact (CategoryTheory.Functor.map_id (q₀.app ⟨b⟩).toFunctor x).trans hkfst.symm⟩
      essSurj := ⟨fun c => by
        rcases c with ⟨z, ⟨⟨y⟩⟩, e⟩
        have _ : (R₀.equiv b).IsEquivalence := R₀.isEquivalence b
        let c₀ : CategoricalPullback (pL.app ⟨b⟩).toFunctor (a₀.app ⟨b⟩).toFunctor :=
          CategoricalPullback.mk z ⟨⟨y⟩⟩ e
        let r := (R₀.equiv b).asEquivalence.inverse.obj c₀
        let u : b.unop ⟶ U'₀ := e₀.inv.app b r.down.as
        have hu_h₀ : u ≫ h₀ = y := by
          have h1 : u ≫ h₀ = (e₀.hom ≫ R₀.toBase).app b u := by rw [hh₀_yoneda]; rfl
          have h2 : e₀.hom.app b u = r.down.as :=
            congrArg (fun φ : R₀.space ⟶ R₀.space => φ.app b r.down.as) e₀.inv_hom_id
          have h3 : R₀.toBase.app b r.down.as = y :=
            hom_eq (yoneda.obj U₀) ((R₀.equiv b).asEquivalence.counitIso.app c₀).hom.snd
          rw [h1]; change R₀.toBase.app b (e₀.hom.app b u) = _; rw [h2, h3]
        have h2 : e₀.hom.app b u = r.down.as :=
          congrArg (fun φ : R₀.space ⟶ R₀.space => φ.app b r.down.as) e₀.inv_hom_id
        let ε := (R₀.equiv b).asEquivalence.counitIso.app c₀
        let α : (q₀.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩ ≅ z :=
          eqToIso (congrArg (fun m => ((R₀.equiv b).obj ⟨⟨m⟩⟩).fst) h2) ≪≫
            (CategoricalPullback.π₁ _ _).mapIso ε
        refine ⟨⟨⟨u⟩⟩, ⟨CategoricalPullback.mkIso α
          (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hu_h₀)) ?_⟩⟩
        have hεw := ε.hom.w
        have hL : (pL.app ⟨b⟩).toFunctor.map α.hom ≫ e.hom =
            ((R₀.equiv b).obj ⟨⟨e₀.hom.app b u⟩⟩).iso.hom ≫
              (a₀.app ⟨b⟩).toFunctor.map (eqToHom ((hcomm₀_app u).trans
                (congrArg (fun m => ULift.up (Discrete.mk m)) hu_h₀))) := by
          dsimp only [α, Iso.trans_hom, Functor.mapIso_hom]
          erw [CategoryTheory.Functor.map_comp, Category.assoc, hεw]
          have hsubst : ∀ {s₁ s₂ : R₀.space.obj b} (hs : s₁ = s₂),
              (pL.app ⟨b⟩).toFunctor.map
                  (eqToHom (congrArg (fun m => ((R₀.equiv b).obj ⟨⟨m⟩⟩).fst) hs)) ≫
                ((R₀.equiv b).obj ⟨⟨s₂⟩⟩).iso.hom =
              ((R₀.equiv b).obj ⟨⟨s₁⟩⟩).iso.hom ≫
                (a₀.app ⟨b⟩).toFunctor.map
                  (eqToHom (congrArg (fun m => ((R₀.equiv b).obj ⟨⟨m⟩⟩).snd) hs)) := by
            rintro s₁ _ rfl; simp
          erw [← Category.assoc, hsubst h2, Category.assoc, ← CategoryTheory.Functor.map_comp]
          congr 2; exact subDisc _ _
        erw [hcomm_iso ⟨⟨u⟩⟩]
        refine hL.trans ?_
        rw [spaceRep_commIso_hom_app pL a₀ R₀ e₀ b u]
        refine ((congrArg (((R₀.equiv b).obj ⟨⟨e₀.hom.app b u⟩⟩).iso.hom ≫ ·) ?_).trans
          (Category.assoc _ _ _).symm)
        exact (congrArg (a₀.app ⟨b⟩).toFunctor.map (subDisc _ _)).trans
          (CategoryTheory.Functor.map_comp (a₀.app ⟨b⟩).toFunctor _ _)⟩ }

/-- Step 4: Birationality on a single integral open component `Oi ⊆ U₀`. -/
private lemma spaceRep_open_birational {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space)
    (ha₀_open : @IsOpenMap U₀ (StackPoints Y) _ (StackPoints.instTopologicalSpace Y)
      (StackPoints.ofScheme a₀))
    (hq₀_open : @IsOpenMap U'₀ (StackPoints X) _ (StackPoints.instTopologicalSpace X)
      (StackPoints.ofScheme
        ((HodgeAtoms.Stack.ofPresheafHom e₀.hom :
          (schemeStack U'₀).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
        R₀.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀)))
    (hIrrX : @IrreducibleSpace (StackPoints X) (StackPoints.instTopologicalSpace X))
    (hU'₀_red : IsReduced U'₀)
    {V : Scheme.{u}} (hV_ne : Nonempty V)
    (j : StackInGroupoids.Hom (schemeStack V) Y)
    (hj_open : representableOpenImmersion _ _ j)
    (hj_dense : @DenseRange (StackPoints Y) (StackPoints.instTopologicalSpace Y) _
      (StackPoints.ofScheme j))
    (hj_equiv : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL j).app ⟨b⟩).toFunctor.IsEquivalence)
    (Oi : U₀.Opens) (hOi_int : IsIntegral Oi.toScheme) :
    let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
    let hi := h₀ ∣_ Oi
    IsIntegral (h₀ ⁻¹ᵁ Oi).toScheme ∧
    (∀ [IsIntegral Oi.toScheme] [IsIntegral (h₀ ⁻¹ᵁ Oi).toScheme],
      hi.base (genericPoint (h₀ ⁻¹ᵁ Oi).toScheme) = genericPoint Oi.toScheme) ∧
    (∀ [IsIntegral Oi.toScheme] [IsIntegral (h₀ ⁻¹ᵁ Oi).toScheme],
      IsIso (hi.stalkMap (genericPoint (h₀ ⁻¹ᵁ Oi).toScheme))) := by
  classical
  let _ : TopologicalSpace (StackPoints X) := StackPoints.instTopologicalSpace X
  let _ : TopologicalSpace (StackPoints Y) := StackPoints.instTopologicalSpace Y
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X) :=
    dmFiniteTypeProperStacks.pointsTopology X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y) :=
    dmFiniteTypeProperStacks.pointsTopology Y
  let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
  have hh₀_yoneda : e₀.hom ≫ R₀.toBase = yoneda.map h₀ := (yoneda.map_preimage _).symm
  let q₀ : StackInGroupoids.Hom (schemeStack U'₀) X :=
    (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
      (schemeStack U'₀).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
    R₀.bicategoricalEquivalence.hom ≫
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
  let comm₀ := spaceRep_commIso pL a₀ R₀ e₀
  let O'i := h₀ ⁻¹ᵁ Oi
  let hi := h₀ ∣_ Oi
  let ai : StackInGroupoids.Hom (schemeStack Oi.toScheme) Y :=
    (HodgeAtoms.schemeStackMap Oi.ι).vcomp a₀
  let qi : StackInGroupoids.Hom (schemeStack O'i.toScheme) X :=
    (HodgeAtoms.schemeStackMap O'i.ι).vcomp q₀
  have hpb_i : IsPullback O'i.ι hi h₀ Oi.ι := (isPullback_morphismRestrict h₀ Oi).flip
  obtain ⟨fP, hfP_cont, hfP_field⟩ := stackPoints_map_continuous pL
  have hfP_q : ∀ u' : O'i.toScheme,
      fP (StackPoints.ofScheme qi u') = StackPoints.ofScheme ai (hi.base u') := by
    intro u'
    have h1 := hfP_field ⟨Spec (O'i.toScheme.residueField u'),
      ⟨O'i.toScheme.residueField u', Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (X.toSchPseudofunctor.map (O'i.toScheme.fromSpecResidueField u').op.toLoc).toFunctor.obj
        ((qi.app ⟨op O'i.toScheme⟩).toFunctor.obj ⟨⟨𝟙 O'i.toScheme⟩⟩)⟩
    let Ku' := Spec (O'i.toScheme.residueField u')
    have hKu' : IsSpecOfField Ku' := ⟨O'i.toScheme.residueField u', Field.toIsField _, ⟨Iso.refl _⟩⟩
    let cu' : Ku' ⟶ O'i.toScheme := O'i.toScheme.fromSpecResidueField u'
    let r : Ku' ⟶ Spec (Oi.toScheme.residueField (hi.base u')) := Spec.map (hi.residueFieldMap u')
    have hr : r ≫ Oi.toScheme.fromSpecResidueField (hi.base u') = cu' ≫ hi :=
      hi.SpecMap_residueFieldMap_fromSpecResidueField u'
    refine h1.trans (Quot.sound ⟨Ku', hKu', 𝟙 Ku', r, ⟨?_⟩⟩)
    let YF := Y.toSchPseudofunctor
    have hnat_p : (pL.app ⟨op O'i.toScheme⟩).toFunctor.obj ((qi.app ⟨op O'i.toScheme⟩).toFunctor.obj ⟨⟨𝟙 O'i.toScheme⟩⟩) ≅
        (ai.app ⟨op O'i.toScheme⟩).toFunctor.obj ⟨⟨𝟙 O'i.toScheme ≫ hi⟩⟩ :=
      ((strongTrans_isoApp comm₀ ⟨op O'i.toScheme⟩)).app ⟨⟨𝟙 O'i.toScheme ≫ O'i.ι⟩⟩ ≪≫
        (a₀.app ⟨op O'i.toScheme⟩).toFunctor.mapIso (eqToIso (by
          change (⟨⟨(𝟙 O'i.toScheme ≫ O'i.ι) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (O'i.toScheme ⟶ U₀))) =
            ⟨⟨(𝟙 O'i.toScheme ≫ hi) ≫ Oi.ι⟩⟩
          rw [Category.assoc, Category.assoc, hpb_i.w]))
    have hnat_a : (ai.app ⟨op O'i.toScheme⟩).toFunctor.obj ⟨⟨𝟙 O'i.toScheme ≫ hi⟩⟩ ≅
        (YF.map hi.op.toLoc).toFunctor.obj ((ai.app ⟨op Oi.toScheme⟩).toFunctor.obj ⟨⟨𝟙 Oi.toScheme⟩⟩) := by
      have hcid : ((schemeStack Oi.toScheme).toSchPseudofunctor.map hi.op.toLoc).toFunctor.obj ⟨⟨𝟙 Oi.toScheme⟩⟩ =
          ⟨⟨𝟙 O'i.toScheme ≫ hi⟩⟩ := by
        change ULift.up (Discrete.mk (hi ≫ 𝟙 Oi.toScheme)) = ULift.up (Discrete.mk (𝟙 O'i.toScheme ≫ hi))
        rw [Category.comp_id, Category.id_comp]
      exact eqToIso (congrArg (ai.app ⟨op O'i.toScheme⟩).toFunctor.obj hcid.symm) ≪≫
        (Cat.Hom.toNatIso (ai.naturality hi.op.toLoc)).app _
    exact (Cat.Hom.toNatIso (YF.mapId ⟨op Ku'⟩)).app _ ≪≫
      (Cat.Hom.toNatIso (pL.naturality cu'.op.toLoc)).app _ ≪≫
      (YF.map cu'.op.toLoc).toFunctor.mapIso (hnat_p ≪≫ hnat_a) ≪≫
      ((Cat.Hom.toNatIso (YF.mapComp hi.op.toLoc cu'.op.toLoc)).app _).symm ≪≫
      eqToIso (congrArg (fun m : Ku' ⟶ Oi.toScheme =>
        (YF.map m.op.toLoc).toFunctor.obj ((ai.app ⟨op Oi.toScheme⟩).toFunctor.obj ⟨⟨𝟙 Oi.toScheme⟩⟩)) hr.symm) ≪≫
      (Cat.Hom.toNatIso (YF.mapComp (Oi.toScheme.fromSpecResidueField (hi.base u')).op.toLoc r.op.toLoc)).app _
  have hj_range_open : IsOpen (Set.range (StackPoints.ofScheme j)) := by
    rw [isOpen_iSup_iff]
    intro T; rw [isOpen_iSup_iff]; intro t
    change IsOpen (StackPoints.ofScheme t ⁻¹' Set.range (StackPoints.ofScheme j))
    obtain ⟨RV, W_T, eV_raw, hw_open⟩ := hj_open.2.2 T t
    let eV : yoneda.obj W_T ≅ RV.space := eV_raw.symm
    let w : W_T ⟶ T := yoneda.preimage (eV.hom ≫ RV.toBase)
    have hEq : StackPoints.ofScheme t ⁻¹' Set.range (StackPoints.ofScheme j) = Set.range w := by
      ext s; constructor
      · rintro ⟨v, hv⟩
        obtain ⟨L, hL, iV, iT, _, hiT, ⟨α⟩⟩ := pointedEtaleChartRefinementCommonFieldPoint j t v s hv
        have _ : (RV.equiv (op L)).IsEquivalence := RV.isEquivalence (op L)
        let c : CategoricalPullback (j.app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
          CategoricalPullback.mk ⟨⟨iV⟩⟩ ⟨⟨iT⟩⟩ α
        let z := (RV.equiv (op L)).asEquivalence.inverse.obj c
        let g : L ⟶ W_T := eV.inv.app (op L) z.down.as
        have hgw : g ≫ w = iT := by
          have hw_yon : eV.hom ≫ RV.toBase = yoneda.map w := (yoneda.map_preimage _).symm
          have h1 : g ≫ w = (eV.hom ≫ RV.toBase).app (op L) g := by rw [hw_yon]; rfl
          have h2 : eV.hom.app (op L) g = z.down.as :=
            congrArg (fun φ : RV.space ⟶ RV.space => φ.app (op L) z.down.as) eV.inv_hom_id
          have h3 : RV.toBase.app (op L) z.down.as = iT :=
            hom_eq (yoneda.obj T) ((RV.equiv (op L)).asEquivalence.counitIso.app c).hom.snd
          rw [h1]; change RV.toBase.app (op L) (eV.hom.app (op L) g) = _; rw [h2, h3]
        obtain ⟨l₀⟩ := specField_nonempty hL
        exact ⟨g.base l₀, by
          have := congrArg (fun φ : L ⟶ T => φ.base l₀) hgw
          dsimp at this; rw [this, hiT l₀]⟩
      · rintro ⟨w₀, rfl⟩
        let Kw := Spec (W_T.residueField w₀)
        have hKw : IsSpecOfField Kw := ⟨W_T.residueField w₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
        let cw : Kw ⟶ W_T := W_T.fromSpecResidueField w₀
        let c := (RV.equiv (op Kw)).obj ⟨⟨eV.hom.app (op Kw) cw⟩⟩
        let v_hom : Kw ⟶ V := c.fst.down.as
        have hc_snd : c.snd = ⟨⟨cw ≫ w⟩⟩ := by
          apply pt_injective
          have h1 : pt (yoneda.obj T) c.snd = (eV.hom ≫ RV.toBase).app (op Kw) cw := rfl
          rw [h1, (yoneda.map_preimage (eV.hom ≫ RV.toBase)).symm]; rfl
        have hOfField : ∀ {S : Scheme.{u}} (sMap : StackInGroupoids.Hom (schemeStack S) Y)
            (g : Kw ⟶ S) (k₀ : Kw),
            StackPoints.ofScheme sMap (g.base k₀) =
              Quot.mk _ ⟨Kw, hKw, (sMap.app ⟨op Kw⟩).toFunctor.obj ⟨⟨g⟩⟩⟩ := by
          intro S sMap g k₀
          let Kl := Spec (Kw.residueField k₀)
          let cl : Kl ⟶ Kw := Kw.fromSpecResidueField k₀
          let r : Kl ⟶ Spec (S.residueField (g.base k₀)) := Spec.map (g.residueFieldMap k₀)
          have hr : r ≫ S.fromSpecResidueField (g.base k₀) = cl ≫ g :=
            g.SpecMap_residueFieldMap_fromSpecResidueField k₀
          refine Quot.sound ⟨Kl, ⟨Kw.residueField k₀, Field.toIsField _, ⟨Iso.refl _⟩⟩, r, cl, ⟨?_⟩⟩
          let YF := Y.toSchPseudofunctor
          have hnat : (sMap.app ⟨op Kw⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅
              (YF.map g.op.toLoc).toFunctor.obj ((sMap.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) := by
            have hcid : ((schemeStack S).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj ⟨⟨𝟙 S⟩⟩ =
                ⟨⟨g⟩⟩ := by
              change ULift.up (Discrete.mk (g ≫ 𝟙 S)) = ULift.up (Discrete.mk g); rw [Category.comp_id]
            exact eqToIso (congrArg (sMap.app ⟨op Kw⟩).toFunctor.obj hcid.symm) ≪≫
              (Cat.Hom.toNatIso (sMap.naturality g.op.toLoc)).app _
          exact ((Cat.Hom.toNatIso (YF.mapComp (S.fromSpecResidueField (g.base k₀)).op.toLoc r.op.toLoc)).app _).symm ≪≫
            eqToIso (congrArg (fun m : Kl ⟶ S =>
              (YF.map m.op.toLoc).toFunctor.obj ((sMap.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)) hr) ≪≫
            (Cat.Hom.toNatIso (YF.mapComp g.op.toLoc cl.op.toLoc)).app _ ≪≫
            (YF.map cl.op.toLoc).toFunctor.mapIso hnat.symm
        obtain ⟨k₀⟩ := specField_nonempty hKw
        refine ⟨v_hom.base k₀, ?_⟩
        have hcw_eq : (cw ≫ w).base k₀ = w.base w₀ := by
          change w.base (cw.base k₀) = w.base w₀
          rw [W_T.fromSpecResidueField_apply w₀ k₀]
        rw [hOfField j v_hom k₀, ← hcw_eq, hOfField t (cw ≫ w) k₀]
        refine Quot.sound ⟨Kw, hKw, 𝟙 Kw, 𝟙 Kw, ⟨?_⟩⟩
        let YF := Y.toSchPseudofunctor
        exact (Cat.Hom.toNatIso (YF.mapId ⟨op Kw⟩)).app _ ≪≫
          c.iso ≪≫ eqToIso (congrArg (t.app ⟨op Kw⟩).toFunctor.obj hc_snd) ≪≫
          ((Cat.Hom.toNatIso (YF.mapId ⟨op Kw⟩)).app _).symm
    rw [hEq]
    have : IsOpenImmersion w := hw_open
    exact w.isOpenEmbedding.isOpen_range
  have hUV_open : IsOpen (fP ⁻¹' Set.range (StackPoints.ofScheme j)) :=
    hj_range_open.preimage hfP_cont
  have hUV_ne : (fP ⁻¹' Set.range (StackPoints.ofScheme j)).Nonempty := by
    obtain ⟨v₀⟩ := hV_ne
    let Kv := Spec (V.residueField v₀)
    have hKv : IsSpecOfField Kv := ⟨V.residueField v₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let cv : Kv ⟶ V := V.fromSpecResidueField v₀
    have _ : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL j).app ⟨op Kv⟩).toFunctor.IsEquivalence :=
      hj_equiv (op Kv)
    let Fsnd := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL j).app ⟨op Kv⟩).toFunctor
    let c := Fsnd.asEquivalence.inverse.obj (⟨⟨cv⟩⟩ : ULift.{u + 1} (Discrete (Kv ⟶ V)))
    have hcsnd : c.snd = ⟨⟨cv⟩⟩ := eqOfDiscHom (Fsnd.asEquivalence.counitIso.hom.app ⟨⟨cv⟩⟩)
    let x₀ : StackPoints X := Quot.mk _ ⟨Kv, hKv, c.fst⟩
    refine ⟨x₀, v₀, ?_⟩
    have hfPx₀ : fP x₀ = Quot.mk _ ⟨Kv, hKv, (pL.app ⟨op Kv⟩).toFunctor.obj c.fst⟩ :=
      hfP_field ⟨Kv, hKv, c.fst⟩
    rw [hfPx₀]
    refine (Quot.sound ⟨Kv, hKv, 𝟙 Kv, 𝟙 Kv, ⟨?_⟩⟩).symm
    let YF := Y.toSchPseudofunctor
    have hnat : (j.app ⟨op Kv⟩).toFunctor.obj ⟨⟨cv⟩⟩ ≅
        (YF.map cv.op.toLoc).toFunctor.obj ((j.app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩) := by
      have hcid : ((schemeStack V).toSchPseudofunctor.map cv.op.toLoc).toFunctor.obj ⟨⟨𝟙 V⟩⟩ = ⟨⟨cv⟩⟩ := by
        change ULift.up (Discrete.mk (cv ≫ 𝟙 V)) = ULift.up (Discrete.mk cv); rw [Category.comp_id]
      exact eqToIso (congrArg (j.app ⟨op Kv⟩).toFunctor.obj hcid.symm) ≪≫
        (Cat.Hom.toNatIso (j.naturality cv.op.toLoc)).app _
    exact (Cat.Hom.toNatIso (YF.mapId ⟨op Kv⟩)).app _ ≪≫
      c.iso ≪≫ eqToIso (congrArg (j.app ⟨op Kv⟩).toFunctor.obj hcsnd) ≪≫ hnat ≪≫
      ((Cat.Hom.toNatIso (YF.mapId ⟨op Kv⟩)).app _).symm
  obtain ⟨RV, W_sch, eV_raw, hw_open⟩ := hj_open.2.2 Oi.toScheme ai
  let eV : yoneda.obj W_sch ≅ RV.space := eV_raw.symm
  let w : W_sch ⟶ Oi.toScheme := yoneda.preimage (eV.hom ≫ RV.toBase)
  have hw_yoneda : eV.hom ≫ RV.toBase = yoneda.map w := (yoneda.map_preimage _).symm
  have _ : IsOpenImmersion w := hw_open
  let W_i : Oi.toScheme.Opens := w.opensRange
  let isoW : W_sch ≅ W_i.toScheme :=
    IsOpenImmersion.isoOfRangeEq w W_i.ι (by rw [Scheme.Opens.range_ι]; rfl)
  have hisoW : isoW.hom ≫ W_i.ι = w := by simp [isoW]
  have hW_ne : Nonempty W_i.toScheme := by
    have ha_open_i : IsOpen (StackPoints.ofScheme ai '' Set.univ) := by
      have hset : StackPoints.ofScheme ai '' Set.univ =
          StackPoints.ofScheme a₀ '' (Oi.ι '' Set.univ) := by
        ext y; constructor
        · rintro ⟨z, -, rfl⟩
          exact ⟨Oi.ι z, ⟨z, trivial, rfl⟩, (ofScheme_vcomp_schemeStackMap Oi.ι a₀ z).symm⟩
        · rintro ⟨_, ⟨z, -, rfl⟩, rfl⟩
          exact ⟨z, trivial, ofScheme_vcomp_schemeStackMap Oi.ι a₀ z⟩
      rw [hset]
      exact ha₀_open _ (Oi.ι.isOpenEmbedding.isOpenMap _ isOpen_univ)
    have ha_ne_i : (StackPoints.ofScheme ai '' Set.univ).Nonempty := by
      obtain ⟨u₀⟩ := (inferInstance : Nonempty Oi.toScheme)
      exact ⟨StackPoints.ofScheme ai u₀, u₀, trivial, rfl⟩
    obtain ⟨_, ⟨u₀, -, hu₀⟩, ⟨v₀, hv₀⟩⟩ := hj_dense.inter_open_nonempty _ ha_open_i ha_ne_i
    obtain ⟨L, hL, iV, iU, _, _, ⟨α⟩⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint j ai v₀ u₀ (hv₀.trans hu₀.symm)
    have _ : (RV.equiv (op L)).IsEquivalence := RV.isEquivalence (op L)
    let c : CategoricalPullback (j.app ⟨op L⟩).toFunctor (ai.app ⟨op L⟩).toFunctor :=
      CategoricalPullback.mk ⟨⟨iV⟩⟩ ⟨⟨iU⟩⟩ α
    let z := (RV.equiv (op L)).asEquivalence.inverse.obj c
    let g : L ⟶ W_sch := eV.inv.app (op L) z.down.as
    obtain ⟨l₀⟩ := specField_nonempty hL
    exact ⟨isoW.hom.base (g.base l₀)⟩
  let hW : (hi ⁻¹ᵁ W_i).toScheme ⟶ W_i.toScheme := hi ∣_ W_i
  have hpb_W : IsPullback (hi ⁻¹ᵁ W_i).ι hW hi W_i.ι := (isPullback_morphismRestrict hi W_i).flip
  have hBij : ∀ S : Scheme.{u}, Function.Bijective (fun g : S ⟶ (hi ⁻¹ᵁ W_i).toScheme => g ≫ hW) := by
    intro S
    have hLiftV : ∀ g : S ⟶ W_i.toScheme,
        ∃ v_g : S ⟶ V,
          Nonempty ((j.app ⟨op S⟩).toFunctor.obj ⟨⟨v_g⟩⟩ ≅
            (ai.app ⟨op S⟩).toFunctor.obj ⟨⟨g ≫ W_i.ι⟩⟩) := by
      intro g
      let c := (RV.equiv (op S)).obj ⟨⟨eV.hom.app (op S) (g ≫ isoW.inv)⟩⟩
      have hc_snd : c.snd = ⟨⟨g ≫ W_i.ι⟩⟩ := by
        apply pt_injective
        have h1 : pt (yoneda.obj Oi.toScheme) c.snd = (eV.hom ≫ RV.toBase).app (op S) (g ≫ isoW.inv) := rfl
        rw [h1, hw_yoneda]
        change (g ≫ isoW.inv) ≫ w = g ≫ W_i.ι
        rw [Category.assoc, ← hisoW, Iso.inv_hom_id_assoc]
      exact ⟨c.fst.down.as, ⟨c.iso ≪≫ eqToIso (congrArg (ai.app ⟨op S⟩).toFunctor.obj hc_snd)⟩⟩
    have _ : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL j).app ⟨op S⟩).toFunctor.IsEquivalence :=
      hj_equiv (op S)
    let Fsnd := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL j).app ⟨op S⟩).toFunctor
    have _ : (R₀.equiv (op S)).IsEquivalence := R₀.isEquivalence (op S)
    constructor
    · intro u₁ u₂ heq
      let g : S ⟶ W_i.toScheme := u₁ ≫ hW
      obtain ⟨v_g, ⟨eV_g⟩⟩ := hLiftV g
      let x₁ : S ⟶ O'i.toScheme := u₁ ≫ (hi ⁻¹ᵁ W_i).ι
      let x₂ : S ⟶ O'i.toScheme := u₂ ≫ (hi ⁻¹ᵁ W_i).ι
      have hx₁_h : x₁ ≫ hi = g ≫ W_i.ι := by
        change (u₁ ≫ (hi ⁻¹ᵁ W_i).ι) ≫ hi = (u₁ ≫ hW) ≫ W_i.ι
        rw [Category.assoc, Category.assoc, hpb_W.w]
      have hx₂_h : x₂ ≫ hi = g ≫ W_i.ι := by
        dsimp only at heq
        change (u₂ ≫ (hi ⁻¹ᵁ W_i).ι) ≫ hi = (u₁ ≫ hW) ≫ W_i.ι
        rw [heq, Category.assoc, Category.assoc, hpb_W.w]
      have hx12_h₀ : (x₁ ≫ O'i.ι) ≫ h₀ = (x₂ ≫ O'i.ι) ≫ h₀ := by
        calc (x₁ ≫ O'i.ι) ≫ h₀
            = (x₁ ≫ hi) ≫ Oi.ι := by rw [Category.assoc, hpb_i.w, ← Category.assoc]
          _ = (x₂ ≫ hi) ≫ Oi.ι := by rw [hx₁_h, ← hx₂_h]
          _ = (x₂ ≫ O'i.ι) ≫ h₀ := by rw [Category.assoc, ← hpb_i.w, ← Category.assoc]
      let c₁ : CategoricalPullback (pL.app ⟨op S⟩).toFunctor (j.app ⟨op S⟩).toFunctor :=
        CategoricalPullback.mk ((q₀.app ⟨op S⟩).toFunctor.obj ⟨⟨x₁ ≫ O'i.ι⟩⟩) ⟨⟨v_g⟩⟩
          (((strongTrans_isoApp comm₀ ⟨op S⟩)).app ⟨⟨x₁ ≫ O'i.ι⟩⟩ ≪≫
            (a₀.app ⟨op S⟩).toFunctor.mapIso (eqToIso (by
              change (⟨⟨(x₁ ≫ O'i.ι) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ U₀))) =
                ⟨⟨(g ≫ W_i.ι) ≫ Oi.ι⟩⟩
              rw [Category.assoc, hpb_i.w, ← Category.assoc, hx₁_h])) ≪≫ eV_g.symm)
      let c₂ : CategoricalPullback (pL.app ⟨op S⟩).toFunctor (j.app ⟨op S⟩).toFunctor :=
        CategoricalPullback.mk ((q₀.app ⟨op S⟩).toFunctor.obj ⟨⟨x₂ ≫ O'i.ι⟩⟩) ⟨⟨v_g⟩⟩
          (((strongTrans_isoApp comm₀ ⟨op S⟩)).app ⟨⟨x₂ ≫ O'i.ι⟩⟩ ≪≫
            (a₀.app ⟨op S⟩).toFunctor.mapIso (eqToIso (by
              change (⟨⟨(x₂ ≫ O'i.ι) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ U₀))) =
                ⟨⟨(g ≫ W_i.ι) ≫ Oi.ι⟩⟩
              rw [Category.assoc, hpb_i.w, ← Category.assoc, hx₂_h])) ≪≫ eV_g.symm)
      let m : c₁ ⟶ c₂ := Fsnd.preimage (𝟙 (⟨⟨v_g⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ V))))
      have hmsnd : m.snd = 𝟙 _ := subDisc _ _
      have hmw := m.w
      rw [hmsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hmw
      have hα : (pL.app ⟨op S⟩).toFunctor.map m.fst ≫
            (comm₀.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨x₂ ≫ O'i.ι⟩⟩ =
          (comm₀.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨x₁ ≫ O'i.ι⟩⟩ ≫
            (a₀.app ⟨op S⟩).toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hx12_h₀)) := by
        have h1 := congrArg (· ≫ eV_g.hom) hmw
        have hL1 : ((pL.app ⟨op S⟩).toFunctor.map m.fst ≫ c₂.iso.hom) ≫ eV_g.hom =
            (pL.app ⟨op S⟩).toFunctor.map m.fst ≫
              (comm₀.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨x₂ ≫ O'i.ι⟩⟩ ≫
                (a₀.app ⟨op S⟩).toFunctor.map (eqToHom (by
                  change (⟨⟨(x₂ ≫ O'i.ι) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ U₀))) =
                    ⟨⟨(g ≫ W_i.ι) ≫ Oi.ι⟩⟩
                  rw [Category.assoc, hpb_i.w, ← Category.assoc, hx₂_h])) := by
          change ((pL.app ⟨op S⟩).toFunctor.map m.fst ≫
              (comm₀.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨x₂ ≫ O'i.ι⟩⟩ ≫
                (a₀.app ⟨op S⟩).toFunctor.map (eqToHom (by
                  change (⟨⟨(x₂ ≫ O'i.ι) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ U₀))) =
                    ⟨⟨(g ≫ W_i.ι) ≫ Oi.ι⟩⟩
                  rw [Category.assoc, hpb_i.w, ← Category.assoc, hx₂_h])) ≫ eV_g.inv) ≫ eV_g.hom = _
          exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
              ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) eV_g.inv_hom_id).trans (Category.comp_id _))))))
        have hR1 : c₁.iso.hom ≫ eV_g.hom =
            (comm₀.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨x₁ ≫ O'i.ι⟩⟩ ≫
              (a₀.app ⟨op S⟩).toFunctor.map (eqToHom (by
                change (⟨⟨(x₁ ≫ O'i.ι) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ U₀))) =
                  ⟨⟨(g ≫ W_i.ι) ≫ Oi.ι⟩⟩
                rw [Category.assoc, hpb_i.w, ← Category.assoc, hx₁_h])) := by
          change ((comm₀.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨x₁ ≫ O'i.ι⟩⟩ ≫
              (a₀.app ⟨op S⟩).toFunctor.map (eqToHom (by
                change (⟨⟨(x₁ ≫ O'i.ι) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ U₀))) =
                  ⟨⟨(g ≫ W_i.ι) ≫ Oi.ι⟩⟩
                rw [Category.assoc, hpb_i.w, ← Category.assoc, hx₁_h])) ≫ eV_g.inv) ≫ eV_g.hom = _
          exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) eV_g.inv_hom_id).trans (Category.comp_id _))))
        replace h1 := hL1.symm.trans (h1.trans hR1)
        apply (cancel_mono ((a₀.app ⟨op S⟩).toFunctor.map (eqToHom (by
          change (⟨⟨(x₂ ≫ O'i.ι) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ U₀))) =
            ⟨⟨(g ≫ W_i.ι) ≫ Oi.ι⟩⟩
          rw [Category.assoc, hpb_i.w, ← Category.assoc, hx₂_h])))).mp
        refine (Category.assoc _ _ _).trans (h1.trans ?_)
        refine (congrArg ((comm₀.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨x₁ ≫ O'i.ι⟩⟩ ≫ ·) ?_).trans
          (Category.assoc _ _ _).symm
        exact (congrArg (a₀.app ⟨op S⟩).toFunctor.map (subDisc _ _)).trans
          (CategoryTheory.Functor.map_comp (a₀.app ⟨op S⟩).toFunctor _ _)
      have hxi_eq : x₁ ≫ O'i.ι = x₂ ≫ O'i.ι := spaceRep_commIso_eq pL a₀ R₀ e₀ m.fst hx12_h₀ hα
      have hx_eq : x₁ = x₂ := (cancel_mono O'i.ι).mp hxi_eq
      exact (cancel_mono (hi ⁻¹ᵁ W_i).ι).mp hx_eq
    · intro g
      obtain ⟨v_g, ⟨eV_g⟩⟩ := hLiftV g
      let c := Fsnd.asEquivalence.inverse.obj (⟨⟨v_g⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ V)))
      have hcsnd : c.snd = ⟨⟨v_g⟩⟩ := eqOfDiscHom (Fsnd.asEquivalence.counitIso.hom.app ⟨⟨v_g⟩⟩)
      let c₀ : CategoricalPullback (pL.app ⟨op S⟩).toFunctor (a₀.app ⟨op S⟩).toFunctor :=
        CategoricalPullback.mk c.fst ⟨⟨(g ≫ W_i.ι) ≫ Oi.ι⟩⟩
          (c.iso ≪≫ eqToIso (congrArg (j.app ⟨op S⟩).toFunctor.obj hcsnd) ≪≫ eV_g)
      let r := (R₀.equiv (op S)).asEquivalence.inverse.obj c₀
      let u₀ : S ⟶ U'₀ := e₀.inv.app (op S) r.down.as
      have hu₀_h₀ : u₀ ≫ h₀ = (g ≫ W_i.ι) ≫ Oi.ι := by
        have h1 : u₀ ≫ h₀ = (e₀.hom ≫ R₀.toBase).app (op S) u₀ := by rw [hh₀_yoneda]; rfl
        have h2 : e₀.hom.app (op S) u₀ = r.down.as :=
          congrArg (fun φ : R₀.space ⟶ R₀.space => φ.app (op S) r.down.as) e₀.inv_hom_id
        have h3 : R₀.toBase.app (op S) r.down.as = (g ≫ W_i.ι) ≫ Oi.ι :=
          hom_eq (yoneda.obj U₀) ((R₀.equiv (op S)).asEquivalence.counitIso.app c₀).hom.snd
        rw [h1]; change R₀.toBase.app (op S) (e₀.hom.app (op S) u₀) = _; rw [h2, h3]
      let x : S ⟶ O'i.toScheme := hpb_i.lift u₀ (g ≫ W_i.ι) hu₀_h₀
      have hxh : x ≫ hi = g ≫ W_i.ι := hpb_i.lift_snd u₀ (g ≫ W_i.ι) hu₀_h₀
      let uW : S ⟶ (hi ⁻¹ᵁ W_i).toScheme := hpb_W.lift x g hxh
      exact ⟨uW, hpb_W.lift_snd x g hxh⟩
  have hhW_iso : IsIso hW := by
    obtain ⟨invW, hinvW⟩ := (hBij W_i.toScheme).2 (𝟙 W_i.toScheme)
    dsimp only at hinvW
    refine ⟨⟨invW, ?_, hinvW⟩⟩
    exact (hBij (hi ⁻¹ᵁ W_i).toScheme).1 (by
      dsimp only
      rw [Category.assoc, hinvW, Category.comp_id, Category.id_comp])
  have hPreW_dense : Dense ((hi ⁻¹ᵁ W_i).carrier : Set O'i.toScheme) := by
    rw [dense_iff_inter_open]
    intro O'loc hO'loc hO'ne
    have hImgOpen : IsOpen (StackPoints.ofScheme qi '' O'loc) := by
      have hset : StackPoints.ofScheme qi '' O'loc =
          StackPoints.ofScheme q₀ '' (O'i.ι '' O'loc) := by
        ext x; constructor
        · rintro ⟨u', hu', rfl⟩
          exact ⟨O'i.ι u', ⟨u', hu', rfl⟩, (ofScheme_vcomp_schemeStackMap O'i.ι q₀ u').symm⟩
        · rintro ⟨_, ⟨u', hu', rfl⟩, rfl⟩
          exact ⟨u', hu', ofScheme_vcomp_schemeStackMap O'i.ι q₀ u'⟩
      rw [hset]
      exact hq₀_open _ (O'i.ι.isOpenEmbedding.isOpenMap _ hO'loc)
    obtain ⟨_, -, ⟨u', hu', rfl⟩, v, hv⟩ :=
      hIrrX.isPreirreducible_univ _ _ hImgOpen hUV_open
        (by rw [Set.univ_inter]; exact hO'ne.image _)
        (by obtain ⟨x, hx⟩ := hUV_ne; exact ⟨x, Set.mem_univ _, hx⟩)
    rw [hfP_q u'] at hv
    obtain ⟨L, hL, iV, iU, _, hiU, ⟨α⟩⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint j ai v (hi.base u') hv
    have _ : (RV.equiv (op L)).IsEquivalence := RV.isEquivalence (op L)
    let c : CategoricalPullback (j.app ⟨op L⟩).toFunctor (ai.app ⟨op L⟩).toFunctor :=
      CategoricalPullback.mk ⟨⟨iV⟩⟩ ⟨⟨iU⟩⟩ α
    let z := (RV.equiv (op L)).asEquivalence.inverse.obj c
    let g : L ⟶ W_sch := eV.inv.app (op L) z.down.as
    have hgw : g ≫ w = iU := by
      have h1 : g ≫ w = (eV.hom ≫ RV.toBase).app (op L) g := by rw [hw_yoneda]; rfl
      have h2 : eV.hom.app (op L) g = z.down.as :=
        congrArg (fun φ : RV.space ⟶ RV.space => φ.app (op L) z.down.as) eV.inv_hom_id
      have h3 : RV.toBase.app (op L) z.down.as = iU :=
        hom_eq (yoneda.obj Oi.toScheme) ((RV.equiv (op L)).asEquivalence.counitIso.app c).hom.snd
      rw [h1]; change RV.toBase.app (op L) (eV.hom.app (op L) g) = _; rw [h2, h3]
    obtain ⟨l₀⟩ := specField_nonempty hL
    have hmemW : hi.base u' ∈ W_i.carrier := by
      refine ⟨g.base l₀, ?_⟩
      have := congrArg (fun φ : L ⟶ Oi.toScheme => φ.base l₀) hgw
      dsimp at this; rw [this, hiU l₀]
    exact ⟨u', hu', hmemW⟩
  have hU'_irr : IrreducibleSpace O'i.toScheme := by
    have hW_irr_sub : IsIrreducible (W_i.carrier : Set Oi.toScheme) :=
      ⟨by obtain ⟨⟨u, hu⟩⟩ := hW_ne; exact ⟨u, hu⟩, fun A B hA hB hneA hneB => by
        obtain ⟨x, -, ⟨hxW, hxA⟩, ⟨_, hxB⟩⟩ :=
          (IrreducibleSpace.isIrreducible_univ Oi.toScheme).isPreirreducible
            (W_i.carrier ∩ A) (W_i.carrier ∩ B) (W_i.is_open'.inter hA) (W_i.is_open'.inter hB)
            (by obtain ⟨z, hzW, hzA⟩ := hneA; exact ⟨z, Set.mem_univ _, hzW, hzA⟩)
            (by obtain ⟨z, hzW, hzB⟩ := hneB; exact ⟨z, Set.mem_univ _, hzW, hzB⟩)
        exact ⟨x, hxW, hxA, hxB⟩⟩
    have hW_irr : IrreducibleSpace W_i.toScheme :=
      { toPreirreducibleSpace := ⟨fun A B hA hB hneA hneB => by
          have h1 : IsOpen (W_i.ι '' A) := W_i.ι.isOpenEmbedding.isOpenMap A hA
          have h2 : IsOpen (W_i.ι '' B) := W_i.ι.isOpenEmbedding.isOpenMap B hB
          obtain ⟨x, _, ⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, h12⟩⟩ :=
            hW_irr_sub.isPreirreducible _ _ h1 h2
              (by obtain ⟨z, -, hz⟩ := hneA; exact ⟨W_i.ι z, z.2, z, hz, rfl⟩)
              (by obtain ⟨z, -, hz⟩ := hneB; exact ⟨W_i.ι z, z.2, z, hz, rfl⟩)
          have heq := W_i.ι.isOpenEmbedding.injective h12
          subst heq; exact ⟨a₂, Set.mem_univ _, ha₁, ha₂⟩⟩
        toNonempty := hW_ne }
    have hPreW_irr : IrreducibleSpace (hi ⁻¹ᵁ W_i).toScheme :=
      hW.homeomorph.symm.surjective.irreducibleSpace hW.homeomorph.symm.continuous
    have hPreW_irr_set : IsIrreducible ((hi ⁻¹ᵁ W_i).carrier : Set O'i.toScheme) := by
      have hrg : Set.range (hi ⁻¹ᵁ W_i).ι.base = (hi ⁻¹ᵁ W_i).carrier := Scheme.Opens.range_ι _
      rw [← hrg, ← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ (hi ⁻¹ᵁ W_i).toScheme).image
        (hi ⁻¹ᵁ W_i).ι.base (hi ⁻¹ᵁ W_i).ι.continuous.continuousOn
    have hUniv : IsIrreducible (Set.univ : Set O'i.toScheme) := by
      rw [← hPreW_dense.closure_eq]
      exact hPreW_irr_set.closure
    exact { toPreirreducibleSpace := ⟨hUniv.isPreirreducible⟩
            toNonempty := let ⟨x, _⟩ := hUniv.nonempty; ⟨x⟩ }
  have hU'_red : IsReduced O'i.toScheme := isReduced_of_isOpenImmersion O'i.ι
  have hU'_int : IsIntegral O'i.toScheme := isIntegral_of_irreducibleSpace_of_isReduced O'i.toScheme
  have : IsIso hW := hhW_iso
  have hgen_mem : ∀ {Z : Type u} [TopologicalSpace Z] [IrreducibleSpace Z] [QuasiSober Z] (U : Set Z),
      IsOpen U → U.Nonempty → genericPoint Z ∈ U := by
    intro Z _ _ _ U hU ⟨z, hz⟩
    have hcl : z ∈ closure ({genericPoint Z} : Set Z) := by rw [genericPoint_spec Z]; trivial
    obtain ⟨x, hxU, hxEq⟩ := mem_closure_iff.mp hcl U hU hz
    rw [Set.mem_singleton_iff] at hxEq; exact hxEq ▸ hxU
  refine ⟨hU'_int, ?_, ?_⟩
  · intro _ _
    have hη'_mem : genericPoint O'i.toScheme ∈ (hi ⁻¹ᵁ W_i).carrier :=
      hgen_mem (hi ⁻¹ᵁ W_i).carrier (hi ⁻¹ᵁ W_i).is_open'
        (by obtain ⟨w₀⟩ := hW_ne; exact ⟨(hW.homeomorph.symm w₀).1, (hW.homeomorph.symm w₀).2⟩)
    have hη_mem : genericPoint Oi.toScheme ∈ W_i.carrier :=
      hgen_mem W_i.carrier W_i.is_open'
        (by obtain ⟨⟨u, hu⟩⟩ := hW_ne; exact ⟨u, hu⟩)
    let η'W : (hi ⁻¹ᵁ W_i).toScheme := ⟨genericPoint O'i.toScheme, hη'_mem⟩
    let ηW : W_i.toScheme := ⟨genericPoint Oi.toScheme, hη_mem⟩
    have hη'W_gen : IsGenericPoint η'W (Set.univ : Set (hi ⁻¹ᵁ W_i).toScheme) := by
      rw [isGenericPoint_iff_specializes]; intro y
      have hsp : (genericPoint O'i.toScheme) ⤳ y.1 :=
        IsGenericPoint.specializes (genericPoint_spec O'i.toScheme) (Set.mem_univ _)
      exact ⟨fun _ => Set.mem_univ _,
        fun _ => ((hi ⁻¹ᵁ W_i).ι.isOpenEmbedding.isInducing.specializes_iff (x := η'W) (y := y)).mp (by exact hsp)⟩
    have hηW_gen : IsGenericPoint ηW (Set.univ : Set W_i.toScheme) := by
      rw [isGenericPoint_iff_specializes]; intro y
      have hsp : (genericPoint Oi.toScheme) ⤳ y.1 :=
        IsGenericPoint.specializes (genericPoint_spec Oi.toScheme) (Set.mem_univ _)
      exact ⟨fun _ => Set.mem_univ _,
        fun _ => (W_i.ι.isOpenEmbedding.isInducing.specializes_iff (x := ηW) (y := y)).mp (by exact hsp)⟩
    have hmap_gen : IsGenericPoint (hW.base η'W) (Set.univ : Set W_i.toScheme) := by
      rw [isGenericPoint_iff_specializes]; intro y
      have hsp := hη'W_gen.specializes (Set.mem_univ (hW.homeomorph.symm y))
      exact ⟨fun _ => Set.mem_univ _, fun _ => by simpa using hsp.map hW.homeomorph.continuous⟩
    have hcomm_base : hi.base (genericPoint O'i.toScheme) = (hW.base η'W).1 := by
      have h := congrArg (fun φ : (hi ⁻¹ᵁ W_i).toScheme ⟶ Oi.toScheme => φ.base η'W) (morphismRestrict_ι hi W_i)
      exact h.symm
    exact hcomm_base.trans (congrArg Subtype.val (hmap_gen.eq hηW_gen))
  · intro _ _
    have hη'_mem : genericPoint O'i.toScheme ∈ (hi ⁻¹ᵁ W_i).carrier :=
      hgen_mem (hi ⁻¹ᵁ W_i).carrier (hi ⁻¹ᵁ W_i).is_open'
        (by obtain ⟨w₀⟩ := hW_ne; exact ⟨(hW.homeomorph.symm w₀).1, (hW.homeomorph.symm w₀).2⟩)
    let η'W : (hi ⁻¹ᵁ W_i).toScheme := ⟨genericPoint O'i.toScheme, hη'_mem⟩
    have hcomm_ι : (hi ⁻¹ᵁ W_i).ι ≫ hi = hW ≫ W_i.ι := (morphismRestrict_ι hi W_i).symm
    have hstalk := Scheme.Hom.stalkMap_congr_hom _ _ hcomm_ι η'W
    have hW_stalk : IsIso (hW.stalkMap η'W) := by
      have : IsOpenImmersion hW := inferInstance
      infer_instance
    have hWi_stalk : IsIso (W_i.ι.stalkMap (hW.base η'W)) := by
      have : IsOpenImmersion W_i.ι := inferInstance
      infer_instance
    have hisoR : IsIso ((hW ≫ W_i.ι).stalkMap η'W) := by
      rw [Scheme.Hom.stalkMap_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hWi_stalk hW_stalk
    have hisoL : IsIso (((hi ⁻¹ᵁ W_i).ι ≫ hi).stalkMap η'W) := by
      rw [hstalk]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hisoR
    rw [Scheme.Hom.stalkMap_comp] at hisoL
    have hpre_stalk : IsIso ((hi ⁻¹ᵁ W_i).ι.stalkMap η'W) := by
      have : IsOpenImmersion (hi ⁻¹ᵁ W_i).ι := inferInstance
      infer_instance
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (hi.stalkMap ((hi ⁻¹ᵁ W_i).ι.base η'W))
      ((hi ⁻¹ᵁ W_i).ι.stalkMap η'W) hpre_stalk hisoL

/-- Step 5: Every codimension-one integral closed substack `E` lifts to a codimension-one point of
some irreducible component `O i` of `U₀`. -/
private lemma atlas_codimOne_lift {K : Type u} [Field K]
    (k : ℕ) {Y : StackOver (Spec (.of K))}
    {U₀ : Scheme.{u}} [IsNoetherian U₀]
    (f₀ : U₀ ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f₀]
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y.X)
    (ha₀_et : IsRepresentableWith (HoldsViaSome @Etale) a₀)
    (ha₀_surj : IsRepresentableWith (HoldsViaSome @Surjective) a₀)
    (hU₀_pure : IsPureDimensional (k + 1) U₀)
    (n : ℕ) (eComp : Fin n ≃ irreducibleComponents U₀)
    (O : Fin n → U₀.Opens) (hO : ∀ i, (O i).carrier = (eComp i).1)
    (E : IntegralClosedSubstack Y)
    (hE : E.dimension = WithBot.some (k : ℕ∞)) :
    ∃ i : Fin n, ∃ z : (O i).toScheme,
      IsGenericPoint (StackPoints.ofScheme ((HodgeAtoms.schemeStackMap (O i).ι).vcomp a₀) z)
        (Set.range E.W.pointsMap) ∧
      ringKrullDim ((O i).toScheme.presheaf.stalk z) = 1 := by
  classical
  let _ : TopologicalSpace (StackPoints Y.X) := StackPoints.instTopologicalSpace Y.X
  let _ : TopologicalSpace (StackPoints E.W.toStack) := StackPoints.instTopologicalSpace E.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points E.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology E.W.toStack
  have _ : IrreducibleSpace (StackPoints E.W.toStack) := E.irreducible
  let A₀ : SmoothAtlas Y.X.toSchPseudofunctor :=
    { U := U₀, map := a₀, isSmooth := repEtale_to_repSmooth a₀ ha₀_et, isSurjective := ha₀_surj }
  have ha₀_open : IsOpenMap (StackPoints.ofScheme a₀) :=
    (points_atlas_and_space_agreement.2 A₀).2.1
  have ha₀_pts_surj : Function.Surjective (StackPoints.ofScheme a₀) :=
    (points_atlas_and_space_agreement.2 A₀).2.2
  let ιE : E.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
    (ClosedSubstack.inclusionOver Y E.W).left
  obtain ⟨R_E, hR_E⟩ := E.W.isClosedImmersion.2.2 U₀ a₀
  let Z_E : Scheme.{u} := hR_E.1.pullback (𝟙 (yoneda.obj U₀))
  let fst_E : yoneda.obj Z_E ⟶ R_E.space := hR_E.1.fst (𝟙 (yoneda.obj U₀))
  let j_E : Z_E ⟶ U₀ := hR_E.1.snd (𝟙 (yoneda.obj U₀))
  have hpb_E : IsPullback fst_E (yoneda.map j_E) R_E.toBase (𝟙 (yoneda.obj U₀)) :=
    hR_E.1.isPullback (𝟙 (yoneda.obj U₀))
  have hj_E : AlgebraicGeometry.IsClosedImmersion j_E :=
    hR_E.2 (𝟙 (yoneda.obj U₀)) fst_E j_E hpb_E
  have _ : IsIso fst_E := hpb_E.isIso_fst_of_isIso inferInstance
  let eZ_presheaf : yoneda.obj Z_E ≅ R_E.space := asIso fst_E
  have heZ_base : eZ_presheaf.hom ≫ R_E.toBase = yoneda.map j_E :=
    hpb_E.w.trans (Category.comp_id _)
  let eZ_PS : (schemeStack Z_E).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_E.space :=
    HodgeAtoms.Stack.ofPresheafHom eZ_presheaf.hom
  let eZ_inv_PS : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_E.space ⟶
      (schemeStack Z_E).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom eZ_presheaf.inv
  let eZ_bicat : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
      (schemeStack Z_E).toSchPseudofunctor
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_E.space) :=
    { hom := eZ_PS
      inv := eZ_inv_PS
      unit := Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (by
          rcases x with ⟨⟨x⟩⟩
          have h := congrArg (fun φ : yoneda.obj Z_E ⟶ yoneda.obj Z_E => φ.app b.as x) eZ_presheaf.hom_inv_id
          exact congrArg (fun y => ULift.up (Discrete.mk y)) h.symm)) (fun _ => subDisc _ _)))
        (fun _ => by ext x; exact subDisc _ _)
      counit := Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (by
          rcases x with ⟨⟨x⟩⟩
          have h := congrArg (fun φ : R_E.space ⟶ R_E.space => φ.app b.as x) eZ_presheaf.inv_hom_id
          exact congrArg (fun y => ULift.up (Discrete.mk y)) h)) (fun _ => subDisc _ _)))
        (fun _ => by ext x; exact subDisc _ _) }
  let e_E : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
      (schemeStack Z_E).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ιE a₀) :=
    eZ_bicat.trans R_E.bicategoricalEquivalence
  obtain ⟨pZ, hpZ_et, hpZ_surj⟩ := closed_chart_atlas Y E.W U₀ a₀ ha₀_et ha₀_surj Z_E e_E
  have hZ_pure : IsPureDimensional k Z_E :=
    atlas_isPureDimensional K Y E k hE Z_E pZ hpZ_et hpZ_surj
  let A_Z : SmoothAtlas E.W.toStack.toSchPseudofunctor :=
    { U := Z_E, map := pZ, isSmooth := repEtale_to_repSmooth pZ hpZ_et, isSurjective := hpZ_surj }
  have hpZ_surj_pts : Function.Surjective (StackPoints.ofScheme pZ) :=
    (points_atlas_and_space_agreement.2 A_Z).2.2
  have hZ_ne : Nonempty Z_E := by
    obtain ⟨e₀_pt⟩ := (inferInstance : IrreducibleSpace (StackPoints E.W.toStack)).toNonempty
    obtain ⟨z, _⟩ := hpZ_surj_pts e₀_pt
    exact ⟨z⟩
  obtain ⟨z_any⟩ := hZ_ne
  let C_Z : Set Z_E := irreducibleComponent z_any
  have hCZ : C_Z ∈ irreducibleComponents Z_E := irreducibleComponent_mem_irreducibleComponents z_any
  let z₀ : Z_E := hCZ.1.genericPoint
  have hz₀_gen : IsGenericPoint z₀ C_Z := by
    rw [IsGenericPoint, hCZ.1.isGenericPoint_genericPoint_closure,
      (isClosed_of_mem_irreducibleComponents C_Z hCZ).closure_eq]
  have hdim_one : ringKrullDim (U₀.presheaf.stalk (j_E.base z₀)) = 1 :=
    stalk_ringKrullDim_eq_one K f₀ k hU₀_pure j_E hZ_pure z₀ ⟨C_Z, hCZ, hz₀_gen⟩
  have hmemU₀ : j_E.base z₀ ∈ ⋃₀ irreducibleComponents U₀ := by
    rw [sUnion_irreducibleComponents]; trivial
  obtain ⟨C_i, hC_i, hxC_i⟩ := hmemU₀
  let i : Fin n := eComp.symm ⟨C_i, hC_i⟩
  have hi_mem : j_E.base z₀ ∈ (O i).carrier := by
    rw [hO i]
    show j_E.base z₀ ∈ (eComp (eComp.symm ⟨C_i, hC_i⟩)).1
    rw [eComp.apply_symm_apply]; exact hxC_i
  let z : (O i).toScheme := ⟨j_E.base z₀, hi_mem⟩
  refine ⟨i, z, ?_, ?_⟩
  · rw [ofScheme_vcomp_schemeStackMap (O i).ι a₀ z]
    change IsGenericPoint (StackPoints.ofScheme a₀ (j_E.base z₀)) (Set.range E.W.pointsMap)
    have hpre_E : StackPoints.ofScheme a₀ ⁻¹' Set.range E.W.pointsMap = Set.range j_E.base := by
      ext u; constructor
      · rintro ⟨e_pt, he_pt⟩
        obtain ⟨z_pt, rfl⟩ := hpZ_surj_pts e_pt
        have hcomp_E : E.W.pointsMap (StackPoints.ofScheme pZ z_pt) =
            StackPoints.ofScheme (pZ.vcomp ιE) z_pt := rfl
        rw [hcomp_E] at he_pt
        obtain ⟨L, hL, iZ, iU, _, hiU, ⟨α⟩⟩ :=
          pointedEtaleChartRefinementCommonFieldPoint (pZ.vcomp ιE) a₀ z_pt u he_pt
        have _ : (R_E.equiv (op L)).IsEquivalence := R_E.isEquivalence (op L)
        let c : CategoricalPullback (ιE.app ⟨op L⟩).toFunctor (a₀.app ⟨op L⟩).toFunctor :=
          CategoricalPullback.mk ((pZ.app ⟨op L⟩).toFunctor.obj ⟨⟨iZ⟩⟩) ⟨⟨iU⟩⟩ α
        let wL := (R_E.equiv (op L)).asEquivalence.inverse.obj c
        let g : L ⟶ Z_E := eZ_presheaf.inv.app (op L) wL.down.as
        have hgj : g ≫ j_E = iU := by
          have h1 : g ≫ j_E = (eZ_presheaf.hom ≫ R_E.toBase).app (op L) g := by rw [heZ_base]; rfl
          have h2 : eZ_presheaf.hom.app (op L) g = wL.down.as :=
            congrArg (fun φ : R_E.space ⟶ R_E.space => φ.app (op L) wL.down.as) eZ_presheaf.inv_hom_id
          have h3 : R_E.toBase.app (op L) wL.down.as = iU :=
            hom_eq (yoneda.obj U₀) ((R_E.equiv (op L)).asEquivalence.counitIso.app c).hom.snd
          rw [h1]; change R_E.toBase.app (op L) (eZ_presheaf.hom.app (op L) g) = _; rw [h2, h3]
        obtain ⟨l₀⟩ := specField_nonempty hL
        refine ⟨g.base l₀, ?_⟩
        have := congrArg (fun φ : L ⟶ U₀ => φ.base l₀) hgj
        dsimp at this; rw [this, hiU l₀]
      · rintro ⟨w, rfl⟩
        let Kw := Spec (Z_E.residueField w)
        have hKw : IsSpecOfField Kw := ⟨Z_E.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
        let cw : Kw ⟶ Z_E := Z_E.fromSpecResidueField w
        let c := (R_E.equiv (op Kw)).obj ⟨⟨eZ_presheaf.hom.app (op Kw) cw⟩⟩
        have hc_snd : c.snd = ⟨⟨cw ≫ j_E⟩⟩ := by
          apply pt_injective
          have h1 : pt (yoneda.obj U₀) c.snd = (eZ_presheaf.hom ≫ R_E.toBase).app (op Kw) cw := rfl
          rw [h1, heZ_base]; rfl
        refine ⟨Quot.mk _ ⟨Kw, hKw, c.fst⟩, ?_⟩
        let r : Kw ⟶ Spec (U₀.residueField (j_E.base w)) := Spec.map (j_E.residueFieldMap w)
        have hr : r ≫ U₀.fromSpecResidueField (j_E.base w) = cw ≫ j_E :=
          j_E.SpecMap_residueFieldMap_fromSpecResidueField w
        refine Quot.sound ⟨Kw, hKw, 𝟙 Kw, r, ⟨?_⟩⟩
        let YF := Y.X.toSchPseudofunctor
        have hnat : (a₀.app ⟨op Kw⟩).toFunctor.obj ⟨⟨cw ≫ j_E⟩⟩ ≅
            (YF.map (cw ≫ j_E).op.toLoc).toFunctor.obj ((a₀.app ⟨op U₀⟩).toFunctor.obj ⟨⟨𝟙 U₀⟩⟩) := by
          have hcid : ((schemeStack U₀).toSchPseudofunctor.map (cw ≫ j_E).op.toLoc).toFunctor.obj ⟨⟨𝟙 U₀⟩⟩ =
              ⟨⟨cw ≫ j_E⟩⟩ := by
            change ULift.up (Discrete.mk ((cw ≫ j_E) ≫ 𝟙 U₀)) = ULift.up (Discrete.mk (cw ≫ j_E))
            rw [Category.comp_id]
          exact eqToIso (congrArg (a₀.app ⟨op Kw⟩).toFunctor.obj hcid.symm) ≪≫
            (Cat.Hom.toNatIso (a₀.naturality (cw ≫ j_E).op.toLoc)).app _
        exact (Cat.Hom.toNatIso (YF.mapId ⟨op Kw⟩)).app _ ≪≫
          c.iso ≪≫ eqToIso (congrArg (a₀.app ⟨op Kw⟩).toFunctor.obj hc_snd) ≪≫ hnat ≪≫
          eqToIso (congrArg (fun m : Kw ⟶ U₀ =>
            (YF.map m.op.toLoc).toFunctor.obj ((a₀.app ⟨op U₀⟩).toFunctor.obj ⟨⟨𝟙 U₀⟩⟩)) hr.symm) ≪≫
          (Cat.Hom.toNatIso (YF.mapComp (U₀.fromSpecResidueField (j_E.base w)).op.toLoc r.op.toLoc)).app _
    have hRange_closed : IsClosed (Set.range E.W.pointsMap) := by
      rw [← isOpen_compl_iff]
      have hEq : (Set.range E.W.pointsMap)ᶜ = StackPoints.ofScheme a₀ '' (Set.range j_E.base)ᶜ := by
        ext y; constructor
        · intro hy
          obtain ⟨u, rfl⟩ := ha₀_pts_surj y
          refine ⟨u, fun hu => hy ?_, rfl⟩
          have : u ∈ StackPoints.ofScheme a₀ ⁻¹' Set.range E.W.pointsMap := by rw [hpre_E]; exact hu
          exact this
        · rintro ⟨u, hu, rfl⟩ hy
          have : u ∈ Set.range j_E.base := by rw [← hpre_E]; exact hy
          exact hu this
      rw [hEq]
      exact ha₀_open _ hj_E.isClosedEmbedding.isClosed_range.isOpen_compl
    have hZ_noeth : TopologicalSpace.NoetherianSpace Z_E :=
      hj_E.isClosedEmbedding.isInducing.noetherianSpace
    have hcomp_fin_Z : (irreducibleComponents Z_E).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    let S_other : Set (Set Z_E) := {C' | C' ∈ irreducibleComponents Z_E ∧ C' ≠ C_Z}
    let O_Z : Set Z_E := (⋃₀ S_other)ᶜ
    have hOZ_open : IsOpen O_Z :=
      (hcomp_fin_Z.subset (fun _ (h : _ ∈ S_other) => h.1)).isClosed_sUnion (fun C' (hC' : C' ∈ S_other) =>
        isClosed_of_mem_irreducibleComponents C' hC'.1) |>.isOpen_compl
    have hz₀_OZ : z₀ ∈ O_Z := by
      rintro ⟨C', ⟨hC'comp, hC'ne⟩, hz₀C'⟩
      have hsub : C_Z ⊆ C' := by
        rw [← hz₀_gen.def]
        exact (isClosed_of_mem_irreducibleComponents C' hC'comp).closure_subset_iff.2
          (Set.singleton_subset_iff.2 hz₀C')
      exact hC'ne (Set.Subset.antisymm (hCZ.2 hC'comp.1 hsub) hsub)
    have hOZ_sub : O_Z ⊆ C_Z := by
      intro w hw
      have hcw := irreducibleComponent_mem_irreducibleComponents w
      by_cases heq : irreducibleComponent w = C_Z
      · rw [← heq]; exact mem_irreducibleComponent
      · exact False.elim (hw ⟨irreducibleComponent w, ⟨hcw, heq⟩, mem_irreducibleComponent⟩)
    obtain ⟨U_O, hUO_open, hUO_eq⟩ := hj_E.isClosedEmbedding.isInducing.isOpen_iff.mp hOZ_open
    have hUO_img : U_O ∩ Set.range j_E.base = j_E.base '' O_Z := by
      ext u; constructor
      · rintro ⟨hu, w, rfl⟩; exact ⟨w, by rw [← hUO_eq]; exact hu, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨by rw [← hUO_eq] at hw; exact hw, w, rfl⟩
    have hRange_irr : IsIrreducible (Set.range E.W.pointsMap) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ (StackPoints E.W.toStack)).image _
        E.W.pointsMap_embedding.continuous.continuousOn
    have hmem_range : StackPoints.ofScheme a₀ (j_E.base z₀) ∈ Set.range E.W.pointsMap := by
      have : j_E.base z₀ ∈ StackPoints.ofScheme a₀ ⁻¹' Set.range E.W.pointsMap := by
        rw [hpre_E]; exact ⟨z₀, rfl⟩
      exact this
    rw [IsGenericPoint]
    refine Set.Subset.antisymm (hRange_closed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hmem_range)) ?_
    intro y hy
    rw [mem_closure_iff]
    intro W_Y hWY_open hy_WY
    have hWO_open : IsOpen (StackPoints.ofScheme a₀ '' U_O) := ha₀_open U_O hUO_open
    have hWO_ne : (Set.range E.W.pointsMap ∩ (StackPoints.ofScheme a₀ '' U_O)).Nonempty :=
      ⟨StackPoints.ofScheme a₀ (j_E.base z₀), hmem_range,
        j_E.base z₀, by rw [← hUO_eq] at hz₀_OZ; exact hz₀_OZ, rfl⟩
    obtain ⟨y', hy'_range, hy'_WY, u', hu'_UO, rfl⟩ :=
      hRange_irr.isPreirreducible W_Y (StackPoints.ofScheme a₀ '' U_O) hWY_open hWO_open
        ⟨y, hy, hy_WY⟩ hWO_ne
    have hu'_range : u' ∈ Set.range j_E.base := by rw [← hpre_E]; exact hy'_range
    have hu'_img : u' ∈ j_E.base '' O_Z := by rw [← hUO_img]; exact ⟨hu'_UO, hu'_range⟩
    obtain ⟨w, hw_OZ, rfl⟩ := hu'_img
    have hpre_WY_open : IsOpen ((StackPoints.ofScheme a₀ ∘ j_E.base) ⁻¹' W_Y) :=
      hWY_open.preimage ((points_atlas_and_space_agreement.2 A₀).1.comp j_E.continuous)
    have hw_cl : w ∈ closure ({z₀} : Set Z_E) := by rw [hz₀_gen.def]; exact hOZ_sub hw_OZ
    obtain ⟨z', hz'W, hz'eq⟩ := (mem_closure_iff.mp hw_cl) _ hpre_WY_open hy'_WY
    rw [Set.mem_singleton_iff] at hz'eq; subst hz'eq
    exact ⟨StackPoints.ofScheme a₀ (j_E.base z₀), hz'W, rfl⟩
  · have heqv : U₀.presheaf.stalk (j_E.base z₀) ≃+* (O i).toScheme.presheaf.stalk z :=
      (asIso ((O i).ι.stalkMap z)).commRingCatIsoToRingEquiv
    rw [← ringKrullDim_eq_of_ringEquiv heqv, hdim_one]

/-- Pull back to a surjective etale scheme atlas and base-change representation by schemes. -/
@[blueprint "birational_alg_space.codimension_one_open.atlas_base_change"]
theorem birational_algSpace_codimension_one_open_atlas_base_change
    {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    {X Y : StackOver (Spec (.of K))}
    (XW : IntegralClosedSubstack X) (hXW : XW.W.objects.prop = ⊤)
    (YW : IntegralClosedSubstack Y) (hYW : YW.W.objects.prop = ⊤)
    (hDim : YW.dimension = ((k + 1).toNat : WithBot ℕ∞))
    (hNormal : IsNormalDMStack Y.X.toSchPseudofunctor)
    (p : StackOver.Hom X Y)
    (hp : IsProperMorphismDMStacks
      ⟨XW.isDeligneMumford, XW.isSeparated, XW.isFiniteType⟩
      ⟨YW.isDeligneMumford, YW.isSeparated, YW.isFiniteType⟩ p)
    (hp_rep : IsRepresentableWith
      (fun Z _ _ => ∃ V : Scheme.{u}, Nonempty (yoneda.obj V ≅ Z)) p.left)
    (hBirat : ∃ (V : Scheme.{u}) (_ : Nonempty V)
      (j : StackInGroupoids.Hom (schemeStack V) Y.X),
      representableOpenImmersion _ _ j ∧ DenseRange (StackPoints.ofScheme j) ∧
      ∀ b : Scheme.{u}ᵒᵖ,
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left j).app ⟨b⟩).toFunctor.IsEquivalence) :
    ∃ (n : ℕ) (_ : 0 < n)
      (U U' : Fin n → Scheme.{u})
      (f : ∀ i, U i ⟶ Spec (CommRingCat.of K))
      (f' : ∀ i, U' i ⟶ Spec (CommRingCat.of K))
      (a : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) Y.X)
      (q : ∀ i, StackInGroupoids.Hom (schemeStack (U' i)) X.X)
      (h : ∀ i, U' i ⟶ U i),
      (∀ i, IsRepresentableWith (HoldsViaSome @Etale) (a i)) ∧
      (∀ y : StackPoints Y.X, ∃ i, ∃ z : U i, StackPoints.ofScheme (a i) z = y) ∧
      (∀ i, IsIntegral (U i) ∧ IsIntegral (U' i) ∧ IsReduced (U' i) ∧
        LocallyOfFiniteType (f i) ∧ QuasiCompact (f i) ∧
        LocallyOfFiniteType (f' i) ∧ QuasiCompact (f' i) ∧
        IsNormalScheme (U i) ∧
        topologicalKrullDim (U i) = ((k + 1).toNat : WithBot ℕ∞) ∧
        IsProper (h i) ∧ h i ≫ f i = f' i ∧
        (∀ [hU : IsIntegral (U i)] [hU' : IsIntegral (U' i)],
          (h i).base (genericPoint (U' i)) = genericPoint (U i)) ∧
        (∀ [hU : IsIntegral (U i)] [hU' : IsIntegral (U' i)],
          IsIso ((h i).stalkMap (genericPoint (U' i)))) ∧
        (∀ x : U i, IsIntegrallyClosed ((U i).presheaf.stalk x))) ∧
      (∀ i, HodgeAtoms.Stack.IsTwoCartesian (q i) (HodgeAtoms.schemeStackMap (h i))
        p.left (a i)) ∧
      (∀ (E : IntegralClosedSubstack Y),
        E.dimension = WithBot.some (Int.toNat k : ℕ∞) →
        ∃ i, ∃ z : U i, IsGenericPoint (StackPoints.ofScheme (a i) z) (Set.range E.W.pointsMap) ∧
          ringKrullDim ((U i).presheaf.stalk z) = 1) := by
  classical
  let _ : TopologicalSpace (StackPoints X.X) := StackPoints.instTopologicalSpace X.X
  let _ : TopologicalSpace (StackPoints Y.X) := StackPoints.instTopologicalSpace Y.X
  have hIrrX : IrreducibleSpace (StackPoints X.X) := irreducibleSpace_of_wholeIntegral XW hXW
  have hIrrY : IrreducibleSpace (StackPoints Y.X) := irreducibleSpace_of_wholeIntegral YW hYW
  -- Step 1: Affine normal Noetherian étale surjective atlas `a₀ : h_{U₀} ⟶ Y.X`.
  obtain ⟨U₀_over, p₀_over, hU₀_aff, _, ha₀_et, ha₀_surj⟩ :=
    HodgeAtoms.Stack.exists_affine_etale_atlas Y YW.isDeligneMumford YW.isFiniteType
  let U₀ : Scheme.{u} := U₀_over.left
  have _ : IsAffine U₀ := hU₀_aff
  let a₀ : StackInGroupoids.Hom (schemeStack U₀) Y.X := p₀_over.left
  have hU₀_norm : IsNormalScheme U₀ := hNormal U₀ a₀ ha₀_et ha₀_surj
  let f₀ : U₀ ⟶ Spec (CommRingCat.of K) :=
    Y.str ((a₀.app (.mk (op U₀))).toFunctor.obj ⟨⟨𝟙 U₀⟩⟩)
  have hf₀_lft : LocallyOfFiniteType f₀ :=
    chart_locallyOfFiniteType Y YW.isFiniteType U₀ a₀ ha₀_et
  have hU₀_lnoeth : IsLocallyNoetherian U₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  have hU₀_comp : CompactSpace U₀ := inferInstance
  have hU₀_noeth : IsNoetherian U₀ :=
    { toIsLocallyNoetherian := hU₀_lnoeth, toCompactSpace := hU₀_comp }
  have hk_add : (k + 1).toNat = k.toNat + 1 := by omega
  obtain ⟨a₀_W, ha₀W_et, ha₀W_surj⟩ := whole_atlas Y YW hYW U₀ a₀ ha₀_et ha₀_surj
  have hU₀_pure : IsPureDimensional (k + 1).toNat U₀ :=
    atlas_isPureDimensional K Y YW (k + 1).toNat hDim U₀ a₀_W ha₀W_et ha₀W_surj
  let A₀ : SmoothAtlas Y.X.toSchPseudofunctor :=
    { U := U₀, map := a₀, isSmooth := repEtale_to_repSmooth a₀ ha₀_et, isSurjective := ha₀_surj }
  have ha₀_open : IsOpenMap (StackPoints.ofScheme a₀) :=
    (points_atlas_and_space_agreement.2 A₀).2.1
  have ha₀_pts_surj : Function.Surjective (StackPoints.ofScheme a₀) :=
    (points_atlas_and_space_agreement.2 A₀).2.2
  -- Step 2: Pull back `p` along `a₀` to get `U'₀`, `h₀ : U'₀ ⟶ U₀`, `q₀ : h_{U'₀} ⟶ X.X`.
  let pL : StackInGroupoids.Hom X.X Y.X := p.left
  obtain ⟨R₀_raw, U'₀, ⟨e₀⟩⟩ := hp_rep.2.2 U₀ a₀
  let R₀ : SpaceRep pL a₀ := R₀_raw
  let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
  let q₀ : StackInGroupoids.Hom (schemeStack U'₀) X.X :=
    (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
      (schemeStack U'₀).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
    R₀.bicategoricalEquivalence.hom ≫
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
  have hq₀_et : IsRepresentableWith (HoldsViaSome @Etale) q₀ :=
    spaceRep_fst_representableWith pL a₀ R₀ e₀ _ ha₀_et
  have hq₀_surj : IsRepresentableWith (HoldsViaSome @Surjective) q₀ :=
    spaceRep_fst_representableWith pL a₀ R₀ e₀ _ ha₀_surj
  obtain ⟨q₀_W, hq₀W_et, hq₀W_surj⟩ := whole_atlas X XW hXW U'₀ q₀ hq₀_et hq₀_surj
  have hU'₀_red : IsReduced U'₀ := XW.etaleAtlases_reduced U'₀ q₀_W hq₀W_et hq₀W_surj
  let A'₀ : SmoothAtlas X.X.toSchPseudofunctor :=
    { U := U'₀, map := q₀, isSmooth := repEtale_to_repSmooth q₀ hq₀_et, isSurjective := hq₀_surj }
  have hq₀_open : IsOpenMap (StackPoints.ofScheme q₀) :=
    (points_atlas_and_space_agreement.2 A'₀).2.1
  have hh₀_proper : IsProper h₀ := by
    rw [isProper_iff]
    exact ⟨spaceRep_isSeparated pL a₀ R₀ e₀ hp.2.2.1,
      spaceRep_universallyClosed pL a₀ R₀ e₀ hp.2.2.2,
      spaceRep_locallyOfFiniteType pL a₀ R₀ e₀ (hp.2.1 U₀ a₀)⟩
  -- Step 3: Decompose `U₀` into its finitely many clopen irreducible components `O i`.
  have hU₀_ne : Nonempty U₀ := by
    obtain ⟨y⟩ := hIrrY.toNonempty
    obtain ⟨u, _⟩ := ha₀_pts_surj y
    exact ⟨u⟩
  have hComp_fin : Finite (irreducibleComponents U₀) :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hComp_ne : Nonempty (irreducibleComponents U₀) := by
    obtain ⟨u⟩ := hU₀_ne
    exact ⟨⟨irreducibleComponent u, irreducibleComponent_mem_irreducibleComponents u⟩⟩
  let n : ℕ := Nat.card (irreducibleComponents U₀)
  have hn : 0 < n := Nat.card_pos
  let eComp : Fin n ≃ irreducibleComponents U₀ := (Finite.equivFin (irreducibleComponents U₀)).symm
  have hComp_open : ∀ i : Fin n, IsOpen ((eComp i).1 : Set U₀) := fun i =>
    isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk
      (fun x => have := hU₀_norm.isDomain_stalk x; inferInstance) (eComp i).2
  let O : Fin n → U₀.Opens := fun i => ⟨(eComp i).1, hComp_open i⟩
  let U : Fin n → Scheme.{u} := fun i => (O i).toScheme
  let O' : Fin n → U'₀.Opens := fun i => h₀ ⁻¹ᵁ (O i)
  let U' : Fin n → Scheme.{u} := fun i => (O' i).toScheme
  let h : ∀ i, U' i ⟶ U i := fun i => h₀ ∣_ (O i)
  let f : ∀ i, U i ⟶ Spec (CommRingCat.of K) := fun i => (O i).ι ≫ f₀
  let f' : ∀ i, U' i ⟶ Spec (CommRingCat.of K) := fun i => h i ≫ f i
  let a : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) Y.X :=
    fun i => (HodgeAtoms.schemeStackMap (O i).ι).vcomp a₀
  let q : ∀ i, StackInGroupoids.Hom (schemeStack (U' i)) X.X :=
    fun i => (HodgeAtoms.schemeStackMap (O' i).ι).vcomp q₀
  have ha_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (a i) := fun i =>
    compositionRepresentableEtale (HodgeAtoms.schemeStackMap (O i).ι) a₀
      (schemeStackMap_representableEtale (O i).ι) ha₀_et
  have hCover : ∀ y : StackPoints Y.X, ∃ i, ∃ z : U i, StackPoints.ofScheme (a i) z = y := by
    intro y
    obtain ⟨u, rfl⟩ := ha₀_pts_surj y
    have hu : u ∈ ⋃₀ irreducibleComponents U₀ := by rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨C, hC, huC⟩ := hu
    let i : Fin n := eComp.symm ⟨C, hC⟩
    have hi : u ∈ (O i).carrier := by
      show u ∈ (eComp (eComp.symm ⟨C, hC⟩)).1
      rw [eComp.apply_symm_apply]; exact huC
    exact ⟨i, ⟨u, hi⟩, ofScheme_vcomp_schemeStackMap (O i).ι a₀ ⟨u, hi⟩⟩
  have hU_norm : ∀ i, IsNormalScheme (U i) := fun i => IsNormalScheme.opens (O i)
  have hU_int : ∀ i, IsIntegral (U i) := fun i => by
    have _ : IsNormalScheme (U i) := hU_norm i
    have hIrrC : IsIrreducible ((O i).carrier : Set U₀) := (eComp i).2.1
    have hIrrU : IrreducibleSpace (U i) :=
      { toPreirreducibleSpace := ⟨fun U₁ U₂ hU₁ hU₂ hne₁ hne₂ => by
          have h1 : IsOpen ((O i).ι '' U₁) := (O i).ι.isOpenEmbedding.isOpenMap U₁ hU₁
          have h2 : IsOpen ((O i).ι '' U₂) := (O i).ι.isOpenEmbedding.isOpenMap U₂ hU₂
          obtain ⟨x, _, ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, h12⟩⟩ :=
            hIrrC.isPreirreducible _ _ h1 h2
              (by obtain ⟨z, -, hz⟩ := hne₁; exact ⟨(O i).ι z, z.2, z, hz, rfl⟩)
              (by obtain ⟨z, -, hz⟩ := hne₂; exact ⟨(O i).ι z, z.2, z, hz, rfl⟩)
          have heq : z₂ = z₁ := (O i).ι.isOpenEmbedding.injective h12
          subst heq; exact ⟨z₂, Set.mem_univ _, hz₁, hz₂⟩⟩
        toNonempty := hIrrC.nonempty.to_subtype }
    exact isIntegral_of_irreducibleSpace_of_isReduced (U i)
  have hU_dim : ∀ i, topologicalKrullDim (U i) = ((k + 1).toNat : WithBot ℕ∞) := fun i =>
    isPureDimensional_iff.1 hU₀_pure (eComp i).1 (eComp i).2
  have hf_lft : ∀ i, LocallyOfFiniteType (f i) := fun i =>
    inferInstanceAs (LocallyOfFiniteType ((O i).ι ≫ f₀))
  have hf_qc : ∀ i, QuasiCompact (f i) := fun i => by
    have hclosed : IsClosed ((eComp i).1 : Set U₀) :=
      isClosed_of_mem_irreducibleComponents _ (eComp i).2
    have _ : CompactSpace (U i) := isCompact_iff_compactSpace.mp hclosed.isCompact
    infer_instance
  have hh_proper : ∀ i, IsProper (h i) := fun i => inferInstanceAs (IsProper (h₀ ∣_ O i))
  have hf'_lft : ∀ i, LocallyOfFiniteType (f' i) := fun i =>
    have := hh_proper i; have := hf_lft i; inferInstanceAs (LocallyOfFiniteType (h i ≫ f i))
  have hf'_qc : ∀ i, QuasiCompact (f' i) := fun i =>
    have := hh_proper i; have := hf_qc i; inferInstanceAs (QuasiCompact (h i ≫ f i))
  have hU'_red : ∀ i, IsReduced (U' i) := fun i => isReduced_of_isOpenImmersion (O' i).ι
  obtain ⟨V, hV_ne, j, hj_open, hj_dense, hj_equiv⟩ := hBirat
  refine ⟨n, hn, U, U', f, f', a, q, h, ha_etale, hCover, ?_,
    fun i => spaceRep_open_isTwoCartesian pL a₀ R₀ e₀ (O i),
    fun E hE => atlas_codimOne_lift k.toNat f₀ a₀ ha₀_et ha₀_surj (hk_add ▸ hU₀_pure) n eComp O
      (fun _ => rfl) E hE⟩
  intro i
  obtain ⟨hU'_int, hGen, hStalkIso⟩ :=
    spaceRep_open_birational pL a₀ R₀ e₀ ha₀_open hq₀_open hIrrX hU'₀_red
      hV_ne j hj_open hj_dense hj_equiv (O i) (hU_int i)
  exact ⟨hU_int i, hU'_int, hU'_red i, hf_lft i, hf_qc i, hf'_lft i, hf'_qc i,
    hU_norm i, hU_dim i, hh_proper i, rfl, hGen, hStalkIso,
    fun x => (hU_norm i).isIntegrallyClosed_stalk x⟩

end HodgeAtoms.Stack
