module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.morphism_identifies
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_etale_descent
import TauCeti.CategoryTheory.Sites.Descent.IsStack
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.snd_comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset_descend_closed_immersion_etale_descent
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open HodgeAtoms.Stack HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans
attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.IntrinsicConeDescent

universe u c d

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" => (W).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
set_option hygiene false in
local notation "fst[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
set_option hygiene false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
set_option hygiene false in
local notation "comm[" f ", " g "]" => twoFibreProductComm.{u, u + 1} f g
local notation "restrict(" W ", " f ", " z ")" =>
  ((W).toSchPseudofunctor.map (f).op.toLoc).toFunctor.obj (z)

set_option maxRecDepth 2048 in
/-- The inclusion of the étale-local closure of the chart images is representable by
algebraic spaces with closed-immersion projections to scheme tests, assuming that
closure pulls back to the given chart substack on every chart. Proved directly from
the chart data (not from `closedSubstack_etale_descent_poset`): this supplies the
closed-immersion field needed to form the descended closed substack in
`closedSubstack_etale_descent_poset_descend`. -/
@[blueprint "closed_substack_etale_descent_poset_descend_closed_immersion"]
theorem closedSubstack_etale_descent_poset_descend_closed_immersion {S : Scheme.{u}}
    {X Z : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hZ : IsAlgebraicStack Z)
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {I : Type u} (U : I → Scheme.{u}) (s : ∀ i, U i ⟶ S)
    (v : ∀ i, (schemeStack (U i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hvOver : ∀ i, v i ≫ p ≅ HodgeAtoms.schemeStackMap (s i))
    (hvEtale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hvSurj : ∀ (T : Scheme.{u}) (x : fibre(X, T)),
      (SmoothArtin.localClosure Scheme.etaleTopology
        (⟨fun T ↦ ⨆ i : I, (saturatedImage (v i)).prop T⟩ :
          X.toSchPseudofunctor.ObjectProperty)).prop ⟨op T⟩ x) :

    let Zᵢ := fun i ↦ twoFibreProductStack π (v i)
    let r := fun i ↦ fst[π, v i]
    let Compatible := { D : ∀ i, ClosedSubstack (Zᵢ i) //
      ∀ i j, inverseImage (fst[r i, r j]) (D i).objects =
        inverseImage (snd[r i, r j]) (D j).objects }
    let inclusion : ∀ {W : StackInGroupoids.{u}} (D : ClosedSubstack W),
        D.toStack.toSchPseudofunctor ⟶ W.toSchPseudofunctor := fun {W} D ↦
      let P : W.toSchPseudofunctor.ObjectProperty := D.objects
      letI : P.IsClosedUnderMapObj := D.isClosedUnderMapObj
      P.ι
    let chartImage := fun (D : Compatible) ↦
      (⟨fun T ↦ ⨆ i : I, (saturatedImage (inclusion (D.val i) ≫ r i)).prop T⟩ :
        Z.toSchPseudofunctor.ObjectProperty)
    ∀ (D : Compatible),
      (∀ i : I, inverseImage (r i)
          (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)) =
        (D.val i).objects) →
      [(SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)).IsClosedUnderMapObj] →
      HodgeAtoms.Stack.IsRepresentableWith
        (fun _ _ q ↦ MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q)
        (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)).ι := by
  intro Zᵢ r Compatible inclusion chartImage D hA hPinst
  -- The descended predicate and its closure properties.
  set P : Z.toSchPseudofunctor.ObjectProperty :=
    SmoothArtin.localClosure Scheme.etaleTopology (chartImage D) with hPdef
  haveI : P.IsClosedUnderMapObj := hPinst
  have hchartIso : (chartImage D).IsClosedUnderIsomorphisms := by
    refine ⟨fun X ↦ ⟨fun {x x'} e0 hx ↦ ?_⟩⟩
    obtain ⟨j, hj⟩ := (ObjectProperty.prop_iSup_iff _ _).mp hx
    refine (ObjectProperty.prop_iSup_iff _ _).mpr ⟨j, ?_⟩
    rw [saturatedImage_prop] at hj ⊢
    obtain ⟨w, ⟨e⟩⟩ := hj
    exact ⟨w, ⟨e ≪≫ e0⟩⟩
  have hchartMap : (chartImage D).IsClosedUnderMapObj := by
    refine ⟨fun {X Y} {M} hM f ↦ ?_⟩
    obtain ⟨j, hj⟩ := (ObjectProperty.prop_iSup_iff _ _).mp hM
    refine (ObjectProperty.prop_iSup_iff _ _).mpr ⟨j, ?_⟩
    rw [saturatedImage_prop] at hj ⊢
    obtain ⟨w, ⟨e⟩⟩ := hj
    exact ⟨((D.val j).toStack.toSchPseudofunctor.map f).toFunctor.obj w,
      ⟨(inclusion (D.val j) ≫ r j).naturalityObjIso f w ≪≫
        (Z.toSchPseudofunctor.map f).toFunctor.mapIso e⟩⟩
  haveI : Z.toSchPseudofunctor.IsStack Scheme.etaleTopology :=
    Pseudofunctor.IsStack.of_le AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology
  obtain ⟨_, _, hPiso, _, _, _, _, _, _, _, _⟩ :=
    SmoothArtin.local_saturated_predicates Scheme.etaleTopology
      (fun S ↦ Z.isGroupoid S.unop) (chartImage D)
  haveI : P.IsClosedUnderIsomorphisms := hPiso
  -- Step 3: over each chart, the pullback of the inclusion is the chart closed immersion.
  have key_snd : ∀ i : I, HodgeAtoms.Stack.IsRepresentableWith
      (fun _ _ q ↦ MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} P.ι (r i)) := by
    intro i
    -- The chart inclusion and its saturated image = the chart predicate.
    have ha : HodgeAtoms.Stack.IsClosedImmersion (X := (D.val i).toStack)
        (Y := Zᵢ i) (inclusion (D.val i)) := (D.val i).isClosedImmersion
    haveI : (D.val i).objects.IsClosedUnderIsomorphisms :=
      (D.val i).isClosedUnderIsomorphisms
    have himage : saturatedImage (inclusion (D.val i)) =
        inverseImage (r i) P := by
      rw [hA i]
      show Pseudofunctor.ObjectProperty.mk _ = Pseudofunctor.ObjectProperty.mk _
      congr 1
      funext b
      ext y
      rw [saturatedImage_prop_iff]
      constructor
      · rintro ⟨x, ⟨e⟩⟩
        exact ((D.val i).objects.prop b).prop_of_iso e x.property
      · intro hy
        exact ⟨⟨y, hy⟩, ⟨Iso.refl _⟩⟩
    let incl : P.fullsubcategory ⟶ Z.toSchPseudofunctor := P.ι
    let b := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} incl (r i)
    have hff_a : ∀ S : Scheme.{u},
        ((inclusion (D.val i)).app ⟨Opposite.op S⟩).toFunctor.Faithful ∧
          (((inclusion (D.val i)).app ⟨Opposite.op S⟩).toFunctor).Full :=
      fun S ↦ HodgeAtoms.Stack.isClosedImmersion_fibrewise_fullyFaithful
        (inclusion (D.val i)) ha S
    have hmem : ∀ (bb : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : (D.val i).toStack.toSchPseudofunctor.obj bb),
        P.prop bb ((((inclusion (D.val i)) ≫ r i).app bb).toFunctor.obj x) := by
      intro bb x
      have h1 : (saturatedImage (inclusion (D.val i))).prop bb
          (((inclusion (D.val i)).app bb).toFunctor.obj x) :=
        saturatedImage_obj_mem (inclusion (D.val i)) bb x
      rw [himage] at h1
      exact h1
    let aE : (D.val i).toStack.toSchPseudofunctor ⟶ P.fullsubcategory :=
      { app bb := Cat.Hom.ofFunctor ((P.prop bb).lift
          (((inclusion (D.val i)) ≫ r i).app bb).toFunctor (hmem bb))
        naturality f := Cat.Hom.isoMk
          (((P.prop _).fullyFaithfulι.whiskeringRight _).preimageIso
            (Cat.Hom.toNatIso (((inclusion (D.val i)) ≫ r i).naturality f)))
        naturality_naturality := by
          intro u v f g η
          ext x
          apply (P.prop _).fullyFaithfulι.map_injective
          exact congrArg (fun α ↦ α.toNatTrans.app x)
            (((inclusion (D.val i)) ≫ r i).naturality_naturality η)
        naturality_id := by
          intro u
          ext x
          apply (P.prop _).fullyFaithfulι.map_injective
          exact congrArg (fun α ↦ α.toNatTrans.app x)
            (((inclusion (D.val i)) ≫ r i).naturality_id u)
        naturality_comp := by
          intro u v w f g
          ext x
          apply (P.prop _).fullyFaithfulι.map_injective
          exact congrArg (fun α ↦ α.toNatTrans.app x)
            (((inclusion (D.val i)) ≫ r i).naturality_comp f g) }
    have hnat : ∀ {u v : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : u ⟶ v)
        (x : (D.val i).toStack.toSchPseudofunctor.obj u),
        ((aE ≫ incl).naturality f).hom.toNatTrans.app x =
          (((inclusion (D.val i)) ≫ r i).naturality f).hom.toNatTrans.app x := by
      intro u v f x
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      simp only [aE, incl]
      erw [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
        Functor.FullyFaithful.preimageIso_hom,
        Functor.FullyFaithful.whiskeringRight_preimage_app,
        Functor.FullyFaithful.map_preimage, Cat.Hom.toNatIso_hom]
      erw [CategoryTheory.Category.comp_id]
    have hnatmod : ∀ {u v : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : u ⟶ v),
        (((inclusion (D.val i)) ≫ r i).naturality f).hom =
          ((aE ≫ incl).naturality f).hom := by
      intro u v f
      ext x
      exact (hnat f x).symm
    have hnatiso : ∀ {u v : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : u ⟶ v),
        (D.val i).toStack.toSchPseudofunctor.map f ◁
            (Iso.refl ((aE ≫ incl).app v)).hom ≫
            (((inclusion (D.val i)) ≫ r i).naturality f).hom =
          ((aE ≫ incl).naturality f).hom ≫
            (Iso.refl ((aE ≫ incl).app u)).hom ▷ Z.toSchPseudofunctor.map f := by
      intro u v f
      erw [hnatmod f]
      ext x
      have hwL : ((D.val i).toStack.toSchPseudofunctor.map f ◁
          (Iso.refl ((aE ≫ incl).app v)).hom).toNatTrans.app x = 𝟙 _ := by
        simp
      have hwR : ((Iso.refl ((aE ≫ incl).app u)).hom ▷
          Z.toSchPseudofunctor.map f).toNatTrans.app x = 𝟙 _ := by
        simp
      erw [Cat.Hom₂.comp_app]
      simp only [Cat.Hom₂.comp_app]
      erw [hwL, hwR]
      erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
    let eiso : aE ≫ incl ≅ (inclusion (D.val i)) ≫ r i :=
      Pseudofunctor.StrongTrans.isoMk (fun b ↦ Iso.refl _) hnatiso
    have heiso_hom_app : ∀ (v : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : (D.val i).toStack.toSchPseudofunctor.obj v),
        (eiso.hom.as.app v).toNatTrans.app x = 𝟙 _ := by
      intro v x
      simp only [eiso]
      erw [Pseudofunctor.StrongTrans.isoMk_hom_as_app
        (η := aE ≫ incl) (θ := (inclusion (D.val i)) ≫ r i)
        (fun b ↦ Iso.refl _) _ v]
      simp only [Iso.refl_hom, Cat.Hom₂.id_app]
      exact Eq.refl _
    let φ : (D.val i).toStack.toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} incl (r i) :=
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} incl (r i) aE
        (inclusion (D.val i)) eiso
    have hf_snd : φ ≫ b ≅ inclusion (D.val i) :=
      TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} incl (r i) aE
        (inclusion (D.val i)) eiso
    have hf_equiv : ∀ v : LocallyDiscrete Scheme.{u}ᵒᵖ,
        ((φ.app v).toFunctor).IsEquivalence := by
      intro v
      obtain ⟨⟨S⟩⟩ := v
      haveI : (((inclusion (D.val i)).app ⟨op S⟩).toFunctor).Faithful := (hff_a S).1
      haveI : (((inclusion (D.val i)).app ⟨op S⟩).toFunctor).Full := (hff_a S).2
      haveI : ((incl.app ⟨op S⟩).toFunctor).Faithful :=
        (P.prop ⟨op S⟩).fullyFaithfulι.faithful
      have hfaith : ((φ.app ⟨op S⟩).toFunctor).Faithful := by
        refine ⟨?_⟩
        intro X Y φ' ψ h
        apply ((inclusion (D.val i)).app ⟨op S⟩).toFunctor.map_injective
        have hsnd := congrArg (fun m ↦ m.snd) h
        exact hsnd
      have hiso : ∀ x : (D.val i).toStack.toSchPseudofunctor.obj ⟨op S⟩,
          ((φ.app ⟨op S⟩).toFunctor.obj x).iso.hom = 𝟙 _ :=
        fun x ↦ heiso_hom_app _ x
      have hfull : ((φ.app ⟨op S⟩).toFunctor).Full := by
        refine ⟨?_⟩
        intro X Y ψ
        obtain ⟨φ', hφ⟩ := ((inclusion (D.val i)).app ⟨op S⟩).toFunctor.map_surjective ψ.snd
        refine ⟨φ', ?_⟩
        have hnatφ : ((aE ≫ incl).app ⟨op S⟩).toFunctor.map φ' =
            (((inclusion (D.val i)) ≫ r i).app ⟨op S⟩).toFunctor.map φ' := by
          have h := (eiso.hom.as.app ⟨op S⟩).toNatTrans.naturality φ'
          erw [heiso_hom_app, heiso_hom_app] at h
          erw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at h
          exact h
        have hψ : (incl.app ⟨op S⟩).toFunctor.map ψ.fst =
            ((r i).app ⟨op S⟩).toFunctor.map ψ.snd := (by
          have hw := ψ.w
          erw [hiso Y, hiso X] at hw
          erw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hw
          exact hw)
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · apply (incl.app ⟨op S⟩).toFunctor.map_injective
          show ((aE ≫ incl).app ⟨op S⟩).toFunctor.map φ' =
            (incl.app ⟨op S⟩).toFunctor.map ψ.fst
          rw [hnatφ]
          show ((r i).app ⟨op S⟩).toFunctor.map
              (((inclusion (D.val i)).app ⟨op S⟩).toFunctor.map φ') =
            (incl.app ⟨op S⟩).toFunctor.map ψ.fst
          rw [hφ]
          exact hψ.symm
        · exact hφ
      have hess : ((φ.app ⟨op S⟩).toFunctor).EssSurj := by
        refine ⟨?_⟩
        intro Y
        have hEr : P.prop ⟨op S⟩ (((r i).app ⟨op S⟩).toFunctor.obj Y.snd) :=
          ObjectProperty.IsClosedUnderIsomorphisms.of_iso Y.iso Y.fst.property
        have hsat : (saturatedImage (inclusion (D.val i))).prop ⟨op S⟩ Y.snd := by
          have h2 : (inverseImage (r i) P).prop ⟨op S⟩ Y.snd := hEr
          rw [← himage] at h2
          exact h2
        obtain ⟨x, ⟨α⟩⟩ := (saturatedImage_prop_iff _ _ _).mp hsat
        let βZ : ((incl.app ⟨op S⟩).toFunctor.obj ((aE.app ⟨op S⟩).toFunctor.obj x)) ≅
            ((incl.app ⟨op S⟩).toFunctor.obj Y.fst) :=
          ((r i).app ⟨op S⟩).toFunctor.mapIso α ≪≫ Y.iso.symm
        let fstIso : ((aE.app ⟨op S⟩).toFunctor.obj x) ≅ Y.fst :=
          (P.prop ⟨op S⟩).fullyFaithfulι.preimageIso βZ
        have hw1 : ((incl.app ⟨op S⟩).toFunctor.map fstIso.hom) ≫ Y.iso.hom =
            ((r i).app ⟨op S⟩).toFunctor.map α.hom := by
          have hpre : (incl.app ⟨op S⟩).toFunctor.map fstIso.hom = βZ.hom := by
            simp only [fstIso, incl]
            erw [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
          rw [hpre]
          simp only [βZ]
          erw [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.symm_hom,
            CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.comp_id]
          exact Eq.refl _
        refine ⟨x, ⟨CategoryTheory.Limits.CategoricalPullback.mkIso fstIso α ?_⟩⟩
        erw [hw1, hiso x, CategoryTheory.Category.id_comp]
        exact Eq.refl _
      haveI := hfaith
      haveI := hfull
      haveI := hess
      exact {}
    -- Transfer representability of the chart inclusion across the equivalence.
    haveI : ∀ v : LocallyDiscrete Scheme.{u}ᵒᵖ, ((φ.app v).toFunctor).IsEquivalence :=
      hf_equiv
    let e0 : Bicategory.Equivalence (D.val i).toStack.toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} incl (r i)) :=
      Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence φ
    have hθ : e0.hom ≫ b ≅ inclusion (D.val i) := by
      simpa [e0, Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] using hf_snd
    have hiso : e0.inv ≫ inclusion (D.val i) ≅ b :=
      whiskerLeftIso e0.inv hθ.symm ≪≫ (α_ e0.inv e0.hom b).symm ≪≫
        whiskerRightIso e0.counit b ≪≫ Bicategory.leftUnitor b
    have haRep : HodgeAtoms.Stack.IsRepresentableWith
        (fun _ _ q ↦ MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q)
        (inclusion (D.val i)) :=
      (HodgeAtoms.Stack.isClosedImmersion_iff_isRepresentableWith _).mp ha
    have hcomp := HodgeAtoms.Stack.IsRepresentableWith.comp_equivalence e0.symm haRep
    exact HodgeAtoms.Stack.isRepresentableWith_of_iso hiso hcomp
  -- Step 4: over an etale cover from `hvSurj`, the inclusion has closed-immersion reps.
  have key_local : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans Z.toSchPseudofunctor),
      ∃ (R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T),
        ∀ a : R.I₀, ∃ R' : SpaceRep P.ι ((schemeStackMap (R.f a)).vcomp t),
          MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R'.toBase := by
    intro T t
    -- The point of `Z` over `T` classified by `t`, and the étale cover from `hvSurj`.
    set zT : fibre(Z, T) := (t.app ⟨op T⟩).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T)).symm (𝟙 T)) with hzT
    obtain ⟨R, hRcov⟩ := (SmoothArtin.localClosure_saturatedImages_iff v
      ((π.app ⟨op T⟩).toFunctor.obj zT)).mp (hvSurj T _)
    choose i hi using hRcov
    refine ⟨R, fun a ↦ ?_⟩
    obtain ⟨y, ⟨e⟩⟩ := (saturatedImage_prop_iff _ _ _).mp (hi a)
    set za : fibre(Z, R.X a) := restrict(Z, R.f a, zT) with hza
    have enat : ((π.app ⟨op (R.X a)⟩).toFunctor.obj za) ≅
        restrict(X, R.f a, ((π.app ⟨op T⟩).toFunctor.obj zT)) :=
      (Cat.Hom.toNatIso (π.naturality (R.f a).op.toLoc)).app zT
    let pa : (Zᵢ (i a)).toSchPseudofunctor.obj ⟨op (R.X a)⟩ := ⟨za, y, enat ≪≫ e.symm⟩
    let u : (schemeStack (R.X a)).toSchPseudofunctor ⟶
        (Zᵢ (i a)).toSchPseudofunctor :=
      (StackInGroupoids.yonedaEquiv (R.X a) (Zᵢ (i a))).inverse.obj pa
    -- Rep of `snd` at `u` from step 3, transferred to a rep of `P.ι` at `u ≫ r i`.
    obtain ⟨R', hR'⟩ := (key_snd (i a)).2.2 (R.X a) u
    have hF : ∀ b, (twoFibreProductSndComparisonFunctor P.ι (r (i a)) u b).IsEquivalence :=
      fun b ↦ twoFibreProductSndComparisonFunctor_isEquivalence P.ι (r (i a)) u b
    haveI : ∀ b, (twoFibreProductSndComparisonFunctor P.ι (r (i a)) u b).IsEquivalence := hF
    have hGkey : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b'),
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} P.ι (r (i a))) u).map w.toLoc).toFunctor ⋙
          (Functor.asEquivalence (twoFibreProductSndComparisonFunctor P.ι (r (i a)) u b')).inverse ≅
        (Functor.asEquivalence (twoFibreProductSndComparisonFunctor P.ι (r (i a)) u b)).inverse ⋙
          ((TauCeti.Stack.twoFiberProduct.{u + 1, u} P.ι (u.vcomp (r (i a)))).map w.toLoc).toFunctor := by
      intro b b' w
      let E (b : Scheme.{u}ᵒᵖ) :=
        Functor.asEquivalence (twoFibreProductSndComparisonFunctor P.ι (r (i a)) u b)
      calc ((TauCeti.Stack.twoFiberProduct.{u + 1, u}
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} P.ι (r (i a))) u).map w.toLoc).toFunctor ⋙
            (E b').inverse
          ≅ ((E b).inverse ⋙ (E b).functor) ⋙
              ((TauCeti.Stack.twoFiberProduct.{u + 1, u}
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} P.ι (r (i a))) u).map w.toLoc).toFunctor ⋙
              (E b').inverse :=
            (Functor.leftUnitor _).symm ≪≫
              Functor.isoWhiskerRight (E b).counitIso.symm _ ≪≫
              (Functor.associator _ _ _).symm
        _ ≅ (E b).inverse ⋙
              (((TauCeti.Stack.twoFiberProduct.{u + 1, u} P.ι (u.vcomp (r (i a)))).map w.toLoc).toFunctor ⋙
                (E b').functor) ⋙ (E b').inverse :=
            Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerLeft _
                (Functor.isoWhiskerRight (twoFibreProductSndComparisonFunctor_naturality
                  P.ι (r (i a)) u w).symm _)
        _ ≅ (E b).inverse ⋙
              ((TauCeti.Stack.twoFiberProduct.{u + 1, u} P.ι (u.vcomp (r (i a)))).map w.toLoc).toFunctor :=
            Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft _ (E b').unitIso.symm ≪≫ Functor.rightUnitor _)
    let R'' : SpaceRep P.ι (u.vcomp (r (i a))) :=
      { space := R'.space
        isAlgebraicSpace := R'.isAlgebraicSpace
        equiv := fun b ↦ R'.equiv b ⋙
          (Functor.asEquivalence (twoFibreProductSndComparisonFunctor P.ι (r (i a)) u b)).inverse
        isEquivalence := fun b ↦ by
          haveI := hF b
          exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
            (R'.isEquivalence b)
            (CategoryTheory.Equivalence.isEquivalence_inverse _)
        naturality := fun {b b'} w ↦
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R'.naturality w) _ ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R'.equiv b) (hGkey w) ≪≫
            (Functor.associator _ _ _).symm }
    have htoBase : R''.toBase = R'.toBase := by
      ext b x
      show R''.toBase.app b x = R'.toBase.app b x
      rw [SpaceRep.toBase_app R'' b x, SpaceRep.toBase_app R' b x]
      exact Pseudofunctor.ofPresheaf.eq_of_hom (eqToHom
        (twoFibreProductSndComparisonFunctor_obj_snd P.ι (r (i a)) u b _).symm ≫
        (((Functor.asEquivalence
          (twoFibreProductSndComparisonFunctor P.ι (r (i a)) u b)).counitIso).hom.app
          ((R'.equiv b).obj (show ULift.{u + 1} (Discrete (R''.space.obj b)) from ⟨⟨x⟩⟩))).snd)
    have hclosed'' : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
        R''.toBase := htoBase.symm ▸ hR'
    -- The two tests are isomorphic, both classifying the point `za`.
    have hiso1 : u ≫ r (i a) ≅ schemeStackMap (R.f a) ≫ t := by
      have hpt : ∀ {S T : Scheme.{u}} (f : S ⟶ T) {b : Scheme.{u}ᵒᵖ} (ψ : b.unop ⟶ S),
          ((schemeStackMap f).app ⟨b⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b).symm ψ) =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm (ψ ≫ f) := by
        intro S T f b ψ
        rw [HodgeAtoms.schemeStackMap_def]
        refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective ?_
        rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
          Equiv.apply_symm_apply]
        rfl
      have e1 : (StackInGroupoids.yonedaEquiv (R.X a) Z).functor.obj (u.vcomp (r (i a))) ≅ za := by
        show ((r (i a)).app ⟨op (R.X a)⟩).toFunctor.obj
            ((u.app ⟨op (R.X a)⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (R.X a)) (op (R.X a))).symm
                (𝟙 (R.X a)))) ≅ za
        have hc := Iso.mk
          (((StackInGroupoids.yonedaEquiv (R.X a) (Zᵢ (i a))).counitIso).hom.app pa)
          (((StackInGroupoids.yonedaEquiv (R.X a) (Zᵢ (i a))).counitIso).inv.app pa)
          (by simp only [← NatTrans.comp_app,
            (StackInGroupoids.yonedaEquiv (R.X a) (Zᵢ (i a))).counitIso.hom_inv_id, NatTrans.id_app])
          (by simp only [← NatTrans.comp_app,
            (StackInGroupoids.yonedaEquiv (R.X a) (Zᵢ (i a))).counitIso.inv_hom_id, NatTrans.id_app])
        exact ((r (i a)).app ⟨op (R.X a)⟩).toFunctor.mapIso hc
      have e2 : (StackInGroupoids.yonedaEquiv (R.X a) Z).functor.obj
          ((schemeStackMap (R.f a)).vcomp t) ≅ za := by
        show (t.app ⟨op (R.X a)⟩).toFunctor.obj
            (((schemeStackMap (R.f a)).app ⟨op (R.X a)⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (R.X a)) (op (R.X a))).symm
                (𝟙 (R.X a)))) ≅ za
        rw [hpt (R.f a) (𝟙 (R.X a)), Category.id_comp]
        exact (Cat.Hom.toNatIso (t.naturality (R.f a).op.toLoc)).app
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T)).symm (𝟙 T))
      exact (StackInGroupoids.yonedaEquiv (R.X a) Z).fullyFaithfulFunctor.preimageIso (e1 ≪≫ e2.symm)
    exact SpaceRep.iso_congr_point
      (P := fun _ _ q ↦ MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q)
      hiso1 R'' hclosed''
  -- Step 5: etale descent of the representation, keeping the closed-immersion property.
  have key_descend : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans Z.toSchPseudofunctor),
      ∃ R' : SpaceRep P.ι t,
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R'.toBase :=
    closedSubstack_etale_descent_poset_descend_closed_immersion_etale_descent
      hX hZ p π U s v hvOver hvEtale hvSurj D hA key_local
  refine ⟨?_, Z.isGroupoid, fun T t ↦ key_descend T t⟩
  intro b
  exact objectProperty_fullsubcategory_isGroupoid Z P b

end HodgeAtoms.IntrinsicConeDescent
