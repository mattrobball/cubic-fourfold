module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_presentation_alg_space_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_presentation_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q_v0
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.cartesian
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_open_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_presentation
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.InvariantAffineOpenQuasiFinite
import StacksFrontier.AlgebraicGeometry.Groupoids.More.Properties.FiniteGroupoidThickening
import StacksFrontier.AlgebraicGeometry.Quot.NumericalSubstackLocus
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Pullback presentation and saturated pieces for Tag 0DUS
(`coarseInduced_etale_of_wellNighAffineTarget_pieces`), single-chart form: the base
change `P` of the well-nigh affine presentation `v` of `Y` along the representable
étale separated morphism `h : Y' → Y` is a scheme, étale and separated over the affine
`V`, its map `vP : h_P → Y'` has 2-fibre product with every test object represented by a
scheme finite, flat, locally of finite presentation and surjective over the test scheme,
and `P` is covered by saturated affine opens `A k`, each cutting out an open substack
`O k` of `Y'` in a 2-cartesian square over `vP` so that `h_{A k} → O k` is finite, flat,
locally of finite presentation and surjective. This is Steps 1–4 of Stacks Project
Tag 0DUS (Lemma 106.13.7) with one chart in place of the double chart. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_well_nigh_affine_target_pieces_presentation"]
theorem coarseInduced_etale_of_wellNighAffineTarget_pieces_presentation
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
    ∃ (P : Scheme.{u}) (gP : P ⟶ V), Etale gP ∧ IsSeparated gP ∧
      ∃ (vP : StackInGroupoids.Hom (schemeStack P) Y'),
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y'),
          ∃ (R : SpaceRep vP t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
            e.hom ≫ R.toBase = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) ∧
        HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) vP
          (ofPresheafHom (yoneda.map gP)) h v ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (vP.vcomp h) ((ofPresheafHom (yoneda.map gP)).vcomp v)) ∧
        ∃ (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k))
          (ι : ∀ k, A k ⟶ P),
          (∀ k, IsOpenImmersion (ι k)) ∧
          (∀ x : P.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x) ∧
          (∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
            Nonempty
              ((((ofPresheafHom (yoneda.map u₁)).vcomp vP).app
                  ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
                (((ofPresheafHom (yoneda.map u₂)).vcomp vP).app
                  ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
            ((∃ w : T ⟶ A k, w ≫ ι k = u₁) ↔ ∃ w : T ⟶ A k, w ≫ ι k = u₂)) ∧
          ∃ (O : K → StackInGroupoids.{u})
            (o : ∀ k, StackInGroupoids.Hom (O k) Y')
            (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k)),
            (∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) (a k)
              (ofPresheafHom (yoneda.map (ι k))) (o k) vP) ∧
            (∀ k (T : Scheme.{u})
              (t : StackInGroupoids.Hom (schemeStack T) Y'),
              ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u})
                (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
                e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p) ∧
            (∀ k (T : Scheme.{u})
              (t : StackInGroupoids.Hom (schemeStack T) (O k)),
              ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u})
                (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
                e.hom ≫ R.toBase = yoneda.map p ∧
                IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) := by
  classical
  have hv_rep : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := Y.toSchPseudofunctor) v :=
    ⟨(schemeStack V).isGroupoid, Y.isGroupoid, fun T t => by
      obtain ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩ := hv T t
      exact ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩⟩
  -- Step 1: Base change of `v` along `h : Y' → Y` is represented by a scheme `P`
  -- étale and separated over `V`, with a 2-cartesian square.
  obtain ⟨R₁, hR₁_et⟩ := hh_et.2.2 V v
  obtain ⟨R₂, hR₂_sep⟩ := hh_sep.2.2 V v
  obtain ⟨eR, heR⟩ := space_representation_iso_over_base R₁ R₂
  have hR₂_et : HoldsViaSome @Etale R₂.toBase := by
    obtain ⟨π, hπ⟩ := hR₁_et
    refine ⟨⟨π.U, π.a ≫ eR.hom, π.isEtaleAtlas.comp_iso eR⟩, ?_⟩
    simpa [Category.assoc, heR] using hπ
  obtain ⟨P, eS, gP, hq, hq_et, hq_sep⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartPresentation_algSpaceScheme
      V R₂.space R₂.isAlgebraicSpace R₂.toBase hR₂_et hR₂_sep
  -- The strong transformation from the discrete pseudofunctor of `R₂.space` to the
  -- 2-fibre product `Y' ×_Y h_V` given by `R₂.equiv`, with naturality `R₂.naturality`.
  let Φ : Pseudofunctor.ofPresheaf.{u + 1} R₂.space ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} h v :=
    { app X := (R₂.equiv X.as).toCatHom
      naturality f := Cat.Hom.isoMk (R₂.naturality f.as)
      naturality_naturality η := by
        obtain rfl := LocallyDiscrete.eq_of_hom η
        obtain rfl := Subsingleton.elim η (𝟙 _)
        rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
        exact Bicategory.id_whiskerRight_comp_eq_comp_whiskerLeft_id _ _ _ _ _
      naturality_id X := by
        ext k
        exact (R₂.subsingleton_hom X.as _ _).elim _ _
      naturality_comp f g := by
        ext k
        exact (R₂.subsingleton_hom _ _ _).elim _ _ }
  -- The second projection of `Φ` is the projection `R₂.toBase` of the representation.
  haveI hdisc : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ,
      CategoryTheory.IsDiscrete (((schemeStack V).toSchPseudofunctor).obj T) :=
    fun T => inferInstanceAs (CategoryTheory.IsDiscrete ((Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj V)).obj T))
  let isoSnd : @Iso (Pseudofunctor.ofPresheaf.{u + 1} R₂.space ⟶
        (schemeStack V).toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (Φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h v))
      (ofPresheafHom R₂.toBase :
        Pseudofunctor.ofPresheaf.{u + 1} R₂.space ⟶ (schemeStack V).toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun X => Cat.Hom.isoMk (show
        (((Φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h v)).app X).toFunctor ≅
          (((ofPresheafHom R₂.toBase :
            Pseudofunctor.ofPresheaf.{u + 1} R₂.space ⟶
              (schemeStack V).toSchPseudofunctor)).app X).toFunctor) from
        NatIso.ofComponents
          (fun k => Pseudofunctor.ofPresheaf.isoMk (by
            obtain ⟨⟨x⟩⟩ := k
            exact (R₂.toBase_app X.as x).symm))
          (fun _ => Subsingleton.elim _ _)))
      (fun _ => by ext k; exact Subsingleton.elim _ _)
  have eqSnd : Φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h v) =
      (ofPresheafHom R₂.toBase :
        Pseudofunctor.ofPresheaf.{u + 1} R₂.space ⟶ (schemeStack V).toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete isoSnd
  -- The induced map `h_P → Y' ×_Y h_V`.
  let mA : (schemeStack P).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} h v :=
    (ofPresheafHom eS.hom).vcomp Φ
  -- Its composite with the second projection is `h_gP`, by `hq`.
  have eqmASnd : mA.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h v) =
      (ofPresheafHom (yoneda.map gP) :
        Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P) ⟶
          (schemeStack V).toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      ((Pseudofunctor.StrongTrans.associator (ofPresheafHom eS.hom) Φ
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h v)) ≪≫
        Bicategory.whiskerLeftIso (ofPresheafHom eS.hom)
          (eqToIso eqSnd) ≪≫
        (Pseudofunctor.ofPresheafMapComp eS.hom R₂.toBase).symm ≪≫
        eqToIso (congrArg Pseudofunctor.ofPresheafMap hq))
  have hmA : ∀ b : Scheme.{u}ᵒᵖ, ((mA.app ⟨b⟩).toFunctor).IsEquivalence := by
    intro b
    haveI hΦ : (Φ.app ⟨b⟩).toFunctor.IsEquivalence := by
      haveI := R₂.isEquivalence b
      exact inferInstanceAs (R₂.equiv b).IsEquivalence
    have hinj : Function.Injective (eS.hom.app b) := by
      intro x y hxy
      have h2 := congrArg (eS.inv.app b) hxy
      simpa using h2
    haveI hE : ((ofPresheafHom eS.hom).app ⟨b⟩).toFunctor.IsEquivalence := by
      constructor
      · exact ⟨fun _ => Discrete.hom_eq⟩
      · exact (Pseudofunctor.full_ofPresheafMap_app_iff eS.hom ⟨b⟩).2 hinj
      · refine ⟨fun z => ?_⟩
        obtain ⟨⟨y⟩⟩ := z
        refine ⟨⟨⟨eS.inv.app b y⟩⟩, ⟨Pseudofunctor.ofPresheaf.isoMk (by
          show eS.hom.app b (eS.inv.app b y) = y
          simp)⟩⟩
    have heq : (mA.app ⟨b⟩).toFunctor =
        ((ofPresheafHom eS.hom).app ⟨b⟩).toFunctor ⋙ (Φ.app ⟨b⟩).toFunctor :=
      rfl
    rw [heq]
    exact @CategoryTheory.Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hE hΦ
  have eqmASnd' : mA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h v =
      (ofPresheafHom (yoneda.map gP) :
        (schemeStack P).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor) :=
    eqmASnd
  let vP : StackInGroupoids.Hom (schemeStack P) Y' :=
    mA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h v)
  have hid : ∀ {F G : SchPseudofunctor.{u}} (η : F ⟶ G),
      (Pseudofunctor.StrongTrans.id F).vcomp η = η := by
    intro F G η
    have hnat : ∀ {a b} (f : a ⟶ b) (x : F.obj a),
        (((Pseudofunctor.StrongTrans.id F).vcomp η).naturality f).hom.toNatTrans.app x =
          (η.naturality f).hom.toNatTrans.app x := by
      intro a b f x
      show ((((Pseudofunctor.StrongTrans.id F : F ⟶ F) ≫ η).naturality f).hom.toNatTrans.app x) =
        (η.naturality f).hom.toNatTrans.app x
      have hidnat : ((Pseudofunctor.StrongTrans.id F).naturality f).hom.toNatTrans.app x =
          𝟙 (((F.map f).toFunctor).obj x) := by
        show (((ρ_ (F.map f)) ≪≫ (λ_ (F.map f)).symm).hom.toNatTrans.app x) =
          𝟙 (((F.map f).toFunctor).obj x)
        simp
      rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, hidnat]
      change (η.app b).toFunctor.map (𝟙 (((F.map f).toFunctor).obj x)) ≫
          (η.naturality f).hom.toNatTrans.app x =
        (η.naturality f).hom.toNatTrans.app x
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
    obtain ⟨app, nat, hn, hi, hc⟩ := η
    change (⟨((Pseudofunctor.StrongTrans.id F).vcomp ⟨app, nat, hn, hi, hc⟩).app,
      ((Pseudofunctor.StrongTrans.id F).vcomp ⟨app, nat, hn, hi, hc⟩).naturality,
      ((Pseudofunctor.StrongTrans.id F).vcomp ⟨app, nat, hn, hi, hc⟩).naturality_naturality,
      ((Pseudofunctor.StrongTrans.id F).vcomp ⟨app, nat, hn, hi, hc⟩).naturality_id,
      ((Pseudofunctor.StrongTrans.id F).vcomp ⟨app, nat, hn, hi, hc⟩).naturality_comp⟩ :
        Pseudofunctor.StrongTrans F G) = ⟨app, nat, hn, hi, hc⟩
    congr 1
    funext a b f
    apply Iso.ext
    ext x
    exact hnat f x
  have hapex : @HodgeAtoms.Stack.IsTwoCartesian (schemeStack P)
      (twoFibreProductStack h v) (schemeStack V) (schemeStack V) mA
      (ofPresheafHom (yoneda.map gP))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h v)
      (Pseudofunctor.StrongTrans.id (schemeStack V).toSchPseudofunctor) := by
    refine ⟨{ isGroupoidValued_source := (twoFibreProductStack h v).isGroupoid
              isGroupoidValued_target := (schemeStack V).isGroupoid
              isGroupoidValued_base := (schemeStack V).isGroupoid
              apex := (schemeStack P).toSchPseudofunctor
              fst := mA
              snd := ofPresheafHom (yoneda.map gP)
              comm := eqToIso eqmASnd ≪≫ (ρ_ (ofPresheafHom (yoneda.map gP))).symm
              isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
    haveI hid2 : (((Pseudofunctor.StrongTrans.id
        (schemeStack V).toSchPseudofunctor).app ⟨b⟩).toFunctor).IsEquivalence := by
      change (CategoryTheory.Functor.id
        ((schemeStack V).toSchPseudofunctor.obj ⟨b⟩)).IsEquivalence
      infer_instance
    refine @CategoryTheory.Functor.isEquivalence_of_comp_right _ _ _ _ _ _ _
      (CategoryTheory.Limits.CategoricalPullback.π₁
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h v).app ⟨b⟩).toFunctor
        (((Pseudofunctor.StrongTrans.id
          (schemeStack V).toSchPseudofunctor).app ⟨b⟩).toFunctor)) ?_ ?_
    · exact CategoryTheory.Limits.CategoricalPullback.isEquivalence_π₁ _ _
    · change ((mA.app ⟨b⟩).toFunctor).IsEquivalence
      exact hmA b
  have hcart : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) vP
      (ofPresheafHom (yoneda.map gP)) h v :=
    isTwoCartesian_paste_left (stackTwoFibreProductCartesianCell_isTwoCartesian h v)
      hapex rfl (hid v).symm
  have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vP.vcomp h) ((ofPresheafHom (yoneda.map gP)).vcomp v)) := by
    obtain ⟨e⟩ := hcart.twoCell
    exact ⟨e.hom.as⟩
  have hs_rep : IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := Y'.toSchPseudofunctor) vP :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_presentationProperties
      Y V hV v hv_rep Y' h P gP vP hcart
  -- Step 2: Finite locally free groupoid scheme `G` on `P` representing `vP`-isomorphisms.
  obtain ⟨B, G, eU, hfin_source, hfin_target, hrep⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartPresentation_groupoid Y' P vP (fun T t => by
      obtain ⟨R, Z, e, p, hp, hfin, hflat, hlfp, _⟩ := hs_rep.2.2 T t
      exact ⟨R, Z, e, p, hp, hfin, hflat, hlfp⟩)
  have : Stacks.Morphisms.IsFiniteLocallyFree G.source.left := hfin_source
  have : Stacks.Morphisms.IsFiniteLocallyFree G.target.left := hfin_target
  have : IsAffine V := hV
  have : Etale gP := hq_et
  have : IsSeparated gP := hq_sep
  have : Etale (eU.hom ≫ gP) := inferInstance
  have : IsSeparated (eU.hom ≫ gP) := inferInstance
  have : LocallyQuasiFinite (eU.hom ≫ gP) := inferInstance
  have : LocallyOfFiniteType (eU.hom ≫ gP) := inferInstance
  -- Step 3: Cover `P` by `vP`-saturated affine opens indexed by `K = P.carrier`.
  have hcover : ∀ x : P.carrier,
      ∃ Wopen : G.objects.left.Opens,
        Stacks.Groupoids.IsInvariantOpen G Wopen ∧
        IsAffineOpen Wopen ∧
        eU.inv.base x ∈ Wopen := fun x =>
    Stacks.AlgebraicGeometry.GroupoidScheme.exists_isInvariantOpen_isAffineOpen_mem_of_quasiFinite
      G (eU.hom ≫ gP) (eU.inv.base x)
  choose Wopen hWinv hWaff hxW using hcover
  let K : Type u := P.carrier
  let A : K → Scheme.{u} := fun k => (Wopen k).toScheme
  let hA : ∀ k, IsAffine (A k) := fun k => hWaff k
  let ι : ∀ k, A k ⟶ P := fun k => (Wopen k).ι ≫ eU.hom
  have hι_open : ∀ k, IsOpenImmersion (ι k) := fun k => inferInstance
  have hι_cov : ∀ x : P.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x := by
    intro x
    refine ⟨x, ⟨eU.inv.base x, hxW x⟩, ?_⟩
    change eU.hom.base (eU.inv.base x) = x
    have hcomp : (eU.inv ≫ eU.hom).base x = x := by
      rw [eU.inv_hom_id]
      rfl
    exact hcomp
  have hsat : ∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp vP).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp vP).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ A k, w ≫ ι k = u₁) ↔ ∃ w : T ⟶ A k, w ≫ ι k = u₂) := by
    intro k T u₁ u₂ hiso
    have key : ∀ u : T ⟶ P,
        (∃ w : T ⟶ A k, w ≫ ι k = u) ↔
          Set.range ⇑(u ≫ eU.inv) ⊆ ↑(Wopen k) := by
      intro u
      rw [← Stacks.AlgebraicGeometry.Scheme.Opens.exists_comp_ι_eq_iff_range_subset (Wopen k)
        (u ≫ eU.inv)]
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨w, by rw [← hw]; simp [ι, Category.assoc]⟩
      · rintro ⟨l, hl⟩
        exact ⟨l, by rw [← Category.assoc, hl]; simp [Category.assoc]⟩
    rw [key u₁, key u₂]
    obtain ⟨wR, hw1, hw2⟩ := hrep T u₁ u₂ hiso
    have hinv := fun r => Stacks.AlgebraicGeometry.mem_invariantSet_source_iff_target G (hWinv k) r
    have e1 : ∀ θ : T, (u₁ ≫ eU.inv).base θ = G.source.left.base (wR.base θ) := by
      intro θ; rw [← hw1]; rfl
    have e2 : ∀ θ : T, (u₂ ≫ eU.inv).base θ = G.target.left.base (wR.base θ) := by
      intro θ; rw [← hw2]; rfl
    constructor
    · intro hsub x hx
      obtain ⟨θ, hθ⟩ := hx
      rw [← hθ, e2 θ]
      exact (hinv (wR.base θ)).mp (hsub ⟨θ, by rw [e1 θ]⟩)
    · intro hsub x hx
      obtain ⟨θ, hθ⟩ := hx
      rw [← hθ, e1 θ]
      exact (hinv (wR.base θ)).mpr (hsub ⟨θ, by rw [e2 θ]⟩)
  -- Step 4: Construct the open substacks `O k` of `Y'` for each saturated affine open `A k`.
  have hsubstack : ∀ k : K,
      ∃ (Ok : StackInGroupoids.{u})
        (ok : StackInGroupoids.Hom Ok Y')
        (ak : StackInGroupoids.Hom (schemeStack (A k)) Ok),
        HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) ak
          (ofPresheafHom (yoneda.map (ι k))) ok vP ∧
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y'),
          ∃ (R : SpaceRep ok t) (Z : Scheme.{u})
            (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
            e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p) ∧
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Ok),
          ∃ (R : SpaceRep ak t) (Z : Scheme.{u})
            (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
            e.hom ≫ R.toBase = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) := by
    intro k
    have : (invariantAffineOpenQ Y' P vP (A k) (ι k)).IsClosedUnderMapObj :=
      invariantAffineOpenQ_isClosedUnderMapObj Y' P vP (A k) (ι k)
    have hStack := invariantAffineOpenQ_fullsubcategory_isStack Y' P vP (A k) (ι k) (hι_open k)
    have hV0 : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (y : (schemeStack (A k)).toSchPseudofunctor.obj a),
        (invariantAffineOpenQ Y' P vP (A k) (ι k)).prop a
          ((((ofPresheafHom (yoneda.map (ι k))).vcomp vP).app a).toFunctor.obj y) :=
      fun a y => invariantAffineOpenQ_of_v0 Y' P vP (A k) (ι k) (hsat k) a y
    let Ok : StackInGroupoids.{u} :=
      ⟨(invariantAffineOpenQ Y' P vP (A k) (ι k)).fullsubcategory,
        objectProperty_fullsubcategory_isGroupoid Y' (invariantAffineOpenQ Y' P vP (A k) (ι k)),
        hStack⟩
    let ok : StackInGroupoids.Hom Ok Y' := (invariantAffineOpenQ Y' P vP (A k) (ι k)).ι
    let ak : StackInGroupoids.Hom (schemeStack (A k)) Ok :=
      HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift (G := schemeStack (A k))
        (invariantAffineOpenQ Y' P vP (A k) (ι k)) hStack
        ((ofPresheafHom (yoneda.map (ι k))).vcomp vP) hV0
    have hcart_k : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) ak
        (ofPresheafHom (yoneda.map (ι k))) ok vP := by
      have : AlgebraicGeometry.IsOpenImmersion (ι k) := hι_open k
      have : Mono (ι k) := AlgebraicGeometry.IsOpenImmersion.mono (ι k)
      exact invariantAffineOpenSubstackData_cartesian Y' P vP (A k) (ι k) hStack hV0
    have hfac : ∀ (T : Scheme.{u}) (y : Ok.toSchPseudofunctor.obj ⟨op T⟩)
        (S' : Scheme.{u}) (g : S' ⟶ T) (u : S' ⟶ P),
        Nonempty (((ok.app ⟨op S'⟩).toFunctor.obj
            ((Ok.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)) ≅
          (((ofPresheafHom (yoneda.map u)).vcomp vP).app
            ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) →
        ∃ w : S' ⟶ A k, w ≫ ι k = u := by
      intro T y S' g u hIso
      have h2 : Nonempty (((Y'.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y.obj) ≅
          (((ofPresheafHom (yoneda.map u)).vcomp vP).app
            ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) := hIso
      exact (invariantAffineOpenQ_prop.mp y.property) S' g u h2
    have hlift : ∀ (T : Scheme.{u}) (x : Y'.toSchPseudofunctor.obj ⟨op T⟩),
        (∀ (S' : Scheme.{u}) (g : S' ⟶ T) (u : S' ⟶ P),
          Nonempty (((Y'.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ≅
            (((ofPresheafHom (yoneda.map u)).vcomp vP).app
              ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) →
          ∃ w : S' ⟶ A k, w ≫ ι k = u) →
        ∃ y : Ok.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty (((ok.app ⟨op T⟩).toFunctor.obj y) ≅ x) := by
      intro T x hx
      exact ⟨⟨x, invariantAffineOpenQ_prop.mpr hx⟩, ⟨Iso.refl _⟩⟩
    have ho_rep :=
      wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstack_openImmersion
        Y' P vP hs_rep (A k) (ι k) (hι_open k) (hsat k) Ok ok ak hcart_k hfac hlift
    have ha_rep :=
      wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstack_presentation
        Y' P vP hs_rep (A k) (ι k) Ok ok ak hcart_k
    refine ⟨Ok, ok, ak, hcart_k, ?_, ?_⟩
    · intro T t
      obtain ⟨R, Z, e, p, hp, hopen⟩ := ho_rep.2.2 T t
      exact ⟨R, Z, e, p, hp, hopen⟩
    · intro T t
      obtain ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩ := ha_rep.2.2 T t
      exact ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩
  choose O o a hcart_O ho_O ha_O using hsubstack
  refine ⟨P, gP, hq_et, hq_sep, vP, ?_, hcart, hmod, K, A, hA, ι, hι_open, hι_cov, hsat,
    O, o, a, hcart_O, ho_O, ha_O⟩
  intro T t
  obtain ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩ := hs_rep.2.2 T t
  exact ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩

end HodgeAtoms.Stack
