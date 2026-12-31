module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.covering_sieve_epimorphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.ringHomFlat_of_iso_commSquare
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_surjective_geom_point_lift
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_lift
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.filtered_colimit_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_point_etale_fiber_value_ext
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber.api
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import TauCeti.AlgebraicGeometry.RationalPoint.Image
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product

@[expose] public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-! ### Part 1: Algebraic-geometry and discrete-groupoid helpers -/

private lemma flat_of_comp_etale {A B C : Scheme.{u}} (f : A ⟶ B) (u : B ⟶ C)
    [Etale u] [AlgebraicGeometry.Flat (f ≫ u)] : AlgebraicGeometry.Flat f := by
  let p₁ : pullback (f ≫ u) u ⟶ A := pullback.fst (f ≫ u) u
  let p₂ : pullback (f ≫ u) u ⟶ B := pullback.snd (f ≫ u) u
  have : Etale p₁ :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (f ≫ u) u).flip inferInstance
  have : AlgebraicGeometry.Flat p₂ :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (f ≫ u) u) inferInstance
  let s : A ⟶ pullback (f ≫ u) u := pullback.lift (𝟙 A) f (Category.id_comp _)
  have hs₁ : s ≫ p₁ = 𝟙 A := pullback.lift_fst _ _ _
  have : Etale (s ≫ p₁) := hs₁.symm ▸ inferInstance
  have : Etale s := Etale.of_comp (f := s) p₁
  have : AlgebraicGeometry.Flat s :=
    (Etale.iff_flat_and_formallyUnramified (f := s)).1 inferInstance |>.1
  have hfac : s ≫ p₂ = f := pullback.lift_snd _ _ _
  rw [← hfac]
  infer_instance

private lemma globalFunctionsMap_flat_of_affine_flat {V' U' : Scheme.{u}} (f' : V' ⟶ U')
    [IsAffine V'] [IsAffine U'] [AlgebraicGeometry.Flat f'] :
    RingHom.Flat (globalFunctionsMap (yoneda.map f')) := by
  have hflat : RingHom.Flat f'.appTop.hom := Scheme.Hom.flat_appTop f'
  have hsq : f'.appTop.hom.comp (representedGlobalSectionsEvaluation U').toRingHom =
      (representedGlobalSectionsEvaluation V').toRingHom.comp
        (globalFunctionsMap (yoneda.map f')) := by
    ext s
    rw [RingHom.comp_apply, RingHom.comp_apply]
    change Scheme.Γ.map f'.op (s.1 (Functor.elementsMk (yoneda.obj U') (op U') (𝟙 U'))) =
      (globalFunctionsMap (yoneda.map f') s).1 (Functor.elementsMk (yoneda.obj V') (op V') (𝟙 V'))
    rw [globalFunctionsMap_apply_val]
    exact s.2 (j := Functor.elementsMk (yoneda.obj U') (op U') (𝟙 U'))
      (j' := Functor.elementsMk (yoneda.obj U') (op V') (𝟙 V' ≫ f'))
      { hom := f'.op, map_val := by simp }
  exact ringHomFlat_of_iso_commSquare (globalFunctionsMap (yoneda.map f')) f'.appTop.hom
    (representedGlobalSectionsEvaluation U') (representedGlobalSectionsEvaluation V') hsq hflat

private lemma shrink_to_affineOpen {K : Type u} [Field K] {S : Scheme.{u}}
    (pt : Spec (CommRingCat.of K) ⟶ S) :
    ∃ (W : S.Opens) (_ : IsAffine W.toScheme) (pt' : Spec (CommRingCat.of K) ⟶ W.toScheme),
      pt' ≫ W.ι = pt := by
  let k₀ : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  obtain ⟨W, hWaff, hmem, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := pt k₀) trivial
  have hrange : Set.range pt ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have hz : z = k₀ := Subsingleton.elim z k₀
    rw [hz]
    exact hmem
  have : IsAffine W.toScheme := hWaff
  exact ⟨W, hWaff, IsOpenImmersion.lift W.ι pt hrange, IsOpenImmersion.lift_fac _ _ _⟩

private lemma ulift_discrete_eq' {α : Type u} (x : ULift.{u + 1} (Discrete α)) :
    x = ULift.up (Discrete.mk x.down.as) := by
  cases x with | up x =>
  cases x with | mk x => rfl

private lemma discrete_hom_eq_eqToHom' {α : Type u}
    {a b : ULift.{u + 1} (Discrete α)} (h : a ⟶ b) (heq : a = b) :
    h = eqToHom heq := by
  subst heq
  exact Subsingleton.elim _ _

/-! ### Part 2: Flat étale charts with a global section-pair 2-isomorphism -/

private lemma flatEtaleCharts_with_sectionPair {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X)
    (hg : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g)
    (x : GeometricPoint X') :
    ∃ (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) a)
      (V : Scheme.{u}) (b : StackInGroupoids.Hom (schemeStack V) X')
      (_ : IsRepresentableWith (HoldsViaSome @Etale) b)
      (f : V ⟶ U) (_ : AlgebraicGeometry.Flat f)
      (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V),
      t ≫ f = s ∧
      Nonempty ((b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) ∧
      Nonempty (@Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a)
        (Pseudofunctor.StrongTrans.vcomp b g)) := by
  let T : Scheme.{u} := Spec (CommRingCat.of x.K)
  obtain ⟨U, a, haEt, haSurj⟩ := hX.exists_etale_atlas
  let gx : StackInGroupoids.Hom (schemeStack T) X := x.point.vcomp g
  obtain ⟨y, ⟨ey⟩⟩ := etaleSurjective_geomPointLift a haEt haSurj x.K gx
  let s : T ⟶ U := yoneda.preimage (homOfStrongTrans y)
  have hs_obj : (y.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) =
      ULift.up (Discrete.mk s) := by
    have hpre : yoneda.map s = homOfStrongTrans y := yoneda.map_preimage _
    have happ := congrArg (fun φ : yoneda.obj T ⟶ yoneda.obj U => φ.app (op T) (𝟙 T)) hpre
    have hs1 : (yoneda.map s).app (op T) (𝟙 T) = s := Category.id_comp s
    have h2 : pt (yoneda.obj U) ((y.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) = s :=
      happ.symm.trans hs1
    rcases h : (y.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) with ⟨⟨s'⟩⟩
    rw [h] at h2
    exact congrArg (fun z => ULift.up (Discrete.mk z)) h2
  let es : (a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk s)) ≅
      (g.app ⟨op T⟩).toFunctor.obj
        ((x.point.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) :=
    (a.app ⟨op T⟩).toFunctor.mapIso (eqToIso hs_obj.symm) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ey ⟨op T⟩)).app
        (ULift.up (Discrete.mk (𝟙 T)))
  obtain ⟨R, π, hfFlat⟩ := hg.2.2 U a
  let V : Scheme.{u} := π.U
  let f : V ⟶ U := yoneda.preimage (π.a ≫ R.toBase)
  have hf_map : yoneda.map f = π.a ≫ R.toBase := yoneda.map_preimage _
  let Rspace : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  let pr₁ : (ofAlgSpace Rspace).toSchPseudofunctor.StrongTrans X'.toSchPseudofunctor :=
    R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g a)
  have hpr₁Et : IsRepresentableWith (HoldsViaSome @Etale) pr₁ :=
    SpaceRep.firstProjection_isRepresentableWith R X'.isGroupoid haEt
  let πHom : AlgSpace.ofScheme.obj V ⟶ Rspace := ObjectProperty.homMk π.a
  have hπEt : IsEtaleSpaceHom πHom := isEtaleSpaceHom_of_etaleAtlas πHom π.isEtaleAtlas
  let b : StackInGroupoids.Hom (schemeStack V) X' :=
    (CategoryTheory.Pseudofunctor.ofPresheafMap πHom.hom).vcomp pr₁
  have hbEt : IsRepresentableWith (HoldsViaSome @Etale) b :=
    compositionRepresentableEtale _ pr₁ ((isEtaleSpaceHom_iff _).1 hπEt) hpr₁Et
  let x₀ := (x.point.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))
  let c : Limits.CategoricalPullback (g.app ⟨op T⟩).toFunctor (a.app ⟨op T⟩).toFunctor :=
    ⟨x₀, ULift.up (Discrete.mk s), es.symm⟩
  have : (R.equiv (op T)).IsEquivalence := R.isEquivalence (op T)
  let ξObj := (R.equiv (op T)).objPreimage c
  let eξ := (R.equiv (op T)).objObjPreimageIso c
  let ξ : R.space.obj (op T) := pt R.space ξObj
  have hξObj : ξObj = ULift.up (Discrete.mk ξ) := ulift_discrete_eq' ξObj
  have hξBase : R.toBase.app (op T) ξ = s := by
    have h1 : R.toBase.app (op T) ξ = pt (yoneda.obj U) ((R.equiv (op T)).obj ξObj).snd := by
      rw [hξObj]; rfl
    exact h1.trans (hom_eq (yoneda.obj U) eξ.hom.snd)
  let ξMap : yoneda.obj T ⟶ R.space := yonedaEquiv.symm ξ
  let hr := π.isEtaleAtlas.relativelyRepresentable
  have : Etale (hr.snd ξMap) := π.isEtaleAtlas.etale_snd ξMap
  have hqSurj : Surjective (hr.snd ξMap) := π.isEtaleAtlas.surjective_snd ξMap
  have : LocallyOfFiniteType (hr.snd ξMap) := inferInstance
  obtain ⟨z₀, -⟩ := hqSurj.surj (IsLocalRing.closedPoint x.K)
  obtain ⟨w, hw, -⟩ :=
    isClosed_univ.isLocallyClosed.exists_rationalPoint_mem (hr.snd ξMap) ⟨z₀, trivial⟩
  let t : T ⟶ V := w ≫ yoneda.preimage (hr.fst ξMap)
  have hπt : π.a.app (op T) t = ξ := by
    have hmap : yoneda.map t ≫ π.a = ξMap := by
      calc yoneda.map t ≫ π.a
          = yoneda.map w ≫ (yoneda.map (yoneda.preimage (hr.fst ξMap)) ≫ π.a) := by
            rw [CategoryTheory.Functor.map_comp, Category.assoc]
        _ = yoneda.map w ≫ (hr.fst ξMap ≫ π.a) := by rw [yoneda.map_preimage]
        _ = yoneda.map w ≫ (yoneda.map (hr.snd ξMap) ≫ ξMap) := by rw [hr.w ξMap]
        _ = (yoneda.map w ≫ yoneda.map (hr.snd ξMap)) ≫ ξMap := by rw [Category.assoc]
        _ = yoneda.map (w ≫ hr.snd ξMap) ≫ ξMap := by rw [← CategoryTheory.Functor.map_comp]
        _ = ξMap := by rw [hw, CategoryTheory.Functor.map_id, Category.id_comp]
    have happ := congrArg (fun φ : yoneda.obj T ⟶ R.space => φ.app (op T) (𝟙 T)) hmap
    have hL : (yoneda.map t ≫ π.a).app (op T) (𝟙 T) = π.a.app (op T) t := by
      change π.a.app (op T) (𝟙 T ≫ t) = _
      rw [Category.id_comp]
    exact hL.symm.trans (happ.trans (Equiv.apply_symm_apply yonedaEquiv ξ))
  have htf : t ≫ f = s := by
    have happ := congrArg (fun φ : yoneda.obj V ⟶ yoneda.obj U => φ.app (op T) t) hf_map
    exact happ.trans (by
      change R.toBase.app (op T) (π.a.app (op T) t) = s
      rw [hπt, hξBase])
  have hbt : (b.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)) =
      ((R.equiv (op T)).obj ξObj).fst := by
    rw [hξObj]
    change ((R.equiv (op T)).obj (ULift.up (Discrete.mk (π.a.app (op T) t)))).fst = _
    rw [hπt]
  let ebt : (b.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅ x₀ :=
    eqToIso hbt ≪≫
      { hom := eξ.hom.fst
        inv := eξ.inv.fst
        hom_inv_id := congrArg Limits.CategoricalPullback.Hom.fst eξ.hom_inv_id
        inv_hom_id := congrArg Limits.CategoricalPullback.Hom.fst eξ.inv_hom_id }
  -- Build the global invertible modification `η_f : (ofPresheafHom (yoneda.map f)).vcomp a ≅ b.vcomp g`.
  let qR : ∀ {c : Scheme.{u}ᵒᵖ} (h : c.unop ⟶ V),
      CategoricalPullback (g.app ⟨c⟩).toFunctor (a.app ⟨c⟩).toFunctor :=
    fun {c} h => (R.equiv c).obj (ULift.up (Discrete.mk (π.a.app c h)))
  have hqR_snd : ∀ {c : Scheme.{u}ᵒᵖ} (h : c.unop ⟶ V),
      (qR h).snd = ULift.up (Discrete.mk (h ≫ f)) := by
    intro c h
    have h1 : pt (yoneda.obj U) (qR h).snd = (π.a ≫ R.toBase).app c h := rfl
    have h2 : (π.a ≫ R.toBase).app c h = h ≫ f := by rw [← hf_map]; rfl
    exact (ulift_discrete_eq' (qR h).snd).trans
      (congrArg (fun u => ULift.up (Discrete.mk u)) (h1.trans h2))
  let ηApp : ∀ (c : Scheme.{u}ᵒᵖ) (h : c.unop ⟶ V),
      ((Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a).app ⟨c⟩).toFunctor.obj
        (ULift.up (Discrete.mk h)) ≅
      ((Pseudofunctor.StrongTrans.vcomp b g).app ⟨c⟩).toFunctor.obj
        (ULift.up (Discrete.mk h)) :=
    fun c h =>
      (a.app ⟨c⟩).toFunctor.mapIso (eqToIso (hqR_snd h).symm) ≪≫ (qR h).iso.symm
  let η_f : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun c => Cat.Hom.isoMk (NatIso.ofComponents (fun h => ηApp c.as h.down.as) (by
        intro h₁ h₂ m
        cases h₁ with | up h₁ =>
        cases h₂ with | up h₂ =>
        cases h₁ with | mk h₁ =>
        cases h₂ with | mk h₂ =>
        have hh : h₁ = h₂ := Discrete.eq_of_hom m
        subst hh
        have hm : m = 𝟙 _ := rfl
        rw [hm]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id])))
      (fun {c c'} u => by
        apply Cat.Hom₂.ext
        ext h
        cases h with | up h =>
        cases h with | mk h =>
        have hπ : π.a.app c'.as (u.as.unop ≫ h) = R.space.map u.as (π.a.app c.as h) :=
          NatTrans.naturality_apply π.a u.as h
        let eNat := (R.naturality u.as).app (ULift.up (Discrete.mk (π.a.app c.as h)))
        let eEq : qR (u.as.unop ≫ h) ≅
            (R.equiv c'.as).obj (ULift.up (Discrete.mk (R.space.map u.as (π.a.app c.as h)))) :=
          eqToIso (by
            change (R.equiv c'.as).obj (ULift.up (Discrete.mk (π.a.app c'.as (u.as.unop ≫ h)))) = _
            rw [hπ])
        let eAll := eEq ≪≫ eNat
        have hw : (g.app ⟨c'.as⟩).toFunctor.map eAll.hom.fst ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g a u.as).obj (qR h)).iso.hom =
            (qR (u.as.unop ≫ h)).iso.hom ≫ (a.app ⟨c'.as⟩).toFunctor.map eAll.hom.snd := eAll.hom.w
        have htwo : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g a u.as).obj (qR h)).iso.hom =
            (g.naturality u).hom.toNatTrans.app (qR h).fst ≫
              (X.toSchPseudofunctor.map u).toFunctor.map (qR h).iso.hom ≫
                (a.naturality u).inv.toNatTrans.app (qR h).snd := by
          dsimp [TauCeti.Stack.twoFiberProduct.map, twoFibreProductCospan]
          simp
          rfl
        rw [htwo] at hw
        have hTinv : (a.naturality u).inv.toNatTrans.app (qR h).snd ≫
            (a.naturality u).hom.toNatTrans.app (qR h).snd = 𝟙 _ := by simp
        have hw_inv : (a.app ⟨c'.as⟩).toFunctor.map eAll.hom.snd ≫
            (a.naturality u).hom.toNatTrans.app (qR h).snd ≫
              (X.toSchPseudofunctor.map u).toFunctor.map (qR h).iso.inv =
            (qR (u.as.unop ≫ h)).iso.inv ≫ (g.app ⟨c'.as⟩).toFunctor.map eAll.hom.fst ≫
              (g.naturality u).hom.toNatTrans.app (qR h).fst := by
          have h1 := congrArg (fun m => (qR (u.as.unop ≫ h)).iso.inv ≫ m ≫
            (a.naturality u).hom.toNatTrans.app (qR h).snd ≫
            (X.toSchPseudofunctor.map u).toFunctor.map (qR h).iso.inv) hw
          simp only [Category.assoc] at h1
          rw [Iso.inv_hom_id_assoc] at h1
          rw [reassoc_of% hTinv, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
            CategoryTheory.Functor.map_id] at h1
          erw [Category.comp_id] at h1
          exact h1.symm
        have hnat_L : ((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a).naturality u).hom.toNatTrans.app
              (ULift.up (Discrete.mk h)) =
            (a.app ⟨c'.as⟩).toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) (Category.assoc u.as.unop h f))) ≫
            (a.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk (h ≫ f))) := by
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
          erw [Category.id_comp, Category.id_comp, Category.comp_id]
          change (a.app ⟨c'.as⟩).toFunctor.map _ ≫ _ = _
          congr 1
        have hnat_R : ((Pseudofunctor.StrongTrans.vcomp b g).naturality u).hom.toNatTrans.app
              (ULift.up (Discrete.mk h)) =
            (g.app ⟨c'.as⟩).toFunctor.map eAll.hom.fst ≫
              (g.naturality u).hom.toNatTrans.app (qR h).fst := by
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
          erw [Category.id_comp, Category.id_comp, Category.comp_id]
          change (g.app ⟨c'.as⟩).toFunctor.map
              ((b.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk h))) ≫ _ = _
          congr 1
          have hb_nat : (b.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk h)) =
              eAll.hom.fst := by
            erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
            erw [Category.id_comp, Category.id_comp, Category.comp_id]
            erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
            erw [Category.id_comp, Category.id_comp, Category.comp_id]
            have h1 : ((R.equiv c'.as).map
                (⟨hπ⟩ : (ULift.up (Discrete.mk (π.a.app c'.as (u.as.unop ≫ h)))) ⟶
                  (ULift.up (Discrete.mk (R.space.map u.as (π.a.app c.as h)))))).fst ≫
                ((R.naturality u.as).hom.app (ULift.up (Discrete.mk (π.a.app c.as h)))).fst ≫
                𝟙 _ = eAll.hom.fst := by
              rw [Category.comp_id]
              have hfst_eq : (R.equiv c'.as).map
                  (⟨hπ⟩ : (ULift.up (Discrete.mk (π.a.app c'.as (u.as.unop ≫ h)))) ⟶
                    (ULift.up (Discrete.mk (R.space.map u.as (π.a.app c.as h))))) =
                  eEq.hom := by
                have hgen : ∀ (x y : R.space.obj c'.as) (hxy : x = y),
                    (R.equiv c'.as).map (⟨hxy⟩ : ULift.up (Discrete.mk x) ⟶ ULift.up (Discrete.mk y)) =
                      eqToHom (congrArg (fun z => (R.equiv c'.as).obj (ULift.up (Discrete.mk z))) hxy) := by
                  rintro x _ rfl
                  exact CategoryTheory.Functor.map_id _ _
                exact hgen _ _ hπ
              rw [hfst_eq]
              rfl
            exact h1
          rw [hb_nat]
        have hnat_a_eq : ∀ {a₁ a₂ : ULift.{u + 1} (Discrete (c.as.unop ⟶ U))} (ha : a₁ = a₂),
            (a.naturality u).hom.toNatTrans.app a₁ ≫
              (X.toSchPseudofunctor.map u).toFunctor.map ((a.app ⟨c.as⟩).toFunctor.map (eqToHom ha)) =
            (a.app ⟨c'.as⟩).toFunctor.map
              (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u).toFunctor.map
                (eqToHom ha)) ≫
              (a.naturality u).hom.toNatTrans.app a₂ := by
          rintro a₁ _ rfl; simp
        change (ηApp c'.as (u.as.unop ≫ h)).hom ≫
            ((Pseudofunctor.StrongTrans.vcomp b g).naturality u).hom.toNatTrans.app
              (ULift.up (Discrete.mk h)) =
          ((Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a).naturality u).hom.toNatTrans.app
              (ULift.up (Discrete.mk h)) ≫
            (X.toSchPseudofunctor.map u).toFunctor.map (ηApp c.as h).hom
        dsimp only [ηApp, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        rw [hnat_L, hnat_R]
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        erw [reassoc_of% (hnat_a_eq (hqR_snd h).symm)]
        have hsd : eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) (Category.assoc u.as.unop h f)) ≫
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u).toFunctor.map
              (eqToHom (hqR_snd h).symm)) =
            eqToHom (hqR_snd (u.as.unop ≫ h)).symm ≫ eAll.hom.snd := Subsingleton.elim _ _
        rw [← CategoryTheory.Functor.map_comp_assoc, hsd, CategoryTheory.Functor.map_comp_assoc]
        erw [hw_inv]
        rfl)
  exact ⟨U, a, haEt, V, b, hbEt, f, hfFlat, s, t, htf, ⟨ebt⟩, ⟨η_f⟩⟩

/-! ### Part 3: The cofiltered category of compatible affine étale chart pairs -/

private structure FlatChartPair {U V : Scheme.{u}} (f : V ⟶ U)
    {K : Type u} [Field K] (s : Spec (CommRingCat.of K) ⟶ U) (t : Spec (CommRingCat.of K) ⟶ V) where
  U' : U.Etale
  hU' : IsAffine U'.left
  s' : Spec (CommRingCat.of K) ⟶ U'.left
  hs' : s' ≫ U'.hom = s
  V' : V.Etale
  hV' : IsAffine V'.left
  t' : Spec (CommRingCat.of K) ⟶ V'.left
  ht' : t' ≫ V'.hom = t
  f' : V'.left ⟶ U'.left
  hf'_comm : V'.hom ≫ f = f' ≫ U'.hom
  hf'_pt : t' ≫ f' = s'

private structure FlatChartPairHom {U V : Scheme.{u}} {f : V ⟶ U}
    {K : Type u} [Field K] {s : Spec (CommRingCat.of K) ⟶ U} {t : Spec (CommRingCat.of K) ⟶ V}
    (d₁ d₂ : FlatChartPair f s t) : Type (u + 1) where
  α : d₁.U' ⟶ d₂.U'
  hα : d₁.s' ≫ α.left = d₂.s'
  β : d₁.V' ⟶ d₂.V'
  hβ : d₁.t' ≫ β.left = d₂.t'
  hsq : β.left ≫ d₂.f' = d₁.f' ≫ α.left
  ul : PUnit.{u + 2} := PUnit.unit

private lemma FlatChartPairHom.ext {U V : Scheme.{u}} {f : V ⟶ U}
    {K : Type u} [Field K] {s : Spec (CommRingCat.of K) ⟶ U} {t : Spec (CommRingCat.of K) ⟶ V}
    {d₁ d₂ : FlatChartPair f s t} {m₁ m₂ : FlatChartPairHom d₁ d₂}
    (hα : m₁.α = m₂.α) (hβ : m₁.β = m₂.β) : m₁ = m₂ := by
  cases m₁; cases m₂; simp only [mk.injEq]; exact ⟨hα, hβ, trivial⟩

private def flatChartPairId {U V : Scheme.{u}} {f : V ⟶ U}
    {K : Type u} [Field K] {s : Spec (CommRingCat.of K) ⟶ U} {t : Spec (CommRingCat.of K) ⟶ V}
    (d : FlatChartPair f s t) : FlatChartPairHom d d where
  α := 𝟙 d.U'
  hα := Category.comp_id d.s'
  β := 𝟙 d.V'
  hβ := Category.comp_id d.t'
  hsq := (Category.id_comp d.f').trans (Category.comp_id d.f').symm

private def flatChartPairComp {U V : Scheme.{u}} {f : V ⟶ U}
    {K : Type u} [Field K] {s : Spec (CommRingCat.of K) ⟶ U} {t : Spec (CommRingCat.of K) ⟶ V}
    {d₁ d₂ d₃ : FlatChartPair f s t}
    (m₁ : FlatChartPairHom d₁ d₂) (m₂ : FlatChartPairHom d₂ d₃) :
    FlatChartPairHom d₁ d₃ where
  α := m₁.α ≫ m₂.α
  hα := by
    change d₁.s' ≫ (m₁.α.left ≫ m₂.α.left) = d₃.s'
    rw [← Category.assoc, m₁.hα, m₂.hα]
  β := m₁.β ≫ m₂.β
  hβ := by
    change d₁.t' ≫ (m₁.β.left ≫ m₂.β.left) = d₃.t'
    rw [← Category.assoc, m₁.hβ, m₂.hβ]
  hsq := by
    change (m₁.β.left ≫ m₂.β.left) ≫ d₃.f' = d₁.f' ≫ (m₁.α.left ≫ m₂.α.left)
    rw [Category.assoc, m₂.hsq, ← Category.assoc, m₁.hsq, Category.assoc]

private instance flatChartPairCategory {U V : Scheme.{u}} {f : V ⟶ U}
    {K : Type u} [Field K] {s : Spec (CommRingCat.of K) ⟶ U} {t : Spec (CommRingCat.of K) ⟶ V} :
    SmallCategory (FlatChartPair f s t) where
  Hom := FlatChartPairHom
  id := flatChartPairId
  comp := flatChartPairComp
  id_comp {_ _} _ := by apply FlatChartPairHom.ext <;> exact Category.id_comp _
  comp_id {_ _} _ := by apply FlatChartPairHom.ext <;> exact Category.comp_id _
  assoc {_ _ _ _} _ _ _ := by apply FlatChartPairHom.ext <;> exact Category.assoc _ _ _

private lemma flatChartPair_isFlat {U V : Scheme.{u}} {f : V ⟶ U} [AlgebraicGeometry.Flat f]
    {K : Type u} [Field K] {s : Spec (CommRingCat.of K) ⟶ U} {t : Spec (CommRingCat.of K) ⟶ V}
    (d : FlatChartPair f s t) : AlgebraicGeometry.Flat d.f' := by
  have : Etale d.U'.hom := d.U'.prop
  have : Etale d.V'.hom := d.V'.prop
  have : AlgebraicGeometry.Flat d.V'.hom :=
    (Etale.iff_flat_and_formallyUnramified (f := d.V'.hom)).1 inferInstance |>.1
  have hcomp : AlgebraicGeometry.Flat (d.f' ≫ d.U'.hom) := d.hf'_comm ▸ inferInstance
  exact flat_of_comp_etale d.f' d.U'.hom

private lemma flatChartPair_isCofiltered {U V : Scheme.{u}} {f : V ⟶ U}
    {K : Type u} [Field K] {s : Spec (CommRingCat.of K) ⟶ U} {t : Spec (CommRingCat.of K) ⟶ V}
    (htf : t ≫ f = s) : IsCofiltered (FlatChartPair f s t) := by
  refine { cone_objs := ?_, cone_maps := ?_, nonempty := ?_ }
  · -- cone_objs
    intro d₁ d₂
    let Upb : Scheme.{u} := pullback d₁.U'.hom d₂.U'.hom
    let pU₁ : Upb ⟶ d₁.U'.left := pullback.fst d₁.U'.hom d₂.U'.hom
    let pU₂ : Upb ⟶ d₂.U'.left := pullback.snd d₁.U'.hom d₂.U'.hom
    have : Etale d₁.U'.hom := d₁.U'.prop
    have : Etale d₂.U'.hom := d₂.U'.prop
    have : Etale pU₁ :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback d₁.U'.hom d₂.U'.hom).flip inferInstance
    let spb : Spec (CommRingCat.of K) ⟶ Upb := pullback.lift d₁.s' d₂.s' (d₁.hs'.trans d₂.hs'.symm)
    obtain ⟨WU, hWUaff, s₃, hs₃⟩ := shrink_to_affineOpen spb
    have : Etale (WU.ι ≫ pU₁ ≫ d₁.U'.hom) := inferInstance
    let U₃ : U.Etale := Scheme.Etale.mk (WU.ι ≫ pU₁ ≫ d₁.U'.hom)
    -- Now build V₃ over `V` mapping to `d₁.V'`, `d₂.V'`, and `U₃`.
    let Vpb : Scheme.{u} := pullback d₁.V'.hom d₂.V'.hom
    let pV₁ : Vpb ⟶ d₁.V'.left := pullback.fst d₁.V'.hom d₂.V'.hom
    let pV₂ : Vpb ⟶ d₂.V'.left := pullback.snd d₁.V'.hom d₂.V'.hom
    have : Etale d₁.V'.hom := d₁.V'.prop
    have : Etale d₂.V'.hom := d₂.V'.prop
    have : Etale pV₁ :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback d₁.V'.hom d₂.V'.hom).flip inferInstance
    let hVpb : Vpb ⟶ Upb := pullback.lift (pV₁ ≫ d₁.f') (pV₂ ≫ d₂.f') (by
      rw [Category.assoc, ← d₁.hf'_comm, Category.assoc, ← d₂.hf'_comm, ← Category.assoc,
        pullback.condition, Category.assoc])
    let tpb : Spec (CommRingCat.of K) ⟶ Vpb := pullback.lift d₁.t' d₂.t' (d₁.ht'.trans d₂.ht'.symm)
    have htpb : tpb ≫ hVpb = spb := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, d₁.hf'_pt, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, d₂.hf'_pt, pullback.lift_snd]
    let Vpb₂ : Scheme.{u} := pullback hVpb WU.ι
    have : Etale (pullback.fst hVpb WU.ι) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback hVpb WU.ι).flip inferInstance
    let tpb₂ : Spec (CommRingCat.of K) ⟶ Vpb₂ := pullback.lift tpb s₃ (htpb.trans hs₃.symm)
    obtain ⟨WV, hWVaff, t₃, ht₃⟩ := shrink_to_affineOpen tpb₂
    let qV : WV.toScheme ⟶ Vpb := WV.ι ≫ pullback.fst hVpb WU.ι
    let f₃ : WV.toScheme ⟶ WU.toScheme := WV.ι ≫ pullback.snd hVpb WU.ι
    have : Etale (qV ≫ pV₁ ≫ d₁.V'.hom) := inferInstance
    let V₃ : V.Etale := Scheme.Etale.mk (qV ≫ pV₁ ≫ d₁.V'.hom)
    have hf₃_comm : V₃.hom ≫ f = f₃ ≫ U₃.hom := by
      change (WV.ι ≫ pullback.fst hVpb WU.ι ≫ pV₁ ≫ d₁.V'.hom) ≫ f =
        (WV.ι ≫ pullback.snd hVpb WU.ι) ≫ (WU.ι ≫ pU₁ ≫ d₁.U'.hom)
      have hfst : hVpb ≫ pU₁ = pV₁ ≫ d₁.f' := pullback.lift_fst _ _ _
      simp only [Category.assoc]
      rw [d₁.hf'_comm, ← Category.assoc pV₁ d₁.f' d₁.U'.hom, ← hfst,
        Category.assoc hVpb pU₁ d₁.U'.hom,
        ← Category.assoc (pullback.fst hVpb WU.ι) hVpb (pU₁ ≫ d₁.U'.hom),
        pullback.condition, Category.assoc]
    have hf₃_pt : t₃ ≫ f₃ = s₃ := by
      dsimp only [f₃]
      rw [← Category.assoc, ht₃, pullback.lift_snd]
    have hs₃_w : s₃ ≫ U₃.hom = s := by
      change s₃ ≫ WU.ι ≫ pU₁ ≫ d₁.U'.hom = s
      rw [← Category.assoc, hs₃, pullback.lift_fst_assoc, d₁.hs']
    have ht₃_w : t₃ ≫ V₃.hom = t := by
      change t₃ ≫ (WV.ι ≫ pullback.fst hVpb WU.ι) ≫ pV₁ ≫ d₁.V'.hom = t
      simp only [← Category.assoc]
      rw [ht₃, pullback.lift_fst, pullback.lift_fst, d₁.ht']
    let d₃ : FlatChartPair f s t :=
      ⟨U₃, hWUaff, s₃, hs₃_w, V₃, hWVaff, t₃, ht₃_w, f₃, hf₃_comm, hf₃_pt⟩
    let α₁ : U₃ ⟶ d₁.U' := MorphismProperty.Over.homMk (WU.ι ≫ pU₁) (by simp [U₃, Category.assoc])
    let α₂ : U₃ ⟶ d₂.U' := MorphismProperty.Over.homMk (WU.ι ≫ pU₂) (by
      change (WU.ι ≫ pU₂) ≫ d₂.U'.hom = WU.ι ≫ pU₁ ≫ d₁.U'.hom
      rw [Category.assoc, ← pullback.condition])
    let β₁ : V₃ ⟶ d₁.V' := MorphismProperty.Over.homMk (qV ≫ pV₁) (by simp [V₃, Category.assoc])
    let β₂ : V₃ ⟶ d₂.V' := MorphismProperty.Over.homMk (qV ≫ pV₂) (by
      change (qV ≫ pV₂) ≫ d₂.V'.hom = qV ≫ pV₁ ≫ d₁.V'.hom
      rw [Category.assoc, ← pullback.condition])
    refine ⟨d₃,
      { α := α₁
        hα := by change s₃ ≫ WU.ι ≫ pU₁ = d₁.s'; rw [← Category.assoc, hs₃, pullback.lift_fst]
        β := β₁
        hβ := by change t₃ ≫ (WV.ι ≫ pullback.fst hVpb WU.ι) ≫ pV₁ = d₁.t'
                 rw [← Category.assoc, ← Category.assoc, ht₃, pullback.lift_fst, pullback.lift_fst]
        hsq := by change (WV.ι ≫ pullback.fst hVpb WU.ι ≫ pV₁) ≫ d₁.f' =
                    (WV.ι ≫ pullback.snd hVpb WU.ι) ≫ WU.ι ≫ pU₁
                  have hfst : hVpb ≫ pU₁ = pV₁ ≫ d₁.f' := pullback.lift_fst _ _ _
                  simp only [Category.assoc]
                  rw [← hfst, ← Category.assoc (pullback.fst hVpb WU.ι) hVpb pU₁, pullback.condition,
                    Category.assoc] },
      { α := α₂
        hα := by change s₃ ≫ WU.ι ≫ pU₂ = d₂.s'; rw [← Category.assoc, hs₃, pullback.lift_snd]
        β := β₂
        hβ := by change t₃ ≫ (WV.ι ≫ pullback.fst hVpb WU.ι) ≫ pV₂ = d₂.t'
                 rw [← Category.assoc, ← Category.assoc, ht₃, pullback.lift_fst, pullback.lift_snd]
        hsq := by change (WV.ι ≫ pullback.fst hVpb WU.ι ≫ pV₂) ≫ d₂.f' =
                    (WV.ι ≫ pullback.snd hVpb WU.ι) ≫ WU.ι ≫ pU₂
                  have hsnd : hVpb ≫ pU₂ = pV₂ ≫ d₂.f' := pullback.lift_snd _ _ _
                  simp only [Category.assoc]
                  rw [← hsnd, ← Category.assoc (pullback.fst hVpb WU.ι) hVpb pU₂, pullback.condition,
                    Category.assoc] },
      trivial⟩
  · -- cone_maps
    intro d₁ d₂ (m₁ : FlatChartPairHom d₁ d₂) (m₂ : FlatChartPairHom d₁ d₂)
    -- Equalize `m₁.α.left` and `m₂.α.left` via diagonal of `d₂.U'.hom`.
    have : Etale d₂.U'.hom := d₂.U'.prop
    have : Etale (pullback.fst d₂.U'.hom d₂.U'.hom) :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback d₂.U'.hom d₂.U'.hom).flip inferInstance
    have hΔU_comp : pullback.diagonal d₂.U'.hom ≫ pullback.fst d₂.U'.hom d₂.U'.hom = 𝟙 _ :=
      pullback.diagonal_fst _
    have : Etale (pullback.diagonal d₂.U'.hom ≫ pullback.fst d₂.U'.hom d₂.U'.hom) :=
      hΔU_comp.symm ▸ inferInstance
    have : Etale (pullback.diagonal d₂.U'.hom) :=
      Etale.of_comp (f := pullback.diagonal d₂.U'.hom) (pullback.fst d₂.U'.hom d₂.U'.hom)
    let pairU : d₁.U'.left ⟶ pullback d₂.U'.hom d₂.U'.hom :=
      pullback.lift m₁.α.left m₂.α.left (by simp)
    let EU : Scheme.{u} := pullback pairU (pullback.diagonal d₂.U'.hom)
    let jU : EU ⟶ d₁.U'.left := pullback.fst pairU (pullback.diagonal d₂.U'.hom)
    have : Etale jU :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback pairU (pullback.diagonal d₂.U'.hom)).flip inferInstance
    have hjU_eq : jU ≫ m₁.α.left = jU ≫ m₂.α.left := by
      have h1 := pullback.condition (f := pairU) (g := pullback.diagonal d₂.U'.hom)
      have hfst := congrArg (· ≫ pullback.fst d₂.U'.hom d₂.U'.hom) h1
      have hsnd := congrArg (· ≫ pullback.snd d₂.U'.hom d₂.U'.hom) h1
      simp only [Category.assoc, pairU, pullback.lift_fst, pullback.lift_snd,
        pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at hfst hsnd
      exact hfst.trans hsnd.symm
    let sEU : Spec (CommRingCat.of K) ⟶ EU :=
      pullback.lift d₁.s' d₂.s' (by
        apply pullback.hom_ext
        · simp [pairU, m₁.hα]
        · simp [pairU, m₂.hα])
    obtain ⟨WU, hWUaff, s₃, hs₃⟩ := shrink_to_affineOpen sEU
    have : Etale d₁.U'.hom := d₁.U'.prop
    have : Etale ((WU.ι ≫ jU) ≫ d₁.U'.hom) := inferInstance
    let U₃ : U.Etale := Scheme.Etale.mk ((WU.ι ≫ jU) ≫ d₁.U'.hom)
    -- Equalize `m₁.β.left` and `m₂.β.left` via diagonal of `d₂.V'.hom`, and pull back `WU ⟶ d₁.U'`.
    have : Etale d₂.V'.hom := d₂.V'.prop
    have : Etale (pullback.fst d₂.V'.hom d₂.V'.hom) :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback d₂.V'.hom d₂.V'.hom).flip inferInstance
    have hΔV_comp : pullback.diagonal d₂.V'.hom ≫ pullback.fst d₂.V'.hom d₂.V'.hom = 𝟙 _ :=
      pullback.diagonal_fst _
    have : Etale (pullback.diagonal d₂.V'.hom ≫ pullback.fst d₂.V'.hom d₂.V'.hom) :=
      hΔV_comp.symm ▸ inferInstance
    have : Etale (pullback.diagonal d₂.V'.hom) :=
      Etale.of_comp (f := pullback.diagonal d₂.V'.hom) (pullback.fst d₂.V'.hom d₂.V'.hom)
    let pairV : d₁.V'.left ⟶ pullback d₂.V'.hom d₂.V'.hom :=
      pullback.lift m₁.β.left m₂.β.left (by simp)
    let EV : Scheme.{u} := pullback pairV (pullback.diagonal d₂.V'.hom)
    let jV : EV ⟶ d₁.V'.left := pullback.fst pairV (pullback.diagonal d₂.V'.hom)
    have : Etale jV :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback pairV (pullback.diagonal d₂.V'.hom)).flip inferInstance
    have hjV_eq : jV ≫ m₁.β.left = jV ≫ m₂.β.left := by
      have h1 := pullback.condition (f := pairV) (g := pullback.diagonal d₂.V'.hom)
      have hfst := congrArg (· ≫ pullback.fst d₂.V'.hom d₂.V'.hom) h1
      have hsnd := congrArg (· ≫ pullback.snd d₂.V'.hom d₂.V'.hom) h1
      simp only [Category.assoc, pairV, pullback.lift_fst, pullback.lift_snd,
        pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at hfst hsnd
      exact hfst.trans hsnd.symm
    let tEV : Spec (CommRingCat.of K) ⟶ EV :=
      pullback.lift d₁.t' d₂.t' (by
        apply pullback.hom_ext
        · simp [pairV, m₁.hβ]
        · simp [pairV, m₂.hβ])
    let EV₂ : Scheme.{u} := pullback (jV ≫ d₁.f') (WU.ι ≫ jU)
    have : Etale (pullback.fst (jV ≫ d₁.f') (WU.ι ≫ jU)) :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback (jV ≫ d₁.f') (WU.ι ≫ jU)).flip inferInstance
    let tEV₂ : Spec (CommRingCat.of K) ⟶ EV₂ :=
      pullback.lift tEV s₃ (by
        rw [← Category.assoc, pullback.lift_fst, d₁.hf'_pt, ← Category.assoc, hs₃,
          pullback.lift_fst])
    obtain ⟨WV, hWVaff, t₃, ht₃⟩ := shrink_to_affineOpen tEV₂
    let qV : WV.toScheme ⟶ d₁.V'.left := WV.ι ≫ pullback.fst (jV ≫ d₁.f') (WU.ι ≫ jU) ≫ jV
    let f₃ : WV.toScheme ⟶ WU.toScheme := WV.ι ≫ pullback.snd (jV ≫ d₁.f') (WU.ι ≫ jU)
    have : Etale d₁.V'.hom := d₁.V'.prop
    have : Etale (qV ≫ d₁.V'.hom) := inferInstance
    let V₃ : V.Etale := Scheme.Etale.mk (qV ≫ d₁.V'.hom)
    have hf₃_sq : qV ≫ d₁.f' = f₃ ≫ (WU.ι ≫ jU) := by
      dsimp only [qV, f₃]
      simp only [Category.assoc]
      rw [pullback.condition]
    have hf₃_comm : V₃.hom ≫ f = f₃ ≫ U₃.hom := by
      change (qV ≫ d₁.V'.hom) ≫ f = f₃ ≫ ((WU.ι ≫ jU) ≫ d₁.U'.hom)
      rw [Category.assoc, d₁.hf'_comm, ← Category.assoc, hf₃_sq, Category.assoc]
    have hs₃_w : s₃ ≫ U₃.hom = s := by
      change s₃ ≫ (WU.ι ≫ jU) ≫ d₁.U'.hom = s
      rw [← Category.assoc, ← Category.assoc, hs₃, pullback.lift_fst, d₁.hs']
    have ht₃_w : t₃ ≫ V₃.hom = t := by
      change t₃ ≫ (WV.ι ≫ pullback.fst _ _ ≫ jV) ≫ d₁.V'.hom = t
      simp only [← Category.assoc]
      rw [ht₃, pullback.lift_fst, pullback.lift_fst, d₁.ht']
    have hf₃_pt : t₃ ≫ f₃ = s₃ := by
      dsimp only [f₃]
      rw [← Category.assoc, ht₃, pullback.lift_snd]
    let d₃ : FlatChartPair f s t :=
      ⟨U₃, hWUaff, s₃, hs₃_w, V₃, hWVaff, t₃, ht₃_w, f₃, hf₃_comm, hf₃_pt⟩
    let α₃ : U₃ ⟶ d₁.U' := MorphismProperty.Over.homMk (WU.ι ≫ jU) rfl
    let β₃ : V₃ ⟶ d₁.V' := MorphismProperty.Over.homMk qV rfl
    let m₃ : d₃ ⟶ d₁ :=
      { α := α₃
        hα := by change s₃ ≫ WU.ι ≫ jU = d₁.s'; rw [← Category.assoc, hs₃, pullback.lift_fst]
        β := β₃
        hβ := by change t₃ ≫ WV.ι ≫ pullback.fst _ _ ≫ jV = d₁.t'
                 simp only [← Category.assoc]
                 rw [ht₃, pullback.lift_fst, pullback.lift_fst]
        hsq := hf₃_sq }
    refine ⟨d₃, m₃, FlatChartPairHom.ext ?_ ?_⟩
    · apply MorphismProperty.Over.Hom.ext
      change (WU.ι ≫ jU) ≫ m₁.α.left = (WU.ι ≫ jU) ≫ m₂.α.left
      rw [Category.assoc, Category.assoc, hjU_eq]
    · apply MorphismProperty.Over.Hom.ext
      change (WV.ι ≫ pullback.fst _ _ ≫ jV) ≫ m₁.β.left =
        (WV.ι ≫ pullback.fst _ _ ≫ jV) ≫ m₂.β.left
      simp only [Category.assoc, hjV_eq]
  · -- nonempty
    obtain ⟨WU, hWUaff, s₀, hs₀⟩ := shrink_to_affineOpen s
    let U₀ : U.Etale := Scheme.Etale.mk WU.ι
    let Vpb : Scheme.{u} := pullback f WU.ι
    have : Etale (pullback.fst f WU.ι) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback f WU.ι).flip inferInstance
    let tpb : Spec (CommRingCat.of K) ⟶ Vpb := pullback.lift t s₀ (htf.trans hs₀.symm)
    obtain ⟨WV, hWVaff, t₀, ht₀⟩ := shrink_to_affineOpen tpb
    have : Etale (WV.ι ≫ pullback.fst f WU.ι) := inferInstance
    let V₀ : V.Etale := Scheme.Etale.mk (WV.ι ≫ pullback.fst f WU.ι)
    let f₀ : WV.toScheme ⟶ WU.toScheme := WV.ι ≫ pullback.snd f WU.ι
    exact ⟨⟨U₀, hWUaff, s₀, hs₀, V₀, hWVaff, t₀, by
        change t₀ ≫ WV.ι ≫ pullback.fst f WU.ι = t
        rw [← Category.assoc, ht₀, pullback.lift_fst],
      f₀, by
        change (WV.ι ≫ pullback.fst f WU.ι) ≫ f = (WV.ι ≫ pullback.snd f WU.ι) ≫ WU.ι
        rw [Category.assoc, Category.assoc, pullback.condition],
      by
        dsimp only [f₀]
        rw [← Category.assoc, ht₀, pullback.lift_snd]⟩⟩

/-! ### Part 4: Small-étale chart functor and evaluation of section pairs at `x` -/

private noncomputable def chartToEtaleSite {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (T_v : StackInGroupoids.Hom (schemeStack T) X)
    (hT_vEt : IsRepresentableWith (HoldsViaSome @Etale) T_v) :
    T.Etale ⥤ AlgebraicSpaceEtaleObject X.toSchPseudofunctor := by
  let Fobj : T.Etale → AlgebraicSpaceEtaleObject X.toSchPseudofunctor := fun Z =>
    { V := AlgSpace.ofScheme.obj Z.left
      v := (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map Z.hom)).vcomp T_v
      isEtale := compositionRepresentableEtale _ T_v
        ((isEtaleSpaceHom_iff _).1 ((schemeYoneda_morphism_isEtale_iff T Z.left Z.hom).1 Z.prop)) hT_vEt }
  let Fmap : ∀ {Z₁ Z₂ : T.Etale}, (Z₁ ⟶ Z₂) → (Fobj Z₁ ⟶ Fobj Z₂) := fun {Z₁ Z₂} g =>
    have hgw : g.left ≫ Z₂.hom = Z₁.hom := by simp
    EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map g.left)
      (fun b h =>
        (T_v.app ⟨b⟩).toFunctor.mapIso
          (eqToIso (congrArg (fun w : b.unop ⟶ T => ULift.up (Discrete.mk w))
            (by rw [← hgw, Category.assoc] : h ≫ Z₁.hom = (h ≫ g.left) ≫ Z₂.hom))))
      (fun {b b'} u h => by
        have hcomp : h ≫ Z₁.hom = (h ≫ g.left) ≫ Z₂.hom := by rw [← hgw, Category.assoc]
        have hnat_F₁ : ((Fobj Z₁).v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk h)) =
            (T_v.app ⟨b'⟩).toFunctor.map
              (eqToHom (congrArg (fun w : b'.unop ⟶ T => ULift.up (Discrete.mk w))
                (Category.assoc u.unop h Z₁.hom))) ≫
            (T_v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (h ≫ Z₁.hom))) := by
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
          erw [Category.id_comp, Category.id_comp, Category.comp_id]
          change (T_v.app ⟨b'⟩).toFunctor.map _ ≫ _ = _
          congr 1
        have hnat_F₂ : ((Fobj Z₂).v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (h ≫ g.left))) =
            (T_v.app ⟨b'⟩).toFunctor.map
              (eqToHom (congrArg (fun w : b'.unop ⟶ T => ULift.up (Discrete.mk w))
                (Category.assoc u.unop (h ≫ g.left) Z₂.hom))) ≫
            (T_v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk ((h ≫ g.left) ≫ Z₂.hom))) := by
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
          erw [Category.id_comp, Category.id_comp, Category.comp_id]
          change (T_v.app ⟨b'⟩).toFunctor.map _ ≫ _ = _
          congr 1
        erw [hnat_F₁, hnat_F₂]
        have hbase : ∀ (a₁ a₂ : b.unop ⟶ T) (ha : a₁ = a₂)
            (c₁ c₂ : b'.unop ⟶ T) (hc₁ : c₁ = u.unop ≫ a₁) (hc₂ : c₂ = u.unop ≫ a₂)
            (p : (ULift.up (Discrete.mk c₂)) ⟶ (ULift.up (Discrete.mk (u.unop ≫ a₂)))),
            ((T_v.app ⟨b'⟩).toFunctor.map
                (eqToHom (congrArg (fun w : b'.unop ⟶ T => ULift.up (Discrete.mk w)) hc₁)) ≫
              (T_v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk a₁))) ≫
                (X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((T_v.app ⟨b⟩).toFunctor.map
                    (eqToHom (congrArg (fun w : b.unop ⟶ T => ULift.up (Discrete.mk w)) ha))) =
              (T_v.app ⟨b'⟩).toFunctor.map
                  (eqToHom (congrArg (fun w : b'.unop ⟶ T => ULift.up (Discrete.mk w))
                    (hc₁.trans ((congrArg (u.unop ≫ ·) ha).trans hc₂.symm)))) ≫
                (T_v.app ⟨b'⟩).toFunctor.map p ≫
                (T_v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk a₂)) := by
          intro a₁ a₂ ha c₁ c₂ hc₁ hc₂ p
          subst ha; subst hc₁; subst hc₂
          rw [discrete_hom_eq_eqToHom' p rfl]
          simp
        have hmerge : ((Fobj Z₂).v.app ⟨b'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply (AlgSpace.ofScheme.map g.left).hom u h⟩ :
              (ULift.up (Discrete.mk ((u.unop ≫ h) ≫ g.left))) ⟶
                (ULift.up (Discrete.mk (u.unop ≫ (h ≫ g.left))))) ≫
            (T_v.app ⟨b'⟩).toFunctor.map
              (eqToHom (congrArg (fun w : b'.unop ⟶ T => ULift.up (Discrete.mk w))
                (Category.assoc u.unop (h ≫ g.left) Z₂.hom))) =
            (T_v.app ⟨b'⟩).toFunctor.map
              (eqToHom (congrArg (fun w : b'.unop ⟶ T => ULift.up (Discrete.mk w))
                (by simp [Category.assoc] : ((u.unop ≫ h) ≫ g.left) ≫ Z₂.hom = u.unop ≫ ((h ≫ g.left) ≫ Z₂.hom)))) := by
          have hStep : ((Fobj Z₂).v.app ⟨b'⟩).toFunctor.map
              (⟨by exact NatTrans.naturality_apply (AlgSpace.ofScheme.map g.left).hom u h⟩ :
                (ULift.up (Discrete.mk ((u.unop ≫ h) ≫ g.left))) ⟶
                  (ULift.up (Discrete.mk (u.unop ≫ (h ≫ g.left))))) =
              (T_v.app ⟨b'⟩).toFunctor.map
                (eqToHom (congrArg (fun w : b'.unop ⟶ T => ULift.up (Discrete.mk w))
                  (congrArg (· ≫ Z₂.hom) (Category.assoc u.unop h g.left)))) := by
            change (T_v.app ⟨b'⟩).toFunctor.map _ = (T_v.app ⟨b'⟩).toFunctor.map _
            congr 1
          rw [hStep, ← CategoryTheory.Functor.map_comp, eqToHom_trans]
        simp only [Functor.mapIso_hom]
        rw [reassoc_of% hmerge]
        exact hbase (h ≫ Z₁.hom) ((h ≫ g.left) ≫ Z₂.hom) hcomp
          ((u.unop ≫ h) ≫ Z₁.hom) (((u.unop ≫ h) ≫ g.left) ≫ Z₂.hom)
          (Category.assoc _ _ _) (by simp [Category.assoc]) _)
  exact
    { obj := Fobj
      map := @Fmap
      map_id := fun Z => by
        apply EtaleSiteHom.ext_α
        · exact AlgSpace.ofScheme.map_id Z.left
        · intro b h
          dsimp only [Fmap]
          rw [etaleSiteHom_α_ofComponents]
          have h1 : h ≫ Z.hom = (h ≫ 𝟙 Z.left) ≫ Z.hom := by simp
          change ((T_v.app ⟨b⟩).toFunctor.mapIso
            (eqToIso (congrArg (fun w : b.unop ⟶ T => ULift.up (Discrete.mk w)) h1))).hom ≍
            (EtaleSiteHom.α (𝟙 (Fobj Z)) b h).hom
          have hid : (EtaleSiteHom.α (𝟙 (Fobj Z)) b h).hom = 𝟙 _ :=
            congrArg Iso.hom (etaleSiteHom_α_ofComponents (𝟙 (Fobj Z).V) (fun _ _ => Iso.refl _) _ b h)
          rw [hid]
          have hgoal : ∀ (a₁ a₂ : b.unop ⟶ T) (ha : a₁ = a₂),
              ((T_v.app ⟨b⟩).toFunctor.map
                (eqToHom (congrArg (fun w : b.unop ⟶ T => ULift.up (Discrete.mk w)) ha))) ≍
                (𝟙 ((T_v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk a₁)))) := by
            rintro a₁ _ rfl; simp
          exact hgoal _ _ h1
      map_comp := fun {Z₁ Z₂ Z₃} g₁ g₂ => by
        apply EtaleSiteHom.ext_α
        · exact AlgSpace.ofScheme.map_comp g₁.left g₂.left
        · intro b h
          dsimp only [Fmap]
          rw [etaleSiteHom_α_ofComponents]
          have hgw₁ : g₁.left ≫ Z₂.hom = Z₁.hom := by simp
          have hgw₂ : g₂.left ≫ Z₃.hom = Z₂.hom := by simp
          have h12 : h ≫ Z₁.hom = (h ≫ g₁.left) ≫ Z₂.hom := by rw [← hgw₁, Category.assoc]
          have h23 : (h ≫ g₁.left) ≫ Z₂.hom = (h ≫ (g₁ ≫ g₂).left) ≫ Z₃.hom := by
            change (h ≫ g₁.left) ≫ Z₂.hom = (h ≫ g₁.left ≫ g₂.left) ≫ Z₃.hom
            simp only [← hgw₂, Category.assoc]
          have h13 : h ≫ Z₁.hom = (h ≫ (g₁ ≫ g₂).left) ≫ Z₃.hom := h12.trans h23
          change ((T_v.app ⟨b⟩).toFunctor.map
            (eqToHom (congrArg (fun w : b.unop ⟶ T => ULift.up (Discrete.mk w)) h13))) ≍
            (EtaleSiteHom.α (Fmap g₁ ≫ Fmap g₂) b h).hom
          have hcomp_α : (EtaleSiteHom.α (Fmap g₁ ≫ Fmap g₂) b h).hom =
              (EtaleSiteHom.α (Fmap g₁) b h).hom ≫
                (EtaleSiteHom.α (Fmap g₂) b ((Fmap g₁).φ.hom.app b h)).hom := by
            change (EtaleSiteHom.α (EtaleSiteHom.ofComponents _ _ _) b h).hom = _
            rw [etaleSiteHom_α_ofComponents]
            rfl
          rw [hcomp_α]
          dsimp only [Fmap]
          rw [etaleSiteHom_α_ofComponents, etaleSiteHom_α_ofComponents]
          have hgoal : ∀ (a₁ a₂ a₃ : b.unop ⟶ T) (h₁₂ : a₁ = a₂) (h₂₃ : a₂ = a₃) (h₁₃ : a₁ = a₃),
              ((T_v.app ⟨b⟩).toFunctor.map
                (eqToHom (congrArg (fun w : b.unop ⟶ T => ULift.up (Discrete.mk w)) h₁₃))) ≍
              ((T_v.app ⟨b⟩).toFunctor.map
                (eqToHom (congrArg (fun w : b.unop ⟶ T => ULift.up (Discrete.mk w)) h₁₂))) ≫
              ((T_v.app ⟨b⟩).toFunctor.map
                (eqToHom (congrArg (fun w : b.unop ⟶ T => ULift.up (Discrete.mk w)) h₂₃))) := by
            rintro a₁ _ _ rfl rfl _; simp
          exact hgoal _ _ _ h12 h23 h13 }

/-- Pull back a global section-pair 2-iso `η_f` along a compatible pair `d : FlatChartPair f s t`. -/
private noncomputable def sectionPairOfFlatChartPair {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {U : Scheme.{u}} {a : StackInGroupoids.Hom (schemeStack U) X}
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    {V : Scheme.{u}} {b : StackInGroupoids.Hom (schemeStack V) X'}
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    {f : V ⟶ U}
    (η_f : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g))
    {K : Type u} [Field K] {s : Spec (CommRingCat.of K) ⟶ U} {t : Spec (CommRingCat.of K) ⟶ V}
    (d : FlatChartPair f s t) :
    ((sectionPairFunctor g hX hX').obj ((chartToEtaleSite a ha).obj d.U')).obj.obj
      (op ((chartToEtaleSite b hb).obj d.V')) := by
  let FU := chartToEtaleSite a ha
  let FV := chartToEtaleSite b hb
  let ηApp : ∀ (c : Scheme.{u}ᵒᵖ) (h : c.unop ⟶ d.V'.left),
      ((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map d.f').hom)
          (FU.obj d.U').v).app ⟨c⟩).toFunctor.obj (ULift.up (Discrete.mk h)) ≅
      ((Pseudofunctor.StrongTrans.vcomp (FV.obj d.V').v g).app ⟨c⟩).toFunctor.obj
        (ULift.up (Discrete.mk h)) := fun c h =>
    have heq : (h ≫ d.f') ≫ d.U'.hom = (h ≫ d.V'.hom) ≫ f := by
      rw [Category.assoc, ← d.hf'_comm, Category.assoc]
    (a.app ⟨c⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun w : c.unop ⟶ U => ULift.up (Discrete.mk w)) heq)) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨c⟩)).app
        (ULift.up (Discrete.mk (h ≫ d.V'.hom)))
  refine ⟨AlgSpace.ofScheme.map d.f', Pseudofunctor.StrongTrans.isoMk
    (fun c => Cat.Hom.isoMk (NatIso.ofComponents (fun h => ηApp c.as h.down.as) (by
      intro h₁ h₂ m
      cases h₁ with | up h₁ =>
      cases h₂ with | up h₂ =>
      cases h₁ with | mk h₁ =>
      cases h₂ with | mk h₂ =>
      have hh : h₁ = h₂ := Discrete.eq_of_hom m
      subst hh
      have hm : m = 𝟙 _ := rfl
      rw [hm]
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id])))
    (fun {c c'} u => by
      apply Cat.Hom₂.ext
      ext h
      cases h with | up h =>
      cases h with | mk h =>
      have hηnat := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk (h ≫ d.V'.hom))))
        (η_f.hom.as.naturality u)
      have hα_app : ∀ (K₀ : Scheme.{u}ᵒᵖ) (k : K₀.unop ⟶ V),
          (η_f.hom.as.app ⟨K₀⟩).toNatTrans.app (ULift.up (Discrete.mk k)) =
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨K₀⟩)).app
              (ULift.up (Discrete.mk k))).hom := fun K₀ k => by
        change (η_f.hom.as.app ⟨K₀⟩).toNatTrans.app _ =
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨K₀⟩)).hom.app _
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      have hnat_L : ((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map d.f').hom)
          (FU.obj d.U').v).naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk h)) =
          (a.app ⟨c'.as⟩).toFunctor.map
            (eqToHom (congrArg (fun w : c'.as.unop ⟶ U => ULift.up (Discrete.mk w))
              (by simp [Category.assoc] : ((u.as.unop ≫ h) ≫ d.f') ≫ d.U'.hom =
                u.as.unop ≫ (h ≫ d.f') ≫ d.U'.hom))) ≫
          (a.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk ((h ≫ d.f') ≫ d.U'.hom))) := by
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
        erw [Category.id_comp, Category.id_comp, Category.comp_id]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
        erw [Category.id_comp, Category.id_comp, Category.comp_id]
        change (a.app ⟨c'.as⟩).toFunctor.map _ ≫ (a.app ⟨c'.as⟩).toFunctor.map _ ≫ _ = _
        rw [← CategoryTheory.Functor.map_comp_assoc]
        congr 1
      have hnat_R : ((Pseudofunctor.StrongTrans.vcomp (FV.obj d.V').v g).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk h)) =
          ((Pseudofunctor.StrongTrans.vcomp b g).app ⟨c'.as⟩).toFunctor.map
            (eqToHom (congrArg (fun w : c'.as.unop ⟶ V => ULift.up (Discrete.mk w))
              (Category.assoc u.as.unop h d.V'.hom))) ≫
          ((Pseudofunctor.StrongTrans.vcomp b g).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk (h ≫ d.V'.hom))) := by
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
        erw [Category.id_comp, Category.id_comp, Category.comp_id]
        have hFV : ((FV.obj d.V').v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk h)) =
            (b.app ⟨c'.as⟩).toFunctor.map
              (eqToHom (congrArg (fun w : c'.as.unop ⟶ V => ULift.up (Discrete.mk w))
                (Category.assoc u.as.unop h d.V'.hom))) ≫
            (b.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk (h ≫ d.V'.hom))) := by
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
          erw [Category.id_comp, Category.id_comp, Category.comp_id]
          change (b.app ⟨c'.as⟩).toFunctor.map _ ≫ _ = _
          congr 1
        have hLHS : (((FV.obj d.V').v.toOplax.naturality u ▷ᵢ g.toOplax.app c').hom.toNatTrans.app
              (ULift.up (Discrete.mk h)) ≫
            ((FV.obj d.V').v.toOplax.app c ◁ᵢ g.toOplax.naturality u).hom.toNatTrans.app
              (ULift.up (Discrete.mk h))) =
            (g.app ⟨c'.as⟩).toFunctor.map
              (((FV.obj d.V').v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk h))) ≫
            (g.naturality u).hom.toNatTrans.app ((b.app ⟨c.as⟩).toFunctor.obj
              (ULift.up (Discrete.mk (h ≫ d.V'.hom)))) := rfl
        have hRHS : ((Pseudofunctor.StrongTrans.vcomp b g).naturality u).hom.toNatTrans.app
              (ULift.up (Discrete.mk (h ≫ d.V'.hom))) =
            (g.app ⟨c'.as⟩).toFunctor.map
              ((b.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk (h ≫ d.V'.hom)))) ≫
            (g.naturality u).hom.toNatTrans.app ((b.app ⟨c.as⟩).toFunctor.obj
              (ULift.up (Discrete.mk (h ≫ d.V'.hom)))) := by
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
          erw [Category.id_comp, Category.id_comp, Category.comp_id]
          rfl
        rw [hLHS, hRHS, hFV, CategoryTheory.Functor.map_comp, Category.assoc]
        rfl
      have hnat_M : ((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk (h ≫ d.V'.hom))) =
          (a.app ⟨c'.as⟩).toFunctor.map
            (eqToHom (congrArg (fun w : c'.as.unop ⟶ U => ULift.up (Discrete.mk w))
              (Category.assoc u.as.unop (h ≫ d.V'.hom) f))) ≫
          (a.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk ((h ≫ d.V'.hom) ≫ f))) := by
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
        erw [Category.id_comp, Category.id_comp, Category.comp_id]
        change (a.app ⟨c'.as⟩).toFunctor.map _ ≫ _ = _
        congr 1
      have hη_eq : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨c'.as⟩)).app
            (ULift.up (Discrete.mk ((u.as.unop ≫ h) ≫ d.V'.hom)))).hom ≫
          ((Pseudofunctor.StrongTrans.vcomp b g).app ⟨c'.as⟩).toFunctor.map
            (eqToHom (congrArg (fun w : c'.as.unop ⟶ V => ULift.up (Discrete.mk w))
              (Category.assoc u.as.unop h d.V'.hom))) =
          (a.app ⟨c'.as⟩).toFunctor.map
            (eqToHom (congrArg (fun w : c'.as.unop ⟶ U => ULift.up (Discrete.mk w))
              (congrArg (· ≫ f) (Category.assoc u.as.unop h d.V'.hom)))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨c'.as⟩)).app
            (ULift.up (Discrete.mk (u.as.unop ≫ h ≫ d.V'.hom)))).hom :=
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨c'.as⟩)).hom.naturality
          (eqToHom (congrArg (fun w : c'.as.unop ⟶ V => ULift.up (Discrete.mk w))
            (Category.assoc u.as.unop h d.V'.hom)))).symm
      have hnat_a_eq : ∀ {a₁ a₂ : c.as.unop ⟶ U} (ha : a₁ = a₂),
          (a.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk a₁)) ≫
            (X.toSchPseudofunctor.map u).toFunctor.map
              ((a.app ⟨c.as⟩).toFunctor.map
                (eqToHom (congrArg (fun w : c.as.unop ⟶ U => ULift.up (Discrete.mk w)) ha))) =
          (a.app ⟨c'.as⟩).toFunctor.map
              (eqToHom (congrArg (fun w : c'.as.unop ⟶ U => ULift.up (Discrete.mk w))
                (congrArg (u.as.unop ≫ ·) ha))) ≫
            (a.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk a₂)) := by
        rintro a₁ _ rfl; simp
      change (ηApp c'.as (u.as.unop ≫ h)).hom ≫
          ((Pseudofunctor.StrongTrans.vcomp (FV.obj d.V').v g).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk h)) =
        ((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map d.f').hom)
            (FU.obj d.U').v).naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk h)) ≫
          (X.toSchPseudofunctor.map u).toFunctor.map (ηApp c.as h).hom
      dsimp only [ηApp, Iso.trans_hom, Functor.mapIso_hom]
      rw [hnat_L, hnat_R, Category.assoc, reassoc_of% hη_eq]
      rw [← hα_app c'.as (u.as.unop ≫ h ≫ d.V'.hom)]
      have hηnat' : (η_f.hom.as.app ⟨c'.as⟩).toNatTrans.app
            (ULift.up (Discrete.mk (u.as.unop ≫ h ≫ d.V'.hom))) ≫
          ((Pseudofunctor.StrongTrans.vcomp b g).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk (h ≫ d.V'.hom))) =
          ((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk (h ≫ d.V'.hom))) ≫
          (X.toSchPseudofunctor.map u).toFunctor.map
            ((η_f.hom.as.app ⟨c.as⟩).toNatTrans.app (ULift.up (Discrete.mk (h ≫ d.V'.hom)))) := hηnat
      rw [hηnat', hnat_M, hα_app c.as (h ≫ d.V'.hom)]
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      erw [reassoc_of% (hnat_a_eq (by rw [Category.assoc, ← d.hf'_comm, Category.assoc] :
        (h ≫ d.f') ≫ d.U'.hom = (h ≫ d.V'.hom) ≫ f))]
      rw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc,
        ← CategoryTheory.Functor.map_comp_assoc]
      congr 1
      change (a.app ⟨c'.as⟩).toFunctor.map _ = (a.app ⟨c'.as⟩).toFunctor.map _
      congr 1
      simp only [eqToIso.hom, eqToHom_trans])⟩

private lemma sectionPair_ext {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {U₀ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {V₀ : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
    {p₁ p₂ : ((sectionPairFunctor g hX hX').obj U₀).obj.obj (op V₀)}
    (hφ : p₁.1 = p₂.1)
    (hη : ∀ (c : Scheme.{u}ᵒᵖ) (h : V₀.V.obj.obj c),
      (p₁.2.hom.as.app ⟨c⟩).toNatTrans.app (ULift.up (Discrete.mk h)) ≍
        (p₂.2.hom.as.app ⟨c⟩).toNatTrans.app (ULift.up (Discrete.mk h))) :
    p₁ = p₂ := by
  cases p₁ with | mk φ₁ η₁ =>
  cases p₂ with | mk φ₂ η₂ =>
  dsimp at hφ
  subst hφ
  congr 1
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro c
  apply Cat.Hom₂.ext
  ext h
  cases h with | up h =>
  cases h with | mk h =>
  exact eq_of_heq (hη c.as h)

/-- Naturality of `sectionPairOfFlatChartPair` under a morphism `m : d₁ ⟶ d₂` in `FlatChartPair`. -/
private lemma sectionPairOfFlatChartPair_natural {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {U : Scheme.{u}} {a : StackInGroupoids.Hom (schemeStack U) X}
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    {V : Scheme.{u}} {b : StackInGroupoids.Hom (schemeStack V) X'}
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    {f : V ⟶ U}
    (η_f : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g))
    {K : Type u} [Field K] {s : Spec (CommRingCat.of K) ⟶ U} {t : Spec (CommRingCat.of K) ⟶ V}
    {d₁ d₂ : FlatChartPair f s t} (m : FlatChartPairHom d₁ d₂) :
    (((sectionPairFunctor g hX hX').map ((chartToEtaleSite a ha).map m.α)).hom.app
        (op ((chartToEtaleSite b hb).obj d₁.V')))
      (sectionPairOfFlatChartPair g hX hX' ha hb η_f d₁) =
    (((sectionPairFunctor g hX hX').obj ((chartToEtaleSite a ha).obj d₂.U')).obj.map
        ((chartToEtaleSite b hb).map m.β).op)
      (sectionPairOfFlatChartPair g hX hX' ha hb η_f d₂) := by
  refine sectionPair_ext g hX hX' ?_ ?_
  · change AlgSpace.ofScheme.map d₁.f' ≫ AlgSpace.ofScheme.map m.α.left =
      AlgSpace.ofScheme.map m.β.left ≫ AlgSpace.ofScheme.map d₂.f'
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, m.hsq]
  · intro c h
    have hαw : m.α.left ≫ d₂.U'.hom = d₁.U'.hom := by simp
    have hβw : m.β.left ≫ d₂.V'.hom = d₁.V'.hom := by simp
    have hL : (((((sectionPairFunctor g hX hX').map ((chartToEtaleSite a ha).map m.α)).hom.app
          (op ((chartToEtaleSite b hb).obj d₁.V')))
          (sectionPairOfFlatChartPair g hX hX' ha hb η_f d₁)).2.hom.as.app ⟨c⟩).toNatTrans.app
            (ULift.up (Discrete.mk h)) =
        (a.app ⟨c⟩).toFunctor.map
          (eqToHom (congrArg (fun w : c.unop ⟶ U => ULift.up (Discrete.mk w))
            (by
              calc ((h ≫ d₁.f') ≫ m.α.left) ≫ d₂.U'.hom
                  = (h ≫ d₁.f') ≫ (m.α.left ≫ d₂.U'.hom) := Category.assoc _ _ _
                _ = (h ≫ d₁.f') ≫ d₁.U'.hom := by rw [hαw]
                _ = h ≫ (d₁.f' ≫ d₁.U'.hom) := Category.assoc _ _ _
                _ = h ≫ (d₁.V'.hom ≫ f) := by rw [← d₁.hf'_comm]
                _ = (h ≫ d₁.V'.hom) ≫ f := (Category.assoc _ _ _).symm))) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨c⟩)).app
          (ULift.up (Discrete.mk (h ≫ d₁.V'.hom)))).hom := by
      change (EtaleSiteHom.α ((chartToEtaleSite a ha).map m.α) c (h ≫ d₁.f')).inv ≫
          ((a.app ⟨c⟩).toFunctor.map _ ≫ _) = _
      have hα_map : (EtaleSiteHom.α ((chartToEtaleSite a ha).map m.α) c (h ≫ d₁.f')).inv =
          (a.app ⟨c⟩).toFunctor.map
            (eqToHom (congrArg (fun w : c.unop ⟶ U => ULift.up (Discrete.mk w))
              (by rw [← hαw, Category.assoc] : ((h ≫ d₁.f') ≫ m.α.left) ≫ d₂.U'.hom =
                (h ≫ d₁.f') ≫ d₁.U'.hom))) := by
        dsimp only [chartToEtaleSite]
        rw [etaleSiteHom_α_ofComponents]
        rfl
      erw [hα_map]
      simp only [← CategoryTheory.Functor.map_comp_assoc, eqToIso.hom, eqToHom_trans]
    have hR : (((((sectionPairFunctor g hX hX').obj ((chartToEtaleSite a ha).obj d₂.U')).obj.map
          ((chartToEtaleSite b hb).map m.β).op)
          (sectionPairOfFlatChartPair g hX hX' ha hb η_f d₂)).2.hom.as.app ⟨c⟩).toNatTrans.app
            (ULift.up (Discrete.mk h)) =
        (a.app ⟨c⟩).toFunctor.map
          (eqToHom (congrArg (fun w : c.unop ⟶ U => ULift.up (Discrete.mk w))
            (by rw [Category.assoc, ← d₂.hf'_comm, Category.assoc, ← Category.assoc m.β.left, hβw, Category.assoc] :
              ((h ≫ m.β.left) ≫ d₂.f') ≫ d₂.U'.hom = (h ≫ d₁.V'.hom) ≫ f))) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨c⟩)).app
          (ULift.up (Discrete.mk (h ≫ d₁.V'.hom)))).hom := by
      have hβ_map : (EtaleSiteHom.α ((chartToEtaleSite b hb).map m.β) c h).inv =
          (b.app ⟨c⟩).toFunctor.map
            (eqToHom (congrArg (fun w : c.unop ⟶ V => ULift.up (Discrete.mk w))
              (by rw [← hβw, Category.assoc] : (h ≫ m.β.left) ≫ d₂.V'.hom = h ≫ d₁.V'.hom))) := by
        change (EtaleSiteHom.α (EtaleSiteHom.ofComponents _ _ _) c h).inv = _
        rw [etaleSiteHom_α_ofComponents]
        rfl
      have hη_nat := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨c⟩)).hom.naturality
        (eqToHom (congrArg (fun w : c.unop ⟶ V => ULift.up (Discrete.mk w))
          (by rw [← hβw, Category.assoc] : (h ≫ m.β.left) ≫ d₂.V'.hom = h ≫ d₁.V'.hom)))).symm
      change ((a.app ⟨c⟩).toFunctor.map _ ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨c⟩)).app
            (ULift.up (Discrete.mk ((h ≫ m.β.left) ≫ d₂.V'.hom)))).hom) ≫
        (g.app ⟨c⟩).toFunctor.map (EtaleSiteHom.α ((chartToEtaleSite b hb).map m.β) c h).inv = _
      rw [Category.assoc, hβ_map]
      erw [hη_nat]
      erw [← CategoryTheory.Functor.map_comp_assoc]
      have hsub : ∀ {x y : ULift.{u + 1} (Discrete (c.unop ⟶ U))} (p q : x ⟶ y), p = q :=
        fun p q => Subsingleton.elim p q
      exact congrArg (· ≫ _) (congrArg ((a.app ⟨c⟩).toFunctor.map) (hsub _ _))
    rw [hL, hR]
    have hgen : ∀ (w₁ w₂ : c.unop ⟶ U) (h₁₂ : w₁ = w₂)
        (h₁ : w₁ = (h ≫ d₁.V'.hom) ≫ f) (h₂ : w₂ = (h ≫ d₁.V'.hom) ≫ f),
        (a.app ⟨c⟩).toFunctor.map
            (eqToHom (congrArg (fun w : c.unop ⟶ U => ULift.up (Discrete.mk w)) h₁)) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨c⟩)).app
            (ULift.up (Discrete.mk (h ≫ d₁.V'.hom)))).hom ≍
        (a.app ⟨c⟩).toFunctor.map
            (eqToHom (congrArg (fun w : c.unop ⟶ U => ULift.up (Discrete.mk w)) h₂)) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨c⟩)).app
            (ULift.up (Discrete.mk (h ≫ d₁.V'.hom)))).hom := by
      rintro w₁ _ rfl h₁ h₂
      rfl
    exact hgen _ _ (by
      change ((h ≫ d₁.f') ≫ m.α.left) ≫ d₂.U'.hom = h ≫ m.β.left ≫ d₂.f' ≫ d₂.U'.hom
      rw [Category.assoc h d₁.f', ← m.hsq, Category.assoc, Category.assoc])
      (by
        calc ((h ≫ d₁.f') ≫ m.α.left) ≫ d₂.U'.hom
            = (h ≫ d₁.f') ≫ (m.α.left ≫ d₂.U'.hom) := Category.assoc _ _ _
          _ = (h ≫ d₁.f') ≫ d₁.U'.hom := by rw [hαw]
          _ = h ≫ (d₁.f' ≫ d₁.U'.hom) := Category.assoc _ _ _
          _ = h ≫ (d₁.V'.hom ≫ f) := by rw [← d₁.hf'_comm]
          _ = (h ≫ d₁.V'.hom) ≫ f := (Category.assoc _ _ _).symm)
      (by rw [Category.assoc, ← d₂.hf'_comm, Category.assoc, ← Category.assoc m.β.left, hβw,
        Category.assoc])

/-- Evaluate a section pair germ in `p.sheafFiber.obj (u_g.obj W)` at the geometric point `x`. -/
private noncomputable def evalSectionPairGerm {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (p.sheafFiber (A := Type (u + 1))).obj ((sectionPairFunctor g hX hX').obj W) →
      geometricPointEtaleFiberValue (x.point.vcomp g) W :=
  let SpecK : Scheme.{u} := Spec (CommRingCat.of x.K)
  let e' : p.fiber ≅
      { obj := geometricPointEtaleFiberValue x.point
        map := fun {_ _} f => ↾fun z => geometricPointEtaleFiberMap x.point f z
        map_id := fun _ => ConcreteCategory.hom_ext _ _ (fun z => geometricPointEtaleFiberMap_id x.point z)
        map_comp := fun f₁ f₂ => ConcreteCategory.hom_ext _ _
          (fun z => geometricPointEtaleFiberMap_comp x.point f₁ f₂ z) } :=
    e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point)
  let evalAt : ∀ (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (z' : p.fiber.obj W'),
      ((sectionPairFunctor g hX hX').obj W).obj.obj (op W') →
        geometricPointEtaleFiberValue (x.point.vcomp g) W := fun W' z' sp =>
    let zv : geometricPointEtaleFiberValue x.point W' := e'.hom.app W' z'
    let w' : W'.V.obj.obj (op SpecK) := zv.snd.down.as
    let αsp := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
      (ULift.up (Discrete.mk w'))
    { fst := Discrete.mk ()
      snd := ULift.up (Discrete.mk (sp.1.hom.app (op SpecK) w'))
      iso := (g.app ⟨op SpecK⟩).toFunctor.mapIso
          (zv.iso ≪≫ (W'.v.app ⟨op SpecK⟩).toFunctor.mapIso (eqToIso (ulift_discrete_eq' zv.snd))) ≪≫
        αsp.symm }
  p.presheafFiberDesc (A := Type (u + 1)) (P := ((sectionPairFunctor g hX hX').obj W).obj)
    (fun W' z' => TypeCat.ofHom (evalAt W' z')) (by
      intro W₁ W₂ k z₁
      ext sp
      have henat : e'.hom.app W₂ (p.fiber.map k z₁) =
          geometricPointEtaleFiberMap x.point k (e'.hom.app W₁ z₁) :=
        ConcreteCategory.congr_hom (e'.hom.naturality k) z₁
      let zv₁ := e'.hom.app W₁ z₁
      let zv₂ := e'.hom.app W₂ (p.fiber.map k z₁)
      have hsnd_eq : (evalAt W₁ z₁ (((sectionPairFunctor g hX hX').obj W).obj.map k.op sp)).snd =
          (evalAt W₂ (p.fiber.map k z₁) sp).snd := by
        change ULift.up (Discrete.mk (sp.1.hom.app (op SpecK) (k.φ.hom.app (op SpecK) zv₁.snd.down.as))) =
          ULift.up (Discrete.mk (sp.1.hom.app (op SpecK) zv₂.snd.down.as))
        congr 2
        have hs := congrArg (fun a => a.snd.down.as) henat
        rw [geometricPointEtaleFiberMap_snd] at hs
        exact congrArg (sp.1.hom.app (op SpecK)) hs.symm
      refine geometricPointEtaleFiberValue_ext hsnd_eq ?_
      have hsp_restrict_hom : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (((sectionPairFunctor g hX hX').obj W).obj.map k.op sp).2 ⟨op SpecK⟩)).app
              (ULift.up (Discrete.mk zv₁.snd.down.as))).hom =
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
              (ULift.up (Discrete.mk (k.φ.hom.app (op SpecK) zv₁.snd.down.as)))).hom ≫
            (g.app ⟨op SpecK⟩).toFunctor.map (k.α (op SpecK) zv₁.snd.down.as).inv := by
        change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (((sectionPairFunctor g hX hX').obj W).obj.map k.op sp).2 ⟨op SpecK⟩)).hom).app _ = _
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        have h1 : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
              (ULift.up (Discrete.mk (k.φ.hom.app (op SpecK) zv₁.snd.down.as)))).hom =
            (sp.2.hom.as.app ⟨op SpecK⟩).toNatTrans.app _ := by
          change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).hom.app _ = _
          rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        rw [h1]
        rfl
      have hsp_restrict : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (((sectionPairFunctor g hX hX').obj W).obj.map k.op sp).2 ⟨op SpecK⟩)).app
              (ULift.up (Discrete.mk zv₁.snd.down.as))).inv =
          (g.app ⟨op SpecK⟩).toFunctor.map (k.α (op SpecK) zv₁.snd.down.as).hom ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
              (ULift.up (Discrete.mk (k.φ.hom.app (op SpecK) zv₁.snd.down.as)))).inv := by
        let i₁ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (((sectionPairFunctor g hX hX').obj W).obj.map k.op sp).2 ⟨op SpecK⟩)).app
              (ULift.up (Discrete.mk zv₁.snd.down.as))
        let i₂ := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
              (ULift.up (Discrete.mk (k.φ.hom.app (op SpecK) zv₁.snd.down.as)))) ≪≫
            (g.app ⟨op SpecK⟩).toFunctor.mapIso (k.α (op SpecK) zv₁.snd.down.as).symm
        have hiso : i₁ = i₂ := Iso.ext hsp_restrict_hom
        exact congrArg Iso.inv hiso
      change ((g.app ⟨op SpecK⟩).toFunctor.map (zv₁.iso.hom ≫
            (W₁.v.app ⟨op SpecK⟩).toFunctor.map (eqToHom (ulift_discrete_eq' zv₁.snd))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (((sectionPairFunctor g hX hX').obj W).obj.map k.op sp).2 ⟨op SpecK⟩)).app
              (ULift.up (Discrete.mk zv₁.snd.down.as))).inv) ≫
          (W.v.app ⟨op SpecK⟩).toFunctor.map (eqToHom hsnd_eq) =
        (g.app ⟨op SpecK⟩).toFunctor.map (zv₂.iso.hom ≫
            (W₂.v.app ⟨op SpecK⟩).toFunctor.map (eqToHom (ulift_discrete_eq' zv₂.snd))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
            (ULift.up (Discrete.mk zv₂.snd.down.as))).inv
      rw [hsp_restrict, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      simp only [Category.assoc]
      have hgv_iso : (g.app ⟨op SpecK⟩).toFunctor.map zv₁.iso.hom ≫
          (g.app ⟨op SpecK⟩).toFunctor.map ((W₁.v.app ⟨op SpecK⟩).toFunctor.map (eqToHom (ulift_discrete_eq' zv₁.snd))) ≫
          (g.app ⟨op SpecK⟩).toFunctor.map (k.α (op SpecK) zv₁.snd.down.as).hom =
          (g.app ⟨op SpecK⟩).toFunctor.map zv₂.iso.hom ≫
          (g.app ⟨op SpecK⟩).toFunctor.map ((W₂.v.app ⟨op SpecK⟩).toFunctor.map
            (eqToHom ((ulift_discrete_eq' zv₂.snd).trans
              (congrArg (fun a => ULift.up (Discrete.mk a)) (by
                have hs := congrArg (fun a => a.snd.down.as) henat
                rw [geometricPointEtaleFiberMap_snd] at hs
                exact hs))))) := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
          ← CategoryTheory.Functor.map_comp]
        congr 1
        have h1 := geometricPointEtaleFiberMap_iso_hom x.point k zv₁
        have hgen : ∀ (a b : geometricPointEtaleFiberValue x.point W₂) (h : a = b),
            a.iso.hom ≫ (W₂.v.app ⟨op SpecK⟩).toFunctor.map (eqToHom (congrArg (·.snd) h)) = b.iso.hom := by
          rintro a _ rfl
          simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
          erw [Category.comp_id]
        have h2 := (hgen _ _ henat).trans h1
        have hcancel := congrArg (· ≫ (W₂.v.app ⟨op SpecK⟩).toFunctor.map
          (eqToHom (geometricPointEtaleFiberMap_snd x.point k zv₁))) h2
        simp only [Category.assoc] at hcancel
        have hcomp_id : ((W₂.v.app ⟨op SpecK⟩).toFunctor.map
              (eqToHom (geometricPointEtaleFiberMap_snd x.point k zv₁).symm) ≫
            (W₂.v.app ⟨op SpecK⟩).toFunctor.map
              (eqToHom (geometricPointEtaleFiberMap_snd x.point k zv₁))) = 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
            CategoryTheory.Functor.map_id]
        erw [hcomp_id, Category.comp_id] at hcancel
        erw [← CategoryTheory.Functor.map_comp, eqToHom_trans] at hcancel
        have htriv : (W₁.v.app ⟨op SpecK⟩).toFunctor.map (eqToHom (ulift_discrete_eq' zv₁.snd)) ≫
            (k.α (op SpecK) zv₁.snd.down.as).hom = (k.α (op SpecK) zv₁.snd.down.as).hom := by
          cases hzv : zv₁.snd with | up z => cases z with | mk q =>
          simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
          erw [Category.id_comp]
        rw [htriv]
        exact hcancel.symm
      rw [reassoc_of% hgv_iso]
      have hαnat : (g.app ⟨op SpecK⟩).toFunctor.map
            ((W₂.v.app ⟨op SpecK⟩).toFunctor.map
              (eqToHom ((ulift_discrete_eq' zv₂.snd).trans
                (congrArg (fun a => ULift.up (Discrete.mk a)) (by
                  have hs := congrArg (fun a => a.snd.down.as) henat
                  rw [geometricPointEtaleFiberMap_snd] at hs
                  exact hs))))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
            (ULift.up (Discrete.mk (k.φ.hom.app (op SpecK) zv₁.snd.down.as)))).inv ≫
          (W.v.app ⟨op SpecK⟩).toFunctor.map (eqToHom hsnd_eq) =
          (g.app ⟨op SpecK⟩).toFunctor.map
            ((W₂.v.app ⟨op SpecK⟩).toFunctor.map (eqToHom (ulift_discrete_eq' zv₂.snd))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
            (ULift.up (Discrete.mk zv₂.snd.down.as))).inv := by
        have hs : zv₂.snd.down.as = k.φ.hom.app (op SpecK) zv₁.snd.down.as := by
          have := congrArg (fun a => a.snd.down.as) henat
          rw [geometricPointEtaleFiberMap_snd] at this
          exact this
        have hstep : ∀ (a₁ a₂ : W₂.V.obj.obj (op SpecK)) (ha : a₁ = a₂)
            (h1 : zv₂.snd = ULift.up (Discrete.mk a₁))
            (h2 : ULift.up (Discrete.mk (sp.1.hom.app (op SpecK) a₂)) =
              ULift.up (Discrete.mk (sp.1.hom.app (op SpecK) a₁))),
            (g.app ⟨op SpecK⟩).toFunctor.map
                ((W₂.v.app ⟨op SpecK⟩).toFunctor.map
                  (eqToHom (h1.trans (congrArg (fun a => ULift.up (Discrete.mk a)) ha)))) ≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
                (ULift.up (Discrete.mk a₂))).inv ≫
              (W.v.app ⟨op SpecK⟩).toFunctor.map (eqToHom h2) =
            (g.app ⟨op SpecK⟩).toFunctor.map
                ((W₂.v.app ⟨op SpecK⟩).toFunctor.map (eqToHom h1)) ≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
                (ULift.up (Discrete.mk a₁))).inv := by
          rintro a₁ _ rfl h1 _
          simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
          erw [Category.comp_id]
        exact hstep _ _ hs _ _
      rw [hαnat])

/-! ### Part 5: Initiality of `Φ_V`, bijectivity of `evalSectionPairGerm`, and `q_X` / `Φ_U` -/

private lemma pt_map' (P : Scheme.{u}ᵒᵖ ⥤ Type u) {T S : Scheme.{u}} (f : T ⟶ S)
    (x : ULift.{u + 1} (Discrete (P.obj (op S)))) :
    pt P (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).map f.op.toLoc).toFunctor.obj x) =
      P.map f.op (pt P x) :=
  rfl

/-- Explicit geometric-point étale fiber functor: the provider alias `geometricPointEtaleFiber xpt`. -/
private noncomputable def explicitGeomFiber' {X : StackInGroupoids.{u}} {K : Type u} [Field K]
    (xpt : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) X) :
    AlgebraicSpaceEtaleObject X.toSchPseudofunctor ⥤ Type (u + 1) :=
  geometricPointEtaleFiber xpt

/-- The alias `explicitGeomFiber'` is the inline functor of `geometricPointEtaleFiber_eq_functor`. -/
private theorem explicitGeomFiber'_eq_functor {X : StackInGroupoids.{u}} {K : Type u} [Field K]
    (xpt : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) X) :
    explicitGeomFiber' xpt =
      { obj := geometricPointEtaleFiberValue xpt
        map := fun {_ _} f => ↾fun z => geometricPointEtaleFiberMap xpt f z
        map_id := fun _ => ConcreteCategory.hom_ext _ _ (fun z => geometricPointEtaleFiberMap_id xpt z)
        map_comp := fun f g => ConcreteCategory.hom_ext _ _
          (fun z => geometricPointEtaleFiberMap_comp xpt f g z) } :=
  geometricPointEtaleFiber_eq_functor xpt

/-- Transport of the alias map action to `geometricPointEtaleFiberMap` along
`geometricPointEtaleFiber_obj_eq`. -/
private theorem explicitGeomFiber'_cast_map_apply {X : StackInGroupoids.{u}} {K : Type u} [Field K]
    (xpt : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) X)
    {W V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : W ⟶ V)
    (z : (explicitGeomFiber' xpt).obj W) :
    cast (geometricPointEtaleFiber_obj_eq xpt V) ((explicitGeomFiber' xpt).map f z) =
      geometricPointEtaleFiberMap xpt f (cast (geometricPointEtaleFiber_obj_eq xpt W) z) := by
  have happ : ∀ {α β : Type (u + 1)} (h : α = β) (a : α), (eqToHom h) a = cast h a := by
    intro α β h a
    cases h
    rfl
  show cast (geometricPointEtaleFiber_obj_eq xpt V) ((geometricPointEtaleFiber xpt).map f z) = _
  have hnat := (eqToHom (geometricPointEtaleFiber_eq_functor xpt)).naturality f
  have h2 := ConcreteCategory.congr_hom hnat z
  simp only [types_comp_apply, CategoryTheory.eqToHom_app, happ] at h2
  exact h2

/-- Small étale point of `T` at a geometric point `s : Spec Ω ⟶ T`, lifted to universe `u + 1`. -/
private noncomputable def liftedSmallEtalePoint' {T : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ T) :
    GrothendieckTopology.Point.{u + 1} (AlgebraicGeometry.Scheme.smallEtaleTopology T) :=
  let q := AlgebraicGeometry.Scheme.pointSmallEtale s
  { fiber := q.fiber ⋙ CategoryTheory.uliftFunctor.{u + 1}
    isCofiltered := Functor.isCofiltered_elements _
    initiallySmall := initiallySmall_of_essentiallySmall _
    jointly_surjective := by
      intro Z R hR a
      obtain ⟨Y, g, hg, y, hy⟩ := q.jointly_surjective R hR a.down
      exact ⟨Y, g, hg, ULift.up y, congrArg ULift.up hy⟩ }

/-- Canonical fiber lift for an object `d` of `(liftedSmallEtalePoint' s).fiber.Elements`
against any geometric point `xpt` equipped with `ebt : T_v(s) ≅ xpt(𝟙)`. -/
private noncomputable def chartFiberLiftVal' {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (T_v : StackInGroupoids.Hom (schemeStack T) X)
    (hT_vEt : IsRepresentableWith (HoldsViaSome @Etale) T_v)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ T)
    (xpt : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of Ω))) X)
    (ebt : (T_v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk s)) ≅
      (xpt.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of Ω))))))
    (d : (liftedSmallEtalePoint' s).fiber.Elements) :
    geometricPointEtaleFiberValue xpt ((chartToEtaleSite T_v hT_vEt).obj d.obj) :=
  { fst := Discrete.mk ()
    snd := ULift.up (Discrete.mk d.val.down.left)
    iso := ebt.symm ≪≫ (T_v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
      (eqToIso (congrArg (fun w : Spec (CommRingCat.of Ω) ⟶ T => ULift.up (Discrete.mk w))
        d.val.down.w.symm)) }

/-- Comparison functor `(liftedSmallEtalePoint' s).fiber.Elements ⥤ (explicitGeomFiber' xpt).Elements`. -/
private noncomputable def chartPointToFiberElements' {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (T_v : StackInGroupoids.Hom (schemeStack T) X)
    (hT_vEt : IsRepresentableWith (HoldsViaSome @Etale) T_v)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ T)
    (xpt : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of Ω))) X)
    (ebt : (T_v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk s)) ≅
      (xpt.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of Ω)))))) :
    (liftedSmallEtalePoint' s).fiber.Elements ⥤ (explicitGeomFiber' xpt).Elements :=
  let F := chartToEtaleSite T_v hT_vEt
  { obj := fun d => Functor.elementsMk (explicitGeomFiber' xpt) (F.obj d.obj)
      (cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal' T_v hT_vEt s xpt ebt d))
    map := fun {d₁ d₂} m =>
      Functor.Elements.homMk (F.map m.hom) (by
        show (explicitGeomFiber' xpt).map (F.map m.hom)
            (cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal' T_v hT_vEt s xpt ebt d₁)) =
          cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal' T_v hT_vEt s xpt ebt d₂)
        have hcast : ∀ {α β : Type (u + 1)} (h : α = β) (a : β), cast h (cast h.symm a) = a := by
          intro α β h a
          cases h
          rfl
        have hcast' : ∀ {α β : Type (u + 1)} (h : α = β) (a : α), cast h.symm (cast h a) = a := by
          intro α β h a
          cases h
          rfl
        have h3 := explicitGeomFiber'_cast_map_apply xpt (F.map m.hom)
          (cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal' T_v hT_vEt s xpt ebt d₁))
        simp only [hcast] at h3
        have h4 := congrArg (cast (geometricPointEtaleFiber_obj_eq xpt _).symm) h3
        simp only [hcast'] at h4
        rw [h4]
        congr 1
        have hval : d₁.val.down.left ≫ m.hom.left = d₂.val.down.left :=
          congrArg (fun z => z.down.left) m.map_val
        have hsnd_eq : (geometricPointEtaleFiberMap xpt (F.map m.hom)
            (chartFiberLiftVal' T_v hT_vEt s xpt ebt d₁)).snd =
            (chartFiberLiftVal' T_v hT_vEt s xpt ebt d₂).snd := by
          rw [geometricPointEtaleFiberMap_snd]
          exact congrArg (fun w : Spec (CommRingCat.of Ω) ⟶ d₂.obj.left =>
            ULift.up (Discrete.mk w)) hval
        refine geometricPointEtaleFiberValue_ext hsnd_eq ?_
        rw [geometricPointEtaleFiberMap_iso_hom]
        simp only [Category.assoc]
        have hgw : m.hom.left ≫ d₂.obj.hom = d₁.obj.hom := by simp
        have hαm : (EtaleSiteHom.α (F.map m.hom) (op (Spec (CommRingCat.of Ω)))
            d₁.val.down.left).hom =
            (T_v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
              (eqToHom (congrArg (fun w : Spec (CommRingCat.of Ω) ⟶ T => ULift.up (Discrete.mk w))
                (by rw [← hgw, Category.assoc] :
                  d₁.val.down.left ≫ d₁.obj.hom = (d₁.val.down.left ≫ m.hom.left) ≫ d₂.obj.hom))) := by
          dsimp only [F, chartToEtaleSite]
          rw [etaleSiteHom_α_ofComponents]
          rfl
        have hlast : ((F.obj d₂.obj).v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
            (eqToHom (geometricPointEtaleFiberMap_snd xpt (F.map m.hom)
              (chartFiberLiftVal' T_v hT_vEt s xpt ebt d₁)).symm) ≫
            ((F.obj d₂.obj).v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map (eqToHom hsnd_eq) =
            (T_v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
              (eqToHom (congrArg (fun w : Spec (CommRingCat.of Ω) ⟶ T => ULift.up (Discrete.mk w))
                (congrArg (· ≫ d₂.obj.hom) hval))) := by
          rw [← CategoryTheory.Functor.map_comp, eqToHom_trans]
          have : ∀ (u₁ u₂ : Spec (CommRingCat.of Ω) ⟶ d₂.obj.left) (hu : u₁ = u₂),
              ((F.obj d₂.obj).v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                (eqToHom (congrArg (fun w : Spec (CommRingCat.of Ω) ⟶ d₂.obj.left =>
                  ULift.up (Discrete.mk w)) hu)) =
              (T_v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                (eqToHom (congrArg (fun w : Spec (CommRingCat.of Ω) ⟶ T =>
                  ULift.up (Discrete.mk w)) (congrArg (· ≫ d₂.obj.hom) hu))) := by
            rintro u₁ _ rfl
            simp
            rfl
          exact this _ _ hval
        dsimp only [chartFiberLiftVal', Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        simp only [Category.assoc]
        rw [hαm, hlast]
        simp only [← CategoryTheory.Functor.map_comp, eqToIso.hom, eqToHom_trans])
    map_id := fun d => by
      apply Functor.Elements.hom_ext
      exact F.map_id d.obj
    map_comp := fun m₁ m₂ => by
      apply Functor.Elements.hom_ext
      exact F.map_comp m₁.hom m₂.hom }

/-- Dominance for `chartPointToFiberElements'`. -/
private lemma chartPointToFiberElements_dominance' {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (T_v : StackInGroupoids.Hom (schemeStack T) X)
    (hT_vEt : IsRepresentableWith (HoldsViaSome @Etale) T_v)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ T)
    (xpt : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of Ω))) X)
    (ebt : (T_v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk s)) ≅
      (xpt.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of Ω))))))
    (e : (explicitGeomFiber' xpt).Elements) :
    ∃ d : (liftedSmallEtalePoint' s).fiber.Elements,
      Nonempty ((chartPointToFiberElements' T_v hT_vEt s xpt ebt).obj d ⟶ e) := by
  let SpecΩ : Scheme.{u} := Spec (CommRingCat.of Ω)
  let F := chartToEtaleSite T_v hT_vEt
  let W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := e.obj
  let z : geometricPointEtaleFiberValue xpt W := cast (geometricPointEtaleFiber_obj_eq xpt W) e.val
  let w : W.V.obj.obj (op SpecΩ) := z.snd.down.as
  obtain ⟨R, π, hpEt⟩ := W.isEtale.2.2 T T_v
  let p : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  have hp_etale : Etale p := hpEt
  have hp_map : yoneda.map p = π.a ≫ R.toBase := yoneda.map_preimage _
  let Z : T.Etale := AlgebraicGeometry.Scheme.Etale.mk p
  let qR : ∀ {b : Scheme.{u}ᵒᵖ} (h : b.unop ⟶ π.U),
      CategoricalPullback (W.v.app ⟨b⟩).toFunctor (T_v.app ⟨b⟩).toFunctor :=
    fun {b} h => (R.equiv b).obj (ULift.up (Discrete.mk (π.a.app b h)))
  have hqR_snd : ∀ {b : Scheme.{u}ᵒᵖ} (h : b.unop ⟶ π.U),
      (qR h).snd = ULift.up (Discrete.mk (h ≫ p)) := by
    intro b h
    have h1 : pt (yoneda.obj T) (qR h).snd = (π.a ≫ R.toBase).app b h := rfl
    have h2 : (π.a ≫ R.toBase).app b h = h ≫ p := by
      rw [← hp_map]; rfl
    exact (ulift_discrete_eq' (qR h).snd).trans
      (congrArg (fun u => ULift.up (Discrete.mk u)) (h1.trans h2))
  have hqR_nat_fst : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (h : b.unop ⟶ π.U),
      pt W.V.obj (qR (u.unop ≫ h)).fst = W.V.obj.map u (pt W.V.obj (qR h).fst) := by
    intro b b' u h
    have hπ : π.a.app b' (u.unop ≫ h) = R.space.map u (π.a.app b h) :=
      NatTrans.naturality_apply π.a u h
    have eNat := (R.naturality u).app (ULift.up (Discrete.mk (π.a.app b h)))
    calc pt W.V.obj (qR (u.unop ≫ h)).fst
        = pt W.V.obj ((R.equiv b').obj (ULift.up (Discrete.mk (R.space.map u (π.a.app b h))))).fst := by
          change pt W.V.obj ((R.equiv b').obj (ULift.up (Discrete.mk (π.a.app b' (u.unop ≫ h))))).fst = _
          rw [hπ]
      _ = pt W.V.obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} W.v T_v u).obj (qR h)).fst :=
          hom_eq W.V.obj eNat.hom.fst
      _ = W.V.obj.map u (pt W.V.obj (qR h).fst) := pt_map' W.V.obj u.unop _
  let kφ : AlgSpace.ofScheme.obj π.U ⟶ W.V := ObjectProperty.homMk
    { app := fun b => TypeCat.ofHom fun h => pt W.V.obj (qR h).fst
      naturality := fun {b b'} u => by
        ext h
        exact hqR_nat_fst u h }
  let kα : ∀ (b : Scheme.{u}ᵒᵖ) (h : b.unop ⟶ π.U),
      ((F.obj Z).v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk h)) ≅
        (W.v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (kφ.hom.app b h))) :=
    fun b h =>
      (T_v.app ⟨b⟩).toFunctor.mapIso (eqToIso (hqR_snd h).symm) ≪≫
        (qR h).iso.symm ≪≫
        (W.v.app ⟨b⟩).toFunctor.mapIso (eqToIso (ulift_discrete_eq' (qR h).fst))
  have hkα_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (h : b.unop ⟶ π.U),
      ((F.obj Z).v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk h)) ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (kα b h).hom =
        (kα b' (u.unop ≫ h)).hom ≫
          (W.v.app ⟨b'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply kφ.hom u h⟩ :
              (ULift.up (Discrete.mk (kφ.hom.app b' (u.unop ≫ h)))) ⟶
                (ULift.up (Discrete.mk (W.V.obj.map u (kφ.hom.app b h))))) ≫
          (W.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (kφ.hom.app b h))) := by
    intro b b' u h
    have hπ : π.a.app b' (u.unop ≫ h) = R.space.map u (π.a.app b h) :=
      NatTrans.naturality_apply π.a u h
    let eNat := (R.naturality u).app (ULift.up (Discrete.mk (π.a.app b h)))
    let eEq : qR (u.unop ≫ h) ≅ (R.equiv b').obj (ULift.up (Discrete.mk (R.space.map u (π.a.app b h)))) :=
      eqToIso (by dsimp [qR]; rw [hπ])
    let eAll := eEq ≪≫ eNat
    have hw : (W.v.app ⟨b'⟩).toFunctor.map eAll.hom.fst ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} W.v T_v u).obj (qR h)).iso.hom =
        (qR (u.unop ≫ h)).iso.hom ≫ (T_v.app ⟨b'⟩).toFunctor.map eAll.hom.snd := eAll.hom.w
    have htwo : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} W.v T_v u).obj (qR h)).iso.hom =
        (W.v.naturality u.toLoc).hom.toNatTrans.app (qR h).fst ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (qR h).iso.hom ≫
            (T_v.naturality u.toLoc).inv.toNatTrans.app (qR h).snd := by
      dsimp [TauCeti.Stack.twoFiberProduct.map, twoFibreProductCospan]
      simp
    rw [htwo] at hw
    have hnat_F : ((F.obj Z).v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk h)) =
        (T_v.app ⟨b'⟩).toFunctor.map
          (eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) (Category.assoc u.unop h p))) ≫
        (T_v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (h ≫ p))) := by
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
      change (T_v.app ⟨b'⟩).toFunctor.map _ ≫ _ = _
      congr 1
    have hnat_T_eq : ∀ {a₁ a₂ : ULift.{u + 1} (Discrete (b.unop ⟶ T))} (ha : a₁ = a₂),
        (T_v.naturality u.toLoc).hom.toNatTrans.app a₁ ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((T_v.app ⟨b⟩).toFunctor.map (eqToHom ha)) =
        (T_v.app ⟨b'⟩).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.map (eqToHom ha)) ≫
          (T_v.naturality u.toLoc).hom.toNatTrans.app a₂ := by
      rintro a₁ _ rfl; simp
    have hnat_W_eq : ∀ {a₁ a₂ : ULift.{u + 1} (Discrete (W.V.obj.obj b))} (ha : a₁ = a₂),
        (W.v.naturality u.toLoc).hom.toNatTrans.app a₁ ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((W.v.app ⟨b⟩).toFunctor.map (eqToHom ha)) =
        (W.v.app ⟨b'⟩).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} W.V.obj).map u.toLoc).toFunctor.map (eqToHom ha)) ≫
          (W.v.naturality u.toLoc).hom.toNatTrans.app a₂ := by
      rintro a₁ _ rfl; simp
    have hw_inv : (T_v.app ⟨b'⟩).toFunctor.map eAll.hom.snd ≫
        (T_v.naturality u.toLoc).hom.toNatTrans.app (qR h).snd ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (qR h).iso.inv =
        (qR (u.unop ≫ h)).iso.inv ≫ (W.v.app ⟨b'⟩).toFunctor.map eAll.hom.fst ≫
          (W.v.naturality u.toLoc).hom.toNatTrans.app (qR h).fst := by
      have h1 : (qR (u.unop ≫ h)).iso.inv ≫
          ((W.v.app ⟨b'⟩).toFunctor.map eAll.hom.fst ≫
            (W.v.naturality u.toLoc).hom.toNatTrans.app (qR h).fst ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (qR h).iso.hom ≫
            (T_v.naturality u.toLoc).inv.toNatTrans.app (qR h).snd) ≫
          (T_v.naturality u.toLoc).hom.toNatTrans.app (qR h).snd ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (qR h).iso.inv =
          (qR (u.unop ≫ h)).iso.inv ≫
          ((qR (u.unop ≫ h)).iso.hom ≫ (T_v.app ⟨b'⟩).toFunctor.map eAll.hom.snd) ≫
          (T_v.naturality u.toLoc).hom.toNatTrans.app (qR h).snd ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (qR h).iso.inv := by
        rw [hw]
      have hTinv : (T_v.naturality u.toLoc).inv.toNatTrans.app (qR h).snd ≫
          (T_v.naturality u.toLoc).hom.toNatTrans.app (qR h).snd = 𝟙 _ := by
        simp
      simp only [Category.assoc] at h1
      rw [Iso.inv_hom_id_assoc] at h1
      rw [reassoc_of% hTinv, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id] at h1
      erw [Category.comp_id] at h1
      exact h1.symm
    dsimp only [kα, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [hnat_F]
    simp only [Category.assoc]
    erw [reassoc_of% (hnat_T_eq (hqR_snd h).symm)]
    have hsd1 : (eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) (Category.assoc u.unop h p)) ≫
        (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.map
          (eqToHom (hqR_snd h).symm))) =
        eqToHom (hqR_snd (u.unop ≫ h)).symm ≫ eAll.hom.snd :=
      Subsingleton.elim _ _
    rw [← CategoryTheory.Functor.map_comp_assoc, hsd1, CategoryTheory.Functor.map_comp_assoc,
      reassoc_of% hw_inv]
    erw [hnat_W_eq (ulift_discrete_eq' (qR h).fst)]
    congr 1; congr 1
    rw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc]
    congr 1
    exact congrArg ((W.v.app ⟨b'⟩).toFunctor.map) (Subsingleton.elim _ _)
  let k : F.obj Z ⟶ W := EtaleSiteHom.ofComponents kφ kα hkα_nat
  let c : CategoricalPullback (W.v.app ⟨op SpecΩ⟩).toFunctor (T_v.app ⟨op SpecΩ⟩).toFunctor :=
    { fst := ULift.up (Discrete.mk w)
      snd := ULift.up (Discrete.mk s)
      iso := (W.v.app ⟨op SpecΩ⟩).toFunctor.mapIso (eqToIso (ulift_discrete_eq' z.snd).symm) ≪≫
        z.iso.symm ≪≫ ebt.symm }
  have : (R.equiv (op SpecΩ)).IsEquivalence := R.isEquivalence (op SpecΩ)
  let ξObj := (R.equiv (op SpecΩ)).objPreimage c
  let eξ := (R.equiv (op SpecΩ)).objObjPreimageIso c
  let ξ : R.space.obj (op SpecΩ) := pt R.space ξObj
  have hξObj : ξObj = ULift.up (Discrete.mk ξ) := ulift_discrete_eq' ξObj
  have hξBase : R.toBase.app (op SpecΩ) ξ = s := by
    have h1 : R.toBase.app (op SpecΩ) ξ = pt (yoneda.obj T) ((R.equiv (op SpecΩ)).obj ξObj).snd := by
      rw [hξObj]; rfl
    exact h1.trans (hom_eq (yoneda.obj T) eξ.hom.snd)
  let ξMap : yoneda.obj SpecΩ ⟶ R.space := yonedaEquiv.symm ξ
  let hr := π.isEtaleAtlas.relativelyRepresentable
  have : Etale (hr.snd ξMap) := π.isEtaleAtlas.etale_snd ξMap
  have hqSurj : Surjective (hr.snd ξMap) := π.isEtaleAtlas.surjective_snd ξMap
  have : LocallyOfFiniteType (hr.snd ξMap) := inferInstance
  obtain ⟨z₀, -⟩ := hqSurj.surj (IsLocalRing.closedPoint Ω)
  obtain ⟨sec, hsec, -⟩ :=
    isClosed_univ.isLocallyClosed.exists_rationalPoint_mem (hr.snd ξMap) ⟨z₀, trivial⟩
  let tZ : SpecΩ ⟶ π.U := sec ≫ yoneda.preimage (hr.fst ξMap)
  have hπt : π.a.app (op SpecΩ) tZ = ξ := by
    have hmap : yoneda.map tZ ≫ π.a = ξMap := by
      calc yoneda.map tZ ≫ π.a
          = yoneda.map sec ≫ (yoneda.map (yoneda.preimage (hr.fst ξMap)) ≫ π.a) := by
            rw [CategoryTheory.Functor.map_comp, Category.assoc]
        _ = yoneda.map sec ≫ (hr.fst ξMap ≫ π.a) := by rw [yoneda.map_preimage]
        _ = yoneda.map sec ≫ (yoneda.map (hr.snd ξMap) ≫ ξMap) := by rw [hr.w ξMap]
        _ = (yoneda.map sec ≫ yoneda.map (hr.snd ξMap)) ≫ ξMap := by rw [Category.assoc]
        _ = yoneda.map (sec ≫ hr.snd ξMap) ≫ ξMap := by rw [← CategoryTheory.Functor.map_comp]
        _ = ξMap := by rw [hsec, CategoryTheory.Functor.map_id, Category.id_comp]
    have happ := congrArg (fun m : yoneda.obj SpecΩ ⟶ R.space => m.app (op SpecΩ) (𝟙 SpecΩ)) hmap
    have hL : (yoneda.map tZ ≫ π.a).app (op SpecΩ) (𝟙 SpecΩ) = π.a.app (op SpecΩ) tZ := by
      change π.a.app (op SpecΩ) (𝟙 SpecΩ ≫ tZ) = _
      rw [Category.id_comp]
    exact hL.symm.trans (happ.trans (Equiv.apply_symm_apply yonedaEquiv ξ))
  have htZp : tZ ≫ p = s := by
    have happ := congrArg (fun m : yoneda.obj π.U ⟶ yoneda.obj T => m.app (op SpecΩ) tZ) hp_map
    exact happ.trans (by
      change R.toBase.app (op SpecΩ) (π.a.app (op SpecΩ) tZ) = s
      rw [hπt, hξBase])
  let d : (liftedSmallEtalePoint' s).fiber.Elements :=
    Functor.elementsMk (liftedSmallEtalePoint' s).fiber Z (ULift.up (Over.homMk tZ htZp))
  refine ⟨d, ⟨Functor.Elements.homMk k ?_⟩⟩
  show (explicitGeomFiber' xpt).map k
      (cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal' T_v hT_vEt s xpt ebt d)) = e.val
  have hcast : ∀ {α β : Type (u + 1)} (h : α = β) (a : β), cast h (cast h.symm a) = a := by
    intro α β h a
    cases h
    rfl
  have hcast' : ∀ {α β : Type (u + 1)} (h : α = β) (a : α), cast h.symm (cast h a) = a := by
    intro α β h a
    cases h
    rfl
  have h3 := explicitGeomFiber'_cast_map_apply xpt k
    (cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal' T_v hT_vEt s xpt ebt d))
  simp only [hcast] at h3
  have h4 := congrArg (cast (geometricPointEtaleFiber_obj_eq xpt _).symm) h3
  simp only [hcast'] at h4
  rw [h4]
  have hz : e.val = cast (geometricPointEtaleFiber_obj_eq xpt _).symm z := by
    show e.val = cast (geometricPointEtaleFiber_obj_eq xpt _).symm (cast (geometricPointEtaleFiber_obj_eq xpt W) e.val)
    rw [hcast']
  rw [hz]
  congr 1
  have hqEq : qR tZ = (R.equiv (op SpecΩ)).obj ξObj := by
    change (R.equiv (op SpecΩ)).obj (ULift.up (Discrete.mk (π.a.app (op SpecΩ) tZ))) = _
    rw [hπt, ← hξObj]
  let eAll : qR tZ ≅ c := eqToIso hqEq ≪≫ eξ
  have hk_w : kφ.hom.app (op SpecΩ) tZ = w :=
    hom_eq W.V.obj eAll.hom.fst
  have hsnd_k : (geometricPointEtaleFiberMap xpt k
      (chartFiberLiftVal' T_v hT_vEt s xpt ebt d)).snd = z.snd := by
    rw [geometricPointEtaleFiberMap_snd]
    exact (congrArg (fun a => ULift.up (Discrete.mk a)) hk_w).trans (ulift_discrete_eq' z.snd).symm
  refine geometricPointEtaleFiberValue_ext hsnd_k ?_
  rw [geometricPointEtaleFiberMap_iso_hom]
  simp only [Category.assoc]
  have hαk : (EtaleSiteHom.α k (op SpecΩ) tZ).hom = (kα (op SpecΩ) tZ).hom := by
    rw [etaleSiteHom_α_ofComponents]
  erw [hαk]
  dsimp only [chartFiberLiftVal', kα, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  have heAll_w : (W.v.app ⟨op SpecΩ⟩).toFunctor.map eAll.hom.fst ≫ c.iso.hom =
      (qR tZ).iso.hom ≫ (T_v.app ⟨op SpecΩ⟩).toFunctor.map eAll.hom.snd := eAll.hom.w
  have heAll_inv : (T_v.app ⟨op SpecΩ⟩).toFunctor.map eAll.hom.snd ≫ c.iso.inv =
      (qR tZ).iso.inv ≫ (W.v.app ⟨op SpecΩ⟩).toFunctor.map eAll.hom.fst := by
    have h1 := congrArg (fun m => (qR tZ).iso.inv ≫ m ≫ c.iso.inv) heAll_w
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h1
    exact h1.symm
  have hsdT' : (eqToHom (congrArg (fun a : SpecΩ ⟶ T => ULift.up (Discrete.mk a)) htZp.symm) ≫
      eqToHom (hqR_snd tZ).symm) ≫ eAll.hom.snd = 𝟙 _ := Subsingleton.elim _ _
  have hsdW' : eqToHom (ulift_discrete_eq' (qR tZ).fst) ≫
      eqToHom (geometricPointEtaleFiberMap_snd xpt k
        (chartFiberLiftVal' T_v hT_vEt s xpt ebt d)).symm ≫
      eqToHom hsnd_k =
      eAll.hom.fst ≫ eqToHom (ulift_discrete_eq' z.snd).symm := Subsingleton.elim _ _
  calc ebt.inv ≫
        ((T_v.app ⟨op SpecΩ⟩).toFunctor.map
          (eqToHom (congrArg (fun a : SpecΩ ⟶ T => ULift.up (Discrete.mk a)) htZp.symm))) ≫
        (T_v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (hqR_snd tZ).symm) ≫
        (qR tZ).iso.inv ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (ulift_discrete_eq' (qR tZ).fst)) ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map
          (eqToHom (geometricPointEtaleFiberMap_snd xpt k
            (chartFiberLiftVal' T_v hT_vEt s xpt ebt d)).symm) ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom hsnd_k)
      = ebt.inv ≫
        ((T_v.app ⟨op SpecΩ⟩).toFunctor.map
          (eqToHom (congrArg (fun a : SpecΩ ⟶ T => ULift.up (Discrete.mk a)) htZp.symm))) ≫
        (T_v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (hqR_snd tZ).symm) ≫
        (qR tZ).iso.inv ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eAll.hom.fst ≫ eqToHom (ulift_discrete_eq' z.snd).symm) := by
          congr 4
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hsdW']
    _ = ebt.inv ≫
        ((T_v.app ⟨op SpecΩ⟩).toFunctor.map
          (eqToHom (congrArg (fun a : SpecΩ ⟶ T => ULift.up (Discrete.mk a)) htZp.symm))) ≫
        (T_v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (hqR_snd tZ).symm) ≫
        ((T_v.app ⟨op SpecΩ⟩).toFunctor.map eAll.hom.snd ≫ c.iso.inv) ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (ulift_discrete_eq' z.snd).symm) := by
          rw [CategoryTheory.Functor.map_comp, ← Category.assoc (qR tZ).iso.inv, ← heAll_inv]
    _ = ebt.inv ≫ c.iso.inv ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (ulift_discrete_eq' z.snd).symm) := by
          congr 1
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
            ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hsdT',
            CategoryTheory.Functor.map_id, Category.id_comp]
    _ = z.iso.hom := by
          dsimp only [c, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, eqToIso.inv]
          simp only [Category.assoc]
          rw [Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp,
            eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
          erw [Category.comp_id]

/-- Equalizer for `chartPointToFiberElements'`. -/
private lemma chartPointToFiberElements_equalize' {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (T_v : StackInGroupoids.Hom (schemeStack T) X)
    (hT_vEt : IsRepresentableWith (HoldsViaSome @Etale) T_v)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ T)
    (xpt : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of Ω))) X)
    (ebt : (T_v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk s)) ≅
      (xpt.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of Ω))))))
    {e : (explicitGeomFiber' xpt).Elements}
    {d : (liftedSmallEtalePoint' s).fiber.Elements}
    (φ₁ φ₂ : (chartPointToFiberElements' T_v hT_vEt s xpt ebt).obj d ⟶ e) :
    ∃ (d' : (liftedSmallEtalePoint' s).fiber.Elements) (gm : d' ⟶ d),
      (chartPointToFiberElements' T_v hT_vEt s xpt ebt).map gm ≫ φ₁ =
        (chartPointToFiberElements' T_v hT_vEt s xpt ebt).map gm ≫ φ₂ := by
  let SpecΩ : Scheme.{u} := Spec (CommRingCat.of Ω)
  let F := chartToEtaleSite T_v hT_vEt
  let W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := e.obj
  let Z : T.Etale := d.obj
  let zZ : (liftedSmallEtalePoint' s).fiber.obj Z := d.val
  let f₁ : F.obj Z ⟶ W := φ₁.hom
  let f₂ : F.obj Z ⟶ W := φ₂.hom
  obtain ⟨R, hREt⟩ := W.isEtale.2.2 Z.left (F.obj Z).v
  have mkSection : ∀ (f : F.obj Z ⟶ W),
      ∃ σ : yoneda.obj Z.left ⟶ R.space,
        σ ≫ R.toBase = 𝟙 (yoneda.obj Z.left) ∧
        ∀ (b : Scheme.{u}ᵒᵖ) (u : b.unop ⟶ Z.left),
          Nonempty ((R.equiv b).obj (ULift.up (Discrete.mk (σ.app b u))) ≅
            (⟨ULift.up (Discrete.mk (f.φ.hom.app b u)), ULift.up (Discrete.mk u),
              (f.α b u).symm⟩ :
              CategoricalPullback (W.v.app ⟨b⟩).toFunctor ((F.obj Z).v.app ⟨b⟩).toFunctor)) := by
    intro f
    obtain ⟨σ, hσ⟩ := SpaceRep.exists_lift R f.φ.hom (𝟙 (yoneda.obj Z.left))
      (fun b u => (f.α b u).symm) (by
        intro b b' w u
        have hnat := f.α_naturality w u
        have hnatW : (W.v.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (f.φ.hom.app b u))) ≫
            (X.toSchPseudofunctor.map w.toLoc).toFunctor.map (f.α b u).inv ≫
            ((F.obj Z).v.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk u)) =
            (W.v.app ⟨b'⟩).toFunctor.map
              (⟨(NatTrans.naturality_apply f.φ.hom w u).symm⟩ :
                (ULift.up (Discrete.mk (W.V.obj.map w (f.φ.hom.app b u)))) ⟶
                  (ULift.up (Discrete.mk (f.φ.hom.app b' (w.unop ≫ u))))) ≫
            (f.α b' (w.unop ≫ u)).inv := by
          have hA : (f.α b' (w.unop ≫ u)).hom ≫
              (W.v.app ⟨b'⟩).toFunctor.map
                (⟨NatTrans.naturality_apply f.φ.hom w u⟩ :
                  (ULift.up (Discrete.mk (f.φ.hom.app b' (w.unop ≫ u)))) ⟶
                    (ULift.up (Discrete.mk (W.V.obj.map w (f.φ.hom.app b u))))) ≫
              (W.v.naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk (f.φ.hom.app b u))) =
              ((F.obj Z).v.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk u)) ≫
              (X.toSchPseudofunctor.map w.toLoc).toFunctor.map (f.α b u).hom := hnat.symm
          have hF_inv : ((F.obj Z).v.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk u)) ≫
              ((F.obj Z).v.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk u)) = 𝟙 _ := by
            simp
          have hW_inv : (W.v.app ⟨b'⟩).toFunctor.map
              (⟨(NatTrans.naturality_apply f.φ.hom w u).symm⟩ :
                (ULift.up (Discrete.mk (W.V.obj.map w (f.φ.hom.app b u)))) ⟶
                  (ULift.up (Discrete.mk (f.φ.hom.app b' (w.unop ≫ u))))) ≫
              (W.v.app ⟨b'⟩).toFunctor.map
                (⟨NatTrans.naturality_apply f.φ.hom w u⟩ :
                  (ULift.up (Discrete.mk (f.φ.hom.app b' (w.unop ≫ u)))) ⟶
                    (ULift.up (Discrete.mk (W.V.obj.map w (f.φ.hom.app b u))))) = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp]
            exact CategoryTheory.Functor.map_id _ _
          have hcomp := congrArg (fun m =>
            (W.v.app ⟨b'⟩).toFunctor.map
              (⟨(NatTrans.naturality_apply f.φ.hom w u).symm⟩ :
                (ULift.up (Discrete.mk (W.V.obj.map w (f.φ.hom.app b u)))) ⟶
                  (ULift.up (Discrete.mk (f.φ.hom.app b' (w.unop ≫ u))))) ≫
            (f.α b' (w.unop ≫ u)).inv ≫
            m ≫
            (X.toSchPseudofunctor.map w.toLoc).toFunctor.map (f.α b u).inv ≫
            ((F.obj Z).v.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk u))) hA
          simp only [Category.assoc] at hcomp
          rw [Iso.inv_hom_id_assoc] at hcomp
          rw [reassoc_of% hW_inv] at hcomp
          rw [← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id,
            CategoryTheory.Functor.map_id, Category.id_comp, hF_inv] at hcomp
          erw [Category.comp_id] at hcomp
          exact hcomp
        have htriv : ((F.obj Z).v.app ⟨b'⟩).toFunctor.map
            (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj Z.left) (X := b')
              (M := ULift.up (Discrete.mk ((yoneda.obj Z.left).map w u)))
              (N := ULift.up (Discrete.mk (w.unop ≫ u)))
              (NatTrans.naturality_apply (𝟙 (yoneda.obj Z.left)) w u).symm) = 𝟙 _ :=
          CategoryTheory.Functor.map_id _ _
        rw [htriv]
        erw [Category.comp_id]
        exact hnatW)
    refine ⟨σ, ?_, hσ⟩
    ext b u
    obtain ⟨eσ⟩ := hσ b u
    exact hom_eq (yoneda.obj Z.left) eσ.hom.snd
  obtain ⟨σ₁, hσ₁base, hσ₁spec⟩ := mkSection f₁
  obtain ⟨σ₂, hσ₂base, hσ₂spec⟩ := mkSection f₂
  let hr := R.isAlgebraicSpace.representableDiagonal.relativelyRepresentable σ₁
  let E : Scheme.{u} := hr.pullback σ₂
  let j : E ⟶ Z.left := hr.snd σ₂
  have hj_eq : yoneda.map j ≫ σ₁ = yoneda.map j ≫ σ₂ := by
    have h1 : hr.fst' σ₂ = hr.snd σ₂ := yoneda.map_injective (by
      calc yoneda.map (hr.fst' σ₂)
          = yoneda.map (hr.fst' σ₂) ≫ (σ₁ ≫ R.toBase) := by rw [hσ₁base, Category.comp_id]
        _ = (yoneda.map (hr.fst' σ₂) ≫ σ₁) ≫ R.toBase := by rw [Category.assoc]
        _ = (yoneda.map (hr.snd σ₂) ≫ σ₂) ≫ R.toBase := by rw [(hr.isPullback' σ₂).w]
        _ = yoneda.map (hr.snd σ₂) ≫ (σ₂ ≫ R.toBase) := by rw [Category.assoc]
        _ = yoneda.map (hr.snd σ₂) := by rw [hσ₂base, Category.comp_id])
    calc yoneda.map j ≫ σ₁
        = yoneda.map (hr.fst' σ₂) ≫ σ₁ := by dsimp only [j]; rw [← h1]
      _ = yoneda.map (hr.snd σ₂) ≫ σ₂ := (hr.isPullback' σ₂).w
  have hidEt : HoldsViaSome @Etale (𝟙 (yoneda.obj Z.left)) := by
    refine ⟨⟨Z.left, 𝟙 (yoneda.obj Z.left),
      ⟨(MorphismProperty.presheaf @Etale.{u}).of_isIso (𝟙 _),
        (MorphismProperty.presheaf @Surjective.{u}).of_isIso (𝟙 _)⟩⟩, ?_⟩
    show Etale (yoneda.preimage (𝟙 (yoneda.obj Z.left) ≫ 𝟙 (yoneda.obj Z.left)))
    rw [Category.comp_id]
    have : yoneda.preimage (𝟙 (yoneda.obj Z.left)) = 𝟙 Z.left :=
      yoneda.map_injective (by rw [yoneda.map_preimage, CategoryTheory.Functor.map_id])
    rw [this]
    infer_instance
  have hjHolds : HoldsViaSome @Etale (yoneda.map j) :=
    holdsViaSome_etale_of_section_pullback R.isAlgebraicSpace
      (𝟙 (yoneda.obj Z.left)) R.toBase σ₁ σ₂ (yoneda.map j)
      (hr.isPullback' σ₂).isoPullback
      hσ₁base hσ₂base (by simp [j]) hidEt hREt
  obtain ⟨πE, hj'Et⟩ := hjHolds
  let j' : πE.U ⟶ Z.left := yoneda.preimage (πE.a ≫ yoneda.map j)
  have : Etale j' := hj'Et
  have hj'_map : yoneda.map j' = πE.a ≫ yoneda.map j := yoneda.map_preimage _
  have hσ_agree : σ₁.app (op SpecΩ) zZ.down.left = σ₂.app (op SpecΩ) zZ.down.left := by
    obtain ⟨e₁⟩ := hσ₁spec (op SpecΩ) zZ.down.left
    obtain ⟨e₂⟩ := hσ₂spec (op SpecΩ) zZ.down.left
    have hcast : ∀ {α β : Type (u + 1)} (h : α = β) (a : β), cast h (cast h.symm a) = a := by
      intro α β h a
      cases h
      rfl
    have hm : (explicitGeomFiber' xpt).map f₁
          (cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal' T_v hT_vEt s xpt ebt d)) =
        (explicitGeomFiber' xpt).map f₂
          (cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal' T_v hT_vEt s xpt ebt d)) :=
      φ₁.map_val.trans φ₂.map_val.symm
    have hmap_eq : geometricPointEtaleFiberMap xpt f₁ (chartFiberLiftVal' T_v hT_vEt s xpt ebt d) =
        geometricPointEtaleFiberMap xpt f₂ (chartFiberLiftVal' T_v hT_vEt s xpt ebt d) := by
      have hcm := congrArg (cast (geometricPointEtaleFiber_obj_eq xpt _)) hm
      rw [explicitGeomFiber'_cast_map_apply, explicitGeomFiber'_cast_map_apply] at hcm
      simpa only [hcast] using hcm
    have hφ_eq : f₁.φ.hom.app (op SpecΩ) zZ.down.left = f₂.φ.hom.app (op SpecΩ) zZ.down.left := by
      have hs := congrArg (fun a => a.snd.down.as) hmap_eq
      rw [geometricPointEtaleFiberMap_snd, geometricPointEtaleFiberMap_snd] at hs
      exact hs
    have hα_eq : (f₁.α (op SpecΩ) zZ.down.left).hom ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map
          (eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) hφ_eq)) =
        (f₂.α (op SpecΩ) zZ.down.left).hom := by
      have h1 := geometricPointEtaleFiberMap_iso_hom xpt f₁
        (chartFiberLiftVal' T_v hT_vEt s xpt ebt d)
      have h2 := geometricPointEtaleFiberMap_iso_hom xpt f₂
        (chartFiberLiftVal' T_v hT_vEt s xpt ebt d)
      have hiso : (geometricPointEtaleFiberMap xpt f₁
            (chartFiberLiftVal' T_v hT_vEt s xpt ebt d)).iso.hom ≫
          (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (congrArg (·.snd) hmap_eq)) =
          (geometricPointEtaleFiberMap xpt f₂
            (chartFiberLiftVal' T_v hT_vEt s xpt ebt d)).iso.hom := by
        have hgen : ∀ (a b : geometricPointEtaleFiberValue xpt W) (h : a = b),
            a.iso.hom ≫ (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (congrArg (·.snd) h)) = b.iso.hom := by
          rintro a _ rfl
          simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
          erw [Category.comp_id]
        exact hgen _ _ hmap_eq
      rw [h1, h2] at hiso
      simp only [Category.assoc] at hiso
      have hcancel := (cancel_epi (chartFiberLiftVal' T_v hT_vEt s xpt ebt d).iso.hom).mp hiso
      have hsd : eqToHom (geometricPointEtaleFiberMap_snd xpt f₁
            (chartFiberLiftVal' T_v hT_vEt s xpt ebt d)).symm ≫
          eqToHom (congrArg (·.snd) hmap_eq) =
          eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) hφ_eq) ≫
          eqToHom (geometricPointEtaleFiberMap_snd xpt f₂
            (chartFiberLiftVal' T_v hT_vEt s xpt ebt d)).symm :=
        Subsingleton.elim _ _
      rw [← CategoryTheory.Functor.map_comp, hsd, CategoryTheory.Functor.map_comp,
        ← Category.assoc] at hcancel
      exact (cancel_mono ((W.v.app ⟨op SpecΩ⟩).toFunctor.map
        (eqToHom (geometricPointEtaleFiberMap_snd xpt f₂
          (chartFiberLiftVal' T_v hT_vEt s xpt ebt d)).symm))).mp hcancel
    let e12 : (⟨ULift.up (Discrete.mk (f₁.φ.hom.app (op SpecΩ) zZ.down.left)),
          ULift.up (Discrete.mk zZ.down.left), (f₁.α (op SpecΩ) zZ.down.left).symm⟩ :
          CategoricalPullback (W.v.app ⟨op SpecΩ⟩).toFunctor ((F.obj Z).v.app ⟨op SpecΩ⟩).toFunctor) ≅
        ⟨ULift.up (Discrete.mk (f₂.φ.hom.app (op SpecΩ) zZ.down.left)),
          ULift.up (Discrete.mk zZ.down.left), (f₂.α (op SpecΩ) zZ.down.left).symm⟩ :=
      CategoricalPullback.mkIso
        (eqToIso (congrArg (fun a => ULift.up (Discrete.mk a)) hφ_eq))
        (Iso.refl _)
        (by
          simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id, Iso.symm_hom]
          have hinv := congrArg (fun m => (f₁.α (op SpecΩ) zZ.down.left).inv ≫ m ≫
            (f₂.α (op SpecΩ) zZ.down.left).inv) hα_eq
          simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at hinv
          exact hinv)
    have : (R.equiv (op SpecΩ)).IsEquivalence := R.isEquivalence (op SpecΩ)
    exact hom_eq R.space ((R.equiv (op SpecΩ)).preimageIso (e₁ ≪≫ e12 ≪≫ e₂.symm)).hom
  have hσ_map_eq : yoneda.map zZ.down.left ≫ σ₁ = yoneda.map zZ.down.left ≫ σ₂ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    exact hσ_agree
  let zE : SpecΩ ⟶ E := hr.lift' zZ.down.left zZ.down.left hσ_map_eq
  have hzEj : zE ≫ j = zZ.down.left := hr.lift'_snd _ _ _
  let hrE := πE.isEtaleAtlas.relativelyRepresentable
  have : Etale (hrE.snd (yoneda.map zE)) := πE.isEtaleAtlas.etale_snd (yoneda.map zE)
  have hqESurj : Surjective (hrE.snd (yoneda.map zE)) :=
    πE.isEtaleAtlas.surjective_snd (yoneda.map zE)
  have : LocallyOfFiniteType (hrE.snd (yoneda.map zE)) := inferInstance
  obtain ⟨w₀, -⟩ := hqESurj.surj (IsLocalRing.closedPoint Ω)
  obtain ⟨secE, hsecE, -⟩ :=
    isClosed_univ.isLocallyClosed.exists_rationalPoint_mem (hrE.snd (yoneda.map zE)) ⟨w₀, trivial⟩
  let zU : SpecΩ ⟶ πE.U := secE ≫ yoneda.preimage (hrE.fst (yoneda.map zE))
  have hzUj' : zU ≫ j' = zZ.down.left := yoneda.map_injective (by
    calc yoneda.map (zU ≫ j')
        = yoneda.map secE ≫ (yoneda.map (yoneda.preimage (hrE.fst (yoneda.map zE))) ≫
            πE.a) ≫ yoneda.map j := by
          rw [CategoryTheory.Functor.map_comp, hj'_map, CategoryTheory.Functor.map_comp,
            Category.assoc, Category.assoc]
      _ = yoneda.map secE ≫ (hrE.fst (yoneda.map zE) ≫ πE.a) ≫ yoneda.map j := by
          rw [yoneda.map_preimage]
      _ = yoneda.map secE ≫ (yoneda.map (hrE.snd (yoneda.map zE)) ≫ yoneda.map zE) ≫
            yoneda.map j := by rw [hrE.w (yoneda.map zE)]
      _ = yoneda.map (secE ≫ hrE.snd (yoneda.map zE)) ≫ yoneda.map (zE ≫ j) := by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          simp only [Category.assoc]
      _ = yoneda.map zZ.down.left := by
          rw [hsecE, hzEj, CategoryTheory.Functor.map_id, Category.id_comp])
  have : Etale (j' ≫ Z.hom) := AlgebraicGeometry.Etale.etale_comp j' Z.hom
  let Z' : T.Etale := AlgebraicGeometry.Scheme.Etale.mk (j' ≫ Z.hom)
  let g : Z' ⟶ Z := MorphismProperty.Over.homMk j' rfl
  let d' : (liftedSmallEtalePoint' s).fiber.Elements := Functor.elementsMk
    (liftedSmallEtalePoint' s).fiber Z'
    (ULift.up (Over.homMk zU (by
      change zU ≫ (j' ≫ Z.hom) = s
      rw [← Category.assoc, hzUj']
      exact zZ.down.w)))
  let gm : d' ⟶ d := Functor.Elements.homMk g (by
    apply congrArg ULift.up
    apply Over.OverMorphism.ext
    exact hzUj')
  refine ⟨d', gm, ?_⟩
  apply Functor.Elements.hom_ext
  change F.map g ≫ f₁ = F.map g ≫ f₂
  have hj'_σ : yoneda.map j' ≫ σ₁ = yoneda.map j' ≫ σ₂ := by
    rw [hj'_map, Category.assoc, hj_eq, Category.assoc]
  have heq_pointwise : ∀ (b : Scheme.{u}ᵒᵖ) (u : b.unop ⟶ πE.U),
      f₁.φ.hom.app b (u ≫ j') = f₂.φ.hom.app b (u ≫ j') ∧
      (f₁.α b (u ≫ j')).hom ≍ (f₂.α b (u ≫ j')).hom := by
    intro b u
    have hσu : σ₁.app b (u ≫ j') = σ₂.app b (u ≫ j') := by
      have := congrArg (fun m : yoneda.obj πE.U ⟶ R.space => m.app b u) hj'_σ
      exact this
    obtain ⟨e₁⟩ := hσ₁spec b (u ≫ j')
    obtain ⟨e₂⟩ := hσ₂spec b (u ≫ j')
    let e12 := e₁.symm ≪≫ eqToIso (by rw [hσu]) ≪≫ e₂
    have hφ : f₁.φ.hom.app b (u ≫ j') = f₂.φ.hom.app b (u ≫ j') :=
      hom_eq W.V.obj e12.hom.fst
    refine ⟨hφ, ?_⟩
    have hw : (W.v.app ⟨b⟩).toFunctor.map e12.hom.fst ≫ (f₂.α b (u ≫ j')).inv =
        (f₁.α b (u ≫ j')).inv ≫ ((F.obj Z).v.app ⟨b⟩).toFunctor.map e12.hom.snd := e12.hom.w
    have hsnd : ((F.obj Z).v.app ⟨b⟩).toFunctor.map e12.hom.snd = 𝟙 _ := by
      rw [discrete_hom_eq_eqToHom' e12.hom.snd rfl, eqToHom_refl, CategoryTheory.Functor.map_id]
    rw [hsnd, Category.comp_id] at hw
    have hfst : e12.hom.fst = eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) hφ) :=
      discrete_hom_eq_eqToHom' _ _
    rw [hfst] at hw
    have hcomp : ∀ (w₁ w₂ : W.V.obj.obj b) (h : w₁ = w₂)
        (α₁ : ((F.obj Z).v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ j'))) ≅
          (W.v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk w₁)))
        (α₂ : ((F.obj Z).v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ j'))) ≅
          (W.v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk w₂))),
        (W.v.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) h)) ≫ α₂.inv =
          α₁.inv → α₁.hom ≍ α₂.hom := by
      rintro w₁ _ rfl α₁ α₂ hinv
      simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp] at hinv
      exact heq_of_eq (congrArg Iso.hom (Iso.ext_inv hinv).symm)
    exact hcomp _ _ hφ (f₁.α b (u ≫ j')) (f₂.α b (u ≫ j')) hw
  apply EtaleSiteHom.ext_α
  · apply ObjectProperty.hom_ext
    ext b u
    exact (heq_pointwise b u).1
  · intro b u
    have hcomp1 : (EtaleSiteHom.α (F.map g ≫ f₁) b u).hom =
        (EtaleSiteHom.α (F.map g) b u).hom ≫ (f₁.α b (u ≫ j')).hom := by
      change (EtaleSiteHom.α (EtaleSiteHom.ofComponents _ _ _) b u).hom = _
      rw [etaleSiteHom_α_ofComponents]
      rfl
    have hcomp2 : (EtaleSiteHom.α (F.map g ≫ f₂) b u).hom =
        (EtaleSiteHom.α (F.map g) b u).hom ≫ (f₂.α b (u ≫ j')).hom := by
      change (EtaleSiteHom.α (EtaleSiteHom.ofComponents _ _ _) b u).hom = _
      rw [etaleSiteHom_α_ofComponents]
      rfl
    rw [hcomp1, hcomp2]
    have hcongr : ∀ {A₁ A₂ : X.toSchPseudofunctor.obj ⟨b⟩}
        {B₁ B₂ : X.toSchPseudofunctor.obj ⟨b⟩} (hB : B₁ = B₂)
        (p : A₁ ⟶ A₂) (q₁ : A₂ ⟶ B₁) (q₂ : A₂ ⟶ B₂),
        q₁ ≍ q₂ → p ≫ q₁ ≍ p ≫ q₂ := by
      rintro A₁ A₂ B₁ _ rfl p q₁ q₂ hq
      cases eq_of_heq hq
      exact HEq.rfl
    exact hcongr (congrArg (fun w => (W.v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk w)))
      (heq_pointwise b u).1) _ _ _ (heq_pointwise b u).2

private lemma chartPointToFiberElements_initial' {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (T_v : StackInGroupoids.Hom (schemeStack T) X)
    (hT_vEt : IsRepresentableWith (HoldsViaSome @Etale) T_v)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ T)
    (xpt : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of Ω))) X)
    (ebt : (T_v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk s)) ≅
      (xpt.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of Ω)))))) :
    (chartPointToFiberElements' T_v hT_vEt s xpt ebt).Initial := by
  haveI : IsCofiltered (liftedSmallEtalePoint' s).fiber.Elements :=
    (liftedSmallEtalePoint' s).isCofiltered
  exact Functor.initial_of_exists_of_isCofiltered _
    (fun e => chartPointToFiberElements_dominance' T_v hT_vEt s xpt ebt e)
    (fun φ₁ φ₂ => chartPointToFiberElements_equalize' T_v hT_vEt s xpt ebt φ₁ φ₂)

/-- Projection `FlatChartPair f s t ⥤ (liftedSmallEtalePoint' t).fiber.Elements`. -/
private noncomputable def projV {U V : Scheme.{u}} (f : V ⟶ U)
    {K : Type u} [Field K] [IsSepClosed K]
    (s : Spec (CommRingCat.of K) ⟶ U) (t : Spec (CommRingCat.of K) ⟶ V) :
    FlatChartPair f s t ⥤ (liftedSmallEtalePoint' t).fiber.Elements where
  obj d := Functor.elementsMk (liftedSmallEtalePoint' t).fiber d.V'
    (ULift.up (Over.homMk d.t' d.ht'))
  map m := Functor.Elements.homMk m.β (by
    apply congrArg ULift.up
    apply Over.OverMorphism.ext
    exact m.hβ)
  map_id _ := by apply Functor.Elements.hom_ext; rfl
  map_comp _ _ := by apply Functor.Elements.hom_ext; rfl

/-- Projection `FlatChartPair f s t ⥤ (liftedSmallEtalePoint' s).fiber.Elements`. -/
private noncomputable def projU {U V : Scheme.{u}} (f : V ⟶ U)
    {K : Type u} [Field K] [IsSepClosed K]
    (s : Spec (CommRingCat.of K) ⟶ U) (t : Spec (CommRingCat.of K) ⟶ V) :
    FlatChartPair f s t ⥤ (liftedSmallEtalePoint' s).fiber.Elements where
  obj d := Functor.elementsMk (liftedSmallEtalePoint' s).fiber d.U'
    (ULift.up (Over.homMk d.s' d.hs'))
  map m := Functor.Elements.homMk m.α (by
    apply congrArg ULift.up
    apply Over.OverMorphism.ext
    exact m.hα)
  map_id _ := by apply Functor.Elements.hom_ext; rfl
  map_comp _ _ := by apply Functor.Elements.hom_ext; rfl

private lemma projV_initial {U V : Scheme.{u}} (f : V ⟶ U)
    {K : Type u} [Field K] [IsSepClosed K]
    (s : Spec (CommRingCat.of K) ⟶ U) (t : Spec (CommRingCat.of K) ⟶ V)
    (htf : t ≫ f = s) :
    (projV f s t).Initial := by
  haveI : IsCofiltered (FlatChartPair f s t) := flatChartPair_isCofiltered htf
  refine Functor.initial_of_exists_of_isCofiltered _ (fun e => ?_) (fun {e d} k₁ k₂ => ?_)
  · let Z : V.Etale := e.obj
    let tZ : Spec (CommRingCat.of K) ⟶ Z.left := e.val.down.left
    have htZ : tZ ≫ Z.hom = t := e.val.down.w
    obtain ⟨WU, hWUaff, s', hs'⟩ := shrink_to_affineOpen s
    let U' : U.Etale := Scheme.Etale.mk WU.ι
    let Zpb : Scheme.{u} := pullback (Z.hom ≫ f) WU.ι
    have : Etale Z.hom := Z.prop
    have : Etale (pullback.fst (Z.hom ≫ f) WU.ι) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback (Z.hom ≫ f) WU.ι).flip inferInstance
    let tpb : Spec (CommRingCat.of K) ⟶ Zpb :=
      pullback.lift tZ s' (by rw [← Category.assoc, htZ, htf, hs'])
    obtain ⟨WV, hWVaff, t', ht'⟩ := shrink_to_affineOpen tpb
    have : Etale ((WV.ι ≫ pullback.fst (Z.hom ≫ f) WU.ι) ≫ Z.hom) := inferInstance
    let V' : V.Etale := Scheme.Etale.mk ((WV.ι ≫ pullback.fst (Z.hom ≫ f) WU.ι) ≫ Z.hom)
    let f' : WV.toScheme ⟶ WU.toScheme := WV.ι ≫ pullback.snd (Z.hom ≫ f) WU.ι
    let d : FlatChartPair f s t :=
      { U' := U', hU' := hWUaff, s' := s', hs' := hs'
        V' := V', hV' := hWVaff, t' := t'
        ht' := by
          change t' ≫ (WV.ι ≫ pullback.fst (Z.hom ≫ f) WU.ι) ≫ Z.hom = t
          rw [← Category.assoc, ← Category.assoc, ht', pullback.lift_fst, htZ]
        f' := f'
        hf'_comm := by
          change ((WV.ι ≫ pullback.fst (Z.hom ≫ f) WU.ι) ≫ Z.hom) ≫ f =
            (WV.ι ≫ pullback.snd (Z.hom ≫ f) WU.ι) ≫ WU.ι
          simp only [Category.assoc, pullback.condition]
        hf'_pt := by
          dsimp only [f']
          rw [← Category.assoc, ht', pullback.lift_snd] }
    let β : d.V' ⟶ Z := MorphismProperty.Over.homMk (WV.ι ≫ pullback.fst (Z.hom ≫ f) WU.ι) rfl
    exact ⟨d, ⟨Functor.Elements.homMk β (by
      apply congrArg ULift.up
      apply Over.OverMorphism.ext
      change t' ≫ WV.ι ≫ pullback.fst (Z.hom ≫ f) WU.ι = tZ
      rw [← Category.assoc, ht', pullback.lift_fst])⟩⟩
  · -- Equalize k₁.hom, k₂.hom : d.V' ⟶ e.obj
    let Z : V.Etale := e.obj
    have : Etale Z.hom := Z.prop
    have : Etale (pullback.fst Z.hom Z.hom) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback Z.hom Z.hom).flip inferInstance
    have hΔ_comp : pullback.diagonal Z.hom ≫ pullback.fst Z.hom Z.hom = 𝟙 ((𝟭 Scheme).obj Z.left) :=
      pullback.lift_fst _ _ _
    have : Etale (pullback.diagonal Z.hom ≫ pullback.fst Z.hom Z.hom) :=
      hΔ_comp.symm ▸ inferInstance
    have : Etale (pullback.diagonal Z.hom) :=
      Etale.of_comp (f := pullback.diagonal Z.hom) (pullback.fst Z.hom Z.hom)
    let pairV : d.V'.left ⟶ pullback Z.hom Z.hom :=
      pullback.lift k₁.hom.left k₂.hom.left (k₁.hom.w.trans k₂.hom.w.symm)
    let EV : Scheme.{u} := pullback pairV (pullback.diagonal Z.hom)
    let jV : EV ⟶ d.V'.left := pullback.fst pairV (pullback.diagonal Z.hom)
    have : Etale jV :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback pairV _).flip inferInstance
    have hjV_eq : jV ≫ k₁.hom.left = jV ≫ k₂.hom.left := by
      have hfst : jV ≫ k₁.hom.left = (jV ≫ pairV) ≫ pullback.fst Z.hom Z.hom := by
        rw [Category.assoc, pullback.lift_fst]
      have hsnd : jV ≫ k₂.hom.left = (jV ≫ pairV) ≫ pullback.snd Z.hom Z.hom := by
        rw [Category.assoc, pullback.lift_snd]
      rw [hfst, hsnd, pullback.condition, Category.assoc, Category.assoc,
        pullback.diagonal_fst, pullback.diagonal_snd]
    have hk_pt : d.t' ≫ k₁.hom.left = d.t' ≫ k₂.hom.left :=
      (congrArg (fun z => z.down.left) k₁.map_val).trans
        (congrArg (fun z => z.down.left) k₂.map_val).symm
    let tEV : Spec (CommRingCat.of K) ⟶ EV :=
      pullback.lift d.t' (d.t' ≫ k₁.hom.left) (by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.diagonal_fst, Category.comp_id]
        · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id,
            hk_pt])
    obtain ⟨WV, hWVaff, t', ht'⟩ := shrink_to_affineOpen tEV
    have : Etale d.V'.hom := d.V'.prop
    have : Etale ((WV.ι ≫ jV) ≫ d.V'.hom) := inferInstance
    let V' : V.Etale := Scheme.Etale.mk ((WV.ι ≫ jV) ≫ d.V'.hom)
    let d' : FlatChartPair f s t :=
      { U' := d.U', hU' := d.hU', s' := d.s', hs' := d.hs'
        V' := V', hV' := hWVaff, t' := t'
        ht' := by
          change t' ≫ (WV.ι ≫ jV) ≫ d.V'.hom = t
          rw [← Category.assoc, ← Category.assoc, ht', pullback.lift_fst, d.ht']
        f' := (WV.ι ≫ jV) ≫ d.f'
        hf'_comm := by
          change ((WV.ι ≫ jV) ≫ d.V'.hom) ≫ f = ((WV.ι ≫ jV) ≫ d.f') ≫ d.U'.hom
          rw [Category.assoc, d.hf'_comm, ← Category.assoc]
        hf'_pt := by
          rw [← Category.assoc, ← Category.assoc, ht', pullback.lift_fst, d.hf'_pt] }
    let m : d' ⟶ d :=
      { α := 𝟙 d.U'
        hα := Category.comp_id d.s'
        β := MorphismProperty.Over.homMk (WV.ι ≫ jV) rfl
        hβ := by
          change t' ≫ WV.ι ≫ jV = d.t'
          rw [← Category.assoc, ht', pullback.lift_fst]
        hsq := (Category.comp_id _).symm }
    refine ⟨d', m, ?_⟩
    apply Functor.Elements.hom_ext
    apply MorphismProperty.Over.Hom.ext
    change (WV.ι ≫ jV) ≫ k₁.hom.left = (WV.ι ≫ jV) ≫ k₂.hom.left
    rw [Category.assoc, Category.assoc, hjV_eq]

private lemma projU_initial {U V : Scheme.{u}} (f : V ⟶ U)
    {K : Type u} [Field K] [IsSepClosed K]
    (s : Spec (CommRingCat.of K) ⟶ U) (t : Spec (CommRingCat.of K) ⟶ V)
    (htf : t ≫ f = s) :
    (projU f s t).Initial := by
  haveI : IsCofiltered (FlatChartPair f s t) := flatChartPair_isCofiltered htf
  refine Functor.initial_of_exists_of_isCofiltered _ (fun e => ?_) (fun {e d} k₁ k₂ => ?_)
  · let Z : U.Etale := e.obj
    let sZ : Spec (CommRingCat.of K) ⟶ Z.left := e.val.down.left
    have hsZ : sZ ≫ Z.hom = s := e.val.down.w
    obtain ⟨WU, hWUaff, s', hs'⟩ := shrink_to_affineOpen sZ
    have : Etale Z.hom := Z.prop
    have : Etale (WU.ι ≫ Z.hom) := inferInstance
    let U' : U.Etale := Scheme.Etale.mk (WU.ι ≫ Z.hom)
    let Vpb : Scheme.{u} := pullback f (WU.ι ≫ Z.hom)
    have : Etale (pullback.fst f (WU.ι ≫ Z.hom)) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (WU.ι ≫ Z.hom)).flip inferInstance
    let tpb : Spec (CommRingCat.of K) ⟶ Vpb :=
      pullback.lift t s' (by rw [htf, ← Category.assoc, hs', hsZ])
    obtain ⟨WV, hWVaff, t', ht'⟩ := shrink_to_affineOpen tpb
    have : Etale (WV.ι ≫ pullback.fst f (WU.ι ≫ Z.hom)) := inferInstance
    let V' : V.Etale := Scheme.Etale.mk (WV.ι ≫ pullback.fst f (WU.ι ≫ Z.hom))
    let f' : WV.toScheme ⟶ WU.toScheme := WV.ι ≫ pullback.snd f (WU.ι ≫ Z.hom)
    let d : FlatChartPair f s t :=
      { U' := U', hU' := hWUaff, s' := s'
        hs' := by change s' ≫ WU.ι ≫ Z.hom = s; rw [← Category.assoc, hs', hsZ]
        V' := V', hV' := hWVaff, t' := t'
        ht' := by
          change t' ≫ WV.ι ≫ pullback.fst f (WU.ι ≫ Z.hom) = t
          rw [← Category.assoc, ht', pullback.lift_fst]
        f' := f'
        hf'_comm := by
          change (WV.ι ≫ pullback.fst f (WU.ι ≫ Z.hom)) ≫ f =
            (WV.ι ≫ pullback.snd f (WU.ι ≫ Z.hom)) ≫ (WU.ι ≫ Z.hom)
          rw [Category.assoc, Category.assoc, pullback.condition]
        hf'_pt := by
          dsimp only [f']
          rw [← Category.assoc, ht', pullback.lift_snd] }
    let α : d.U' ⟶ Z := MorphismProperty.Over.homMk WU.ι rfl
    exact ⟨d, ⟨Functor.Elements.homMk α (by
      apply congrArg ULift.up
      apply Over.OverMorphism.ext
      exact hs')⟩⟩
  · -- Equalize k₁.hom, k₂.hom : d.U' ⟶ e.obj
    let Z : U.Etale := e.obj
    have : Etale Z.hom := Z.prop
    have : Etale (pullback.fst Z.hom Z.hom) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback Z.hom Z.hom).flip inferInstance
    have hΔ_comp : pullback.diagonal Z.hom ≫ pullback.fst Z.hom Z.hom = 𝟙 ((𝟭 Scheme).obj Z.left) :=
      pullback.lift_fst _ _ _
    have : Etale (pullback.diagonal Z.hom ≫ pullback.fst Z.hom Z.hom) :=
      hΔ_comp.symm ▸ inferInstance
    have : Etale (pullback.diagonal Z.hom) :=
      Etale.of_comp (f := pullback.diagonal Z.hom) (pullback.fst Z.hom Z.hom)
    let pairU : d.U'.left ⟶ pullback Z.hom Z.hom :=
      pullback.lift k₁.hom.left k₂.hom.left (k₁.hom.w.trans k₂.hom.w.symm)
    let EU : Scheme.{u} := pullback pairU (pullback.diagonal Z.hom)
    let jU : EU ⟶ d.U'.left := pullback.fst pairU (pullback.diagonal Z.hom)
    have : Etale jU :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback pairU _).flip inferInstance
    have hjU_eq : jU ≫ k₁.hom.left = jU ≫ k₂.hom.left := by
      have hfst : jU ≫ k₁.hom.left = (jU ≫ pairU) ≫ pullback.fst Z.hom Z.hom := by
        rw [Category.assoc, pullback.lift_fst]
      have hsnd : jU ≫ k₂.hom.left = (jU ≫ pairU) ≫ pullback.snd Z.hom Z.hom := by
        rw [Category.assoc, pullback.lift_snd]
      rw [hfst, hsnd, pullback.condition, Category.assoc, Category.assoc,
        pullback.diagonal_fst, pullback.diagonal_snd]
    have hk_pt : d.s' ≫ k₁.hom.left = d.s' ≫ k₂.hom.left :=
      (congrArg (fun z => z.down.left) k₁.map_val).trans
        (congrArg (fun z => z.down.left) k₂.map_val).symm
    let sEU : Spec (CommRingCat.of K) ⟶ EU :=
      pullback.lift d.s' (d.s' ≫ k₁.hom.left) (by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.diagonal_fst, Category.comp_id]
        · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id,
            hk_pt])
    obtain ⟨WU, hWUaff, s', hs'⟩ := shrink_to_affineOpen sEU
    have : Etale d.U'.hom := d.U'.prop
    have : Etale ((WU.ι ≫ jU) ≫ d.U'.hom) := inferInstance
    let U' : U.Etale := Scheme.Etale.mk ((WU.ι ≫ jU) ≫ d.U'.hom)
    let Vpb : Scheme.{u} := pullback d.f' (WU.ι ≫ jU)
    have : Etale (pullback.fst d.f' (WU.ι ≫ jU)) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback d.f' (WU.ι ≫ jU)).flip inferInstance
    let tpb : Spec (CommRingCat.of K) ⟶ Vpb :=
      pullback.lift d.t' s' (by rw [d.hf'_pt, ← Category.assoc, hs', pullback.lift_fst])
    obtain ⟨WV, hWVaff, t', ht'⟩ := shrink_to_affineOpen tpb
    have : Etale d.V'.hom := d.V'.prop
    have : Etale ((WV.ι ≫ pullback.fst d.f' (WU.ι ≫ jU)) ≫ d.V'.hom) := inferInstance
    let V' : V.Etale := Scheme.Etale.mk ((WV.ι ≫ pullback.fst d.f' (WU.ι ≫ jU)) ≫ d.V'.hom)
    let f' : WV.toScheme ⟶ WU.toScheme := WV.ι ≫ pullback.snd d.f' (WU.ι ≫ jU)
    let d' : FlatChartPair f s t :=
      { U' := U', hU' := hWUaff, s' := s'
        hs' := by
          change s' ≫ (WU.ι ≫ jU) ≫ d.U'.hom = s
          rw [← Category.assoc, ← Category.assoc, hs', pullback.lift_fst, d.hs']
        V' := V', hV' := hWVaff, t' := t'
        ht' := by
          change t' ≫ (WV.ι ≫ pullback.fst d.f' (WU.ι ≫ jU)) ≫ d.V'.hom = t
          rw [← Category.assoc, ← Category.assoc, ht', pullback.lift_fst, d.ht']
        f' := f'
        hf'_comm := by
          change ((WV.ι ≫ pullback.fst d.f' (WU.ι ≫ jU)) ≫ d.V'.hom) ≫ f =
            (WV.ι ≫ pullback.snd d.f' (WU.ι ≫ jU)) ≫ ((WU.ι ≫ jU) ≫ d.U'.hom)
          simp only [Category.assoc]
          rw [d.hf'_comm, ← Category.assoc (pullback.fst _ _), pullback.condition,
            Category.assoc, Category.assoc]
        hf'_pt := by
          dsimp only [f']
          rw [← Category.assoc, ht', pullback.lift_snd] }
    let m : d' ⟶ d :=
      { α := MorphismProperty.Over.homMk (WU.ι ≫ jU) rfl
        hα := by
          change s' ≫ WU.ι ≫ jU = d.s'
          rw [← Category.assoc, hs', pullback.lift_fst]
        β := MorphismProperty.Over.homMk (WV.ι ≫ pullback.fst d.f' (WU.ι ≫ jU)) rfl
        hβ := by
          change t' ≫ WV.ι ≫ pullback.fst d.f' (WU.ι ≫ jU) = d.t'
          rw [← Category.assoc, ht', pullback.lift_fst]
        hsq := by
          change (WV.ι ≫ pullback.fst d.f' (WU.ι ≫ jU)) ≫ d.f' =
            (WV.ι ≫ pullback.snd d.f' (WU.ι ≫ jU)) ≫ (WU.ι ≫ jU)
          rw [Category.assoc, Category.assoc, pullback.condition] }
    refine ⟨d', m, ?_⟩
    apply Functor.Elements.hom_ext
    apply MorphismProperty.Over.Hom.ext
    change (WU.ι ≫ jU) ≫ k₁.hom.left = (WU.ι ≫ jU) ≫ k₂.hom.left
    rw [Category.assoc, Category.assoc, hjU_eq]

/-- Convert a natural isomorphism `F ≅ G` of `Type`-valued functors into an equivalence of their
categories of elements. -/
private noncomputable def elementsEquivOfNatIso {C : Type*} [Category* C]
    {F G : C ⥤ Type w} (e : F ≅ G) : F.Elements ≌ G.Elements where
  functor :=
    { obj := fun x => Functor.elementsMk G x.obj (e.hom.app x.obj x.val)
      map := fun {x y} f => Functor.Elements.homMk f.hom (by
        have h := ConcreteCategory.congr_hom (CC := fun X ↦ X) (e.hom.naturality f.hom) x.val
        exact h.symm.trans (congrArg (e.hom.app y.obj) f.map_val))
      map_id := fun _ => by apply Functor.Elements.hom_ext; rfl
      map_comp := fun _ _ => by apply Functor.Elements.hom_ext; rfl }
  inverse :=
    { obj := fun y => Functor.elementsMk F y.obj (e.inv.app y.obj y.val)
      map := fun {x y} f => Functor.Elements.homMk f.hom (by
        have h := ConcreteCategory.congr_hom (CC := fun X ↦ X) (e.inv.naturality f.hom) x.val
        exact h.symm.trans (congrArg (e.inv.app y.obj) f.map_val))
      map_id := fun _ => by apply Functor.Elements.hom_ext; rfl
      map_comp := fun _ _ => by apply Functor.Elements.hom_ext; rfl }
  unitIso := NatIso.ofComponents
    (fun x =>
      { hom := Functor.Elements.homMk (𝟙 x.obj) (by
          change F.map (𝟙 x.obj) x.val = e.inv.app x.obj (e.hom.app x.obj x.val)
          rw [CategoryTheory.Functor.map_id]
          have h := ConcreteCategory.congr_hom (CC := fun X ↦ X) (e.hom_inv_id_app x.obj) x.val
          exact h.symm)
        inv := Functor.Elements.homMk (𝟙 x.obj) (by
          change F.map (𝟙 x.obj) (e.inv.app x.obj (e.hom.app x.obj x.val)) = x.val
          rw [CategoryTheory.Functor.map_id]
          exact ConcreteCategory.congr_hom (CC := fun X ↦ X) (e.hom_inv_id_app x.obj) x.val)
        hom_inv_id := by apply Functor.Elements.hom_ext; exact Category.id_comp _
        inv_hom_id := by apply Functor.Elements.hom_ext; exact Category.id_comp _ })
    (fun _ => by apply Functor.Elements.hom_ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents
    (fun y =>
      { hom := Functor.Elements.homMk (𝟙 y.obj) (by
          change G.map (𝟙 y.obj) (e.hom.app y.obj (e.inv.app y.obj y.val)) = y.val
          rw [CategoryTheory.Functor.map_id]
          exact ConcreteCategory.congr_hom (CC := fun X ↦ X) (e.inv_hom_id_app y.obj) y.val)
        inv := Functor.Elements.homMk (𝟙 y.obj) (by
          change G.map (𝟙 y.obj) y.val = e.hom.app y.obj (e.inv.app y.obj y.val)
          rw [CategoryTheory.Functor.map_id]
          have h := ConcreteCategory.congr_hom (CC := fun X ↦ X) (e.inv_hom_id_app y.obj) y.val
          exact h.symm)
        hom_inv_id := by apply Functor.Elements.hom_ext; exact Category.id_comp _
        inv_hom_id := by apply Functor.Elements.hom_ext; exact Category.id_comp _ })
    (fun _ => by apply Functor.Elements.hom_ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp := fun _ => by apply Functor.Elements.hom_ext; exact Category.id_comp _

/-- Functor `Φ_V : FlatChartPair f s t ⥤ p.fiber.Elements`. -/
private noncomputable def phiV {X' : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {U V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U) (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ebt : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) :
    FlatChartPair f s t ⥤ p.fiber.Elements :=
  let e' : p.fiber ≅ explicitGeomFiber' x.point :=
    e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point) ≪≫
      eqToIso (explicitGeomFiber'_eq_functor x.point).symm
  projV f s t ⋙ chartPointToFiberElements' b hb t x.point ebt ⋙
    (elementsEquivOfNatIso e').inverse

private lemma phiV_initial {X' : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {U V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U) (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (htf : t ≫ f = s)
    (ebt : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) :
    (phiV p x e b hb f s t ebt).Initial := by
  let e' : p.fiber ≅ explicitGeomFiber' x.point :=
    e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point) ≪≫
      eqToIso (explicitGeomFiber'_eq_functor x.point).symm
  haveI : (projV f s t).Initial := projV_initial f s t htf
  haveI : (chartPointToFiberElements' b hb t x.point ebt).Initial :=
    chartPointToFiberElements_initial' b hb t x.point ebt
  haveI : (elementsEquivOfNatIso e').inverse.IsEquivalence := inferInstance
  dsimp only [phiV]
  exact Functor.initial_comp _ _

/-- Initial comparison from pointed étale neighborhoods of a chart lift to pointed
étale neighborhoods of a point `p` of the stack site. The functor sends a pointed
étale neighborhood
`(Z, l)` of `V` to the étale object induced by `Z` via the chart `b`, equipped
with the point transported from the pointed value attached to `l`; the formulas
below record the underlying algebraic space, the chart morphism, the second
component and connecting isomorphism of the pointed value, and the underlying
algebraic-space map of a restriction morphism (stated with heterogeneous
equality, since the types mention the image object). -/
theorem exists_chartPointToPFiberElements_initial {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    (x : GeometricPoint Y) (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) :
    ∃ Φ : ((AlgebraicGeometry.Scheme.pointSmallEtale t).fiber ⋙
        CategoryTheory.uliftFunctor.{u + 1}).Elements ⥤ p.fiber.Elements,
      Φ.Initial ∧
      (∀ d, ((Φ.obj d).obj).V = AlgSpace.ofScheme.obj d.obj.left ∧
        (Φ.obj d).obj.v ≍ (ofPresheafHom (yoneda.map d.obj.hom)).vcomp b ∧
        ∃ z : geometricPointEtaleFiberValue x.point ((Φ.obj d).obj),
          (Φ.obj d).val =
            (e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point)).inv.app
              ((Φ.obj d).obj) z ∧
          z.snd ≍ (ULift.up (Discrete.mk d.val.down.left) :
            ULift.{u + 1} (Discrete (Spec (CommRingCat.of x.K) ⟶ d.obj.left))) ∧
          z.iso.hom ≍ ηT.inv ≫
            (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
              (eqToHom (congrArg
                (fun w : Spec (CommRingCat.of x.K) ⟶ V => ULift.up (Discrete.mk w))
                d.val.down.w.symm))) ∧
      (∀ {d₁ d₂} (m : d₁ ⟶ d₂),
        ((Φ.map m).hom).φ ≍ AlgSpace.ofScheme.map m.hom.left) := by
  let e' : p.fiber ≅ explicitGeomFiber' x.point :=
    e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point) ≪≫
      eqToIso (explicitGeomFiber'_eq_functor x.point).symm
  let Φ : ((AlgebraicGeometry.Scheme.pointSmallEtale t).fiber ⋙
      CategoryTheory.uliftFunctor.{u + 1}).Elements ⥤ p.fiber.Elements :=
    chartPointToFiberElements' b hb t x.point ηT ⋙ (elementsEquivOfNatIso e').inverse
  haveI : (chartPointToFiberElements' b hb t x.point ηT).Initial :=
    chartPointToFiberElements_initial' b hb t x.point ηT
  haveI : (elementsEquivOfNatIso e').inverse.IsEquivalence := inferInstance
  haveI : Φ.Initial := Functor.initial_comp _ _
  refine ⟨Φ, inferInstance, ?_, ?_⟩
  · intro d
    refine ⟨rfl, HEq.rfl, chartFiberLiftVal' b hb t x.point ηT d, ?_, HEq.rfl, HEq.rfl⟩
    have happInv : ∀ {F G : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor ⥤ Type (u + 1)} (h : F = G)
        (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (a : G.obj W),
        (eqToIso h).inv.app W a = cast (congrArg (fun K => K.obj W) h).symm a := by
      intro F G h W a
      cases h
      rfl
    have htransInv : ∀ {F G H : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor ⥤ Type (u + 1)}
        (i : F ≅ G) (j : G ≅ H) (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (a : H.obj W),
        (i ≪≫ j).inv.app W a = i.inv.app W (j.inv.app W a) := by
      intro _ _ _ _ _ _ _
      rfl
    show (e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point) ≪≫
        eqToIso (explicitGeomFiber'_eq_functor x.point).symm).inv.app ((Φ.obj d).obj)
        (cast (geometricPointEtaleFiber_obj_eq x.point _).symm (chartFiberLiftVal' b hb t x.point ηT d)) =
      (e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point)).inv.app ((Φ.obj d).obj)
        (chartFiberLiftVal' b hb t x.point ηT d)
    simp only [htransInv, happInv, cast_cast]
  · intro d₁ d₂ m
    exact HEq.rfl

/-- Evaluation formula for `evalSectionPairGerm` on a germ represented by `(W', z, sp)`. -/
private lemma evalSectionPairGerm_toPresheafFiber {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (z : p.fiber.obj W')
    (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W')) :
    let SpecK : Scheme.{u} := Spec (CommRingCat.of x.K)
    let e' : p.fiber ≅
        { obj := geometricPointEtaleFiberValue x.point
          map := fun {_ _} f => ↾fun z => geometricPointEtaleFiberMap x.point f z
          map_id := fun _ => ConcreteCategory.hom_ext _ _ (fun z => geometricPointEtaleFiberMap_id x.point z)
          map_comp := fun f₁ f₂ => ConcreteCategory.hom_ext _ _
            (fun z => geometricPointEtaleFiberMap_comp x.point f₁ f₂ z) } :=
      e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point)
    let zv := e'.hom.app W' z
    evalSectionPairGerm g hX hX' p x e W
      (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp) =
      { fst := Discrete.mk ()
        snd := ULift.up (Discrete.mk (sp.1.hom.app (op SpecK) zv.snd.down.as))
        iso := (g.app ⟨op SpecK⟩).toFunctor.mapIso
            (zv.iso ≪≫ (W'.v.app ⟨op SpecK⟩).toFunctor.mapIso (eqToIso (ulift_discrete_eq' zv.snd))) ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
            (ULift.up (Discrete.mk zv.snd.down.as))).symm } := by
  exact ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
    (p.toPresheafFiber_presheafFiberDesc (P := ((sectionPairFunctor g hX hX').obj W).obj) _ _ W' z) sp

/-- Naturality of `evalSectionPairGerm` in `W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor`. -/
private lemma evalSectionPairGerm_natural {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {W₁ W₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (h : W₁ ⟶ W₂)
    (α : (p.sheafFiber (A := Type (u + 1))).obj ((sectionPairFunctor g hX hX').obj W₁)) :
    evalSectionPairGerm g hX hX' p x e W₂
      (((p.sheafFiber (A := Type (u + 1))).map ((sectionPairFunctor g hX hX').map h)) α) =
      geometricPointEtaleFiberMap (x.point.vcomp g) h
        (evalSectionPairGerm g hX hX' p x e W₁ α) := by
  let SpecK : Scheme.{u} := Spec (CommRingCat.of x.K)
  let e' : p.fiber ≅
      { obj := geometricPointEtaleFiberValue x.point
        map := fun {_ _} f => ↾fun z => geometricPointEtaleFiberMap x.point f z
        map_id := fun _ => ConcreteCategory.hom_ext _ _ (fun z => geometricPointEtaleFiberMap_id x.point z)
        map_comp := fun f₁ f₂ => ConcreteCategory.hom_ext _ _
          (fun z => geometricPointEtaleFiberMap_comp x.point f₁ f₂ z) } :=
    e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point)
  obtain ⟨e₀, sp, rfl⟩ := Types.jointly_surjective_of_isColimit
    (colimit.isColimit ((Functor.Elements.π p.fiber).op ⋙
      ((sectionPairFunctor g hX hX').obj W₁).obj)) α
  let W' := e₀.unop.obj
  let z := e₀.unop.val
  have hmap : ((p.sheafFiber (A := Type (u + 1))).map ((sectionPairFunctor g hX hX').map h))
      (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W₁).obj sp) =
      p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W₂).obj
        (((sectionPairFunctor g hX hX').map h).hom.app (op W') sp) :=
    ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (p.toPresheafFiber_naturality ((sectionPairFunctor g hX hX').map h).hom W' z) sp
  change evalSectionPairGerm g hX hX' p x e W₂
      (((p.sheafFiber (A := Type (u + 1))).map ((sectionPairFunctor g hX hX').map h))
        (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W₁).obj sp)) =
    geometricPointEtaleFiberMap (x.point.vcomp g) h
      (evalSectionPairGerm g hX hX' p x e W₁
        (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W₁).obj sp))
  rw [hmap, evalSectionPairGerm_toPresheafFiber, evalSectionPairGerm_toPresheafFiber]
  let zv := e'.hom.app W' z
  let ev₁ : geometricPointEtaleFiberValue (x.point.vcomp g) W₁ :=
    { fst := Discrete.mk ()
      snd := ULift.up (Discrete.mk (sp.1.hom.app (op SpecK) zv.snd.down.as))
      iso := (g.app ⟨op SpecK⟩).toFunctor.mapIso
          (zv.iso ≪≫ (W'.v.app ⟨op SpecK⟩).toFunctor.mapIso (eqToIso (ulift_discrete_eq' zv.snd))) ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
          (ULift.up (Discrete.mk zv.snd.down.as))).symm }
  have hsnd : (ULift.up (Discrete.mk
      ((((sectionPairFunctor g hX hX').map h).hom.app (op W') sp).1.hom.app (op SpecK) zv.snd.down.as))) =
      (geometricPointEtaleFiberMap (x.point.vcomp g) h ev₁).snd := by
    rw [geometricPointEtaleFiberMap_snd]
    rfl
  refine geometricPointEtaleFiberValue_ext hsnd ?_
  rw [geometricPointEtaleFiberMap_iso_hom]
  have htriv : (W₂.v.app ⟨op SpecK⟩).toFunctor.map (eqToHom hsnd) =
      (W₂.v.app ⟨op SpecK⟩).toFunctor.map
        (eqToHom (geometricPointEtaleFiberMap_snd (x.point.vcomp g) h ev₁).symm) := by
    congr 1
  have hsp2 : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (((sectionPairFunctor g hX hX').map h).hom.app (op W') sp).2 ⟨op SpecK⟩)).app
        (ULift.up (Discrete.mk zv.snd.down.as))).inv =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
        (ULift.up (Discrete.mk zv.snd.down.as))).inv ≫
      (h.α (op SpecK) (sp.1.hom.app (op SpecK) zv.snd.down.as)).hom := by
    have hhom : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (((sectionPairFunctor g hX hX').map h).hom.app (op W') sp).2 ⟨op SpecK⟩)).app
          (ULift.up (Discrete.mk zv.snd.down.as))).hom =
        (h.α (op SpecK) (sp.1.hom.app (op SpecK) zv.snd.down.as)).inv ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
          (ULift.up (Discrete.mk zv.snd.down.as))).hom := by
      have h1 : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (((sectionPairFunctor g hX hX').map h).hom.app (op W') sp).2 ⟨op SpecK⟩)).app
            (ULift.up (Discrete.mk zv.snd.down.as))).hom =
          ((((sectionPairFunctor g hX hX').map h).hom.app (op W') sp).2.hom.as.app ⟨op SpecK⟩).toNatTrans.app
            (ULift.up (Discrete.mk zv.snd.down.as)) := by
        change ((Cat.Hom.toNatIso _).hom).app _ = _
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      have h2 : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op SpecK⟩)).app
            (ULift.up (Discrete.mk zv.snd.down.as))).hom =
          (sp.2.hom.as.app ⟨op SpecK⟩).toNatTrans.app
            (ULift.up (Discrete.mk zv.snd.down.as)) := by
        change ((Cat.Hom.toNatIso _).hom).app _ = _
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rw [h1, h2]
      rfl
    apply (cancel_epi ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (((sectionPairFunctor g hX hX').map h).hom.app (op W') sp).2 ⟨op SpecK⟩)).app
        (ULift.up (Discrete.mk zv.snd.down.as))).hom).mp
    rw [Iso.hom_inv_id, hhom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  erw [hsp2, htriv]
  simp only [Category.assoc]
  rfl

/-- Compatibility of `evalSectionPairGerm` with `sectionPairOfFlatChartPair`. -/
private lemma evalSectionPairGerm_on_flatChartPair {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U)
    (η_f : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g))
    (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (htf : t ≫ f = s)
    (ebt : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (d : FlatChartPair f s t) :
    let SpecK : Scheme.{u} := Spec (CommRingCat.of x.K)
    let eas : (a.app ⟨op SpecK⟩).toFunctor.obj (ULift.up (Discrete.mk s)) ≅
        ((x.point.vcomp g).app ⟨op SpecK⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 SpecK))) :=
      (a.app ⟨op SpecK⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun w : SpecK ⟶ U => ULift.up (Discrete.mk w)) htf.symm)) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨op SpecK⟩)).app
        (ULift.up (Discrete.mk t)) ≪≫
      (g.app ⟨op SpecK⟩).toFunctor.mapIso ebt
    evalSectionPairGerm g hX hX' p x e ((chartToEtaleSite a ha).obj d.U')
      (p.toPresheafFiber ((chartToEtaleSite b hb).obj d.V')
        ((phiV p x e b hb f s t ebt).obj d).val
        ((sectionPairFunctor g hX hX').obj ((chartToEtaleSite a ha).obj d.U')).obj
        (sectionPairOfFlatChartPair g hX hX' ha hb η_f d)) =
      chartFiberLiftVal' a ha s (x.point.vcomp g) eas ((projU f s t).obj d) := by
  intro SpecK eas
  let e' : p.fiber ≅
      { obj := geometricPointEtaleFiberValue x.point
        map := fun {_ _} f => ↾fun z => geometricPointEtaleFiberMap x.point f z
        map_id := fun _ => ConcreteCategory.hom_ext _ _ (fun z => geometricPointEtaleFiberMap_id x.point z)
        map_comp := fun f₁ f₂ => ConcreteCategory.hom_ext _ _
          (fun z => geometricPointEtaleFiberMap_comp x.point f₁ f₂ z) } :=
    e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point)
  have hzv : e'.hom.app ((chartToEtaleSite b hb).obj d.V')
      ((phiV p x e b hb f s t ebt).obj d).val =
      chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d) := by
    have happInv : ∀ {F G : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor ⥤ Type (u + 1)} (h : F = G)
        (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (a : G.obj W),
        (eqToIso h).inv.app W a = cast (congrArg (fun K => K.obj W) h).symm a := by
      intro F G h W a
      cases h
      rfl
    have htransInv : ∀ {F G H : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor ⥤ Type (u + 1)}
        (i : F ≅ G) (j : G ≅ H) (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (a : H.obj W),
        (i ≪≫ j).inv.app W a = i.inv.app W (j.inv.app W a) := by
      intro _ _ _ _ _ _ _
      rfl
    have hval : ((phiV p x e b hb f s t ebt).obj d).val =
        e'.inv.app ((chartToEtaleSite b hb).obj d.V')
          (chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d)) := by
      show (e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point) ≪≫
          eqToIso (explicitGeomFiber'_eq_functor x.point).symm).inv.app _
          (cast (geometricPointEtaleFiber_obj_eq x.point _).symm
            (chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d))) =
        (e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point)).inv.app _
          (chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d))
      simp only [htransInv, happInv, cast_cast]
    have h1 := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (e'.inv_hom_id_app ((chartToEtaleSite b hb).obj d.V'))
      (chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d))
    simp only [types_comp_apply, CategoryTheory.types_id_apply] at h1
    rw [hval]
    exact h1
  rw [evalSectionPairGerm_toPresheafFiber]
  have hsnd : (ULift.up (Discrete.mk
      ((sectionPairOfFlatChartPair g hX hX' ha hb η_f d).1.hom.app (op SpecK)
        (e'.hom.app ((chartToEtaleSite b hb).obj d.V')
          ((phiV p x e b hb f s t ebt).obj d).val).snd.down.as))) =
      (chartFiberLiftVal' a ha s (x.point.vcomp g) eas ((projU f s t).obj d)).snd := by
    change ULift.up (Discrete.mk ((e'.hom.app ((chartToEtaleSite b hb).obj d.V')
        ((phiV p x e b hb f s t ebt).obj d).val).snd.down.as ≫ d.f')) =
      ULift.up (Discrete.mk d.s')
    rw [hzv]
    exact congrArg (fun w : SpecK ⟶ d.U'.left => ULift.up (Discrete.mk w)) d.hf'_pt
  refine geometricPointEtaleFiberValue_ext hsnd ?_
  have hgen_eval : ∀ (zv : geometricPointEtaleFiberValue x.point ((chartToEtaleSite b hb).obj d.V'))
      (hz : zv = chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d))
      (hsn : ULift.up (Discrete.mk (zv.snd.down.as ≫ d.f')) = ULift.up (Discrete.mk d.s')),
      ((g.app ⟨op SpecK⟩).toFunctor.map
        (zv.iso.hom ≫
          (((chartToEtaleSite b hb).obj d.V').v.app ⟨op SpecK⟩).toFunctor.map
            (eqToHom (ulift_discrete_eq' zv.snd))) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (sectionPairOfFlatChartPair g hX hX' ha hb η_f d).2 ⟨op SpecK⟩)).app
            (ULift.up (Discrete.mk zv.snd.down.as))).inv) ≫
        (((chartToEtaleSite a ha).obj d.U').v.app ⟨op SpecK⟩).toFunctor.map (eqToHom hsn) =
      (chartFiberLiftVal' a ha s (x.point.vcomp g) eas ((projU f s t).obj d)).iso.hom := by
    intro zv hz hsn
    subst hz
    dsimp only [chartFiberLiftVal', projV, projU, Over.homMk_left, eas, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, eqToIso.inv, eqToIso.hom]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    have htrivV : (((chartToEtaleSite b hb).obj d.V').v.app ⟨op SpecK⟩).toFunctor.map
        (eqToHom (ulift_discrete_eq' (ULift.up (Discrete.mk d.t')))) = 𝟙 _ := by
      rw [eqToHom_refl, CategoryTheory.Functor.map_id]
    rw [htrivV]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    have hsp_inv : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (sectionPairOfFlatChartPair g hX hX' ha hb η_f d).2 ⟨op SpecK⟩)).app
          (ULift.up (Discrete.mk d.t'))).inv =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨op SpecK⟩)).app
          (ULift.up (Discrete.mk (d.t' ≫ d.V'.hom)))).inv ≫
        (a.app ⟨op SpecK⟩).toFunctor.map
          (eqToHom (congrArg (fun w : SpecK ⟶ U => ULift.up (Discrete.mk w))
            ((Category.assoc d.t' d.V'.hom f).trans
              ((congrArg (d.t' ≫ ·) d.hf'_comm).trans (Category.assoc d.t' d.f' d.U'.hom).symm)))) := by
      have hhom : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (sectionPairOfFlatChartPair g hX hX' ha hb η_f d).2 ⟨op SpecK⟩)).app
            (ULift.up (Discrete.mk d.t'))).hom =
          (a.app ⟨op SpecK⟩).toFunctor.map
            (eqToHom (congrArg (fun w : SpecK ⟶ U => ULift.up (Discrete.mk w))
              ((Category.assoc d.t' d.f' d.U'.hom).trans
                ((congrArg (d.t' ≫ ·) d.hf'_comm.symm).trans (Category.assoc d.t' d.V'.hom f).symm)))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨op SpecK⟩)).app
            (ULift.up (Discrete.mk (d.t' ≫ d.V'.hom)))).hom := by
        change ((Cat.Hom.toNatIso _).hom).app _ = _
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        rfl
      apply (cancel_epi ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (sectionPairOfFlatChartPair g hX hX' ha hb η_f d).2 ⟨op SpecK⟩)).app
          (ULift.up (Discrete.mk d.t'))).hom).mp
      rw [Iso.hom_inv_id, hhom]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,
        eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
      rfl
    rw [hsp_inv]
    simp only [Category.assoc]
    have hη_nat := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨op SpecK⟩)).inv.naturality
      (eqToHom (congrArg (fun w : SpecK ⟶ V => ULift.up (Discrete.mk w)) d.ht'.symm))).symm
    have hη_nat' : (g.app ⟨op SpecK⟩).toFunctor.map
          ((b.app ⟨op SpecK⟩).toFunctor.map
            (eqToHom (congrArg (fun w : SpecK ⟶ V => ULift.up (Discrete.mk w)) d.ht'.symm))) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨op SpecK⟩)).app
          (ULift.up (Discrete.mk (d.t' ≫ d.V'.hom)))).inv =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨op SpecK⟩)).app
          (ULift.up (Discrete.mk t))).inv ≫
        (a.app ⟨op SpecK⟩).toFunctor.map
          (eqToHom (congrArg (fun w : SpecK ⟶ U => ULift.up (Discrete.mk w))
            (congrArg (· ≫ f) d.ht'.symm))) := by
      exact hη_nat.symm
    erw [reassoc_of% hη_nat']
    have hUmap : (((chartToEtaleSite a ha).obj d.U').v.app ⟨op SpecK⟩).toFunctor.map (eqToHom hsn) =
        (a.app ⟨op SpecK⟩).toFunctor.map
          (eqToHom (congrArg (fun w : SpecK ⟶ U => ULift.up (Discrete.mk w))
            (congrArg (· ≫ d.U'.hom) d.hf'_pt))) := by
      have : ∀ (u₁ u₂ : SpecK ⟶ d.U'.left) (hu : u₁ = u₂),
          (((chartToEtaleSite a ha).obj d.U').v.app ⟨op SpecK⟩).toFunctor.map
            (eqToHom (congrArg (fun w : SpecK ⟶ d.U'.left => ULift.up (Discrete.mk w)) hu)) =
          (a.app ⟨op SpecK⟩).toFunctor.map
            (eqToHom (congrArg (fun w : SpecK ⟶ U => ULift.up (Discrete.mk w))
              (congrArg (· ≫ d.U'.hom) hu))) := by
        rintro u₁ _ rfl; simp; rfl
      exact this _ _ d.hf'_pt
    rw [hUmap]
    dsimp only [SpecK]
    simp only [← CategoryTheory.Functor.map_comp, eqToHom_trans]
  exact hgen_eval _ hzv hsnd

/-- Injectivity of `evalSectionPairGerm`: two germs of section pairs at `x` with the same
evaluation at `x` agree on a smaller étale neighborhood of `t` in `V`. -/
private lemma evalSectionPairGerm_injective {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {U V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U) (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (htf : t ≫ f = s)
    (ebt : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    Function.Injective (evalSectionPairGerm g hX hX' p x e W) := by
  let SpecK : Scheme.{u} := Spec (CommRingCat.of x.K)
  let e' : p.fiber ≅
      { obj := geometricPointEtaleFiberValue x.point
        map := fun {_ _} f => ↾fun z => geometricPointEtaleFiberMap x.point f z
        map_id := fun _ => ConcreteCategory.hom_ext _ _ (fun z => geometricPointEtaleFiberMap_id x.point z)
        map_comp := fun f₁ f₂ => ConcreteCategory.hom_ext _ _
          (fun z => geometricPointEtaleFiberMap_comp x.point f₁ f₂ z) } :=
    e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point)
  let Φ := phiV p x e b hb f s t ebt
  haveI : Φ.Initial := phiV_initial p x e b hb f s t htf ebt
  haveI : IsCofiltered (FlatChartPair f s t) := flatChartPair_isCofiltered htf
  let F := ((sectionPairFunctor g hX hX').obj W).obj
  intro α₁ α₂ heq
  obtain ⟨e₁, s₁, rfl⟩ := Types.jointly_surjective_of_isColimit
    (colimit.isColimit ((Functor.Elements.π p.fiber).op ⋙ F)) α₁
  obtain ⟨e₂, s₂, rfl⟩ := Types.jointly_surjective_of_isColimit
    (colimit.isColimit ((Functor.Elements.π p.fiber).op ⋙ F)) α₂
  -- Pull both representatives back to a single `d : FlatChartPair f s t`.
  let c₁ : CostructuredArrow Φ e₁.unop := Classical.arbitrary _
  let c₂ : CostructuredArrow Φ e₂.unop := Classical.arbitrary _
  let d₁ : FlatChartPair f s t := c₁.left
  let d₂ : FlatChartPair f s t := c₂.left
  let k₁ : Φ.obj d₁ ⟶ e₁.unop := c₁.hom
  let k₂ : Φ.obj d₂ ⟶ e₂.unop := c₂.hom
  let d : FlatChartPair f s t := IsCofiltered.min d₁ d₂
  let m₁ : d ⟶ d₁ := IsCofiltered.minToLeft d₁ d₂
  let m₂ : d ⟶ d₂ := IsCofiltered.minToRight d₁ d₂
  let q₁ : Φ.obj d ⟶ e₁.unop := Φ.map m₁ ≫ k₁
  let q₂ : Φ.obj d ⟶ e₂.unop := Φ.map m₂ ≫ k₂
  let sp₁ : F.obj (op ((chartToEtaleSite b hb).obj d.V')) := F.map q₁.hom.op s₁
  let sp₂ : F.obj (op ((chartToEtaleSite b hb).obj d.V')) := F.map q₂.hom.op s₂
  have hrep₁ : p.toPresheafFiber e₁.unop.obj e₁.unop.val F s₁ =
      p.toPresheafFiber ((chartToEtaleSite b hb).obj d.V') (Φ.obj d).val F sp₁ := by
    have hw := p.toPresheafFiber_w q₁.hom (Φ.obj d).val F
    have hqval : p.fiber.map q₁.hom (Φ.obj d).val = e₁.unop.val := q₁.map_val
    have h1 := ConcreteCategory.congr_hom (CC := fun X ↦ X) hw s₁
    dsimp [sp₁]
    rw [← hqval]
    exact h1.symm
  have hrep₂ : p.toPresheafFiber e₂.unop.obj e₂.unop.val F s₂ =
      p.toPresheafFiber ((chartToEtaleSite b hb).obj d.V') (Φ.obj d).val F sp₂ := by
    have hw := p.toPresheafFiber_w q₂.hom (Φ.obj d).val F
    have hqval : p.fiber.map q₂.hom (Φ.obj d).val = e₂.unop.val := q₂.map_val
    have h1 := ConcreteCategory.congr_hom (CC := fun X ↦ X) hw s₂
    dsimp [sp₂]
    rw [← hqval]
    exact h1.symm
  change evalSectionPairGerm g hX hX' p x e W
      (p.toPresheafFiber e₁.unop.obj e₁.unop.val F s₁) =
    evalSectionPairGerm g hX hX' p x e W
      (p.toPresheafFiber e₂.unop.obj e₂.unop.val F s₂) at heq
  change p.toPresheafFiber e₁.unop.obj e₁.unop.val F s₁ =
    p.toPresheafFiber e₂.unop.obj e₂.unop.val F s₂
  rw [hrep₁, hrep₂] at heq ⊢
  -- Now `sp₁, sp₂` are section pairs on `FV.obj d.V'` with equal evaluation at `d.t'`.
  let FV := chartToEtaleSite b hb
  let Z : V.Etale := d.V'
  let vZ := (FV.obj Z).v.vcomp g
  obtain ⟨R, hREt⟩ := W.isEtale.2.2 Z.left vZ
  have mkSec : ∀ (sp : F.obj (op (FV.obj Z))),
      ∃ σ : yoneda.obj Z.left ⟶ R.space,
        σ ≫ R.toBase = 𝟙 (yoneda.obj Z.left) ∧
        ∀ (c : Scheme.{u}ᵒᵖ) (u : c.unop ⟶ Z.left),
          Nonempty ((R.equiv c).obj (ULift.up (Discrete.mk (σ.app c u))) ≅
            (⟨ULift.up (Discrete.mk (sp.1.hom.app c u)), ULift.up (Discrete.mk u),
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨c⟩)).app
                (ULift.up (Discrete.mk u)))⟩ :
              CategoricalPullback (W.v.app ⟨c⟩).toFunctor (vZ.app ⟨c⟩).toFunctor)) := by
    intro sp
    obtain ⟨σ, hσ⟩ := SpaceRep.exists_lift R sp.1.hom (𝟙 (yoneda.obj Z.left))
      (fun c u => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨c⟩)).app
        (ULift.up (Discrete.mk u)))
      (by
        intro c c' w u
        have hL : (W.v.naturality w.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk (sp.1.hom.app c u))) ≫
            (X.toSchPseudofunctor.map w.toLoc).toFunctor.map
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨c⟩)).app
                (ULift.up (Discrete.mk u))).hom =
            (W.v.app ⟨c'⟩).toFunctor.map
              (⟨(NatTrans.naturality_apply sp.1.hom w u).symm⟩ :
                (ULift.up (Discrete.mk (W.V.obj.map w (sp.1.hom.app c u)))) ⟶
                  (ULift.up (Discrete.mk (sp.1.hom.app c' (w.unop ≫ u))))) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨c'⟩)).app
              (ULift.up (Discrete.mk (w.unop ≫ u)))).hom ≫
            (vZ.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk u)) := by
          -- From `sp.2.hom.naturality w.toLoc` applied to `u`:
          -- `(sp.2.hom.app c') ≫ (vZ.nat w) = ((ofPresheafHom sp.1 ≫ W.v).nat w) ≫ X.map w (sp.2.hom.app c)`
          have hn := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk u)))
            (sp.2.hom.as.naturality w.toLoc)
          -- Rearrange by multiplying on the left by `W.v.map (naturality_apply.symm)`.
          have hW_inv : (W.v.app ⟨c'⟩).toFunctor.map
              (⟨(NatTrans.naturality_apply sp.1.hom w u).symm⟩ :
                (ULift.up (Discrete.mk (W.V.obj.map w (sp.1.hom.app c u)))) ⟶
                  (ULift.up (Discrete.mk (sp.1.hom.app c' (w.unop ≫ u))))) ≫
              (W.v.app ⟨c'⟩).toFunctor.map
                (⟨NatTrans.naturality_apply sp.1.hom w u⟩ :
                  (ULift.up (Discrete.mk (sp.1.hom.app c' (w.unop ≫ u)))) ⟶
                    (ULift.up (Discrete.mk (W.V.obj.map w (sp.1.hom.app c u))))) = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp]
            exact CategoryTheory.Functor.map_id _ _
          have h1 : (W.v.app ⟨c'⟩).toFunctor.map
              (⟨NatTrans.naturality_apply sp.1.hom w u⟩ :
                (ULift.up (Discrete.mk (sp.1.hom.app c' (w.unop ≫ u)))) ⟶
                  (ULift.up (Discrete.mk (W.V.obj.map w (sp.1.hom.app c u))))) ≫
              (W.v.naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk (sp.1.hom.app c u))) ≫
              (X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨c⟩)).app
                  (ULift.up (Discrete.mk u))).hom =
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨c'⟩)).app
                (ULift.up (Discrete.mk (w.unop ≫ u)))).hom ≫
              (vZ.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk u)) := by
            rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hn
            have hnat_vcomp :
                (((ofPresheafHom sp.1.hom).vcomp W.v).naturality w.toLoc).hom.toNatTrans.app
                  (ULift.up (Discrete.mk u)) =
                (W.v.app ⟨c'⟩).toFunctor.map
                  (⟨NatTrans.naturality_apply sp.1.hom w u⟩ :
                    (ULift.up (Discrete.mk (sp.1.hom.app c' (w.unop ≫ u)))) ⟶
                      (ULift.up (Discrete.mk (W.V.obj.map w (sp.1.hom.app c u))))) ≫
                (W.v.naturality w.toLoc).hom.toNatTrans.app
                  (ULift.up (Discrete.mk (sp.1.hom.app c u))) := by
              erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
              erw [Category.id_comp, Category.id_comp, Category.comp_id]
              change (W.v.app ⟨c'⟩).toFunctor.map _ ≫ _ = _
              congr 1
            rw [← Category.assoc]
            erw [← hnat_vcomp]
            have hsp_c : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨c⟩)).app
                (ULift.up (Discrete.mk u))).hom =
                (sp.2.hom.as.app ⟨c⟩).toNatTrans.app (ULift.up (Discrete.mk u)) := by
              change ((Cat.Hom.toNatIso _).hom).app _ = _
              rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
            have hsp_c' : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨c'⟩)).app
                (ULift.up (Discrete.mk (w.unop ≫ u)))).hom =
                (sp.2.hom.as.app ⟨c'⟩).toNatTrans.app (ULift.up (Discrete.mk (w.unop ≫ u))) := by
              change ((Cat.Hom.toNatIso _).hom).app _ = _
              rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
            rw [hsp_c, hsp_c']
            exact hn.symm
          have h2 := congrArg (fun m =>
            (W.v.app ⟨c'⟩).toFunctor.map
              (⟨(NatTrans.naturality_apply sp.1.hom w u).symm⟩ :
                (ULift.up (Discrete.mk (W.V.obj.map w (sp.1.hom.app c u)))) ⟶
                  (ULift.up (Discrete.mk (sp.1.hom.app c' (w.unop ≫ u))))) ≫ m) h1
          simp only [← Category.assoc] at h2
          rw [hW_inv, Category.id_comp] at h2
          simpa only [Category.assoc] using h2
        have hcomp := congrArg (· ≫ (vZ.naturality w.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk u))) hL
        have hvZ_inv : (vZ.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk u)) ≫
            (vZ.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk u)) = 𝟙 _ := by
          simp
        simp only [Category.assoc] at hcomp
        rw [hvZ_inv] at hcomp
        erw [Category.comp_id] at hcomp
        have htriv : (vZ.app ⟨c'⟩).toFunctor.map
            (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj Z.left) (X := c')
              (M := ULift.up (Discrete.mk ((yoneda.obj Z.left).map w u)))
              (N := ULift.up (Discrete.mk (w.unop ≫ u)))
              (NatTrans.naturality_apply (𝟙 (yoneda.obj Z.left)) w u).symm) = 𝟙 _ :=
          CategoryTheory.Functor.map_id _ _
        rw [htriv]
        erw [Category.comp_id]
        exact hcomp)
    refine ⟨σ, ?_, hσ⟩
    ext c u
    obtain ⟨eσ⟩ := hσ c u
    exact hom_eq (yoneda.obj Z.left) eσ.hom.snd
  obtain ⟨σ₁, hσ₁base, hσ₁spec⟩ := mkSec sp₁
  obtain ⟨σ₂, hσ₂base, hσ₂spec⟩ := mkSec sp₂
  let hr := R.isAlgebraicSpace.representableDiagonal.relativelyRepresentable σ₁
  let E : Scheme.{u} := hr.pullback σ₂
  let j : E ⟶ Z.left := hr.snd σ₂
  have hj_eq : yoneda.map j ≫ σ₁ = yoneda.map j ≫ σ₂ := by
    have h1 : hr.fst' σ₂ = hr.snd σ₂ := yoneda.map_injective (by
      calc yoneda.map (hr.fst' σ₂)
          = yoneda.map (hr.fst' σ₂) ≫ (σ₁ ≫ R.toBase) := by rw [hσ₁base, Category.comp_id]
        _ = (yoneda.map (hr.fst' σ₂) ≫ σ₁) ≫ R.toBase := by rw [Category.assoc]
        _ = (yoneda.map (hr.snd σ₂) ≫ σ₂) ≫ R.toBase := by rw [(hr.isPullback' σ₂).w]
        _ = yoneda.map (hr.snd σ₂) ≫ (σ₂ ≫ R.toBase) := by rw [Category.assoc]
        _ = yoneda.map (hr.snd σ₂) := by rw [hσ₂base, Category.comp_id])
    calc yoneda.map j ≫ σ₁
        = yoneda.map (hr.fst' σ₂) ≫ σ₁ := by dsimp only [j]; rw [← h1]
      _ = yoneda.map (hr.snd σ₂) ≫ σ₂ := (hr.isPullback' σ₂).w
  have hidEt : HoldsViaSome @Etale (𝟙 (yoneda.obj Z.left)) := by
    refine ⟨⟨Z.left, 𝟙 (yoneda.obj Z.left),
      ⟨(MorphismProperty.presheaf @Etale.{u}).of_isIso (𝟙 _),
        (MorphismProperty.presheaf @Surjective.{u}).of_isIso (𝟙 _)⟩⟩, ?_⟩
    show Etale (yoneda.preimage (𝟙 (yoneda.obj Z.left) ≫ 𝟙 (yoneda.obj Z.left)))
    rw [Category.comp_id]
    have : yoneda.preimage (𝟙 (yoneda.obj Z.left)) = 𝟙 Z.left :=
      yoneda.map_injective (by rw [yoneda.map_preimage, CategoryTheory.Functor.map_id])
    rw [this]
    infer_instance
  have hjHolds : HoldsViaSome @Etale (yoneda.map j) :=
    holdsViaSome_etale_of_section_pullback R.isAlgebraicSpace
      (𝟙 (yoneda.obj Z.left)) R.toBase σ₁ σ₂ (yoneda.map j)
      (hr.isPullback' σ₂).isoPullback
      hσ₁base hσ₂base (by simp [j]) hidEt hREt
  obtain ⟨πE, hj'Et⟩ := hjHolds
  let j' : πE.U ⟶ Z.left := yoneda.preimage (πE.a ≫ yoneda.map j)
  have : Etale j' := hj'Et
  have hj'_map : yoneda.map j' = πE.a ≫ yoneda.map j := yoneda.map_preimage _
  have hzv : e'.hom.app (FV.obj Z) (Φ.obj d).val =
      chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d) := by
    have happInv : ∀ {F G : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor ⥤ Type (u + 1)} (h : F = G)
        (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (a : G.obj W),
        (eqToIso h).inv.app W a = cast (congrArg (fun K => K.obj W) h).symm a := by
      intro F G h W a
      cases h
      rfl
    have htransInv : ∀ {F G H : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor ⥤ Type (u + 1)}
        (i : F ≅ G) (j : G ≅ H) (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (a : H.obj W),
        (i ≪≫ j).inv.app W a = i.inv.app W (j.inv.app W a) := by
      intro _ _ _ _ _ _ _
      rfl
    have hval : (Φ.obj d).val =
        e'.inv.app (FV.obj Z)
          (chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d)) := by
      show (e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point) ≪≫
          eqToIso (explicitGeomFiber'_eq_functor x.point).symm).inv.app _
          (cast (geometricPointEtaleFiber_obj_eq x.point _).symm
            (chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d))) =
        (e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point)).inv.app _
          (chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d))
      simp only [htransInv, happInv, cast_cast]
    have h1 := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (e'.inv_hom_id_app (FV.obj Z))
      (chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d))
    simp only [types_comp_apply, CategoryTheory.types_id_apply] at h1
    rw [hval]
    exact h1
  have hσ_agree : σ₁.app (op SpecK) d.t' = σ₂.app (op SpecK) d.t' := by
    obtain ⟨e₁'⟩ := hσ₁spec (op SpecK) d.t'
    obtain ⟨e₂'⟩ := hσ₂spec (op SpecK) d.t'
    rw [evalSectionPairGerm_toPresheafFiber, evalSectionPairGerm_toPresheafFiber] at heq
    have hφ_eq : sp₁.1.hom.app (op SpecK) d.t' = sp₂.1.hom.app (op SpecK) d.t' := by
      have hs := congrArg (fun a => a.snd.down.as) heq
      change sp₁.1.hom.app (op SpecK) (e'.hom.app (FV.obj Z) (Φ.obj d).val).snd.down.as =
        sp₂.1.hom.app (op SpecK) (e'.hom.app (FV.obj Z) (Φ.obj d).val).snd.down.as at hs
      rw [hzv] at hs
      exact hs
    have hθ_eq : (W.v.app ⟨op SpecK⟩).toFunctor.map
          (eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) hφ_eq)) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₂.2 ⟨op SpecK⟩)).app
          (ULift.up (Discrete.mk d.t'))).hom =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₁.2 ⟨op SpecK⟩)).app
          (ULift.up (Discrete.mk d.t'))).hom := by
      have hiso :
          (((g.app ⟨op SpecK⟩).toFunctor.map
              ((e'.hom.app (FV.obj Z) (Φ.obj d).val).iso.hom ≫
                ((FV.obj Z).v.app ⟨op SpecK⟩).toFunctor.map
                  (eqToHom (ulift_discrete_eq' (e'.hom.app (FV.obj Z) (Φ.obj d).val).snd))) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₁.2 ⟨op SpecK⟩)).app
              (ULift.up (Discrete.mk (e'.hom.app (FV.obj Z) (Φ.obj d).val).snd.down.as))).inv) ≫
            (W.v.app ⟨op SpecK⟩).toFunctor.map (eqToHom (congrArg (·.snd) heq))) =
          (g.app ⟨op SpecK⟩).toFunctor.map
              ((e'.hom.app (FV.obj Z) (Φ.obj d).val).iso.hom ≫
                ((FV.obj Z).v.app ⟨op SpecK⟩).toFunctor.map
                  (eqToHom (ulift_discrete_eq' (e'.hom.app (FV.obj Z) (Φ.obj d).val).snd))) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₂.2 ⟨op SpecK⟩)).app
              (ULift.up (Discrete.mk (e'.hom.app (FV.obj Z) (Φ.obj d).val).snd.down.as))).inv := by
        have hgen : ∀ (a b : geometricPointEtaleFiberValue (x.point.vcomp g) W) (h : a = b),
            a.iso.hom ≫ (W.v.app ⟨op SpecK⟩).toFunctor.map (eqToHom (congrArg (·.snd) h)) = b.iso.hom := by
          rintro a _ rfl
          simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
          erw [Category.comp_id]
        exact hgen _ _ heq
      have hgen_iso : ∀ (zv : geometricPointEtaleFiberValue x.point (FV.obj Z))
          (hz : zv = chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d))
          (hsn : ULift.up (Discrete.mk (sp₁.1.hom.app (op SpecK) zv.snd.down.as)) =
            ULift.up (Discrete.mk (sp₂.1.hom.app (op SpecK) zv.snd.down.as))),
          ((g.app ⟨op SpecK⟩).toFunctor.map
              (zv.iso.hom ≫ ((FV.obj Z).v.app ⟨op SpecK⟩).toFunctor.map
                (eqToHom (ulift_discrete_eq' zv.snd))) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₁.2 ⟨op SpecK⟩)).app
              (ULift.up (Discrete.mk zv.snd.down.as))).inv) ≫
            (W.v.app ⟨op SpecK⟩).toFunctor.map (eqToHom hsn) =
          (g.app ⟨op SpecK⟩).toFunctor.map
              (zv.iso.hom ≫ ((FV.obj Z).v.app ⟨op SpecK⟩).toFunctor.map
                (eqToHom (ulift_discrete_eq' zv.snd))) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₂.2 ⟨op SpecK⟩)).app
              (ULift.up (Discrete.mk zv.snd.down.as))).inv →
          (W.v.app ⟨op SpecK⟩).toFunctor.map
              (eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) hφ_eq)) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₂.2 ⟨op SpecK⟩)).app
              (ULift.up (Discrete.mk d.t'))).hom =
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₁.2 ⟨op SpecK⟩)).app
              (ULift.up (Discrete.mk d.t'))).hom := by
        intro zv hz hsn h
        subst hz
        simp only [Category.assoc] at h
        have hcancel := (cancel_epi ((g.app ⟨op SpecK⟩).toFunctor.map
          ((chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d)).iso.hom ≫
            ((FV.obj Z).v.app ⟨op SpecK⟩).toFunctor.map
              (eqToHom (ulift_discrete_eq' (ULift.up (Discrete.mk d.t'))))))).mp h
        dsimp only [chartFiberLiftVal', projV, Over.homMk_left] at hcancel
        have hmul := congrArg (fun m =>
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₁.2 ⟨op SpecK⟩)).app
            (ULift.up (Discrete.mk d.t'))).hom ≫ m ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₂.2 ⟨op SpecK⟩)).app
            (ULift.up (Discrete.mk d.t'))).hom) hcancel
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at hmul
        exact hmul
      exact hgen_iso _ hzv (congrArg (·.snd) heq) hiso
    let e12 : (⟨ULift.up (Discrete.mk (sp₁.1.hom.app (op SpecK) d.t')),
          ULift.up (Discrete.mk d.t'),
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₁.2 ⟨op SpecK⟩)).app
            (ULift.up (Discrete.mk d.t'))⟩ :
          CategoricalPullback (W.v.app ⟨op SpecK⟩).toFunctor (vZ.app ⟨op SpecK⟩).toFunctor) ≅
        ⟨ULift.up (Discrete.mk (sp₂.1.hom.app (op SpecK) d.t')),
          ULift.up (Discrete.mk d.t'),
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₂.2 ⟨op SpecK⟩)).app
            (ULift.up (Discrete.mk d.t'))⟩ :=
      CategoricalPullback.mkIso
        (eqToIso (congrArg (fun a => ULift.up (Discrete.mk a)) hφ_eq))
        (Iso.refl _)
        (by
          simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
          exact hθ_eq)
    have : (R.equiv (op SpecK)).IsEquivalence := R.isEquivalence (op SpecK)
    exact hom_eq R.space ((R.equiv (op SpecK)).preimageIso (e₁' ≪≫ e12 ≪≫ e₂'.symm)).hom
  have hσ_map_eq : yoneda.map d.t' ≫ σ₁ = yoneda.map d.t' ≫ σ₂ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    exact hσ_agree
  let zE : SpecK ⟶ E := hr.lift' d.t' d.t' hσ_map_eq
  have hzEj : zE ≫ j = d.t' := hr.lift'_snd _ _ _
  let hrE := πE.isEtaleAtlas.relativelyRepresentable
  have : Etale (hrE.snd (yoneda.map zE)) := πE.isEtaleAtlas.etale_snd (yoneda.map zE)
  have hqESurj : Surjective (hrE.snd (yoneda.map zE)) :=
    πE.isEtaleAtlas.surjective_snd (yoneda.map zE)
  have : LocallyOfFiniteType (hrE.snd (yoneda.map zE)) := inferInstance
  obtain ⟨w₀, -⟩ := hqESurj.surj (IsLocalRing.closedPoint x.K)
  obtain ⟨secE, hsecE, -⟩ :=
    isClosed_univ.isLocallyClosed.exists_rationalPoint_mem (hrE.snd (yoneda.map zE)) ⟨w₀, trivial⟩
  let zU : SpecK ⟶ πE.U := secE ≫ yoneda.preimage (hrE.fst (yoneda.map zE))
  have hzUj' : zU ≫ j' = d.t' := yoneda.map_injective (by
    calc yoneda.map (zU ≫ j')
        = yoneda.map secE ≫ (yoneda.map (yoneda.preimage (hrE.fst (yoneda.map zE))) ≫
            πE.a) ≫ yoneda.map j := by
          rw [CategoryTheory.Functor.map_comp, hj'_map, CategoryTheory.Functor.map_comp,
            Category.assoc, Category.assoc]
      _ = yoneda.map secE ≫ (hrE.fst (yoneda.map zE) ≫ πE.a) ≫ yoneda.map j := by
          rw [yoneda.map_preimage]
      _ = yoneda.map secE ≫ (yoneda.map (hrE.snd (yoneda.map zE)) ≫ yoneda.map zE) ≫
            yoneda.map j := by rw [hrE.w (yoneda.map zE)]
      _ = yoneda.map (secE ≫ hrE.snd (yoneda.map zE)) ≫ yoneda.map (zE ≫ j) := by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          simp only [Category.assoc]
      _ = yoneda.map d.t' := by
          rw [hsecE, hzEj, CategoryTheory.Functor.map_id, Category.id_comp])
  have : Etale Z.hom := Z.prop
  have : Etale (j' ≫ Z.hom) := AlgebraicGeometry.Etale.etale_comp j' Z.hom
  let Z' : V.Etale := Scheme.Etale.mk (j' ≫ Z.hom)
  let gj : Z' ⟶ Z := MorphismProperty.Over.homMk j' rfl
  let dV' : (liftedSmallEtalePoint' t).fiber.Elements := Functor.elementsMk
    (liftedSmallEtalePoint' t).fiber Z'
    (ULift.up (Over.homMk zU (by
      change zU ≫ (j' ≫ Z.hom) = t
      rw [← Category.assoc, hzUj', d.ht'])))
  let gmV : dV' ⟶ (projV f s t).obj d := Functor.Elements.homMk gj (by
    apply congrArg ULift.up
    apply Over.OverMorphism.ext
    exact hzUj')
  let k : FV.obj Z' ⟶ FV.obj Z := FV.map gj
  let z' : p.fiber.obj (FV.obj Z') :=
    e'.inv.app (FV.obj Z') (chartFiberLiftVal' b hb t x.point ebt dV')
  have hk_val : p.fiber.map k z' = (Φ.obj d).val := by
    have hcast : ∀ {α β : Type (u + 1)} (h : α = β) (a : β), cast h (cast h.symm a) = a := by
      intro α β h a
      cases h
      rfl
    have hcastInj : ∀ {α β : Type (u + 1)} (h : α = β), Function.Injective (cast h) := by
      intro α β h
      cases h
      exact Function.injective_id
    have happInv : ∀ {F G : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor ⥤ Type (u + 1)} (h : F = G)
        (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (a : G.obj W),
        (eqToIso h).inv.app W a = cast (congrArg (fun K => K.obj W) h).symm a := by
      intro F G h W a
      cases h
      rfl
    have htransInv : ∀ {F G H : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor ⥤ Type (u + 1)}
        (i : F ≅ G) (j : G ≅ H) (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (a : H.obj W),
        (i ≪≫ j).inv.app W a = i.inv.app W (j.inv.app W a) := by
      intro _ _ _ _ _ _ _
      rfl
    have hnat : ∀ (z : (geometricPointEtaleFiber x.point).obj (FV.obj Z')),
        p.fiber.map k (e.inv.app (FV.obj Z') z) =
          e.inv.app (FV.obj Z) ((geometricPointEtaleFiber x.point).map k z) := by
      intro z
      have h := ConcreteCategory.congr_hom (CC := fun X ↦ X) (e.inv.naturality k) z
      simpa only [types_comp_apply] using h.symm
    have hm : geometricPointEtaleFiberMap x.point k (chartFiberLiftVal' b hb t x.point ebt dV') =
        chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d) := by
      have hcm := congrArg (cast (geometricPointEtaleFiber_obj_eq x.point _))
        ((chartPointToFiberElements' b hb t x.point ebt).map gmV).map_val
      change cast (geometricPointEtaleFiber_obj_eq x.point _)
          ((explicitGeomFiber' x.point).map k
            (cast (geometricPointEtaleFiber_obj_eq x.point _).symm (chartFiberLiftVal' b hb t x.point ebt dV'))) =
        cast (geometricPointEtaleFiber_obj_eq x.point _)
          (cast (geometricPointEtaleFiber_obj_eq x.point _).symm
            (chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d))) at hcm
      rw [explicitGeomFiber'_cast_map_apply] at hcm
      simpa only [hcast] using hcm
    have hz' : z' = e.inv.app (FV.obj Z')
        (cast (congrArg (fun F => F.obj (FV.obj Z')) (geometricPointEtaleFiber_eq_functor x.point)).symm
          (chartFiberLiftVal' b hb t x.point ebt dV')) := by
      show (e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point)).inv.app (FV.obj Z')
          (chartFiberLiftVal' b hb t x.point ebt dV') = _
      simp only [htransInv, happInv]
    have hΦ : (Φ.obj d).val = e.inv.app (FV.obj Z)
        (cast (congrArg (fun F => F.obj (FV.obj Z)) (geometricPointEtaleFiber_eq_functor x.point)).symm
          (chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d))) := by
      show (e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point) ≪≫
          eqToIso (explicitGeomFiber'_eq_functor x.point).symm).inv.app _
          (cast (geometricPointEtaleFiber_obj_eq x.point _).symm
            (chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d))) = _
      simp only [htransInv, happInv, cast_cast]
      rfl
    rw [hz', hΦ, hnat]
    congr 1
    apply hcastInj (geometricPointEtaleFiber_obj_eq x.point (FV.obj Z))
    show cast (geometricPointEtaleFiber_obj_eq x.point (FV.obj Z))
        ((explicitGeomFiber' x.point).map k
          (cast (congrArg (fun F => F.obj (FV.obj Z')) (geometricPointEtaleFiber_eq_functor x.point)).symm
            (chartFiberLiftVal' b hb t x.point ebt dV'))) =
      cast (geometricPointEtaleFiber_obj_eq x.point (FV.obj Z))
        (cast (congrArg (fun F => F.obj (FV.obj Z)) (geometricPointEtaleFiber_eq_functor x.point)).symm
          (chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d)))
    rw [explicitGeomFiber'_cast_map_apply]
    simp only [cast_cast]
    rw [show cast _ (chartFiberLiftVal' b hb t x.point ebt dV') =
          chartFiberLiftVal' b hb t x.point ebt dV' from rfl,
        show cast _ (chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d)) =
          chartFiberLiftVal' b hb t x.point ebt ((projV f s t).obj d) from rfl]
    exact hm
  -- Show `F.map k.op sp₁ = F.map k.op sp₂` via `sectionPair_ext`.
  have hj'_σ : yoneda.map j' ≫ σ₁ = yoneda.map j' ≫ σ₂ := by
    rw [hj'_map, Category.assoc, hj_eq, Category.assoc]
  have hsp_eq : F.map k.op sp₁ = F.map k.op sp₂ := by
    have hpt : ∀ (c : Scheme.{u}ᵒᵖ) (u : c.unop ⟶ πE.U),
        sp₁.1.hom.app c (u ≫ j') = sp₂.1.hom.app c (u ≫ j') ∧
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₁.2 ⟨c⟩)).app
          (ULift.up (Discrete.mk (u ≫ j')))).hom ≍
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₂.2 ⟨c⟩)).app
          (ULift.up (Discrete.mk (u ≫ j')))).hom := by
      intro c u
      have hσu : σ₁.app c (u ≫ j') = σ₂.app c (u ≫ j') :=
        congrArg (fun m : yoneda.obj πE.U ⟶ R.space => m.app c u) hj'_σ
      obtain ⟨e₁'⟩ := hσ₁spec c (u ≫ j')
      obtain ⟨e₂'⟩ := hσ₂spec c (u ≫ j')
      let e12 := e₁'.symm ≪≫ eqToIso (by rw [hσu]) ≪≫ e₂'
      have hφ : sp₁.1.hom.app c (u ≫ j') = sp₂.1.hom.app c (u ≫ j') :=
        hom_eq W.V.obj e12.hom.fst
      refine ⟨hφ, ?_⟩
      have hw : (W.v.app ⟨c⟩).toFunctor.map e12.hom.fst ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₂.2 ⟨c⟩)).app
            (ULift.up (Discrete.mk (u ≫ j')))).hom =
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₁.2 ⟨c⟩)).app
            (ULift.up (Discrete.mk (u ≫ j')))).hom ≫
          (vZ.app ⟨c⟩).toFunctor.map e12.hom.snd := e12.hom.w
      have hsnd : (vZ.app ⟨c⟩).toFunctor.map e12.hom.snd = 𝟙 _ := by
        rw [discrete_hom_eq_eqToHom' e12.hom.snd rfl, eqToHom_refl, CategoryTheory.Functor.map_id]
      rw [hsnd, Category.comp_id] at hw
      have hfst : e12.hom.fst = eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) hφ) :=
        discrete_hom_eq_eqToHom' _ _
      rw [hfst] at hw
      let Yobj := (vZ.app ⟨c⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ j')))
      have hcomp : ∀ (w₁ w₂ : W.V.obj.obj c) (h : w₁ = w₂)
          (α₁ : (W.v.app ⟨c⟩).toFunctor.obj (ULift.up (Discrete.mk w₁)) ⟶ Yobj)
          (α₂ : (W.v.app ⟨c⟩).toFunctor.obj (ULift.up (Discrete.mk w₂)) ⟶ Yobj),
          (W.v.app ⟨c⟩).toFunctor.map (eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) h)) ≫ α₂ = α₁ →
          α₁ ≍ α₂ := by
        rintro w₁ _ rfl α₁ α₂ h1
        simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp] at h1
        exact heq_of_eq h1.symm
      exact hcomp _ _ hφ _ _ hw
    apply sectionPair_ext
    · apply ObjectProperty.hom_ext
      ext c u
      exact (hpt c u).1
    · intro c u
      have hcongr : ∀ {A₁ A₂ B C : X.toSchPseudofunctor.obj ⟨c⟩} (hA : A₁ = A₂)
          (q₁ : A₁ ⟶ B) (q₂ : A₂ ⟶ B) (r : B ⟶ C), q₁ ≍ q₂ → q₁ ≫ r ≍ q₂ ≫ r := by
        rintro A₁ _ B C rfl q₁ q₂ r hq
        cases eq_of_heq hq
        exact HEq.rfl
      have hpt2 : (sp₁.2.hom.as.app ⟨c⟩).toNatTrans.app (ULift.up (Discrete.mk (u ≫ j'))) ≍
          (sp₂.2.hom.as.app ⟨c⟩).toNatTrans.app (ULift.up (Discrete.mk (u ≫ j'))) := by
        have heq1 : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₁.2 ⟨c⟩)).app
            (ULift.up (Discrete.mk (u ≫ j')))).hom =
            (sp₁.2.hom.as.app ⟨c⟩).toNatTrans.app (ULift.up (Discrete.mk (u ≫ j'))) := by
          change ((Cat.Hom.toNatIso _).hom).app _ = _
          rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        have heq2 : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp₂.2 ⟨c⟩)).app
            (ULift.up (Discrete.mk (u ≫ j')))).hom =
            (sp₂.2.hom.as.app ⟨c⟩).toNatTrans.app (ULift.up (Discrete.mk (u ≫ j'))) := by
          change ((Cat.Hom.toNatIso _).hom).app _ = _
          rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        rw [← heq1, ← heq2]
        exact (hpt c u).2
      change ((sp₁.2.hom.as.app ⟨c⟩).toNatTrans.app (ULift.up (Discrete.mk (u ≫ j')))) ≫ _ ≍
        ((sp₂.2.hom.as.app ⟨c⟩).toNatTrans.app (ULift.up (Discrete.mk (u ≫ j')))) ≫ _
      exact hcongr (congrArg (fun w => (W.v.app ⟨c⟩).toFunctor.obj (ULift.up (Discrete.mk w)))
        (hpt c u).1) _ _ _ hpt2
  have hw1 := ConcreteCategory.congr_hom (CC := fun X ↦ X) (p.toPresheafFiber_w k z' F) sp₁
  have hw2 := ConcreteCategory.congr_hom (CC := fun X ↦ X) (p.toPresheafFiber_w k z' F) sp₂
  rw [hk_val] at hw1 hw2
  calc p.toPresheafFiber (FV.obj Z) (Φ.obj d).val F sp₁
      = p.toPresheafFiber (FV.obj Z') z' F (F.map k.op sp₁) := hw1.symm
    _ = p.toPresheafFiber (FV.obj Z') z' F (F.map k.op sp₂) := by rw [hsp_eq]
    _ = p.toPresheafFiber (FV.obj Z) (Φ.obj d).val F sp₂ := hw2

/-- Surjectivity of `evalSectionPairGerm`. -/
private lemma evalSectionPairGerm_surjective {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U)
    (η_f : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g))
    (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (htf : t ≫ f = s)
    (ebt : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    Function.Surjective (evalSectionPairGerm g hX hX' p x e W) := by
  let SpecK : Scheme.{u} := Spec (CommRingCat.of x.K)
  let eas : (a.app ⟨op SpecK⟩).toFunctor.obj (ULift.up (Discrete.mk s)) ≅
      ((x.point.vcomp g).app ⟨op SpecK⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 SpecK))) :=
    (a.app ⟨op SpecK⟩).toFunctor.mapIso
      (eqToIso (congrArg (fun w : SpecK ⟶ U => ULift.up (Discrete.mk w)) htf.symm)) ≪≫
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨op SpecK⟩)).app
      (ULift.up (Discrete.mk t)) ≪≫
    (g.app ⟨op SpecK⟩).toFunctor.mapIso ebt
  intro z
  obtain ⟨dU, ⟨kU⟩⟩ := chartPointToFiberElements_dominance' a ha s (x.point.vcomp g) eas
    (Functor.elementsMk (explicitGeomFiber' (x.point.vcomp g)) W
      (cast (geometricPointEtaleFiber_obj_eq (x.point.vcomp g) W).symm z))
  haveI : (projU f s t).Initial := projU_initial f s t htf
  let cU : CostructuredArrow (projU f s t) dU := Classical.arbitrary _
  let d : FlatChartPair f s t := cU.left
  let mU : (projU f s t).obj d ⟶ dU := cU.hom
  let k : (chartToEtaleSite a ha).obj d.U' ⟶ W := (chartToEtaleSite a ha).map mU.hom ≫ kU.hom
  let α₀ : (p.sheafFiber (A := Type (u + 1))).obj
      ((sectionPairFunctor g hX hX').obj ((chartToEtaleSite a ha).obj d.U')) :=
    p.toPresheafFiber ((chartToEtaleSite b hb).obj d.V')
      ((phiV p x e b hb f s t ebt).obj d).val
      ((sectionPairFunctor g hX hX').obj ((chartToEtaleSite a ha).obj d.U')).obj
      (sectionPairOfFlatChartPair g hX hX' ha hb η_f d)
  refine ⟨((p.sheafFiber (A := Type (u + 1))).map ((sectionPairFunctor g hX hX').map k)) α₀, ?_⟩
  have hcast : ∀ {α β : Type (u + 1)} (h : α = β) (a : β), cast h (cast h.symm a) = a := by
    intro α β h a
    cases h
    rfl
  let hcomp := (chartPointToFiberElements' a ha s (x.point.vcomp g) eas).map mU ≫ kU
  have hmv := hcomp.map_val
  have hmv2 : geometricPointEtaleFiberMap (x.point.vcomp g) hcomp.hom
        (chartFiberLiftVal' a ha s (x.point.vcomp g) eas ((projU f s t).obj d)) = z := by
    have h1 := congrArg (cast (geometricPointEtaleFiber_obj_eq (x.point.vcomp g) W)) hmv
    change cast (geometricPointEtaleFiber_obj_eq (x.point.vcomp g) W)
        ((explicitGeomFiber' (x.point.vcomp g)).map hcomp.hom
          (cast (geometricPointEtaleFiber_obj_eq (x.point.vcomp g) _).symm
            (chartFiberLiftVal' a ha s (x.point.vcomp g) eas ((projU f s t).obj d)))) =
      cast (geometricPointEtaleFiber_obj_eq (x.point.vcomp g) W)
        (cast (geometricPointEtaleFiber_obj_eq (x.point.vcomp g) W).symm z) at h1
    rw [explicitGeomFiber'_cast_map_apply] at h1
    simpa only [hcast] using h1
  rw [evalSectionPairGerm_natural,
    evalSectionPairGerm_on_flatChartPair g hX hX' p x e a ha b hb f η_f s t htf ebt d]
  exact hmv2

/-- Natural isomorphism `u_g ⋙ p.sheafFiber ≅ explicitGeomFiber' (x.point.vcomp g)`. -/
private noncomputable def evalNatIso {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U)
    (η_f : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g))
    (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (htf : t ≫ f = s)
    (ebt : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) :
    sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1)) ≅
      explicitGeomFiber' (x.point.vcomp g) :=
  (NatIso.ofComponents (F := sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1)))
    (G := { obj := geometricPointEtaleFiberValue (x.point.vcomp g)
            map := fun {_ _} f => ↾fun z => geometricPointEtaleFiberMap (x.point.vcomp g) f z
            map_id := fun _ => ConcreteCategory.hom_ext _ _
              (fun z => geometricPointEtaleFiberMap_id (x.point.vcomp g) z)
            map_comp := fun f₁ f₂ => ConcreteCategory.hom_ext _ _
              (fun z => geometricPointEtaleFiberMap_comp (x.point.vcomp g) f₁ f₂ z) })
    (fun W => (Equiv.ofBijective (evalSectionPairGerm g hX hX' p x e W)
      ⟨evalSectionPairGerm_injective g hX hX' p x e b hb f s t htf ebt W,
       evalSectionPairGerm_surjective g hX hX' p x e a ha b hb f η_f s t htf ebt W⟩).toIso)
    (fun h => by
      ext α
      exact evalSectionPairGerm_natural g hX hX' p x e h α)) ≪≫
    eqToIso (explicitGeomFiber'_eq_functor (x.point.vcomp g)).symm

/-- At a geometric point, given representable étale scheme charts `a` and `b` and a scheme
morphism `f : V ⟶ U` compatible with `g` under the charts, the type-valued sheaf fiber of the
section-pair functor at a point identified with the geometric point is naturally isomorphic to
the geometric-point etale fiber of the composite point. No flatness on `f` is needed. -/
theorem sectionPairFunctor_sheafFiber_of_charts {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U)
    (η_f : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g))
    (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (htf : t ≫ f = s)
    (ebt : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) :
    Nonempty (sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1)) ≅
      geometricPointEtaleFiber (x.point.vcomp g)) :=
  ⟨evalNatIso g hX hX' p x e a ha b hb f η_f s t htf ebt ≪≫
    eqToIso ((explicitGeomFiber'_eq_functor (x.point.vcomp g)).trans
      (geometricPointEtaleFiber_eq_functor (x.point.vcomp g)).symm)⟩

/-- Functor `Φ_U : FlatChartPair f s t ⥤ (u_g ⋙ p.sheafFiber).Elements`. -/
private noncomputable def phiU {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U)
    (η_f : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g))
    (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ebt : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) :
    FlatChartPair f s t ⥤ (sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1))).Elements where
  obj d := Functor.elementsMk (sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1)))
    ((chartToEtaleSite a ha).obj d.U')
    (p.toPresheafFiber ((chartToEtaleSite b hb).obj d.V')
      ((phiV p x e b hb f s t ebt).obj d).val
      ((sectionPairFunctor g hX hX').obj ((chartToEtaleSite a ha).obj d.U')).obj
      (sectionPairOfFlatChartPair g hX hX' ha hb η_f d))
  map {d₁ d₂} m := Functor.Elements.homMk ((chartToEtaleSite a ha).map m.α) (by
    change ((p.sheafFiber (A := Type (u + 1))).map
      ((sectionPairFunctor g hX hX').map ((chartToEtaleSite a ha).map m.α)))
      (p.toPresheafFiber ((chartToEtaleSite b hb).obj d₁.V')
        ((phiV p x e b hb f s t ebt).obj d₁).val
        ((sectionPairFunctor g hX hX').obj ((chartToEtaleSite a ha).obj d₁.U')).obj
        (sectionPairOfFlatChartPair g hX hX' ha hb η_f d₁)) =
      p.toPresheafFiber ((chartToEtaleSite b hb).obj d₂.V')
        ((phiV p x e b hb f s t ebt).obj d₂).val
        ((sectionPairFunctor g hX hX').obj ((chartToEtaleSite a ha).obj d₂.U')).obj
        (sectionPairOfFlatChartPair g hX hX' ha hb η_f d₂)
    have hnat := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (p.toPresheafFiber_naturality
        ((sectionPairFunctor g hX hX').map ((chartToEtaleSite a ha).map m.α)).hom
        ((chartToEtaleSite b hb).obj d₁.V')
        ((phiV p x e b hb f s t ebt).obj d₁).val)
      (sectionPairOfFlatChartPair g hX hX' ha hb η_f d₁)
    have hsp := sectionPairOfFlatChartPair_natural g hX hX' ha hb η_f m
    have hw := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (p.toPresheafFiber_w ((chartToEtaleSite b hb).map m.β)
        ((phiV p x e b hb f s t ebt).obj d₁).val
        ((sectionPairFunctor g hX hX').obj ((chartToEtaleSite a ha).obj d₂.U')).obj)
      (sectionPairOfFlatChartPair g hX hX' ha hb η_f d₂)
    have hmval : p.fiber.map ((chartToEtaleSite b hb).map m.β)
        ((phiV p x e b hb f s t ebt).obj d₁).val =
        ((phiV p x e b hb f s t ebt).obj d₂).val :=
      ((phiV p x e b hb f s t ebt).map m).map_val
    rw [hmval] at hw
    exact hnat.trans ((congrArg _ hsp).trans hw))
  map_id d := by apply Functor.Elements.hom_ext; exact (chartToEtaleSite a ha).map_id d.U'
  map_comp m₁ m₂ := by apply Functor.Elements.hom_ext; exact (chartToEtaleSite a ha).map_comp m₁.α m₂.α

private lemma phiU_initial {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U)
    (η_f : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g))
    (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (htf : t ≫ f = s)
    (ebt : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) :
    (phiU g hX hX' p x e a ha b hb f η_f s t ebt).Initial := by
  let SpecK : Scheme.{u} := Spec (CommRingCat.of x.K)
  let eas : (a.app ⟨op SpecK⟩).toFunctor.obj (ULift.up (Discrete.mk s)) ≅
      ((x.point.vcomp g).app ⟨op SpecK⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 SpecK))) :=
    (a.app ⟨op SpecK⟩).toFunctor.mapIso
      (eqToIso (congrArg (fun w : SpecK ⟶ U => ULift.up (Discrete.mk w)) htf.symm)) ≪≫
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η_f ⟨op SpecK⟩)).app
      (ULift.up (Discrete.mk t)) ≪≫
    (g.app ⟨op SpecK⟩).toFunctor.mapIso ebt
  let evIso := evalNatIso g hX hX' p x e a ha b hb f η_f s t htf ebt
  let target := projU f s t ⋙ chartPointToFiberElements' a ha s (x.point.vcomp g) eas ⋙
    (elementsEquivOfNatIso evIso).inverse
  haveI : (projU f s t).Initial := projU_initial f s t htf
  haveI : (chartPointToFiberElements' a ha s (x.point.vcomp g) eas).Initial :=
    chartPointToFiberElements_initial' a ha s (x.point.vcomp g) eas
  haveI : (elementsEquivOfNatIso evIso).inverse.IsEquivalence := inferInstance
  haveI : target.Initial := Functor.initial_comp _ _
  have hiso : target ≅ phiU g hX hX' p x e a ha b hb f η_f s t ebt :=
    NatIso.ofComponents
      (fun d =>
        have hval : (target.obj d).val =
            ((phiU g hX hX' p x e a ha b hb f η_f s t ebt).obj d).val := by
          apply evalSectionPairGerm_injective g hX hX' p x e b hb f s t htf ebt _
          have hL : evalSectionPairGerm g hX hX' p x e ((chartToEtaleSite a ha).obj d.U')
              (target.obj d).val =
              chartFiberLiftVal' a ha s (x.point.vcomp g) eas ((projU f s t).obj d) := by
            have hcast : ∀ {α β : Type (u + 1)} (h : α = β) (a : β), cast h (cast h.symm a) = a := by
              intro α β h a
              cases h
              rfl
            have happIso : ∀ {F G : AlgebraicSpaceEtaleObject X.toSchPseudofunctor ⥤ Type (u + 1)}
                (h : F = G) (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (a : F.obj W),
                (eqToIso h).hom.app W a = cast (congrArg (fun K => K.obj W) h) a := by
              intro F G h W a
              cases h
              rfl
            have h1 := ConcreteCategory.congr_hom (CC := fun X ↦ X)
              (evIso.inv_hom_id_app ((chartToEtaleSite a ha).obj d.U'))
              (cast (geometricPointEtaleFiber_obj_eq (x.point.vcomp g) _).symm
                (chartFiberLiftVal' a ha s (x.point.vcomp g) eas ((projU f s t).obj d)))
            have hval : (target.obj d).val = evIso.inv.app ((chartToEtaleSite a ha).obj d.U')
                (cast (geometricPointEtaleFiber_obj_eq (x.point.vcomp g) _).symm
                  (chartFiberLiftVal' a ha s (x.point.vcomp g) eas ((projU f s t).obj d))) := rfl
            have hh : evIso.hom.app ((chartToEtaleSite a ha).obj d.U') (target.obj d).val =
                cast (geometricPointEtaleFiber_obj_eq (x.point.vcomp g) _).symm
                  (evalSectionPairGerm g hX hX' p x e ((chartToEtaleSite a ha).obj d.U')
                    (target.obj d).val) := by
              show (eqToIso (explicitGeomFiber'_eq_functor (x.point.vcomp g)).symm).hom.app _
                  (evalSectionPairGerm g hX hX' p x e ((chartToEtaleSite a ha).obj d.U')
                    (target.obj d).val) = _
              rw [happIso]
            simp only [types_comp_apply, CategoryTheory.types_id_apply] at h1
            rw [← hval, hh] at h1
            have h2 := congrArg (cast (geometricPointEtaleFiber_obj_eq (x.point.vcomp g) _)) h1
            simpa only [hcast] using h2
          exact hL.trans (evalSectionPairGerm_on_flatChartPair g hX hX' p x e a ha b hb f η_f s t
            htf ebt d).symm
        { hom := Functor.Elements.homMk (𝟙 _) (by
            change ((sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1))).map (𝟙 _))
              (target.obj d).val = _
            rw [CategoryTheory.Functor.map_id]
            exact hval)
          inv := Functor.Elements.homMk (𝟙 _) (by
            change ((sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1))).map (𝟙 _))
              ((phiU g hX hX' p x e a ha b hb f η_f s t ebt).obj d).val = _
            rw [CategoryTheory.Functor.map_id]
            exact hval.symm)
          hom_inv_id := by apply Functor.Elements.hom_ext; exact Category.id_comp _
          inv_hom_id := by apply Functor.Elements.hom_ext; exact Category.id_comp _ })
      (fun _ => by
        apply Functor.Elements.hom_ext
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  exact Functor.initial_of_natIso hiso

/-- The pushforward point `q_X` of `p` along `g`, with fiber `u_g ⋙ p.sheafFiber`. -/
private noncomputable def pushforwardPoint {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U)
    (η_f : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g))
    (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (htf : t ≫ f = s)
    (ebt : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) :
    GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor) :=
  let Φ := phiU g hX hX' p x e a ha b hb f η_f s t ebt
  haveI : Φ.Initial := phiU_initial g hX hX' p x e a ha b hb f η_f s t htf ebt
  haveI : IsCofiltered (FlatChartPair f s t) := flatChartPair_isCofiltered htf
  haveI : InitiallySmall.{u + 1} (FlatChartPair f s t) := initiallySmall_of_essentiallySmall _
  { fiber := sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1))
    isCofiltered := IsCofiltered.of_initial Φ
    initiallySmall := initiallySmall_of_initial_of_initiallySmall Φ
    jointly_surjective := by
      intro c S hS α
      let J' := etaleTopology X'.toSchPseudofunctor
      letI : HasWeakSheafify J' (Type (u + 1)) := (instHasSheafifyType (J := J')).isRightAdjoint
      letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J' (Type (u + 1))) :=
        Sheaf.instHasColimitsOfSize
      have hepi : Epi (Sigma.desc (fun b : (S.arrows.uncurry : Type _) =>
          (sectionPairFunctor g hX hX').map b.1.2)) :=
        sectionPair_coveringSieve_epi g hX hX' c S hS
      let L := p.sheafFiber (A := Type (u + 1))
      haveI : L.IsLeftAdjoint := p.skyscraperSheafAdjunction.isLeftAdjoint
      haveI : Epi (L.map (Sigma.desc (fun b : (S.arrows.uncurry : Type _) =>
          (sectionPairFunctor g hX hX').map b.1.2))) :=
        Functor.map_epi L _
      have hsurj : Function.Surjective (L.map (Sigma.desc (fun b : (S.arrows.uncurry : Type _) =>
          (sectionPairFunctor g hX hX').map b.1.2))) :=
        (epi_iff_surjective _).mp inferInstance
      obtain ⟨w, hw⟩ := hsurj α
      have hcolim := isColimitOfHasCoproductOfPreservesColimit L
        (fun b : (S.arrows.uncurry : Type _) => (sectionPairFunctor g hX hX').obj b.1.1)
      obtain ⟨⟨b⟩, y, hy⟩ := Types.jointly_surjective_of_isColimit hcolim w
      let y' : L.obj ((sectionPairFunctor g hX hX').obj b.1.1) := y
      refine ⟨b.1.1, b.1.2, b.2, y', ?_⟩
      change L.map ((sectionPairFunctor g hX hX').map b.1.2) y' = α
      have hcomm : L.map (Sigma.ι (fun b : (S.arrows.uncurry : Type _) =>
            (sectionPairFunctor g hX hX').obj b.1.1) b) ≫
          L.map (Sigma.desc (fun b : (S.arrows.uncurry : Type _) =>
            (sectionPairFunctor g hX hX').map b.1.2)) =
          L.map ((sectionPairFunctor g hX hX').map b.1.2) := by
        rw [← CategoryTheory.Functor.map_comp, colimit.ι_desc]
        rfl
      rw [← hcomm]
      exact (congrArg (L.map (Sigma.desc (fun b : (S.arrows.uncurry : Type _) =>
        (sectionPairFunctor g hX hX').map b.1.2))) hy).trans hw }

/-! ### Part 6: Skyscraper comparison, adjoint uniqueness, and filtered colimit flatness -/

private lemma commRingCat_pi_ext {ι : Type (u + 1)} {f : ι → CommRingCat.{u + 1}}
    {a b : (∏ᶜ f : CommRingCat.{u + 1})}
    (h : ∀ i, (Pi.π f i).hom a = (Pi.π f i).hom b) : a = b := by
  let G := forget CommRingCat.{u + 1}
  let e := PreservesProduct.iso G f
  have hcomp : TypeCat.ofHom (fun _ : PUnit.{u + 2} => e.hom a) =
      TypeCat.ofHom (fun _ : PUnit.{u + 2} => e.hom b) := by
    apply Pi.hom_ext
    intro i
    ext _
    change (e.hom ≫ Pi.π (fun j => G.obj (f j)) i) a = (e.hom ≫ Pi.π (fun j => G.obj (f j)) i) b
    rw [PreservesProduct.iso_hom, piComparison_comp_π]
    exact h i
  have he : e.hom a = e.hom b :=
    ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X) hcomp PUnit.unit
  have h1 := ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X) e.hom_inv_id a
  have h2 := ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X) e.hom_inv_id b
  exact h1.symm.trans ((congrArg e.inv he).trans h2)

/-- Evaluation of a section of `(ringedDirectImage geom).obj (p.skyscraperSheaf M)` at a germ
`α ∈ p.sheafFiber.obj (u_g.obj W)`. -/
private noncomputable def evSkyscraperFn {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (M : CommRingCat.{u + 1}) (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (α : (p.sheafFiber (A := Type (u + 1))).obj ((sectionPairFunctor g hX hX').obj W))
    (ψ : ((Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hX hX')).obj
      (p.skyscraperSheaf M)).obj.obj (op W)) : M :=
  let K := etaleTopology X'.toSchPseudofunctor
  let ψ' : (sectionPairFunctor g hX hX').obj W ⟶
      (sheafCompose K (forget CommRingCat.{u + 1})).obj (p.skyscraperSheaf M) := ψ
  ((p.skyscraperSheafAdjunction (A := CommRingCat.{u + 1})).counit.app M).hom
    (((p.sheafFiberCompIso (forget CommRingCat.{u + 1})).hom.app (p.skyscraperSheaf M))
      (((p.sheafFiber (A := Type (u + 1))).map ψ') α))

private lemma evSkyscraperFn_rep {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (M : CommRingCat.{u + 1}) (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (z : p.fiber.obj W')
    (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W'))
    (ψ : ((Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hX hX')).obj
      (p.skyscraperSheaf M)).obj.obj (op W)) :
    evSkyscraperFn g hX hX' p M W
      (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp) ψ =
      (Pi.π (fun (_ : p.fiber.obj W') => M) z).hom
        ((ψ : (sectionPairFunctor g hX hX').obj W ⟶
          (sheafCompose (etaleTopology X'.toSchPseudofunctor)
            (forget CommRingCat.{u + 1})).obj (p.skyscraperSheaf M)).hom.app (op W') sp) := by
  let K := etaleTopology X'.toSchPseudofunctor
  let ψ' : (sectionPairFunctor g hX hX').obj W ⟶
      (sheafCompose K (forget CommRingCat.{u + 1})).obj (p.skyscraperSheaf M) := ψ
  dsimp only [evSkyscraperFn]
  have h1 : ((p.sheafFiber (A := Type (u + 1))).map ψ')
      (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp) =
      p.toPresheafFiber W' z ((p.skyscraperPresheaf M) ⋙ forget CommRingCat.{u + 1})
        (ψ'.hom.app (op W') sp) :=
    ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
      (p.toPresheafFiber_naturality ψ'.hom W' z) sp
  rw [h1]
  have h2 : ((p.sheafFiberCompIso (forget CommRingCat.{u + 1})).hom.app (p.skyscraperSheaf M))
      (p.toPresheafFiber W' z ((p.skyscraperPresheaf M) ⋙ forget CommRingCat.{u + 1})
        (ψ'.hom.app (op W') sp)) =
      (p.toPresheafFiber W' z (p.skyscraperPresheaf M)).hom (ψ'.hom.app (op W') sp) :=
    ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
      (p.toPresheafFiber_presheafFiberCompIso_hom_app (forget CommRingCat.{u + 1}) W' z
        (p.skyscraperPresheaf M)) (ψ'.hom.app (op W') sp)
  rw [h2]
  have hcounit : p.toPresheafFiber W' z (p.skyscraperPresheaf M) ≫
      (p.skyscraperSheafAdjunction (A := CommRingCat.{u + 1})).counit.app M =
      Pi.π (fun (_ : p.fiber.obj W') => M) z := by
    have h1 := ((p.skyscraperSheafAdjunction (A := CommRingCat.{u + 1})).homEquiv_counit
      (g := 𝟙 (p.skyscraperSheaf M)))
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at h1
    have hc : (p.skyscraperSheafAdjunction (A := CommRingCat.{u + 1})).counit.app M =
        p.skyscraperPresheafHomEquiv.symm (𝟙 (p.skyscraperPresheaf M)) := by
      rw [← h1]
      exact p.skyscraperSheafAdjunction_homEquiv_symm_apply (𝟙 (p.skyscraperSheaf M))
    erw [hc, p.toPresheafFiber_skyscraperPresheafHomEquiv_symm]
    exact Category.id_comp _
  have h3 := ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
    (congrArg (forget CommRingCat.{u + 1}).map hcounit) (ψ'.hom.app (op W') sp)
  exact h3

private noncomputable def evSkyscraperHom {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (M : CommRingCat.{u + 1}) (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (α : (p.sheafFiber (A := Type (u + 1))).obj ((sectionPairFunctor g hX hX').obj W)) :
    ((Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hX hX')).obj
      (p.skyscraperSheaf M)).obj.obj (op W) ⟶ M := by
  let gm := inducedEtaleGeometricMorphism g hX hX'
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology X'.toSchPseudofunctor
  let G := (sheafCompose K (forget CommRingCat.{u + 1})).obj (p.skyscraperSheaf M)
  let : MonoidalCategory (Sheaf J (Type (u + 1))) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : MonoidalCategory (Sheaf K (Type (u + 1))) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : @BraidedCategory (Sheaf J (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : Limits.PreservesLimitsOfSize.{0, 0} gm.R := gm.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts gm.R := inferInstance
  let : gm.R.Braided := Functor.Braided.ofChosenFiniteProducts gm.R
  have hμ_app : ∀ (x y : (sectionPairFunctor g hX hX').obj W ⟶ G)
      (W' : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
      (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj W'),
      (((Functor.LaxMonoidal.μ gm.R G G).hom.app (op W) (x, y)).hom.app W' sp) =
        (x.hom.app W' sp, y.hom.app W' sp) := by
    intro x y W' sp
    have hfst := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst gm.R G G)) (op W))
      ((x, y) : (gm.R.obj G).obj.obj (op W) × (gm.R.obj G).obj.obj (op W))
    have hsnd := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd gm.R G G)) (op W))
      ((x, y) : (gm.R.obj G).obj.obj (op W) × (gm.R.obj G).obj.obj (op W))
    have hfst' : (((Functor.LaxMonoidal.μ gm.R G G).hom.app (op W) (x, y)).hom.app W' sp).1 =
        x.hom.app W' sp :=
      ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hfst) W') sp
    have hsnd' : (((Functor.LaxMonoidal.μ gm.R G G).hom.app (op W) (x, y)).hom.app W' sp).2 =
        y.hom.app W' sp :=
      ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hsnd) W') sp
    exact Prod.ext hfst' hsnd'
  let T := (Sheaf.ringedDirectImage gm).obj (p.skyscraperSheaf M)
  letI : CommRing (T.obj.obj (op W)) := (T.obj.obj (op W)).commRing
  refine @CommRingCat.ofHom (T.obj.obj (op W)) M (T.obj.obj (op W)).commRing M.commRing
    { toFun := evSkyscraperFn g hX hX' p M W α
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_ }
  · obtain ⟨e₀, sp, rfl⟩ := Types.jointly_surjective_of_isColimit
      (colimit.isColimit ((Functor.Elements.π p.fiber).op ⋙
        ((sectionPairFunctor g hX hX').obj W).obj)) α
    change evSkyscraperFn g hX hX' p M W
      (p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W).obj sp) 1 = 1
    rw [evSkyscraperFn_rep]
    exact (Pi.π (fun (_ : p.fiber.obj e₀.unop.obj) => M) e₀.unop.val).hom.map_one
  · intro x y
    obtain ⟨e₀, sp, rfl⟩ := Types.jointly_surjective_of_isColimit
      (colimit.isColimit ((Functor.Elements.π p.fiber).op ⋙
        ((sectionPairFunctor g hX hX').obj W).obj)) α
    change evSkyscraperFn g hX hX' p M W
        (p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W).obj sp)
        (x * y) =
      evSkyscraperFn g hX hX' p M W
        (p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W).obj sp) x *
      evSkyscraperFn g hX hX' p M W
        (p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W).obj sp) y
    rw [evSkyscraperFn_rep, evSkyscraperFn_rep, evSkyscraperFn_rep]
    have hμ := hμ_app x y (op e₀.unop.obj) sp
    let x₁ : (p.skyscraperSheaf M).obj.obj (op e₀.unop.obj) :=
      (((Functor.LaxMonoidal.μ gm.R G G).hom.app (op W) (x, y)).hom.app (op e₀.unop.obj) sp).1
    let x₂ : (p.skyscraperSheaf M).obj.obj (op e₀.unop.obj) :=
      (((Functor.LaxMonoidal.μ gm.R G G).hom.app (op W) (x, y)).hom.app (op e₀.unop.obj) sp).2
    have hμ₁ : x₁ = (x : (sectionPairFunctor g hX hX').obj W ⟶ G).hom.app (op e₀.unop.obj) sp :=
      congrArg Prod.fst hμ
    have hμ₂ : x₂ = (y : (sectionPairFunctor g hX hX').obj W ⟶ G).hom.app (op e₀.unop.obj) sp :=
      congrArg Prod.snd hμ
    change (Pi.π (fun (_ : p.fiber.obj e₀.unop.obj) => M) e₀.unop.val).hom (x₁ * x₂) = _
    rw [hμ₁, hμ₂, map_mul]
  · obtain ⟨e₀, sp, rfl⟩ := Types.jointly_surjective_of_isColimit
      (colimit.isColimit ((Functor.Elements.π p.fiber).op ⋙
        ((sectionPairFunctor g hX hX').obj W).obj)) α
    change evSkyscraperFn g hX hX' p M W
      (p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W).obj sp) 0 = 0
    rw [evSkyscraperFn_rep]
    exact (Pi.π (fun (_ : p.fiber.obj e₀.unop.obj) => M) e₀.unop.val).hom.map_zero
  · intro x y
    obtain ⟨e₀, sp, rfl⟩ := Types.jointly_surjective_of_isColimit
      (colimit.isColimit ((Functor.Elements.π p.fiber).op ⋙
        ((sectionPairFunctor g hX hX').obj W).obj)) α
    change evSkyscraperFn g hX hX' p M W
        (p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W).obj sp)
        (x + y) =
      evSkyscraperFn g hX hX' p M W
        (p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W).obj sp) x +
      evSkyscraperFn g hX hX' p M W
        (p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W).obj sp) y
    rw [evSkyscraperFn_rep, evSkyscraperFn_rep, evSkyscraperFn_rep]
    have hμ := hμ_app x y (op e₀.unop.obj) sp
    let x₁ : (p.skyscraperSheaf M).obj.obj (op e₀.unop.obj) :=
      (((Functor.LaxMonoidal.μ gm.R G G).hom.app (op W) (x, y)).hom.app (op e₀.unop.obj) sp).1
    let x₂ : (p.skyscraperSheaf M).obj.obj (op e₀.unop.obj) :=
      (((Functor.LaxMonoidal.μ gm.R G G).hom.app (op W) (x, y)).hom.app (op e₀.unop.obj) sp).2
    have hμ₁ : x₁ = (x : (sectionPairFunctor g hX hX').obj W ⟶ G).hom.app (op e₀.unop.obj) sp :=
      congrArg Prod.fst hμ
    have hμ₂ : x₂ = (y : (sectionPairFunctor g hX hX').obj W ⟶ G).hom.app (op e₀.unop.obj) sp :=
      congrArg Prod.snd hμ
    change (Pi.π (fun (_ : p.fiber.obj e₀.unop.obj) => M) e₀.unop.val).hom (x₁ + x₂) = _
    rw [hμ₁, hμ₂, map_add]

/-- The natural isomorphism `p.skyscraperSheafFunctor ⋙ ringedDirectImage geom ≅ q_X.skyscraperSheafFunctor`. -/
private noncomputable def ringedDirectImageSkyscraperIso {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (q_X : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor))
    (hq : q_X.fiber = sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1))) :
    p.skyscraperSheafFunctor (A := CommRingCat.{u + 1}) ⋙
        Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hX hX') ≅
      q_X.skyscraperSheafFunctor (A := CommRingCat.{u + 1}) := by
  let gm := inducedEtaleGeometricMorphism g hX hX'
  let K := etaleTopology X'.toSchPseudofunctor
  let appW : ∀ (M : CommRingCat.{u + 1}) (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor),
      ((Sheaf.ringedDirectImage gm).obj (p.skyscraperSheaf M)).obj.obj (op W) ⟶
        (q_X.skyscraperPresheaf M).obj (op W) := fun M W =>
    Pi.lift (fun α : q_X.fiber.obj W =>
      evSkyscraperHom g hX hX' p M W (cast (congrArg (fun F => F.obj W) hq) α))
  have happW_iso : ∀ (M : CommRingCat.{u + 1}) (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor),
      IsIso (appW M W) := by
    intro M W
    -- Reflect along `forget CommRingCat` and exhibit an explicit two-sided inverse function.
    have h_iso : IsIso ((forget CommRingCat.{u + 1}).map (appW M W)) := by
      rw [isIso_iff_bijective]
      let forgetSkyIso : p.skyscraperSheaf ((forget CommRingCat.{u + 1}).obj M) ≅
          (sheafCompose K (forget CommRingCat.{u + 1})).obj (p.skyscraperSheaf M) :=
        (fullyFaithfulSheafToPresheaf K (Type (u + 1))).preimageIso
          (NatIso.ofComponents
            (fun W' => (PreservesProduct.iso (forget CommRingCat.{u + 1})
              (fun (_ : p.fiber.obj W'.unop) => M)).symm)
            (fun {W₁ W₂} u => by
              apply (cancel_mono (PreservesProduct.iso (forget CommRingCat.{u + 1})
                (fun (_ : p.fiber.obj W₂.unop) => M)).hom).mp
              rw [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
              apply Pi.hom_ext
              intro z
              dsimp only [Iso.symm_hom, Functor.comp_map]
              rw [Category.assoc, PreservesProduct.iso_hom]
              erw [piComparison_comp_π]
              rw [Category.assoc]
              change _ = (PreservesProduct.iso (forget CommRingCat.{u + 1})
                  (fun (_ : p.fiber.obj W₁.unop) => M)).inv ≫
                (forget CommRingCat.{u + 1}).map ((p.skyscraperPresheaf M).map u) ≫
                (forget CommRingCat.{u + 1}).map (Pi.π (fun (_ : p.fiber.obj W₂.unop) => M) z)
              rw [← CategoryTheory.Functor.map_comp]
              have h1 : (p.skyscraperPresheaf M).map u ≫ Pi.π (fun _ => M) z =
                  Pi.π (fun _ => M) (p.fiber.map u.unop z) :=
                Pi.lift_comp_π _ _
              have h2 : (p.skyscraperPresheaf ((forget CommRingCat.{u + 1}).obj M)).map u ≫
                  Pi.π (fun _ => (forget CommRingCat.{u + 1}).obj M) z =
                  Pi.π (fun _ => (forget CommRingCat.{u + 1}).obj M) (p.fiber.map u.unop z) :=
                Pi.lift_comp_π _ _
              erw [h1, h2]
              rw [Iso.eq_inv_comp, PreservesProduct.iso_hom, piComparison_comp_π]))
      let invFn : (q_X.skyscraperPresheaf M).obj (op W) →
          ((Sheaf.ringedDirectImage gm).obj (p.skyscraperSheaf M)).obj.obj (op W) := fun x =>
        let f : (p.sheafFiber (A := Type (u + 1))).obj ((sectionPairFunctor g hX hX').obj W) ⟶
            (forget CommRingCat.{u + 1}).obj M :=
          TypeCat.ofHom fun α =>
            (Pi.π (fun (_ : q_X.fiber.obj W) => M) (cast (congrArg (fun F => F.obj W) hq.symm) α)).hom x
        ((p.skyscraperSheafAdjunction (A := Type (u + 1))).homEquiv
          ((sectionPairFunctor g hX hX').obj W) ((forget CommRingCat.{u + 1}).obj M) f) ≫
          forgetSkyIso.hom
      refine Function.bijective_iff_has_inverse.mpr ⟨invFn, ?_, ?_⟩
      · intro ψ
        let ψ' : (sectionPairFunctor g hX hX').obj W ⟶
            (sheafCompose K (forget CommRingCat.{u + 1})).obj (p.skyscraperSheaf M) := ψ
        show invFn ((appW M W).hom ψ) = ψ'
        apply Sheaf.hom_ext
        ext W' sp
        apply commRingCat_pi_ext
        intro z
        change (Pi.π (fun (_ : p.fiber.obj W'.unop) => M) z).hom
            ((invFn ((appW M W).hom ψ)).hom.app W' sp) =
          (Pi.π (fun (_ : p.fiber.obj W'.unop) => M) z).hom (ψ'.hom.app W' sp)
        have hπ_inv : (Pi.π (fun (_ : p.fiber.obj W'.unop) => M) z).hom
            ((invFn ((appW M W).hom ψ)).hom.app W' sp) =
            (Pi.π (fun (_ : q_X.fiber.obj W) => M)
              (cast (congrArg (fun F => F.obj W) hq.symm)
                (p.toPresheafFiber W'.unop z ((sectionPairFunctor g hX hX').obj W).obj sp))).hom
              ((appW M W).hom ψ) := by
          dsimp only [invFn, forgetSkyIso]
          let f₀ : (p.sheafFiber (A := Type (u + 1))).obj ((sectionPairFunctor g hX hX').obj W) ⟶
              (forget CommRingCat.{u + 1}).obj M :=
            TypeCat.ofHom fun α =>
              (Pi.π (fun (_ : q_X.fiber.obj W) => M)
                (cast (congrArg (fun F => F.obj W) hq.symm) α)).hom ((appW M W).hom ψ)
          have hcomp : (((p.skyscraperSheafAdjunction (A := Type (u + 1))).homEquiv
                ((sectionPairFunctor g hX hX').obj W) ((forget CommRingCat.{u + 1}).obj M) f₀).hom.app W' ≫
              (PreservesProduct.iso (forget CommRingCat.{u + 1})
                (fun (_ : p.fiber.obj W'.unop) => M)).inv ≫
              (forget CommRingCat.{u + 1}).map (Pi.π (fun (_ : p.fiber.obj W'.unop) => M) z)) =
              p.toPresheafFiber W'.unop z ((sectionPairFunctor g hX hX').obj W).obj ≫ f₀ := by
            have hinv : (PreservesProduct.iso (forget CommRingCat.{u + 1})
                (fun (_ : p.fiber.obj W'.unop) => M)).inv ≫
                (forget CommRingCat.{u + 1}).map (Pi.π (fun (_ : p.fiber.obj W'.unop) => M) z) =
                Pi.π (fun (_ : p.fiber.obj W'.unop) => (forget CommRingCat.{u + 1}).obj M) z := by
              rw [Iso.inv_comp_eq, PreservesProduct.iso_hom, piComparison_comp_π]
            rw [hinv]
            erw [p.skyscraperSheafAdjunction_homEquiv_apply_hom, p.skyscraperPresheafHomEquiv_app_π]
          exact ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X) hcomp sp
        rw [hπ_inv]
        have happ_π : (Pi.π (fun (_ : q_X.fiber.obj W) => M)
              (cast (congrArg (fun F => F.obj W) hq.symm)
                (p.toPresheafFiber W'.unop z ((sectionPairFunctor g hX hX').obj W).obj sp))).hom
              ((appW M W).hom ψ) =
            evSkyscraperFn g hX hX' p M W
              (p.toPresheafFiber W'.unop z ((sectionPairFunctor g hX hX').obj W).obj sp) ψ := by
          have h1 := ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
            (congrArg (forget CommRingCat.{u + 1}).map
              (Pi.lift_comp_π (fun α : q_X.fiber.obj W =>
                evSkyscraperHom g hX hX' p M W (cast (congrArg (fun F => F.obj W) hq) α))
                (cast (congrArg (fun F => F.obj W) hq.symm)
                  (p.toPresheafFiber W'.unop z ((sectionPairFunctor g hX hX').obj W).obj sp)))) ψ
          simp only [cast_cast, cast_eq] at h1
          exact h1
        rw [happ_π, evSkyscraperFn_rep]
        rfl
      · intro x
        apply commRingCat_pi_ext
        intro α
        have hπ : (Pi.π (fun (_ : q_X.fiber.obj W) => M) α).hom ((appW M W).hom (invFn x)) =
            evSkyscraperFn g hX hX' p M W (cast (congrArg (fun F => F.obj W) hq) α) (invFn x) :=
          ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
            (congrArg (forget CommRingCat.{u + 1}).map
              (Pi.lift_comp_π (fun β : q_X.fiber.obj W =>
                evSkyscraperHom g hX hX' p M W (cast (congrArg (fun F => F.obj W) hq) β)) α))
            (invFn x)
        change (Pi.π (fun (_ : q_X.fiber.obj W) => M) α).hom ((appW M W).hom (invFn x)) = _
        rw [hπ]
        obtain ⟨e₀, sp, hα⟩ := Types.jointly_surjective_of_isColimit
          (colimit.isColimit ((Functor.Elements.π p.fiber).op ⋙
            ((sectionPairFunctor g hX hX').obj W).obj))
          (cast (congrArg (fun F => F.obj W) hq) α)
        have hα' : cast (congrArg (fun F => F.obj W) hq) α =
            p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W).obj sp :=
          hα.symm
        rw [hα', evSkyscraperFn_rep]
        dsimp only [invFn, forgetSkyIso]
        let f₀ : (p.sheafFiber (A := Type (u + 1))).obj ((sectionPairFunctor g hX hX').obj W) ⟶
            (forget CommRingCat.{u + 1}).obj M :=
          TypeCat.ofHom fun β =>
            (Pi.π (fun (_ : q_X.fiber.obj W) => M)
              (cast (congrArg (fun F => F.obj W) hq.symm) β)).hom x
        have hcomp : (((p.skyscraperSheafAdjunction (A := Type (u + 1))).homEquiv
              ((sectionPairFunctor g hX hX').obj W) ((forget CommRingCat.{u + 1}).obj M) f₀).hom.app
                (op e₀.unop.obj) ≫
            (PreservesProduct.iso (forget CommRingCat.{u + 1})
              (fun (_ : p.fiber.obj e₀.unop.obj) => M)).inv ≫
            (forget CommRingCat.{u + 1}).map (Pi.π (fun (_ : p.fiber.obj e₀.unop.obj) => M) e₀.unop.val)) =
            p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W).obj ≫ f₀ := by
          have hinv : (PreservesProduct.iso (forget CommRingCat.{u + 1})
              (fun (_ : p.fiber.obj e₀.unop.obj) => M)).inv ≫
              (forget CommRingCat.{u + 1}).map (Pi.π (fun (_ : p.fiber.obj e₀.unop.obj) => M) e₀.unop.val) =
              Pi.π (fun (_ : p.fiber.obj e₀.unop.obj) => (forget CommRingCat.{u + 1}).obj M) e₀.unop.val := by
            rw [Iso.inv_comp_eq, PreservesProduct.iso_hom, piComparison_comp_π]
          rw [hinv]
          erw [p.skyscraperSheafAdjunction_homEquiv_apply_hom, p.skyscraperPresheafHomEquiv_app_π]
        have hres := ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X) hcomp sp
        erw [hres]
        change (Pi.π (fun (_ : q_X.fiber.obj W) => M)
          (cast (congrArg (fun F => F.obj W) hq.symm)
            (p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W).obj sp))).hom x = _
        rw [← hα', cast_cast, cast_eq]
        rfl
    exact @isIso_of_reflects_iso _ _ _ _ _ _ (appW M W) (forget CommRingCat.{u + 1}) h_iso _
  refine NatIso.ofComponents (fun M => ?_) (fun {M N} u => ?_)
  · refine (fullyFaithfulSheafToPresheaf (etaleTopology X.toSchPseudofunctor)
      CommRingCat.{u + 1}).preimageIso (NatIso.ofComponents
      (fun W => asIso (appW M W.unop)) (fun {W₁ W₂} h => ?_))
    apply Pi.hom_ext
    intro α
    dsimp [appW]
    rw [Category.assoc, Pi.lift_comp_π, Category.assoc]
    have hq_π : (q_X.skyscraperPresheaf M).map h ≫ Pi.π (fun _ => M) α =
        Pi.π (fun _ => M) (q_X.fiber.map h.unop α) := Pi.lift_comp_π _ _
    erw [hq_π]
    rw [Pi.lift_comp_π]
    ext ψ
    change evSkyscraperFn g hX hX' p M W₂.unop (cast (congrArg (fun F => F.obj W₂.unop) hq) α)
        (((Sheaf.ringedDirectImage gm).obj (p.skyscraperSheaf M)).obj.map h ψ) =
      evSkyscraperFn g hX hX' p M W₁.unop
        (cast (congrArg (fun F => F.obj W₁.unop) hq) (q_X.fiber.map h.unop α)) ψ
    obtain ⟨e₀, sp, hα⟩ := Types.jointly_surjective_of_isColimit
      (colimit.isColimit ((Functor.Elements.π p.fiber).op ⋙
        ((sectionPairFunctor g hX hX').obj W₂.unop).obj))
      (cast (congrArg (fun F => F.obj W₂.unop) hq) α)
    have hα' : cast (congrArg (fun F => F.obj W₂.unop) hq) α =
        p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W₂.unop).obj sp :=
      hα.symm
    have hq_map : cast (congrArg (fun F => F.obj W₁.unop) hq) (q_X.fiber.map h.unop α) =
        ((p.sheafFiber (A := Type (u + 1))).map ((sectionPairFunctor g hX hX').map h.unop))
          (cast (congrArg (fun F => F.obj W₂.unop) hq) α) := by
      have hgen : ∀ {F₁ F₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor ⥤ Type (u + 1)}
          (heq : F₁ = F₂) (β : F₁.obj W₂.unop),
          cast (congrArg (fun F => F.obj W₁.unop) heq) (F₁.map h.unop β) =
            F₂.map h.unop (cast (congrArg (fun F => F.obj W₂.unop) heq) β) := by
        rintro F₁ _ rfl β; rfl
      exact hgen hq α
    rw [hq_map, hα']
    have hnat : ((p.sheafFiber (A := Type (u + 1))).map ((sectionPairFunctor g hX hX').map h.unop))
        (p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W₂.unop).obj sp) =
        p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W₁.unop).obj
          (((sectionPairFunctor g hX hX').map h.unop).hom.app (op e₀.unop.obj) sp) :=
      ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
        (p.toPresheafFiber_naturality ((sectionPairFunctor g hX hX').map h.unop).hom
          e₀.unop.obj e₀.unop.val) sp
    rw [hnat, evSkyscraperFn_rep, evSkyscraperFn_rep]
    rfl
  · apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply Pi.hom_ext
    intro α
    change ((Sheaf.ringedDirectImage gm).map (p.skyscraperSheafFunctor.map u)).hom.app W ≫
        appW N W.unop ≫ Pi.π (fun _ => N) α =
      (appW M W.unop ≫ (q_X.skyscraperSheafFunctor.map u).hom.app W) ≫ Pi.π (fun _ => N) α
    dsimp only [appW]
    rw [Pi.lift_comp_π, Category.assoc]
    have hq_u : (q_X.skyscraperSheafFunctor.map u).hom.app W ≫ Pi.π (fun _ => N) α =
        Pi.π (fun _ => M) α ≫ u := Pi.map_π (fun _ => u) α
    rw [hq_u, Pi.lift_comp_π_assoc]
    ext ψ
    obtain ⟨e₀, sp, hα⟩ := Types.jointly_surjective_of_isColimit
      (colimit.isColimit ((Functor.Elements.π p.fiber).op ⋙
        ((sectionPairFunctor g hX hX').obj W.unop).obj))
      (cast (congrArg (fun F => F.obj W.unop) hq) α)
    have hα' : cast (congrArg (fun F => F.obj W.unop) hq) α =
        p.toPresheafFiber e₀.unop.obj e₀.unop.val ((sectionPairFunctor g hX hX').obj W.unop).obj sp :=
      hα.symm
    change evSkyscraperFn g hX hX' p N W.unop (cast (congrArg (fun F => F.obj W.unop) hq) α)
        (((Sheaf.ringedDirectImage gm).map (p.skyscraperSheafFunctor.map u)).hom.app W ψ) =
      u.hom (evSkyscraperFn g hX hX' p M W.unop (cast (congrArg (fun F => F.obj W.unop) hq) α) ψ)
    rw [hα', evSkyscraperFn_rep, evSkyscraperFn_rep]
    exact ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
      (congrArg (forget CommRingCat.{u + 1}).map
        (Pi.map_π (fun (_ : p.fiber.obj e₀.unop.obj) => u) e₀.unop.val))
      ((ψ : (sectionPairFunctor g hX hX').obj W.unop ⟶
        (sheafCompose K (forget CommRingCat.{u + 1})).obj (p.skyscraperSheaf M)).hom.app
          (op e₀.unop.obj) sp)

private lemma ringedDirectImageSkyscraperIso_hom_app_π {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (q_X : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor))
    (hq : q_X.fiber = sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1)))
    (M : CommRingCat.{u + 1}) (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (α : q_X.fiber.obj W) :
    ((ringedDirectImageSkyscraperIso g hX hX' p q_X hq).hom.app M).hom.app (op W) ≫
        Pi.π (fun (_ : q_X.fiber.obj W) => M) α =
      evSkyscraperHom g hX hX' p M W (cast (congrArg (fun F => F.obj W) hq) α) := by
  dsimp only [ringedDirectImageSkyscraperIso]
  exact Pi.lift_comp_π (fun β : q_X.fiber.obj W =>
    evSkyscraperHom g hX hX' p M W (cast (congrArg (fun F => F.obj W) hq) β)) α

private lemma adj_comp_homEquiv {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F₁ : C ⥤ D} {G₁ : D ⥤ C} {F₂ : D ⥤ E} {G₂ : E ⥤ D}
    (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (X : C) (Z : E) (f : F₂.obj (F₁.obj X) ⟶ Z) :
    (adj₁.comp adj₂).homEquiv X Z f = adj₁.homEquiv X (G₂.obj Z) (adj₂.homEquiv (F₁.obj X) Z f) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simp [Adjunction.comp]

/-- At a geometric point, for a representable flat map of Deligne-Mumford stacks,
the type-valued sheaf fiber at a point identified with the geometric point is
naturally isomorphic to the geometric-point etale fiber of the composite point. -/
theorem sectionPairFunctor_sheafFiber_of_flat {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hg : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g)
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point) :
    Nonempty (sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1)) ≅
      geometricPointEtaleFiber (x.point.vcomp g)) := by
  obtain ⟨U, a, ha, V, b, hb, f, _hflat_f, s, t, htf, ⟨ebt⟩, ⟨η_f⟩⟩ :=
    flatEtaleCharts_with_sectionPair g hX hg x
  exact ⟨evalNatIso g hX hX' p x e a ha b hb f η_f s t htf ebt ≪≫
    eqToIso ((explicitGeomFiber'_eq_functor (x.point.vcomp g)).trans
      (geometricPointEtaleFiber_eq_functor (x.point.vcomp g)).symm)⟩

/-- At a geometric point, a representable flat map of Deligne–Mumford stacks induces
a flat map on the étale stalk rings. -/
@[blueprint "stack_etale_structure_map_flat_at_geometric_point"]
theorem structureMap_stalk_flat {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hg : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g)
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point) :
    RingHom.Flat (((p.sheafFiber (A := CommRingCat.{u + 1})).map
      (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom) := by
  obtain ⟨U, a, ha, V, b, hb, f, hflat_f, s, t, htf, ⟨ebt⟩, ⟨η_f⟩⟩ :=
    flatEtaleCharts_with_sectionPair g hX hg x
  haveI : AlgebraicGeometry.Flat f := hflat_f
  haveI : IsCofiltered (FlatChartPair f s t) := flatChartPair_isCofiltered htf
  haveI : IsFiltered (FlatChartPair f s t)ᵒᵖ := inferInstance
  let FU := chartToEtaleSite a ha
  let FV := chartToEtaleSite b hb
  let Φ_V := phiV p x e b hb f s t ebt
  let Φ_U := phiU g hX hX' p x e a ha b hb f η_f s t ebt
  let q_X := pushforwardPoint g hX hX' p x e a ha b hb f η_f s t htf ebt
  haveI : Φ_V.Initial := phiV_initial p x e b hb f s t htf ebt
  haveI : Φ_U.Initial := phiU_initial g hX hX' p x e a ha b hb f η_f s t htf ebt
  haveI : Φ_V.op.Final := inferInstance
  haveI : Φ_U.op.Final := inferInstance
  let gm := inducedEtaleGeometricMorphism g hX hX'
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology X'.toSchPseudofunctor
  let O_X := structureSheafCommRing X.toSchPseudofunctor
  let O_X' := structureSheafCommRing X'.toSchPseudofunctor
  let P_X := structurePresheaf X.toSchPseudofunctor
  let P_X' := structurePresheaf X'.toSchPseudofunctor
  -- Filtered diagrams of rings over `(FlatChartPair f s t)ᵒᵖ`.
  let A : (FlatChartPair f s t)ᵒᵖ ⥤ CommRingCat.{u + 1} :=
    Φ_U.op ⋙ (Functor.Elements.π q_X.fiber).op ⋙ P_X
  let B : (FlatChartPair f s t)ᵒᵖ ⥤ CommRingCat.{u + 1} :=
    Φ_V.op ⋙ (Functor.Elements.π p.fiber).op ⋙ P_X'
  let ψ : A ⟶ B :=
    { app := fun d => CommRingCat.ofHom (globalFunctionsMap (yoneda.map d.unop.f'))
      naturality := fun {d₁ d₂} m => by
        ext r
        change globalFunctionsMap (yoneda.map d₂.unop.f')
            (globalFunctionsMap (yoneda.map m.unop.α.left) r) =
          globalFunctionsMap (yoneda.map m.unop.β.left)
            (globalFunctionsMap (yoneda.map d₁.unop.f') r)
        have hcomp : ∀ {S₁ S₂ S₃ : Scheme.{u}} (u : S₁ ⟶ S₂) (v : S₂ ⟶ S₃) (x : globalFunctions (yoneda.obj S₃)),
            globalFunctionsMap (yoneda.map u) (globalFunctionsMap (yoneda.map v) x) =
              globalFunctionsMap (yoneda.map (u ≫ v)) x := by
          intro S₁ S₂ S₃ u v x
          rw [globalFunctionsMap_comp_apply, ← yoneda.map_comp]
        rw [hcomp, hcomp, m.unop.hsq] }
  have hψ_flat : ∀ d : (FlatChartPair f s t)ᵒᵖ, RingHom.Flat (ψ.app d).hom := by
    intro d
    haveI : IsAffine d.unop.U'.left := d.unop.hU'
    haveI : IsAffine d.unop.V'.left := d.unop.hV'
    haveI : AlgebraicGeometry.Flat d.unop.f' := flatChartPair_isFlat d.unop
    exact globalFunctionsMap_flat_of_affine_flat d.unop.f'
  have hcolim_flat : RingHom.Flat (colimMap ψ).hom :=
    HodgeAtoms.ringHomFlat_colimMap_of_isFiltered ψ hψ_flat
  -- Adjoint uniqueness: `q_X.sheafFiber ≅ ringedInverseImage gm ⋙ p.sheafFiber`.
  let adj_ring := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm
  let adj_p := p.skyscraperSheafAdjunction (A := CommRingCat.{u + 1})
  let adj_q := q_X.skyscraperSheafAdjunction (A := CommRingCat.{u + 1})
  let R_iso : p.skyscraperSheafFunctor (A := CommRingCat.{u + 1}) ⋙ Sheaf.ringedDirectImage gm ≅
      q_X.skyscraperSheafFunctor (A := CommRingCat.{u + 1}) :=
    ringedDirectImageSkyscraperIso g hX hX' p q_X rfl
  let adj1' := (adj_ring.comp adj_p).ofNatIsoRight R_iso
  let E : q_X.sheafFiber (A := CommRingCat.{u + 1}) ≅
      Sheaf.ringedInverseImage gm ⋙ p.sheafFiber (A := CommRingCat.{u + 1}) :=
    Adjunction.leftAdjointUniq adj_q adj1'
  -- Assemble the two isomorphisms `i₁ : colimit A ≅ p.sheafFiber (gm⁻¹ O_X)` and
  -- `i₂ : colimit B ≅ p.sheafFiber O_{X'}`.
  let i₁ : colimit A ≅ (p.sheafFiber (A := CommRingCat.{u + 1})).obj
      ((Sheaf.ringedInverseImage gm).obj O_X) :=
    Functor.Final.colimitIso Φ_U.op ((Functor.Elements.π q_X.fiber).op ⋙ P_X) ≪≫
      ((q_X.presheafToSheafCompSheafFiberIso CommRingCat.{u + 1}).symm.app P_X) ≪≫
      E.app O_X
  let i₂ : colimit B ≅ (p.sheafFiber (A := CommRingCat.{u + 1})).obj O_X' :=
    Functor.Final.colimitIso Φ_V.op ((Functor.Elements.π p.fiber).op ⋙ P_X') ≪≫
      ((p.presheafToSheafCompSheafFiberIso CommRingCat.{u + 1}).symm.app P_X')
  -- Verify the commuting square `colimMap ψ ≫ i₂.hom = i₁.hom ≫ p.sheafFiber.map φ.structureMap`.
  have hsq_cat : colimMap ψ ≫ i₂.hom =
      i₁.hom ≫ (p.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hX hX').structureMap := by
    let M := (p.sheafFiber (A := CommRingCat.{u + 1})).obj O_X'
    let f_stalk : (p.sheafFiber (A := CommRingCat.{u + 1})).obj
        ((Sheaf.ringedInverseImage gm).obj O_X) ⟶ M :=
      (p.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hX hX').structureMap
    -- Compute the `adj_q`-transpose of `E.hom.app O_X ≫ f_stalk`.
    have htrans : adj_q.homEquiv O_X M (E.hom.app O_X ≫ f_stalk) =
        structureSheafRingMap g hX hX' ≫
          (Sheaf.ringedDirectImage gm).map (adj_p.unit.app O_X') ≫ R_iso.hom.app M := by
      rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, ← Category.assoc,
        Adjunction.unit_leftAdjointUniq_hom_app adj_q adj1' O_X, ← Adjunction.homEquiv_unit,
        Adjunction.homEquiv_ofNatIsoRight_apply, adj_comp_homEquiv]
      have h1 : adj_p.homEquiv ((Sheaf.ringedInverseImage gm).obj O_X) M f_stalk =
          (inducedEtaleRingedToposMorphism g hX hX').structureMap ≫ adj_p.unit.app O_X' := by
        rw [Adjunction.homEquiv_unit, ← adj_p.unit_naturality]
        rfl
      rw [h1, Adjunction.homEquiv_naturality_right]
      have h2 : adj_ring.homEquiv O_X O_X'
          (inducedEtaleRingedToposMorphism g hX hX').structureMap =
          structureSheafRingMap g hX hX' :=
        Equiv.apply_symm_apply (adj_ring.homEquiv O_X O_X') (structureSheafRingMap g hX hX')
      rw [h2, Category.assoc]
    apply colimit.hom_ext
    intro d
    dsimp only [i₁, i₂, Iso.trans_hom]
    rw [ι_colimMap_assoc, Functor.Final.ι_colimitIso_hom_assoc, Category.assoc,
      Functor.Final.ι_colimitIso_hom_assoc]
    have hL : (CategoryTheory.toSheafify J P_X).app (op (FU.obj d.unop.U')) ≫
        (adj_q.homEquiv O_X M (E.hom.app O_X ≫ f_stalk)).hom.app (op (FU.obj d.unop.U')) ≫
        Pi.π (fun (_ : q_X.fiber.obj (FU.obj d.unop.U')) => M) (Φ_U.obj d.unop).val =
        colimit.ι ((Functor.Elements.π q_X.fiber).op ⋙ P_X) (Φ_U.op.obj d) ≫
          ((q_X.presheafToSheafCompSheafFiberIso CommRingCat.{u + 1}).symm.app P_X).hom ≫
          (E.app O_X).hom ≫ f_stalk := by
      dsimp only [adj_q]
      erw [q_X.skyscraperSheafAdjunction_homEquiv_apply_hom, q_X.skyscraperPresheafHomEquiv_app_π,
        ← Category.assoc, ← q_X.toPresheafFiber_naturality, Category.assoc]
    have hR0 : ψ.app d ≫ colimit.ι ((Functor.Elements.π p.fiber).op ⋙ P_X') (Φ_V.op.obj d) ≫
        ((p.presheafToSheafCompSheafFiberIso CommRingCat.{u + 1}).symm.app P_X').hom =
        ψ.app d ≫ p.toPresheafFiber (FV.obj d.unop.V') (Φ_V.obj d.unop).val P_X' ≫
          (p.presheafFiber (A := CommRingCat.{u + 1})).map (CategoryTheory.toSheafify K P_X') := rfl
    change ψ.app d ≫ colimit.ι ((Functor.Elements.π p.fiber).op ⋙ P_X') (Φ_V.op.obj d) ≫
        ((p.presheafToSheafCompSheafFiberIso CommRingCat.{u + 1}).symm.app P_X').hom =
      colimit.ι ((Functor.Elements.π q_X.fiber).op ⋙ P_X) (Φ_U.op.obj d) ≫
        (((q_X.presheafToSheafCompSheafFiberIso CommRingCat.{u + 1}).symm.app P_X).hom ≫
          (E.app O_X).hom) ≫ f_stalk
    simp only [Category.assoc]
    rw [hR0, ← hL, htrans]
    -- Now compute the RHS elementwise!
    ext r
    have hβ : ((CategoryTheory.toSheafify J P_X).app (op (FU.obj d.unop.U')) ≫
        (structureSheafRingMap g hX hX').hom.app (op (FU.obj d.unop.U'))).hom r =
        sectionwiseValue g hX hX' (FU.obj d.unop.U') r := by
      have hsh : CategoryTheory.toSheafify J P_X ≫ (structureSheafRingMap g hX hX').hom =
          ((sheafificationAdjunction J CommRingCat.{u + 1}).homEquiv P_X _
            (structureSheafRingMap g hX hX')) := rfl
      have hcancel := Equiv.apply_symm_apply
        ((sheafificationAdjunction J CommRingCat.{u + 1}).homEquiv P_X
          ((Sheaf.ringedDirectImage gm).obj O_X'))
        ({ app := fun W => @CommRingCat.ofHom (P_X.obj W) (((Sheaf.ringedDirectImage gm).obj O_X').obj.obj W)
             (P_X.obj W).commRing (((Sheaf.ringedDirectImage gm).obj O_X').obj.obj W).commRing
             { toFun := sectionwiseValue g hX hX' W.unop
               map_one' := (sectionwiseRingLaws g hX hX').1 W.unop |>.2.1
               map_mul' := (sectionwiseRingLaws g hX hX').1 W.unop |>.2.2.2
               map_zero' := (sectionwiseRingLaws g hX hX').1 W.unop |>.1
               map_add' := (sectionwiseRingLaws g hX hX').1 W.unop |>.2.2.1 }
           naturality := fun {W₁ W₂} h => by
             ext s₀
             exact ((sectionwiseRingLaws g hX hX').2 W₁.unop W₂.unop h.unop s₀).symm } :
          P_X ⟶ ((Sheaf.ringedDirectImage gm).obj O_X').obj)
      have happ := congrArg (fun m : P_X ⟶ ((Sheaf.ringedDirectImage gm).obj O_X').obj =>
        (m.app (op (FU.obj d.unop.U'))).hom r) (hsh.trans hcancel)
      exact happ
    have hR1 : (((CategoryTheory.toSheafify J P_X).app (op (FU.obj d.unop.U')) ≫
        (structureSheafRingMap g hX hX' ≫
          (Sheaf.ringedDirectImage gm).map (adj_p.unit.app O_X') ≫ R_iso.hom.app M).hom.app
            (op (FU.obj d.unop.U')) ≫
        Pi.π (fun (_ : q_X.fiber.obj (FU.obj d.unop.U')) => M) (Φ_U.obj d.unop).val)).hom r =
        evSkyscraperFn g hX hX' p M (FU.obj d.unop.U') (Φ_U.obj d.unop).val
          (((Sheaf.ringedDirectImage gm).map (adj_p.unit.app O_X')).hom.app (op (FU.obj d.unop.U'))
            (sectionwiseValue g hX hX' (FU.obj d.unop.U') r)) := by
      have hπ_R : (R_iso.hom.app M).hom.app (op (FU.obj d.unop.U')) ≫
          Pi.π (fun (_ : q_X.fiber.obj (FU.obj d.unop.U')) => M) (Φ_U.obj d.unop).val =
          evSkyscraperHom g hX hX' p M (FU.obj d.unop.U') (Φ_U.obj d.unop).val :=
        ringedDirectImageSkyscraperIso_hom_app_π g hX hX' p q_X rfl M (FU.obj d.unop.U')
          (Φ_U.obj d.unop).val
      change ((CategoryTheory.toSheafify J P_X).app (op (FU.obj d.unop.U')) ≫
          (structureSheafRingMap g hX hX').hom.app (op (FU.obj d.unop.U')) ≫
          ((Sheaf.ringedDirectImage gm).map (adj_p.unit.app O_X')).hom.app (op (FU.obj d.unop.U')) ≫
          (R_iso.hom.app M).hom.app (op (FU.obj d.unop.U')) ≫
          Pi.π (fun (_ : q_X.fiber.obj (FU.obj d.unop.U')) => M) (Φ_U.obj d.unop).val).hom r = _
      rw [hπ_R]
      change (evSkyscraperHom g hX hX' p M (FU.obj d.unop.U') (Φ_U.obj d.unop).val).hom
        ((((Sheaf.ringedDirectImage gm).map (adj_p.unit.app O_X')).hom.app (op (FU.obj d.unop.U'))).hom
          (((CategoryTheory.toSheafify J P_X).app (op (FU.obj d.unop.U')) ≫
            (structureSheafRingMap g hX hX').hom.app (op (FU.obj d.unop.U'))).hom r)) = _
      rw [hβ]
      rfl
    erw [hR1]
    change (p.toPresheafFiber (FV.obj d.unop.V') (Φ_V.obj d.unop).val P_X' ≫
        (p.presheafFiber (A := CommRingCat.{u + 1})).map (CategoryTheory.toSheafify K P_X')).hom
          (globalFunctionsMap (yoneda.map d.unop.f') r) =
      evSkyscraperFn g hX hX' p M (FU.obj d.unop.U')
        (p.toPresheafFiber (FV.obj d.unop.V') (Φ_V.obj d.unop).val
          ((sectionPairFunctor g hX hX').obj (FU.obj d.unop.U')).obj
          (sectionPairOfFlatChartPair g hX hX' ha hb η_f d.unop))
        (((Sheaf.ringedDirectImage gm).map (adj_p.unit.app O_X')).hom.app (op (FU.obj d.unop.U'))
          (sectionwiseValue g hX hX' (FU.obj d.unop.U') r))
    rw [evSkyscraperFn_rep]
    have hunit_π : (adj_p.unit.app O_X').hom.app (op (FV.obj d.unop.V')) ≫
        Pi.π (fun (_ : p.fiber.obj (FV.obj d.unop.V')) => M) (Φ_V.obj d.unop).val =
        p.toPresheafFiber (FV.obj d.unop.V') (Φ_V.obj d.unop).val O_X'.obj := by
      have hu : adj_p.unit.app O_X' = adj_p.homEquiv O_X' M (𝟙 M) := by
        rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
        erw [Category.comp_id]
      rw [hu]
      dsimp only [adj_p]
      erw [p.skyscraperSheafAdjunction_homEquiv_apply_hom, p.skyscraperPresheafHomEquiv_app_π]
      erw [Category.comp_id]
      rfl
    have hnat_p : (CategoryTheory.toSheafify K P_X').app (op (FV.obj d.unop.V')) ≫
        p.toPresheafFiber (FV.obj d.unop.V') (Φ_V.obj d.unop).val O_X'.obj =
        p.toPresheafFiber (FV.obj d.unop.V') (Φ_V.obj d.unop).val P_X' ≫
          (p.presheafFiber (A := CommRingCat.{u + 1})).map (CategoryTheory.toSheafify K P_X') :=
      (p.toPresheafFiber_naturality (CategoryTheory.toSheafify K P_X')
        (FV.obj d.unop.V') (Φ_V.obj d.unop).val).symm
    have heq_hom : (CategoryTheory.toSheafify K P_X').app (op (FV.obj d.unop.V')) ≫
        (adj_p.unit.app O_X').hom.app (op (FV.obj d.unop.V')) ≫
        Pi.π (fun (_ : p.fiber.obj (FV.obj d.unop.V')) => M) (Φ_V.obj d.unop).val =
        p.toPresheafFiber (FV.obj d.unop.V') (Φ_V.obj d.unop).val P_X' ≫
          (p.presheafFiber (A := CommRingCat.{u + 1})).map (CategoryTheory.toSheafify K P_X') := by
      rw [hunit_π, hnat_p]
    exact (ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
      (congrArg (forget CommRingCat.{u + 1}).map heq_hom)
      (globalFunctionsMap (yoneda.map d.unop.f') r)).symm
  -- Transport flatness across the isomorphisms `i₁, i₂`.
  have hsq_inv : i₁.inv ≫ colimMap ψ =
      (p.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hX hX').structureMap ≫ i₂.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hsq_cat]
  have hsq_ring :
      (colimMap ψ).hom.comp i₁.symm.commRingCatIsoToRingEquiv.toRingHom =
      i₂.symm.commRingCatIsoToRingEquiv.toRingHom.comp
        ((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom := by
    ext r
    exact ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
      (congrArg (forget CommRingCat.{u + 1}).map hsq_inv) r
  exact ringHomFlat_of_iso_commSquare
    ((p.sheafFiber (A := CommRingCat.{u + 1})).map
      (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom
    (colimMap ψ).hom
    i₁.symm.commRingCatIsoToRingEquiv
    i₂.symm.commRingCatIsoToRingEquiv
    hsq_ring hcolim_flat

/-- First half of the ring computation law for the sheaf-fiber identification at a point
`q` whose fiber is the section-pair composite: applying the stalk of the structure map after
the identification sends a sheafified germ of a regular function at a section-pair germ to
the corresponding skyscraper evaluation of the sectionwise pullback. -/
private lemma transportedPoint_ringGerm_upToEv {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (q : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor))
    (hq : q.fiber = sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1))) :
    ∃ E : q.sheafFiber (A := CommRingCat.{u + 1}) ≅
        Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism g hX hX').geometric ⋙
          p.sheafFiber (A := CommRingCat.{u + 1}),
      ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W'))
        (r : (structurePresheaf X.toSchPseudofunctor).obj (op W)),
        (((p.sheafFiber (A := CommRingCat.{u + 1})).map
            (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom)
          ((E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom
            (q.toPresheafFiber W
              (cast (congrArg (fun F => F.obj W) hq.symm)
                (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))
              (structureSheafCommRing X.toSchPseudofunctor).obj
              (((CategoryTheory.toSheafify (etaleTopology X.toSchPseudofunctor)
                (structurePresheaf X.toSchPseudofunctor)).app (op W)).hom r))) =
          evSkyscraperFn g hX hX' p
            ((p.sheafFiber (A := CommRingCat.{u + 1})).obj
              (structureSheafCommRing X'.toSchPseudofunctor)) W
            (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)
            (((Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hX hX')).map
                ((p.skyscraperSheafAdjunction (A := CommRingCat.{u + 1})).unit.app
                  (structureSheafCommRing X'.toSchPseudofunctor))).hom.app (op W)
              (sectionwiseValue g hX hX' W r)) := by
  let gm := inducedEtaleGeometricMorphism g hX hX'
  let adj_ring := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm
  let adj_p := p.skyscraperSheafAdjunction (A := CommRingCat.{u + 1})
  let adj_q := q.skyscraperSheafAdjunction (A := CommRingCat.{u + 1})
  let R_iso : p.skyscraperSheafFunctor (A := CommRingCat.{u + 1}) ⋙
        Sheaf.ringedDirectImage gm ≅
      q.skyscraperSheafFunctor (A := CommRingCat.{u + 1}) :=
    ringedDirectImageSkyscraperIso g hX hX' p q hq
  let adj1' := (adj_ring.comp adj_p).ofNatIsoRight R_iso
  let E : q.sheafFiber (A := CommRingCat.{u + 1}) ≅
      Sheaf.ringedInverseImage gm ⋙ p.sheafFiber (A := CommRingCat.{u + 1}) :=
    Adjunction.leftAdjointUniq adj_q adj1'
  refine ⟨E, ?_⟩
  intro W W' z sp r
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology X'.toSchPseudofunctor
  let O_X := structureSheafCommRing X.toSchPseudofunctor
  let O_X' := structureSheafCommRing X'.toSchPseudofunctor
  let P_X := structurePresheaf X.toSchPseudofunctor
  let P_X' := structurePresheaf X'.toSchPseudofunctor
  let M := (p.sheafFiber (A := CommRingCat.{u + 1})).obj O_X'
  let f_stalk : (p.sheafFiber (A := CommRingCat.{u + 1})).obj
      ((Sheaf.ringedInverseImage gm).obj O_X) ⟶ M :=
    (p.sheafFiber (A := CommRingCat.{u + 1})).map
      (inducedEtaleRingedToposMorphism g hX hX').structureMap
  have htrans : adj_q.homEquiv O_X M (E.hom.app O_X ≫ f_stalk) =
      structureSheafRingMap g hX hX' ≫
        (Sheaf.ringedDirectImage gm).map (adj_p.unit.app O_X') ≫ R_iso.hom.app M := by
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, ← Category.assoc,
      Adjunction.unit_leftAdjointUniq_hom_app adj_q adj1' O_X, ← Adjunction.homEquiv_unit,
      Adjunction.homEquiv_ofNatIsoRight_apply, adj_comp_homEquiv]
    have h1 : adj_p.homEquiv ((Sheaf.ringedInverseImage gm).obj O_X) M f_stalk =
        (inducedEtaleRingedToposMorphism g hX hX').structureMap ≫ adj_p.unit.app O_X' := by
      rw [Adjunction.homEquiv_unit, ← adj_p.unit_naturality]
      rfl
    rw [h1, Adjunction.homEquiv_naturality_right]
    have h2 : adj_ring.homEquiv O_X O_X'
        (inducedEtaleRingedToposMorphism g hX hX').structureMap =
        structureSheafRingMap g hX hX' :=
      Equiv.apply_symm_apply (adj_ring.homEquiv O_X O_X') (structureSheafRingMap g hX hX')
    rw [h2, Category.assoc]
  have hLgen : (CategoryTheory.toSheafify J P_X).app (op W) ≫
      (adj_q.homEquiv O_X M (E.hom.app O_X ≫ f_stalk)).hom.app (op W) ≫
      Pi.π (fun (_ : q.fiber.obj W) => M)
        (cast (congrArg (fun F => F.obj W) hq.symm)
          (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)) =
    q.toPresheafFiber W
      (cast (congrArg (fun F => F.obj W) hq.symm)
        (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)) P_X ≫
      (q.presheafFiber (A := CommRingCat.{u + 1})).map (CategoryTheory.toSheafify J P_X) ≫
      (E.hom.app O_X ≫ f_stalk) := by
    dsimp only [adj_q]
    erw [q.skyscraperSheafAdjunction_homEquiv_apply_hom, q.skyscraperPresheafHomEquiv_app_π,
      ← Category.assoc, ← q.toPresheafFiber_naturality, Category.assoc]
  have hnat_q : (CategoryTheory.toSheafify J P_X).app (op W) ≫
      q.toPresheafFiber W
        (cast (congrArg (fun F => F.obj W) hq.symm)
          (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)) O_X.obj =
    q.toPresheafFiber W
      (cast (congrArg (fun F => F.obj W) hq.symm)
        (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)) P_X ≫
      (q.presheafFiber (A := CommRingCat.{u + 1})).map (CategoryTheory.toSheafify J P_X) :=
    (q.toPresheafFiber_naturality (CategoryTheory.toSheafify J P_X) W
      (cast (congrArg (fun F => F.obj W) hq.symm)
        (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))).symm
  have hgerm : (((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom)
        ((E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom
          (q.toPresheafFiber W
            (cast (congrArg (fun F => F.obj W) hq.symm)
              (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))
            (structureSheafCommRing X.toSchPseudofunctor).obj
            (((CategoryTheory.toSheafify (etaleTopology X.toSchPseudofunctor)
              (structurePresheaf X.toSchPseudofunctor)).app (op W)).hom r)))
      = ((CategoryTheory.toSheafify J P_X).app (op W) ≫
          (adj_q.homEquiv O_X M (E.hom.app O_X ≫ f_stalk)).hom.app (op W) ≫
          Pi.π (fun (_ : q.fiber.obj W) => M)
            (cast (congrArg (fun F => F.obj W) hq.symm)
              (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))).hom r := by
    have hh := ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
      (congrArg (forget CommRingCat.{u + 1}).map hLgen) r
    have hg := ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
      (congrArg (forget CommRingCat.{u + 1}).map hnat_q) r
    exact (congrArg (fun y => (E.hom.app O_X ≫ f_stalk).hom y) hg).trans hh.symm
  have hβgen : ((CategoryTheory.toSheafify J P_X).app (op W) ≫
      (structureSheafRingMap g hX hX').hom.app (op W)).hom r =
      sectionwiseValue g hX hX' W r := by
    have hsh : CategoryTheory.toSheafify J P_X ≫ (structureSheafRingMap g hX hX').hom =
        ((sheafificationAdjunction J CommRingCat.{u + 1}).homEquiv P_X _
          (structureSheafRingMap g hX hX')) := rfl
    have hcancel := Equiv.apply_symm_apply
      ((sheafificationAdjunction J CommRingCat.{u + 1}).homEquiv P_X
        ((Sheaf.ringedDirectImage gm).obj O_X'))
      ({ app := fun W => @CommRingCat.ofHom (P_X.obj W) (((Sheaf.ringedDirectImage gm).obj O_X').obj.obj W)
           (P_X.obj W).commRing (((Sheaf.ringedDirectImage gm).obj O_X').obj.obj W).commRing
           { toFun := sectionwiseValue g hX hX' W.unop
             map_one' := (sectionwiseRingLaws g hX hX').1 W.unop |>.2.1
             map_mul' := (sectionwiseRingLaws g hX hX').1 W.unop |>.2.2.2
             map_zero' := (sectionwiseRingLaws g hX hX').1 W.unop |>.1
             map_add' := (sectionwiseRingLaws g hX hX').1 W.unop |>.2.2.1 }
         naturality := fun {W₁ W₂} h => by
           ext s₀
           exact ((sectionwiseRingLaws g hX hX').2 W₁.unop W₂.unop h.unop s₀).symm } :
        P_X ⟶ ((Sheaf.ringedDirectImage gm).obj O_X').obj)
    have happ := congrArg (fun m : P_X ⟶ ((Sheaf.ringedDirectImage gm).obj O_X').obj =>
      (m.app (op W)).hom r) (hsh.trans hcancel)
    exact happ
  have hcastα : cast (congrArg (fun F => F.obj W) hq)
        (cast (congrArg (fun F => F.obj W) hq.symm)
          (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))
      = p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp := by
    simp only [cast_cast, cast_eq]
  have hcalc : ((CategoryTheory.toSheafify J P_X).app (op W) ≫
      (adj_q.homEquiv O_X M (E.hom.app O_X ≫ f_stalk)).hom.app (op W) ≫
      Pi.π (fun (_ : q.fiber.obj W) => M)
        (cast (congrArg (fun F => F.obj W) hq.symm)
          (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))).hom r =
    evSkyscraperFn g hX hX' p M W
      (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)
      (((Sheaf.ringedDirectImage gm).map (adj_p.unit.app O_X')).hom.app (op W)
        (sectionwiseValue g hX hX' W r)) := by
    have hπ_R : (R_iso.hom.app M).hom.app (op W) ≫
        Pi.π (fun (_ : q.fiber.obj W) => M)
          (cast (congrArg (fun F => F.obj W) hq.symm)
            (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)) =
        evSkyscraperHom g hX hX' p M W
          (cast (congrArg (fun F => F.obj W) hq)
            (cast (congrArg (fun F => F.obj W) hq.symm)
              (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))) :=
      ringedDirectImageSkyscraperIso_hom_app_π g hX hX' p q hq M W
        (cast (congrArg (fun F => F.obj W) hq.symm)
          (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))
    rw [htrans]
    change ((CategoryTheory.toSheafify J P_X).app (op W) ≫
        (structureSheafRingMap g hX hX').hom.app (op W) ≫
        ((Sheaf.ringedDirectImage gm).map (adj_p.unit.app O_X')).hom.app (op W) ≫
        (R_iso.hom.app M).hom.app (op W) ≫
        Pi.π (fun (_ : q.fiber.obj W) => M)
          (cast (congrArg (fun F => F.obj W) hq.symm)
            (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))).hom r = _
    rw [hπ_R]
    change (evSkyscraperHom g hX hX' p M W
        (cast (congrArg (fun F => F.obj W) hq)
          (cast (congrArg (fun F => F.obj W) hq.symm)
            (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)))).hom
      ((((Sheaf.ringedDirectImage gm).map (adj_p.unit.app O_X')).hom.app (op W)).hom
        (((CategoryTheory.toSheafify J P_X).app (op W) ≫
          (structureSheafRingMap g hX hX').hom.app (op W)).hom r)) = _
    rw [hβgen, hcastα]
    rfl
  exact hgerm.trans hcalc

/-- Final step of the ring computation law: the skyscraper evaluation at a section-pair
germ is the germ of the sectionwise pullback, by the unit computation at the point `p`. -/
private lemma transportedPoint_ringGerm_finalStep {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (z : p.fiber.obj W')
    (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W'))
    (r : (structurePresheaf X.toSchPseudofunctor).obj (op W)) :
          evSkyscraperFn g hX hX' p
            ((p.sheafFiber (A := CommRingCat.{u + 1})).obj
              (structureSheafCommRing X'.toSchPseudofunctor)) W
            (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)
            (((Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hX hX')).map
                ((p.skyscraperSheafAdjunction (A := CommRingCat.{u + 1})).unit.app
                  (structureSheafCommRing X'.toSchPseudofunctor))).hom.app (op W)
              (sectionwiseValue g hX hX' W r)) =
          (p.toPresheafFiber W' z (structureSheafCommRing X'.toSchPseudofunctor).obj).hom
            ((sectionwiseValue g hX hX' W r).hom.app (op W') sp) := by
  let K := etaleTopology X'.toSchPseudofunctor
  let O_X' := structureSheafCommRing X'.toSchPseudofunctor
  let P_X' := structurePresheaf X'.toSchPseudofunctor
  let M := (p.sheafFiber (A := CommRingCat.{u + 1})).obj O_X'
  let adj_p := p.skyscraperSheafAdjunction (A := CommRingCat.{u + 1})
  rw [evSkyscraperFn_rep]
  have hunit_π : (adj_p.unit.app O_X').hom.app (op W') ≫
      Pi.π (fun (_ : p.fiber.obj W') => M) z =
      p.toPresheafFiber W' z O_X'.obj := by
    have hu : adj_p.unit.app O_X' = adj_p.homEquiv O_X' M (𝟙 M) := by
      rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
      erw [Category.comp_id]
    rw [hu]
    dsimp only [adj_p]
    erw [p.skyscraperSheafAdjunction_homEquiv_apply_hom, p.skyscraperPresheafHomEquiv_app_π]
    erw [Category.comp_id]
    rfl
  have hnat_p : (CategoryTheory.toSheafify K P_X').app (op W') ≫
      p.toPresheafFiber W' z O_X'.obj =
      p.toPresheafFiber W' z P_X' ≫
        (p.presheafFiber (A := CommRingCat.{u + 1})).map (CategoryTheory.toSheafify K P_X') :=
    (p.toPresheafFiber_naturality (CategoryTheory.toSheafify K P_X') W' z).symm
  have heq_hom : (CategoryTheory.toSheafify K P_X').app (op W') ≫
      (adj_p.unit.app O_X').hom.app (op W') ≫
      Pi.π (fun (_ : p.fiber.obj W') => M) z =
      p.toPresheafFiber W' z P_X' ≫
        (p.presheafFiber (A := CommRingCat.{u + 1})).map (CategoryTheory.toSheafify K P_X') := by
    rw [hunit_π, hnat_p]
  exact (ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
      (congrArg (forget CommRingCat.{u + 1}).map heq_hom)
      (globalFunctionsMap sp.1.hom r)).trans
    (ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
      (congrArg (forget CommRingCat.{u + 1}).map hnat_p)
      (globalFunctionsMap sp.1.hom r)).symm

/-- Ring computation law for the sheaf-fiber identification at a point `q` whose fiber is
the section-pair composite: applying the stalk of the structure map after the identification
sends a sheafified germ of a regular function at a section-pair germ to the germ of its
sectionwise pullback along the section pair. -/
private lemma transportedPoint_ringGerm {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (q : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor))
    (hq : q.fiber = sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1))) :
    ∃ E : q.sheafFiber (A := CommRingCat.{u + 1}) ≅
        Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism g hX hX').geometric ⋙
          p.sheafFiber (A := CommRingCat.{u + 1}),
      ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W'))
        (r : (structurePresheaf X.toSchPseudofunctor).obj (op W)),
        (((p.sheafFiber (A := CommRingCat.{u + 1})).map
            (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom)
          ((E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom
            (q.toPresheafFiber W
              (cast (congrArg (fun F => F.obj W) hq.symm)
                (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))
              (structureSheafCommRing X.toSchPseudofunctor).obj
              (((CategoryTheory.toSheafify (etaleTopology X.toSchPseudofunctor)
                (structurePresheaf X.toSchPseudofunctor)).app (op W)).hom r))) =
          (p.toPresheafFiber W' z (structureSheafCommRing X'.toSchPseudofunctor).obj).hom
            ((sectionwiseValue g hX hX' W r).hom.app (op W') sp) := by
  obtain ⟨E, hE⟩ := transportedPoint_ringGerm_upToEv g hX hX' p q hq
  refine ⟨E, ?_⟩
  intro W W' z sp r
  exact (hE W W' z sp r).trans
    (transportedPoint_ringGerm_finalStep g hX hX' p W W' z sp r)

end HodgeAtoms.Stack

end

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_points_conservative.sieve_criterion_points_part.0.HodgeAtoms.Stack.ulift_discrete_eq"]
private lemma ulift_discrete_eq {α : Type u} (x : ULift.{u + 1} (Discrete α)) :
    x = ULift.up (Discrete.mk x.down.as) := by
  cases x with | up x =>
  cases x with | mk x => rfl

@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_points_conservative.sieve_criterion_points_part.0.HodgeAtoms.Stack.discrete_hom_eq_eqToHom"]
private lemma discrete_hom_eq_eqToHom {α : Type u}
    {a b : ULift.{u + 1} (Discrete α)} (h : a ⟶ b) (heq : a = b) :
    h = eqToHom heq := by
  subst heq
  exact Subsingleton.elim _ _

@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_points_conservative.sieve_criterion_points_part.0.HodgeAtoms.Stack.fieldPoint_subsingleton_nonempty"]
private lemma fieldPoint_subsingleton_nonempty {S : Scheme.{u}} (hS : IsSpecOfField S) :
    Subsingleton S ∧ Nonempty S := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hS
  let _ : Field K := hK.toField
  let e : S ≅ Spec (CommRingCat.of K) := e
  refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
  rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
    Subsingleton.elim (e.hom a) (e.hom b)]

@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_points_conservative.sieve_criterion_points_part.0.HodgeAtoms.Stack.common_field_extension"]
private lemma common_field_extension {AB : SchemePresheaf.{u}} (a b : FieldPoint AB)
    (h : (Points.mk a : Points AB) = Points.mk b) :
    ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (j₁ : L ⟶ a.S) (j₂ : L ⟶ b.S),
      AB.map j₁.op a.x = AB.map j₂.op b.x := by
  have he := Points.eqvGen_of_mk_eq h
  clear h
  induction he with
  | rel a b h => exact h
  | refl a => exact ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, rfl⟩
  | symm a b _ ih =>
    obtain ⟨L, hL, j₁, j₂, hj⟩ := ih
    exact ⟨L, hL, j₂, j₁, hj.symm⟩
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨L, hL, j₁, j₂, hj⟩ := ih₁
    obtain ⟨M, hM, k₁, k₂, hk⟩ := ih₂
    obtain ⟨xL⟩ := (fieldPoint_subsingleton_nonempty hL).2
    obtain ⟨xM⟩ := (fieldPoint_subsingleton_nonempty hM).2
    obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := j₂) (g := k₁) xL xM ((fieldPoint_subsingleton_nonempty b.isSpecOfField).1.elim _ _)
    let P : Scheme.{u} := Limits.pullback j₂ k₁
    let pr₁ : P ⟶ L := Limits.pullback.fst j₂ k₁
    let pr₂ : P ⟶ M := Limits.pullback.snd j₂ k₁
    have hpr : pr₁ ≫ j₂ = pr₂ ≫ k₁ := Limits.pullback.condition
    let n : Spec (P.residueField z) ⟶ P := P.fromSpecResidueField z
    refine ⟨Spec (P.residueField z), ⟨P.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      n ≫ pr₁ ≫ j₁, n ≫ pr₂ ≫ k₂, ?_⟩
    calc AB.map (n ≫ pr₁ ≫ j₁).op a.x
        = AB.map (n ≫ pr₁).op (AB.map j₁.op a.x) := by
          simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply]
      _ = AB.map (n ≫ pr₁).op (AB.map j₂.op b.x) := congrArg _ hj
      _ = AB.map (n ≫ pr₁ ≫ j₂).op b.x := by
          simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply]
      _ = AB.map (n ≫ pr₂ ≫ k₁).op b.x := by rw [hpr]
      _ = AB.map (n ≫ pr₂).op (AB.map k₁.op b.x) := by
          simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply]
      _ = AB.map (n ≫ pr₂).op (AB.map k₂.op c.x) := congrArg _ hk
      _ = AB.map (n ≫ pr₂ ≫ k₂).op c.x := by
          simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply]

/-- Explicit functor equal to `geometricPointEtaleFiber x`: the provider alias itself. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_points_conservative.sieve_criterion_points_part.0.HodgeAtoms.Stack.explicitGeomFiber"]
private noncomputable def explicitGeomFiber {X : StackInGroupoids.{u}} {S : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack S) X) :
    AlgebraicSpaceEtaleObject X.toSchPseudofunctor ⥤ Type (u + 1) :=
  geometricPointEtaleFiber x

/-- The alias `explicitGeomFiber` is the inline functor of `geometricPointEtaleFiber_eq_functor`. -/
private theorem explicitGeomFiber_eq_functor {X : StackInGroupoids.{u}} {S : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack S) X) :
    explicitGeomFiber x =
      { obj := geometricPointEtaleFiberValue x
        map := fun {_ _} f => ↾fun z => geometricPointEtaleFiberMap x f z
        map_id := fun _ => ConcreteCategory.hom_ext _ _ (fun z => geometricPointEtaleFiberMap_id x z)
        map_comp := fun f g => ConcreteCategory.hom_ext _ _
          (fun z => geometricPointEtaleFiberMap_comp x f g z) } :=
  geometricPointEtaleFiber_eq_functor x

/-- Transport of the alias map action to `geometricPointEtaleFiberMap` along
`geometricPointEtaleFiber_obj_eq`. -/
private theorem explicitGeomFiber_cast_map_apply {X : StackInGroupoids.{u}} {S : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack S) X)
    {W V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : W ⟶ V)
    (z : (explicitGeomFiber x).obj W) :
    cast (geometricPointEtaleFiber_obj_eq x V) ((explicitGeomFiber x).map f z) =
      geometricPointEtaleFiberMap x f (cast (geometricPointEtaleFiber_obj_eq x W) z) := by
  have happ : ∀ {α β : Type (u + 1)} (h : α = β) (a : α), (eqToHom h) a = cast h a := by
    intro α β h a
    cases h
    rfl
  show cast (geometricPointEtaleFiber_obj_eq x V) ((geometricPointEtaleFiber x).map f z) = _
  have hnat := (eqToHom (geometricPointEtaleFiber_eq_functor x)).naturality f
  have h2 := ConcreteCategory.congr_hom hnat z
  simp only [types_comp_apply, CategoryTheory.eqToHom_app, happ] at h2
  exact h2

/-- Canonical fiber lift for an object `d` of `(liftedSmallEtalePoint' s).fiber.Elements`. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_points_conservative.sieve_criterion_points_part.0.HodgeAtoms.Stack.chartFiberLiftVal"]
private noncomputable def chartFiberLiftVal {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (T_v : StackInGroupoids.Hom (schemeStack T) X)
    (hT_vEt : IsRepresentableWith (HoldsViaSome @Etale) T_v)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ T)
    (d : (liftedSmallEtalePoint' s).fiber.Elements) :
    geometricPointEtaleFiberValue
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp T_v)
      ((chartToEtaleSite T_v hT_vEt).obj d.obj) :=
  let xpt := (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp T_v
  let ebt := ((T_v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
    (eqToIso (congrArg (fun w : Spec (CommRingCat.of Ω) ⟶ T => ULift.up (Discrete.mk w))
      (Category.id_comp s)))).symm
  chartFiberLiftVal' T_v hT_vEt s xpt ebt d

/-- For a chart-composite point, the two comparison morphisms combine into the image
of the composite equality. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_points_conservative.sieve_criterion_points_part.0.HodgeAtoms.Stack.chartFiberLiftVal_iso_hom"]
private theorem chartFiberLiftVal_iso_hom {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (T_v : StackInGroupoids.Hom (schemeStack T) X)
    (hT_vEt : IsRepresentableWith (HoldsViaSome @Etale) T_v)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ T)
    (d : (liftedSmallEtalePoint' s).fiber.Elements) :
    (chartFiberLiftVal T_v hT_vEt s d).iso.hom =
      (T_v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
        (eqToHom (congrArg (fun w : Spec (CommRingCat.of Ω) ⟶ T => ULift.up (Discrete.mk w))
          ((Category.id_comp s).trans d.val.down.w.symm))) := by
  simp only [chartFiberLiftVal, chartFiberLiftVal', Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, eqToIso.hom, ← CategoryTheory.Functor.map_comp, eqToHom_trans]

/-- Comparison functor `(liftedSmallEtalePoint' s).fiber.Elements ⥤ (explicitGeomFiber x).Elements`. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_points_conservative.sieve_criterion_points_part.0.HodgeAtoms.Stack.chartPointToFiberElements"]
private noncomputable def chartPointToFiberElements {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (T_v : StackInGroupoids.Hom (schemeStack T) X)
    (hT_vEt : IsRepresentableWith (HoldsViaSome @Etale) T_v)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ T) :
    (liftedSmallEtalePoint' s).fiber.Elements ⥤
      (explicitGeomFiber ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp T_v)).Elements :=
  let F := chartToEtaleSite T_v hT_vEt
  let xpt := (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp T_v
  { obj := fun d => Functor.elementsMk (explicitGeomFiber xpt) (F.obj d.obj)
      (cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal T_v hT_vEt s d))
    map := fun {d₁ d₂} m =>
      Functor.Elements.homMk (F.map m.hom) (by
        show (explicitGeomFiber xpt).map (F.map m.hom)
            (cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal T_v hT_vEt s d₁)) =
          cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal T_v hT_vEt s d₂)
        have hcast : ∀ {α β : Type (u + 1)} (h : α = β) (a : β), cast h (cast h.symm a) = a := by
          intro α β h a
          cases h
          rfl
        have hcast' : ∀ {α β : Type (u + 1)} (h : α = β) (a : α), cast h.symm (cast h a) = a := by
          intro α β h a
          cases h
          rfl
        have h3 := explicitGeomFiber_cast_map_apply xpt (F.map m.hom)
          (cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal T_v hT_vEt s d₁))
        simp only [hcast] at h3
        have h4 := congrArg (cast (geometricPointEtaleFiber_obj_eq xpt _).symm) h3
        simp only [hcast'] at h4
        rw [h4]
        congr 1
        have hval : d₁.val.down.left ≫ m.hom.left = d₂.val.down.left :=
          congrArg (fun z => z.down.left) m.map_val
        have hsnd_eq : (geometricPointEtaleFiberMap xpt (F.map m.hom)
            (chartFiberLiftVal T_v hT_vEt s d₁)).snd =
            (chartFiberLiftVal T_v hT_vEt s d₂).snd := by
          rw [geometricPointEtaleFiberMap_snd]
          exact congrArg (fun w : Spec (CommRingCat.of Ω) ⟶ d₂.obj.left =>
            ULift.up (Discrete.mk w)) hval
        refine geometricPointEtaleFiberValue_ext hsnd_eq ?_
        rw [geometricPointEtaleFiberMap_iso_hom]
        simp only [Category.assoc]
        have hgw : m.hom.left ≫ d₂.obj.hom = d₁.obj.hom := by simp
        have hαm : (EtaleSiteHom.α (F.map m.hom) (op (Spec (CommRingCat.of Ω)))
            d₁.val.down.left).hom =
            (T_v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
              (eqToHom (congrArg (fun w : Spec (CommRingCat.of Ω) ⟶ T => ULift.up (Discrete.mk w))
                (by rw [← hgw, Category.assoc] :
                  d₁.val.down.left ≫ d₁.obj.hom = (d₁.val.down.left ≫ m.hom.left) ≫ d₂.obj.hom))) := by
          dsimp only [F, chartToEtaleSite]
          rw [etaleSiteHom_α_ofComponents]
          rfl
        have hlast : ((F.obj d₂.obj).v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
            (eqToHom (geometricPointEtaleFiberMap_snd xpt (F.map m.hom)
              (chartFiberLiftVal T_v hT_vEt s d₁)).symm) ≫
            ((F.obj d₂.obj).v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map (eqToHom hsnd_eq) =
            (T_v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
              (eqToHom (congrArg (fun w : Spec (CommRingCat.of Ω) ⟶ T => ULift.up (Discrete.mk w))
                (congrArg (· ≫ d₂.obj.hom) hval))) := by
          rw [← CategoryTheory.Functor.map_comp, eqToHom_trans]
          have : ∀ (u₁ u₂ : Spec (CommRingCat.of Ω) ⟶ d₂.obj.left) (hu : u₁ = u₂),
              ((F.obj d₂.obj).v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                (eqToHom (congrArg (fun w : Spec (CommRingCat.of Ω) ⟶ d₂.obj.left =>
                  ULift.up (Discrete.mk w)) hu)) =
              (T_v.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                (eqToHom (congrArg (fun w : Spec (CommRingCat.of Ω) ⟶ T =>
                  ULift.up (Discrete.mk w)) (congrArg (· ≫ d₂.obj.hom) hu))) := by
            rintro u₁ _ rfl
            simp
            rfl
          exact this _ _ hval
        rw [chartFiberLiftVal_iso_hom, chartFiberLiftVal_iso_hom]
        erw [hαm]
        rw [hlast, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
          eqToHom_trans, eqToHom_trans])
    map_id := fun d => by
      apply Functor.Elements.hom_ext
      exact F.map_id d.obj
    map_comp := fun m₁ m₂ => by
      apply Functor.Elements.hom_ext
      exact F.map_comp m₁.hom m₂.hom }

/-- Part A (Dominance): every geometric-point lift over an étale chart `W` is dominated by
an étale neighborhood of `s : Spec Ω ⟶ T`. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_points_conservative.sieve_criterion_points_part.0.HodgeAtoms.Stack.chartPointToFiberElements_dominance"]
private lemma chartPointToFiberElements_dominance {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (T_v : StackInGroupoids.Hom (schemeStack T) X)
    (hT_vEt : IsRepresentableWith (HoldsViaSome @Etale) T_v)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ T)
    (e : (explicitGeomFiber
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp T_v)).Elements) :
    ∃ d : (liftedSmallEtalePoint' s).fiber.Elements,
      Nonempty ((chartPointToFiberElements T_v hT_vEt s).obj d ⟶ e) := by
  let SpecΩ : Scheme.{u} := Spec (CommRingCat.of Ω)
  let xpt := (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp T_v
  let F := chartToEtaleSite T_v hT_vEt
  let W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := e.obj
  let z : geometricPointEtaleFiberValue xpt W := cast (geometricPointEtaleFiber_obj_eq xpt W) e.val
  let w : W.V.obj.obj (op SpecΩ) := z.snd.down.as
  obtain ⟨R, π, hpEt⟩ := W.isEtale.2.2 T T_v
  let p : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  have hp_etale : Etale p := hpEt
  have hp_map : yoneda.map p = π.a ≫ R.toBase := yoneda.map_preimage _
  let Z : T.Etale := AlgebraicGeometry.Scheme.Etale.mk p
  let qR : ∀ {b : Scheme.{u}ᵒᵖ} (h : b.unop ⟶ π.U),
      CategoricalPullback (W.v.app ⟨b⟩).toFunctor (T_v.app ⟨b⟩).toFunctor :=
    fun {b} h => (R.equiv b).obj (ULift.up (Discrete.mk (π.a.app b h)))
  have hqR_snd : ∀ {b : Scheme.{u}ᵒᵖ} (h : b.unop ⟶ π.U),
      (qR h).snd = ULift.up (Discrete.mk (h ≫ p)) := by
    intro b h
    have h1 : pt (yoneda.obj T) (qR h).snd = (π.a ≫ R.toBase).app b h := rfl
    have h2 : (π.a ≫ R.toBase).app b h = h ≫ p := by
      rw [← hp_map]; rfl
    exact (ulift_discrete_eq (qR h).snd).trans
      (congrArg (fun u => ULift.up (Discrete.mk u)) (h1.trans h2))
  have hqR_nat_fst : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (h : b.unop ⟶ π.U),
      pt W.V.obj (qR (u.unop ≫ h)).fst = W.V.obj.map u (pt W.V.obj (qR h).fst) := by
    intro b b' u h
    have hπ : π.a.app b' (u.unop ≫ h) = R.space.map u (π.a.app b h) :=
      NatTrans.naturality_apply π.a u h
    have eNat := (R.naturality u).app (ULift.up (Discrete.mk (π.a.app b h)))
    calc pt W.V.obj (qR (u.unop ≫ h)).fst
        = pt W.V.obj ((R.equiv b').obj (ULift.up (Discrete.mk (R.space.map u (π.a.app b h))))).fst := by
          change pt W.V.obj ((R.equiv b').obj (ULift.up (Discrete.mk (π.a.app b' (u.unop ≫ h))))).fst = _
          rw [hπ]
      _ = pt W.V.obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} W.v T_v u).obj (qR h)).fst :=
          hom_eq W.V.obj eNat.hom.fst
      _ = W.V.obj.map u (pt W.V.obj (qR h).fst) := pt_map W.V.obj u.unop _
  let kφ : AlgSpace.ofScheme.obj π.U ⟶ W.V := ObjectProperty.homMk
    { app := fun b => TypeCat.ofHom fun h => pt W.V.obj (qR h).fst
      naturality := fun {b b'} u => by
        ext h
        exact hqR_nat_fst u h }
  let kα : ∀ (b : Scheme.{u}ᵒᵖ) (h : b.unop ⟶ π.U),
      ((F.obj Z).v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk h)) ≅
        (W.v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (kφ.hom.app b h))) :=
    fun b h =>
      (T_v.app ⟨b⟩).toFunctor.mapIso (eqToIso (hqR_snd h).symm) ≪≫
        (qR h).iso.symm ≪≫
        (W.v.app ⟨b⟩).toFunctor.mapIso (eqToIso (ulift_discrete_eq (qR h).fst))
  have hkα_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (h : b.unop ⟶ π.U),
      ((F.obj Z).v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk h)) ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (kα b h).hom =
        (kα b' (u.unop ≫ h)).hom ≫
          (W.v.app ⟨b'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply kφ.hom u h⟩ :
              (ULift.up (Discrete.mk (kφ.hom.app b' (u.unop ≫ h)))) ⟶
                (ULift.up (Discrete.mk (W.V.obj.map u (kφ.hom.app b h))))) ≫
          (W.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (kφ.hom.app b h))) := by
    intro b b' u h
    have hπ : π.a.app b' (u.unop ≫ h) = R.space.map u (π.a.app b h) :=
      NatTrans.naturality_apply π.a u h
    let eNat := (R.naturality u).app (ULift.up (Discrete.mk (π.a.app b h)))
    let eEq : qR (u.unop ≫ h) ≅ (R.equiv b').obj (ULift.up (Discrete.mk (R.space.map u (π.a.app b h)))) :=
      eqToIso (by dsimp [qR]; rw [hπ])
    let eAll := eEq ≪≫ eNat
    have hw : (W.v.app ⟨b'⟩).toFunctor.map eAll.hom.fst ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} W.v T_v u).obj (qR h)).iso.hom =
        (qR (u.unop ≫ h)).iso.hom ≫ (T_v.app ⟨b'⟩).toFunctor.map eAll.hom.snd := eAll.hom.w
    have htwo : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} W.v T_v u).obj (qR h)).iso.hom =
        (W.v.naturality u.toLoc).hom.toNatTrans.app (qR h).fst ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (qR h).iso.hom ≫
            (T_v.naturality u.toLoc).inv.toNatTrans.app (qR h).snd := by
      dsimp [TauCeti.Stack.twoFiberProduct.map, twoFibreProductCospan]
      simp
    rw [htwo] at hw
    have hnat_F : ((F.obj Z).v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk h)) =
        (T_v.app ⟨b'⟩).toFunctor.map
          (eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) (Category.assoc u.unop h p))) ≫
        (T_v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (h ≫ p))) := by
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
      change (T_v.app ⟨b'⟩).toFunctor.map _ ≫ _ = _
      congr 1
    have hnat_T_eq : ∀ {a₁ a₂ : ULift.{u + 1} (Discrete (b.unop ⟶ T))} (ha : a₁ = a₂),
        (T_v.naturality u.toLoc).hom.toNatTrans.app a₁ ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((T_v.app ⟨b⟩).toFunctor.map (eqToHom ha)) =
        (T_v.app ⟨b'⟩).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.map (eqToHom ha)) ≫
          (T_v.naturality u.toLoc).hom.toNatTrans.app a₂ := by
      rintro a₁ _ rfl; simp
    have hnat_W_eq : ∀ {a₁ a₂ : ULift.{u + 1} (Discrete (W.V.obj.obj b))} (ha : a₁ = a₂),
        (W.v.naturality u.toLoc).hom.toNatTrans.app a₁ ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((W.v.app ⟨b⟩).toFunctor.map (eqToHom ha)) =
        (W.v.app ⟨b'⟩).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} W.V.obj).map u.toLoc).toFunctor.map (eqToHom ha)) ≫
          (W.v.naturality u.toLoc).hom.toNatTrans.app a₂ := by
      rintro a₁ _ rfl; simp
    have hw_inv : (T_v.app ⟨b'⟩).toFunctor.map eAll.hom.snd ≫
        (T_v.naturality u.toLoc).hom.toNatTrans.app (qR h).snd ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (qR h).iso.inv =
        (qR (u.unop ≫ h)).iso.inv ≫ (W.v.app ⟨b'⟩).toFunctor.map eAll.hom.fst ≫
          (W.v.naturality u.toLoc).hom.toNatTrans.app (qR h).fst := by
      have h1 : (qR (u.unop ≫ h)).iso.inv ≫
          ((W.v.app ⟨b'⟩).toFunctor.map eAll.hom.fst ≫
            (W.v.naturality u.toLoc).hom.toNatTrans.app (qR h).fst ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (qR h).iso.hom ≫
            (T_v.naturality u.toLoc).inv.toNatTrans.app (qR h).snd) ≫
          (T_v.naturality u.toLoc).hom.toNatTrans.app (qR h).snd ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (qR h).iso.inv =
          (qR (u.unop ≫ h)).iso.inv ≫
          ((qR (u.unop ≫ h)).iso.hom ≫ (T_v.app ⟨b'⟩).toFunctor.map eAll.hom.snd) ≫
          (T_v.naturality u.toLoc).hom.toNatTrans.app (qR h).snd ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (qR h).iso.inv := by
        rw [hw]
      have hTinv : (T_v.naturality u.toLoc).inv.toNatTrans.app (qR h).snd ≫
          (T_v.naturality u.toLoc).hom.toNatTrans.app (qR h).snd = 𝟙 _ := by
        simp
      simp only [Category.assoc] at h1
      rw [Iso.inv_hom_id_assoc] at h1
      rw [reassoc_of% hTinv, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id] at h1
      erw [Category.comp_id] at h1
      exact h1.symm
    dsimp only [kα, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [hnat_F]
    simp only [Category.assoc]
    erw [reassoc_of% (hnat_T_eq (hqR_snd h).symm)]
    have hsd1 : (eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) (Category.assoc u.unop h p)) ≫
        (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.map
          (eqToHom (hqR_snd h).symm))) =
        eqToHom (hqR_snd (u.unop ≫ h)).symm ≫ eAll.hom.snd :=
      Subsingleton.elim _ _
    rw [← CategoryTheory.Functor.map_comp_assoc, hsd1, CategoryTheory.Functor.map_comp_assoc,
      reassoc_of% hw_inv]
    erw [hnat_W_eq (ulift_discrete_eq (qR h).fst)]
    congr 1; congr 1
    rw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc]
    congr 1
    exact congrArg ((W.v.app ⟨b'⟩).toFunctor.map) (Subsingleton.elim _ _)
  let k : F.obj Z ⟶ W := EtaleSiteHom.ofComponents kφ kα hkα_nat
  let c : CategoricalPullback (W.v.app ⟨op SpecΩ⟩).toFunctor (T_v.app ⟨op SpecΩ⟩).toFunctor :=
    { fst := ULift.up (Discrete.mk w)
      snd := ULift.up (Discrete.mk s)
      iso := (W.v.app ⟨op SpecΩ⟩).toFunctor.mapIso (eqToIso (ulift_discrete_eq z.snd).symm) ≪≫
        z.iso.symm ≪≫
        (T_v.app ⟨op SpecΩ⟩).toFunctor.mapIso
          (eqToIso (congrArg (fun a : SpecΩ ⟶ T => ULift.up (Discrete.mk a)) (Category.id_comp s))) }
  have : (R.equiv (op SpecΩ)).IsEquivalence := R.isEquivalence (op SpecΩ)
  let ξObj := (R.equiv (op SpecΩ)).objPreimage c
  let eξ := (R.equiv (op SpecΩ)).objObjPreimageIso c
  let ξ : R.space.obj (op SpecΩ) := pt R.space ξObj
  have hξObj : ξObj = ULift.up (Discrete.mk ξ) := ulift_discrete_eq ξObj
  have hξBase : R.toBase.app (op SpecΩ) ξ = s := by
    have h1 : R.toBase.app (op SpecΩ) ξ = pt (yoneda.obj T) ((R.equiv (op SpecΩ)).obj ξObj).snd := by
      rw [hξObj]; rfl
    exact h1.trans (hom_eq (yoneda.obj T) eξ.hom.snd)
  let ξMap : yoneda.obj SpecΩ ⟶ R.space := yonedaEquiv.symm ξ
  let hr := π.isEtaleAtlas.relativelyRepresentable
  have : Etale (hr.snd ξMap) := π.isEtaleAtlas.etale_snd ξMap
  have hqSurj : Surjective (hr.snd ξMap) := π.isEtaleAtlas.surjective_snd ξMap
  have : LocallyOfFiniteType (hr.snd ξMap) := inferInstance
  obtain ⟨z₀, -⟩ := hqSurj.surj (IsLocalRing.closedPoint Ω)
  obtain ⟨sec, hsec, -⟩ :=
    isClosed_univ.isLocallyClosed.exists_rationalPoint_mem (hr.snd ξMap) ⟨z₀, trivial⟩
  let tZ : SpecΩ ⟶ π.U := sec ≫ yoneda.preimage (hr.fst ξMap)
  have hπt : π.a.app (op SpecΩ) tZ = ξ := by
    have hmap : yoneda.map tZ ≫ π.a = ξMap := by
      calc yoneda.map tZ ≫ π.a
          = yoneda.map sec ≫ (yoneda.map (yoneda.preimage (hr.fst ξMap)) ≫ π.a) := by
            rw [CategoryTheory.Functor.map_comp, Category.assoc]
        _ = yoneda.map sec ≫ (hr.fst ξMap ≫ π.a) := by rw [yoneda.map_preimage]
        _ = yoneda.map sec ≫ (yoneda.map (hr.snd ξMap) ≫ ξMap) := by rw [hr.w ξMap]
        _ = (yoneda.map sec ≫ yoneda.map (hr.snd ξMap)) ≫ ξMap := by rw [Category.assoc]
        _ = yoneda.map (sec ≫ hr.snd ξMap) ≫ ξMap := by rw [← CategoryTheory.Functor.map_comp]
        _ = ξMap := by rw [hsec, CategoryTheory.Functor.map_id, Category.id_comp]
    have happ := congrArg (fun m : yoneda.obj SpecΩ ⟶ R.space => m.app (op SpecΩ) (𝟙 SpecΩ)) hmap
    have hL : (yoneda.map tZ ≫ π.a).app (op SpecΩ) (𝟙 SpecΩ) = π.a.app (op SpecΩ) tZ := by
      change π.a.app (op SpecΩ) (𝟙 SpecΩ ≫ tZ) = _
      rw [Category.id_comp]
    exact hL.symm.trans (happ.trans (Equiv.apply_symm_apply yonedaEquiv ξ))
  have htZp : tZ ≫ p = s := by
    have happ := congrArg (fun m : yoneda.obj π.U ⟶ yoneda.obj T => m.app (op SpecΩ) tZ) hp_map
    exact happ.trans (by
      change R.toBase.app (op SpecΩ) (π.a.app (op SpecΩ) tZ) = s
      rw [hπt, hξBase])
  let d : (liftedSmallEtalePoint' s).fiber.Elements :=
    Functor.elementsMk (liftedSmallEtalePoint' s).fiber Z (ULift.up (Over.homMk tZ htZp))
  refine ⟨d, ⟨Functor.Elements.homMk k ?_⟩⟩
  show (explicitGeomFiber xpt).map k
      (cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal T_v hT_vEt s d)) = e.val
  have hcast : ∀ {α β : Type (u + 1)} (h : α = β) (a : β), cast h (cast h.symm a) = a := by
    intro α β h a
    cases h
    rfl
  have hcast' : ∀ {α β : Type (u + 1)} (h : α = β) (a : α), cast h.symm (cast h a) = a := by
    intro α β h a
    cases h
    rfl
  have h3 := explicitGeomFiber_cast_map_apply xpt k
    (cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal T_v hT_vEt s d))
  simp only [hcast] at h3
  have h4 := congrArg (cast (geometricPointEtaleFiber_obj_eq xpt _).symm) h3
  simp only [hcast'] at h4
  rw [h4]
  have hz : e.val = cast (geometricPointEtaleFiber_obj_eq xpt _).symm z := by
    show e.val = cast (geometricPointEtaleFiber_obj_eq xpt _).symm (cast (geometricPointEtaleFiber_obj_eq xpt W) e.val)
    rw [hcast']
  rw [hz]
  congr 1
  have hqEq : qR tZ = (R.equiv (op SpecΩ)).obj ξObj := by
    change (R.equiv (op SpecΩ)).obj (ULift.up (Discrete.mk (π.a.app (op SpecΩ) tZ))) = _
    rw [hπt, ← hξObj]
  let eAll : qR tZ ≅ c := eqToIso hqEq ≪≫ eξ
  have hk_w : kφ.hom.app (op SpecΩ) tZ = w :=
    hom_eq W.V.obj eAll.hom.fst
  have hsnd_k : (geometricPointEtaleFiberMap xpt k (chartFiberLiftVal T_v hT_vEt s d)).snd = z.snd := by
    rw [geometricPointEtaleFiberMap_snd]
    exact (congrArg (fun a => ULift.up (Discrete.mk a)) hk_w).trans (ulift_discrete_eq z.snd).symm
  refine geometricPointEtaleFiberValue_ext hsnd_k ?_
  rw [geometricPointEtaleFiberMap_iso_hom]
  simp only [Category.assoc]
  have hαk : (EtaleSiteHom.α k (op SpecΩ) tZ).hom = (kα (op SpecΩ) tZ).hom := by
    rw [etaleSiteHom_α_ofComponents]
  erw [hαk]
  rw [chartFiberLiftVal_iso_hom]
  dsimp only [kα, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  have heAll_w : (W.v.app ⟨op SpecΩ⟩).toFunctor.map eAll.hom.fst ≫ c.iso.hom =
      (qR tZ).iso.hom ≫ (T_v.app ⟨op SpecΩ⟩).toFunctor.map eAll.hom.snd := eAll.hom.w
  have heAll_inv : (T_v.app ⟨op SpecΩ⟩).toFunctor.map eAll.hom.snd ≫ c.iso.inv =
      (qR tZ).iso.inv ≫ (W.v.app ⟨op SpecΩ⟩).toFunctor.map eAll.hom.fst := by
    have h1 := congrArg (fun m => (qR tZ).iso.inv ≫ m ≫ c.iso.inv) heAll_w
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h1
    exact h1.symm
  have hsdT' : (eqToHom (congrArg (fun a : SpecΩ ⟶ T => ULift.up (Discrete.mk a))
      ((Category.id_comp s).trans htZp.symm)) ≫ eqToHom (hqR_snd tZ).symm) ≫ eAll.hom.snd =
      eqToHom (congrArg (fun a : SpecΩ ⟶ T => ULift.up (Discrete.mk a)) (Category.id_comp s)) :=
    Subsingleton.elim _ _
  have hsdW' : eqToHom (ulift_discrete_eq (qR tZ).fst) ≫
      eqToHom (geometricPointEtaleFiberMap_snd xpt k (chartFiberLiftVal T_v hT_vEt s d)).symm ≫
      eqToHom hsnd_k =
      eAll.hom.fst ≫ eqToHom (ulift_discrete_eq z.snd).symm := Subsingleton.elim _ _
  calc ((T_v.app ⟨op SpecΩ⟩).toFunctor.map
          (eqToHom (congrArg (fun a : SpecΩ ⟶ T => ULift.up (Discrete.mk a))
            ((Category.id_comp s).trans htZp.symm)))) ≫
        (T_v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (hqR_snd tZ).symm) ≫
        (qR tZ).iso.inv ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (ulift_discrete_eq (qR tZ).fst)) ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map
          (eqToHom (geometricPointEtaleFiberMap_snd xpt k (chartFiberLiftVal T_v hT_vEt s d)).symm) ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom hsnd_k)
      = ((T_v.app ⟨op SpecΩ⟩).toFunctor.map
          (eqToHom (congrArg (fun a : SpecΩ ⟶ T => ULift.up (Discrete.mk a))
            ((Category.id_comp s).trans htZp.symm)))) ≫
        (T_v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (hqR_snd tZ).symm) ≫
        (qR tZ).iso.inv ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eAll.hom.fst ≫ eqToHom (ulift_discrete_eq z.snd).symm) := by
          congr 3
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hsdW']
    _ = ((T_v.app ⟨op SpecΩ⟩).toFunctor.map
          (eqToHom (congrArg (fun a : SpecΩ ⟶ T => ULift.up (Discrete.mk a))
            ((Category.id_comp s).trans htZp.symm)))) ≫
        (T_v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (hqR_snd tZ).symm) ≫
        ((qR tZ).iso.inv ≫ (W.v.app ⟨op SpecΩ⟩).toFunctor.map eAll.hom.fst) ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (ulift_discrete_eq z.snd).symm) := by
          rw [CategoryTheory.Functor.map_comp]; simp only [Category.assoc]
    _ = ((T_v.app ⟨op SpecΩ⟩).toFunctor.map
          (eqToHom (congrArg (fun a : SpecΩ ⟶ T => ULift.up (Discrete.mk a))
            ((Category.id_comp s).trans htZp.symm)))) ≫
        (T_v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (hqR_snd tZ).symm) ≫
        ((T_v.app ⟨op SpecΩ⟩).toFunctor.map eAll.hom.snd ≫ c.iso.inv) ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (ulift_discrete_eq z.snd).symm) := by
          rw [← heAll_inv]
    _ = (T_v.app ⟨op SpecΩ⟩).toFunctor.map
          (eqToHom (congrArg (fun a : SpecΩ ⟶ T => ULift.up (Discrete.mk a)) (Category.id_comp s))) ≫
        c.iso.inv ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (ulift_discrete_eq z.snd).symm) := by
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
            ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hsdT']
          simp only [Category.assoc]
          rfl
    _ = z.iso.hom := by
          dsimp only [c, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, eqToIso.inv]
          simp only [Category.assoc]
          rw [← CategoryTheory.Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
            CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_comp,
            eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
          erw [Category.comp_id]
          exact Category.id_comp _

/-- Part B (Equalizer): two morphisms from an étale neighborhood `F(Z)` to `W` that agree on the
geometric point lift are equalized after shrinking to a smaller étale neighborhood `Z' ⟶ Z`. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_points_conservative.sieve_criterion_points_part.0.HodgeAtoms.Stack.chartPointToFiberElements_equalize"]
private lemma chartPointToFiberElements_equalize {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (T_v : StackInGroupoids.Hom (schemeStack T) X)
    (hT_vEt : IsRepresentableWith (HoldsViaSome @Etale) T_v)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ T)
    {e : (explicitGeomFiber
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp T_v)).Elements}
    {d : (liftedSmallEtalePoint' s).fiber.Elements}
    (φ₁ φ₂ : (chartPointToFiberElements T_v hT_vEt s).obj d ⟶ e) :
    ∃ (d' : (liftedSmallEtalePoint' s).fiber.Elements) (gm : d' ⟶ d),
      (chartPointToFiberElements T_v hT_vEt s).map gm ≫ φ₁ =
        (chartPointToFiberElements T_v hT_vEt s).map gm ≫ φ₂ := by
  let SpecΩ : Scheme.{u} := Spec (CommRingCat.of Ω)
  let xpt := (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp T_v
  let F := chartToEtaleSite T_v hT_vEt
  let W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := e.obj
  let Z : T.Etale := d.obj
  let zZ : (liftedSmallEtalePoint' s).fiber.obj Z := d.val
  let f₁ : F.obj Z ⟶ W := φ₁.hom
  let f₂ : F.obj Z ⟶ W := φ₂.hom
  obtain ⟨R, hREt⟩ := W.isEtale.2.2 Z.left (F.obj Z).v
  have mkSection : ∀ (f : F.obj Z ⟶ W),
      ∃ σ : yoneda.obj Z.left ⟶ R.space,
        σ ≫ R.toBase = 𝟙 (yoneda.obj Z.left) ∧
        ∀ (b : Scheme.{u}ᵒᵖ) (u : b.unop ⟶ Z.left),
          Nonempty ((R.equiv b).obj (ULift.up (Discrete.mk (σ.app b u))) ≅
            (⟨ULift.up (Discrete.mk (f.φ.hom.app b u)), ULift.up (Discrete.mk u),
              (f.α b u).symm⟩ :
              CategoricalPullback (W.v.app ⟨b⟩).toFunctor ((F.obj Z).v.app ⟨b⟩).toFunctor)) := by
    intro f
    obtain ⟨σ, hσ⟩ := SpaceRep.exists_lift R f.φ.hom (𝟙 (yoneda.obj Z.left))
      (fun b u => (f.α b u).symm) (by
        intro b b' w u
        have hnat := f.α_naturality w u
        have hnatW : (W.v.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (f.φ.hom.app b u))) ≫
            (X.toSchPseudofunctor.map w.toLoc).toFunctor.map (f.α b u).inv ≫
            ((F.obj Z).v.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk u)) =
            (W.v.app ⟨b'⟩).toFunctor.map
              (⟨(NatTrans.naturality_apply f.φ.hom w u).symm⟩ :
                (ULift.up (Discrete.mk (W.V.obj.map w (f.φ.hom.app b u)))) ⟶
                  (ULift.up (Discrete.mk (f.φ.hom.app b' (w.unop ≫ u))))) ≫
            (f.α b' (w.unop ≫ u)).inv := by
          have hA : (f.α b' (w.unop ≫ u)).hom ≫
              (W.v.app ⟨b'⟩).toFunctor.map
                (⟨NatTrans.naturality_apply f.φ.hom w u⟩ :
                  (ULift.up (Discrete.mk (f.φ.hom.app b' (w.unop ≫ u)))) ⟶
                    (ULift.up (Discrete.mk (W.V.obj.map w (f.φ.hom.app b u))))) ≫
              (W.v.naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk (f.φ.hom.app b u))) =
              ((F.obj Z).v.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk u)) ≫
              (X.toSchPseudofunctor.map w.toLoc).toFunctor.map (f.α b u).hom := hnat.symm
          have hF_inv : ((F.obj Z).v.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk u)) ≫
              ((F.obj Z).v.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk u)) = 𝟙 _ := by
            simp
          have hW_inv : (W.v.app ⟨b'⟩).toFunctor.map
              (⟨(NatTrans.naturality_apply f.φ.hom w u).symm⟩ :
                (ULift.up (Discrete.mk (W.V.obj.map w (f.φ.hom.app b u)))) ⟶
                  (ULift.up (Discrete.mk (f.φ.hom.app b' (w.unop ≫ u))))) ≫
              (W.v.app ⟨b'⟩).toFunctor.map
                (⟨NatTrans.naturality_apply f.φ.hom w u⟩ :
                  (ULift.up (Discrete.mk (f.φ.hom.app b' (w.unop ≫ u)))) ⟶
                    (ULift.up (Discrete.mk (W.V.obj.map w (f.φ.hom.app b u))))) = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp]
            exact CategoryTheory.Functor.map_id _ _
          have hcomp := congrArg (fun m =>
            (W.v.app ⟨b'⟩).toFunctor.map
              (⟨(NatTrans.naturality_apply f.φ.hom w u).symm⟩ :
                (ULift.up (Discrete.mk (W.V.obj.map w (f.φ.hom.app b u)))) ⟶
                  (ULift.up (Discrete.mk (f.φ.hom.app b' (w.unop ≫ u))))) ≫
            (f.α b' (w.unop ≫ u)).inv ≫
            m ≫
            (X.toSchPseudofunctor.map w.toLoc).toFunctor.map (f.α b u).inv ≫
            ((F.obj Z).v.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk u))) hA
          simp only [Category.assoc] at hcomp
          rw [Iso.inv_hom_id_assoc] at hcomp
          rw [reassoc_of% hW_inv] at hcomp
          rw [← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id,
            CategoryTheory.Functor.map_id, Category.id_comp, hF_inv] at hcomp
          erw [Category.comp_id] at hcomp
          exact hcomp
        have htriv : ((F.obj Z).v.app ⟨b'⟩).toFunctor.map
            (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj Z.left) (X := b')
              (M := ULift.up (Discrete.mk ((yoneda.obj Z.left).map w u)))
              (N := ULift.up (Discrete.mk (w.unop ≫ u)))
              (NatTrans.naturality_apply (𝟙 (yoneda.obj Z.left)) w u).symm) = 𝟙 _ :=
          CategoryTheory.Functor.map_id _ _
        rw [htriv]
        erw [Category.comp_id]
        exact hnatW)
    refine ⟨σ, ?_, hσ⟩
    ext b u
    obtain ⟨eσ⟩ := hσ b u
    exact hom_eq (yoneda.obj Z.left) eσ.hom.snd
  obtain ⟨σ₁, hσ₁base, hσ₁spec⟩ := mkSection f₁
  obtain ⟨σ₂, hσ₂base, hσ₂spec⟩ := mkSection f₂
  let hr := R.isAlgebraicSpace.representableDiagonal.relativelyRepresentable σ₁
  let E : Scheme.{u} := hr.pullback σ₂
  let j : E ⟶ Z.left := hr.snd σ₂
  have hj_eq : yoneda.map j ≫ σ₁ = yoneda.map j ≫ σ₂ := by
    have h1 : hr.fst' σ₂ = hr.snd σ₂ := yoneda.map_injective (by
      calc yoneda.map (hr.fst' σ₂)
          = yoneda.map (hr.fst' σ₂) ≫ (σ₁ ≫ R.toBase) := by rw [hσ₁base, Category.comp_id]
        _ = (yoneda.map (hr.fst' σ₂) ≫ σ₁) ≫ R.toBase := by rw [Category.assoc]
        _ = (yoneda.map (hr.snd σ₂) ≫ σ₂) ≫ R.toBase := by rw [(hr.isPullback' σ₂).w]
        _ = yoneda.map (hr.snd σ₂) ≫ (σ₂ ≫ R.toBase) := by rw [Category.assoc]
        _ = yoneda.map (hr.snd σ₂) := by rw [hσ₂base, Category.comp_id])
    calc yoneda.map j ≫ σ₁
        = yoneda.map (hr.fst' σ₂) ≫ σ₁ := by dsimp only [j]; rw [← h1]
      _ = yoneda.map (hr.snd σ₂) ≫ σ₂ := (hr.isPullback' σ₂).w
  have hidEt : HoldsViaSome @Etale (𝟙 (yoneda.obj Z.left)) := by
    refine ⟨⟨Z.left, 𝟙 (yoneda.obj Z.left),
      ⟨(MorphismProperty.presheaf @Etale.{u}).of_isIso (𝟙 _),
        (MorphismProperty.presheaf @Surjective.{u}).of_isIso (𝟙 _)⟩⟩, ?_⟩
    show Etale (yoneda.preimage (𝟙 (yoneda.obj Z.left) ≫ 𝟙 (yoneda.obj Z.left)))
    rw [Category.comp_id]
    have : yoneda.preimage (𝟙 (yoneda.obj Z.left)) = 𝟙 Z.left :=
      yoneda.map_injective (by rw [yoneda.map_preimage, CategoryTheory.Functor.map_id])
    rw [this]
    infer_instance
  have hjHolds : HoldsViaSome @Etale (yoneda.map j) :=
    holdsViaSome_etale_of_section_pullback R.isAlgebraicSpace
      (𝟙 (yoneda.obj Z.left)) R.toBase σ₁ σ₂ (yoneda.map j)
      (hr.isPullback' σ₂).isoPullback
      hσ₁base hσ₂base (by simp [j]) hidEt hREt
  obtain ⟨πE, hj'Et⟩ := hjHolds
  let j' : πE.U ⟶ Z.left := yoneda.preimage (πE.a ≫ yoneda.map j)
  have : Etale j' := hj'Et
  have hj'_map : yoneda.map j' = πE.a ≫ yoneda.map j := yoneda.map_preimage _
  have hσ_agree : σ₁.app (op SpecΩ) zZ.down.left = σ₂.app (op SpecΩ) zZ.down.left := by
    obtain ⟨e₁⟩ := hσ₁spec (op SpecΩ) zZ.down.left
    obtain ⟨e₂⟩ := hσ₂spec (op SpecΩ) zZ.down.left
    have hcast : ∀ {α β : Type (u + 1)} (h : α = β) (a : β), cast h (cast h.symm a) = a := by
      intro α β h a
      cases h
      rfl
    have hm : (explicitGeomFiber xpt).map f₁
          (cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal T_v hT_vEt s d)) =
        (explicitGeomFiber xpt).map f₂
          (cast (geometricPointEtaleFiber_obj_eq xpt _).symm (chartFiberLiftVal T_v hT_vEt s d)) :=
      φ₁.map_val.trans φ₂.map_val.symm
    have hmap_eq : geometricPointEtaleFiberMap xpt f₁ (chartFiberLiftVal T_v hT_vEt s d) =
        geometricPointEtaleFiberMap xpt f₂ (chartFiberLiftVal T_v hT_vEt s d) := by
      have hcm := congrArg (cast (geometricPointEtaleFiber_obj_eq xpt _)) hm
      rw [explicitGeomFiber_cast_map_apply, explicitGeomFiber_cast_map_apply] at hcm
      simpa only [hcast] using hcm
    have hφ_eq : f₁.φ.hom.app (op SpecΩ) zZ.down.left = f₂.φ.hom.app (op SpecΩ) zZ.down.left := by
      have hs := congrArg (fun a => a.snd.down.as) hmap_eq
      rw [geometricPointEtaleFiberMap_snd, geometricPointEtaleFiberMap_snd] at hs
      exact hs
    have hα_eq : (f₁.α (op SpecΩ) zZ.down.left).hom ≫
        (W.v.app ⟨op SpecΩ⟩).toFunctor.map
          (eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) hφ_eq)) =
        (f₂.α (op SpecΩ) zZ.down.left).hom := by
      have h1 := geometricPointEtaleFiberMap_iso_hom xpt f₁ (chartFiberLiftVal T_v hT_vEt s d)
      have h2 := geometricPointEtaleFiberMap_iso_hom xpt f₂ (chartFiberLiftVal T_v hT_vEt s d)
      have hiso : (geometricPointEtaleFiberMap xpt f₁ (chartFiberLiftVal T_v hT_vEt s d)).iso.hom ≫
          (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (congrArg (·.snd) hmap_eq)) =
          (geometricPointEtaleFiberMap xpt f₂ (chartFiberLiftVal T_v hT_vEt s d)).iso.hom := by
        have hgen : ∀ (a b : geometricPointEtaleFiberValue xpt W) (h : a = b),
            a.iso.hom ≫ (W.v.app ⟨op SpecΩ⟩).toFunctor.map (eqToHom (congrArg (·.snd) h)) = b.iso.hom := by
          rintro a _ rfl
          simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
          erw [Category.comp_id]
        exact hgen _ _ hmap_eq
      rw [h1, h2] at hiso
      simp only [Category.assoc] at hiso
      have hcancel := (cancel_epi (chartFiberLiftVal T_v hT_vEt s d).iso.hom).mp hiso
      have hsd : eqToHom (geometricPointEtaleFiberMap_snd xpt f₁
            (chartFiberLiftVal T_v hT_vEt s d)).symm ≫
          eqToHom (congrArg (·.snd) hmap_eq) =
          eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) hφ_eq) ≫
          eqToHom (geometricPointEtaleFiberMap_snd xpt f₂
            (chartFiberLiftVal T_v hT_vEt s d)).symm :=
        Subsingleton.elim _ _
      rw [← CategoryTheory.Functor.map_comp, hsd, CategoryTheory.Functor.map_comp,
        ← Category.assoc] at hcancel
      exact (cancel_mono ((W.v.app ⟨op SpecΩ⟩).toFunctor.map
        (eqToHom (geometricPointEtaleFiberMap_snd xpt f₂
          (chartFiberLiftVal T_v hT_vEt s d)).symm))).mp hcancel
    let e12 : (⟨ULift.up (Discrete.mk (f₁.φ.hom.app (op SpecΩ) zZ.down.left)),
          ULift.up (Discrete.mk zZ.down.left), (f₁.α (op SpecΩ) zZ.down.left).symm⟩ :
          CategoricalPullback (W.v.app ⟨op SpecΩ⟩).toFunctor ((F.obj Z).v.app ⟨op SpecΩ⟩).toFunctor) ≅
        ⟨ULift.up (Discrete.mk (f₂.φ.hom.app (op SpecΩ) zZ.down.left)),
          ULift.up (Discrete.mk zZ.down.left), (f₂.α (op SpecΩ) zZ.down.left).symm⟩ :=
      CategoricalPullback.mkIso
        (eqToIso (congrArg (fun a => ULift.up (Discrete.mk a)) hφ_eq))
        (Iso.refl _)
        (by
          simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id, Iso.symm_hom]
          have hinv := congrArg (fun m => (f₁.α (op SpecΩ) zZ.down.left).inv ≫ m ≫
            (f₂.α (op SpecΩ) zZ.down.left).inv) hα_eq
          simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at hinv
          exact hinv)
    have : (R.equiv (op SpecΩ)).IsEquivalence := R.isEquivalence (op SpecΩ)
    exact hom_eq R.space ((R.equiv (op SpecΩ)).preimageIso (e₁ ≪≫ e12 ≪≫ e₂.symm)).hom
  have hσ_map_eq : yoneda.map zZ.down.left ≫ σ₁ = yoneda.map zZ.down.left ≫ σ₂ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    exact hσ_agree
  let zE : SpecΩ ⟶ E := hr.lift' zZ.down.left zZ.down.left hσ_map_eq
  have hzEj : zE ≫ j = zZ.down.left := hr.lift'_snd _ _ _
  let hrE := πE.isEtaleAtlas.relativelyRepresentable
  have : Etale (hrE.snd (yoneda.map zE)) := πE.isEtaleAtlas.etale_snd (yoneda.map zE)
  have hqESurj : Surjective (hrE.snd (yoneda.map zE)) :=
    πE.isEtaleAtlas.surjective_snd (yoneda.map zE)
  have : LocallyOfFiniteType (hrE.snd (yoneda.map zE)) := inferInstance
  obtain ⟨w₀, -⟩ := hqESurj.surj (IsLocalRing.closedPoint Ω)
  obtain ⟨secE, hsecE, -⟩ :=
    isClosed_univ.isLocallyClosed.exists_rationalPoint_mem (hrE.snd (yoneda.map zE)) ⟨w₀, trivial⟩
  let zU : SpecΩ ⟶ πE.U := secE ≫ yoneda.preimage (hrE.fst (yoneda.map zE))
  have hzUj' : zU ≫ j' = zZ.down.left := yoneda.map_injective (by
    calc yoneda.map (zU ≫ j')
        = yoneda.map secE ≫ (yoneda.map (yoneda.preimage (hrE.fst (yoneda.map zE))) ≫
            πE.a) ≫ yoneda.map j := by
          rw [CategoryTheory.Functor.map_comp, hj'_map, CategoryTheory.Functor.map_comp,
            Category.assoc, Category.assoc]
      _ = yoneda.map secE ≫ (hrE.fst (yoneda.map zE) ≫ πE.a) ≫ yoneda.map j := by
          rw [yoneda.map_preimage]
      _ = yoneda.map secE ≫ (yoneda.map (hrE.snd (yoneda.map zE)) ≫ yoneda.map zE) ≫
            yoneda.map j := by rw [hrE.w (yoneda.map zE)]
      _ = yoneda.map (secE ≫ hrE.snd (yoneda.map zE)) ≫ yoneda.map (zE ≫ j) := by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          simp only [Category.assoc]
      _ = yoneda.map zZ.down.left := by
          rw [hsecE, hzEj, CategoryTheory.Functor.map_id, Category.id_comp])
  have : Etale (j' ≫ Z.hom) := AlgebraicGeometry.Etale.etale_comp j' Z.hom
  let Z' : T.Etale := AlgebraicGeometry.Scheme.Etale.mk (j' ≫ Z.hom)
  let g : Z' ⟶ Z := MorphismProperty.Over.homMk j' rfl
  let d' : (liftedSmallEtalePoint' s).fiber.Elements := Functor.elementsMk
    (liftedSmallEtalePoint' s).fiber Z'
    (ULift.up (Over.homMk zU (by
      change zU ≫ (j' ≫ Z.hom) = s
      rw [← Category.assoc, hzUj']
      exact zZ.down.w)))
  let gm : d' ⟶ d := Functor.Elements.homMk g (by
    apply congrArg ULift.up
    apply Over.OverMorphism.ext
    exact hzUj')
  refine ⟨d', gm, ?_⟩
  apply Functor.Elements.hom_ext
  change F.map g ≫ f₁ = F.map g ≫ f₂
  have hj'_σ : yoneda.map j' ≫ σ₁ = yoneda.map j' ≫ σ₂ := by
    rw [hj'_map, Category.assoc, hj_eq, Category.assoc]
  have heq_pointwise : ∀ (b : Scheme.{u}ᵒᵖ) (u : b.unop ⟶ πE.U),
      f₁.φ.hom.app b (u ≫ j') = f₂.φ.hom.app b (u ≫ j') ∧
      (f₁.α b (u ≫ j')).hom ≍ (f₂.α b (u ≫ j')).hom := by
    intro b u
    have hσu : σ₁.app b (u ≫ j') = σ₂.app b (u ≫ j') := by
      have := congrArg (fun m : yoneda.obj πE.U ⟶ R.space => m.app b u) hj'_σ
      exact this
    obtain ⟨e₁⟩ := hσ₁spec b (u ≫ j')
    obtain ⟨e₂⟩ := hσ₂spec b (u ≫ j')
    let e12 := e₁.symm ≪≫ eqToIso (by rw [hσu]) ≪≫ e₂
    have hφ : f₁.φ.hom.app b (u ≫ j') = f₂.φ.hom.app b (u ≫ j') :=
      hom_eq W.V.obj e12.hom.fst
    refine ⟨hφ, ?_⟩
    have hw : (W.v.app ⟨b⟩).toFunctor.map e12.hom.fst ≫ (f₂.α b (u ≫ j')).inv =
        (f₁.α b (u ≫ j')).inv ≫ ((F.obj Z).v.app ⟨b⟩).toFunctor.map e12.hom.snd := e12.hom.w
    have hsnd : ((F.obj Z).v.app ⟨b⟩).toFunctor.map e12.hom.snd = 𝟙 _ := by
      rw [discrete_hom_eq_eqToHom e12.hom.snd rfl, eqToHom_refl, CategoryTheory.Functor.map_id]
    rw [hsnd, Category.comp_id] at hw
    have hfst : e12.hom.fst = eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) hφ) :=
      discrete_hom_eq_eqToHom _ _
    rw [hfst] at hw
    have hcomp : ∀ (w₁ w₂ : W.V.obj.obj b) (h : w₁ = w₂)
        (α₁ : ((F.obj Z).v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ j'))) ≅
          (W.v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk w₁)))
        (α₂ : ((F.obj Z).v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ j'))) ≅
          (W.v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk w₂))),
        (W.v.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun a => ULift.up (Discrete.mk a)) h)) ≫ α₂.inv =
          α₁.inv → α₁.hom ≍ α₂.hom := by
      rintro w₁ _ rfl α₁ α₂ hinv
      simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp] at hinv
      exact heq_of_eq (congrArg Iso.hom (Iso.ext_inv hinv).symm)
    exact hcomp _ _ hφ (f₁.α b (u ≫ j')) (f₂.α b (u ≫ j')) hw
  apply EtaleSiteHom.ext_α
  · apply ObjectProperty.hom_ext
    ext b u
    exact (heq_pointwise b u).1
  · intro b u
    have hcomp_α : ∀ (f : F.obj Z ⟶ W),
        (EtaleSiteHom.α (F.map g ≫ f) b u).hom =
          (EtaleSiteHom.α (F.map g) b u).hom ≫ (f.α b (u ≫ j')).hom := by
      intro f
      change (EtaleSiteHom.α (EtaleSiteHom.ofComponents _ _ _) b u).hom = _
      rw [etaleSiteHom_α_ofComponents]
      rfl
    rw [hcomp_α f₁, hcomp_α f₂]
    have h1 := (heq_pointwise b u).1
    have h2 := (heq_pointwise b u).2
    have hgoal : ∀ (w₁ w₂ : W.V.obj.obj b) (h : w₁ = w₂)
        (m : ((F.obj Z').v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ⟶
          ((F.obj Z).v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ j'))))
        (a₁ : ((F.obj Z).v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ j'))) ⟶
          (W.v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk w₁)))
        (a₂ : ((F.obj Z).v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (u ≫ j'))) ⟶
          (W.v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk w₂))),
        a₁ ≍ a₂ → m ≫ a₁ ≍ m ≫ a₂ := by
      rintro w₁ _ rfl m a₁ a₂ ha
      cases eq_of_heq ha
      rfl
    exact hgoal _ _ h1 _ _ _ h2

/-- Part C (Joint surjectivity): covering sieves in `etaleTopology X` act jointly surjectively
on geometric-point fibers once `fib.Elements` is cofiltered. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_points_conservative.sieve_criterion_points_part.0.HodgeAtoms.Stack.explicitGeomFiber_jointly_surjective"]
private lemma explicitGeomFiber_jointly_surjective {X : StackInGroupoids.{u}}
    (x : GeometricPoint X) [IsCofiltered (explicitGeomFiber x.point).Elements]
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (R : Sieve W)
    (hR : Precoverage.Saturate (etalePrecoverage X.toSchPseudofunctor) W R) :
    ∀ (W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (f₀ : W' ⟶ W)
      (z' : (explicitGeomFiber x.point).obj W'),
      ∃ (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (g : U ⟶ W')
        (_ : R (g ≫ f₀)) (y : (explicitGeomFiber x.point).obj U),
        (explicitGeomFiber x.point).map g y = z' := by
  let Ω := x.K
  let SpecΩ : Scheme.{u} := Spec (CommRingCat.of Ω)
  let fib := explicitGeomFiber x.point
  induction hR with
  | of W R₀ hR₀ =>
    intro W' f₀ z'
    obtain ⟨hEt, hSurj⟩ := hR₀
    let zW : geometricPointEtaleFiberValue x.point W :=
      geometricPointEtaleFiberMap x.point f₀ (cast (geometricPointEtaleFiber_obj_eq x.point W') z')
    let w : W.V.obj.obj (op SpecΩ) := zW.snd.down.as
    let wPt : Points W.V.obj :=
      Points.mk ⟨SpecΩ, IsSpecOfField.ofSpec (CommRingCat.of Ω) (Field.toIsField Ω), w⟩
    obtain ⟨Y, r, hrR₀, yPt, hyPt⟩ := hSurj wPt
    obtain ⟨b, rfl⟩ := Points.exists_rep yPt
    have hrEt : IsEtaleSpaceHom r.φ := hEt r hrR₀
    let a₁ : FieldPoint W.V.obj := ⟨b.S, b.isSpecOfField, r.φ.hom.app (op b.S) b.x⟩
    obtain ⟨L, hL, j₁, j₂, hj⟩ := common_field_extension a₁
      ⟨SpecΩ, IsSpecOfField.ofSpec (CommRingCat.of Ω) (Field.toIsField Ω), w⟩
      (by simpa only [Points.map_mk] using hyPt)
    let qL : Y.V.obj.obj (op L) := Y.V.obj.map j₁.op b.x
    have hEqL : r.φ.hom.app (op L) qL = W.V.obj.map j₂.op w := by
      calc r.φ.hom.app (op L) qL
          = W.V.obj.map j₁.op (r.φ.hom.app (op b.S) b.x) := r.φ.hom.naturality_apply j₁.op b.x
        _ = W.V.obj.map j₂.op w := hj
    let wMap : yoneda.obj SpecΩ ⟶ W.V.obj := yonedaEquiv.symm w
    obtain ⟨R_pb, π_pb, hp_pbEt⟩ :=
      ((isEtaleSpaceHom_iff _).1 hrEt).2.2 SpecΩ (CategoryTheory.Pseudofunctor.ofPresheafMap wMap)
    let p_pb : π_pb.U ⟶ SpecΩ := yoneda.preimage (π_pb.a ≫ R_pb.toBase)
    have : Etale p_pb := hp_pbEt
    have hp_pb_map : yoneda.map p_pb = π_pb.a ≫ R_pb.toBase := yoneda.map_preimage _
    have : (R_pb.equiv (op L)).IsEquivalence := R_pb.isEquivalence (op L)
    let cL : CategoricalPullback
        ((CategoryTheory.Pseudofunctor.ofPresheafMap r.φ.hom).app ⟨op L⟩).toFunctor
        ((CategoryTheory.Pseudofunctor.ofPresheafMap wMap).app ⟨op L⟩).toFunctor :=
      { fst := ULift.up (Discrete.mk qL)
        snd := ULift.up (Discrete.mk j₂)
        iso := eqToIso (congrArg (fun a => ULift.up (Discrete.mk a)) (by
          change r.φ.hom.app (op L) qL = wMap.app (op L) j₂
          rw [hEqL]
          exact (yonedaEquiv_symm_app_apply w (op L) j₂).symm)) }
    let rL : R_pb.space.obj (op L) := pt R_pb.space ((R_pb.equiv (op L)).objPreimage cL)
    let rLHom : yoneda.obj L ⟶ R_pb.space := yonedaEquiv.symm rL
    let hr_pb := π_pb.isEtaleAtlas.relativelyRepresentable
    obtain ⟨l₀⟩ := (fieldPoint_subsingleton_nonempty hL).2
    obtain ⟨u₀, -⟩ := (π_pb.isEtaleAtlas.surjective_snd rLHom).surj l₀
    have : LocallyOfFiniteType p_pb := inferInstance
    obtain ⟨sec_pb, hsec_pb, -⟩ :=
      isClosed_univ.isLocallyClosed.exists_rationalPoint_mem p_pb ⟨hr_pb.fst' rLHom u₀, trivial⟩
    let obj_pb := (R_pb.equiv (op SpecΩ)).obj
      (ULift.up (Discrete.mk (π_pb.a.app (op SpecΩ) sec_pb)))
    let uY : Y.V.obj.obj (op SpecΩ) := pt Y.V.obj obj_pb.fst
    have huY_snd : pt (yoneda.obj SpecΩ) obj_pb.snd = 𝟙 SpecΩ := by
      have h1 : pt (yoneda.obj SpecΩ) obj_pb.snd = (π_pb.a ≫ R_pb.toBase).app (op SpecΩ) sec_pb := rfl
      have h2 : (π_pb.a ≫ R_pb.toBase).app (op SpecΩ) sec_pb = sec_pb ≫ p_pb := by
        rw [← hp_pb_map]; rfl
      exact h1.trans (h2.trans hsec_pb)
    have hr_uY : r.φ.hom.app (op SpecΩ) uY = w := by
      have h1 := hom_eq W.V.obj obj_pb.iso.hom
      have h2 : pt W.V.obj
          (((CategoryTheory.Pseudofunctor.ofPresheafMap wMap).app ⟨op SpecΩ⟩).toFunctor.obj obj_pb.snd) =
          w := by
        change wMap.app (op SpecΩ) (pt (yoneda.obj SpecΩ) obj_pb.snd) = w
        rw [huY_snd]
        exact Equiv.apply_symm_apply yonedaEquiv w
      exact h1.trans h2
    let zY : geometricPointEtaleFiberValue x.point Y :=
      { fst := Discrete.mk ()
        snd := ULift.up (Discrete.mk uY)
        iso := zW.iso ≪≫
          (W.v.app ⟨op SpecΩ⟩).toFunctor.mapIso
            (eqToIso ((ulift_discrete_eq zW.snd).trans
              (congrArg (fun a => ULift.up (Discrete.mk a)) hr_uY.symm))) ≪≫
          (r.α (op SpecΩ) uY).symm }
    have hzY : geometricPointEtaleFiberMap x.point r zY = zW := by
      have hsnd_r : (geometricPointEtaleFiberMap x.point r zY).snd = zW.snd := by
        rw [geometricPointEtaleFiberMap_snd]
        exact (congrArg (fun a => ULift.up (Discrete.mk a)) hr_uY).trans
          (ulift_discrete_eq zW.snd).symm
      refine geometricPointEtaleFiberValue_ext hsnd_r ?_
      rw [geometricPointEtaleFiberMap_iso_hom]
      dsimp only [zY, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      simp only [Category.assoc]
      erw [Iso.inv_hom_id_assoc]
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      simp only [eqToIso.hom, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
      erw [Category.comp_id]
    let eW' : fib.Elements := Functor.elementsMk fib W' z'
    let eY : fib.Elements := Functor.elementsMk fib Y
      (cast (geometricPointEtaleFiber_obj_eq x.point Y).symm zY)
    let eW : fib.Elements := Functor.elementsMk fib W
      (cast (geometricPointEtaleFiber_obj_eq x.point W).symm zW)
    let U₁ : fib.Elements := IsCofiltered.min eW' eY
    let p₁ : U₁ ⟶ eW' := IsCofiltered.minToLeft eW' eY
    let p₂ : U₁ ⟶ eY := IsCofiltered.minToRight eW' eY
    let m₁ : U₁ ⟶ eW := p₁ ≫ Functor.Elements.homMk f₀ (by
      show (explicitGeomFiber x.point).map f₀ z' =
        cast (geometricPointEtaleFiber_obj_eq x.point W).symm zW
      have hcast' : ∀ {α β : Type (u + 1)} (h : α = β) (a : α), cast h.symm (cast h a) = a := by
        intro α β h a
        cases h
        rfl
      have h3 := explicitGeomFiber_cast_map_apply x.point f₀ z'
      have h4 := congrArg (cast (geometricPointEtaleFiber_obj_eq x.point W).symm) h3
      simp only [hcast'] at h4
      exact h4)
    let m₂ : U₁ ⟶ eW := p₂ ≫ Functor.Elements.homMk r (by
      show (explicitGeomFiber x.point).map r
          (cast (geometricPointEtaleFiber_obj_eq x.point Y).symm zY) =
        cast (geometricPointEtaleFiber_obj_eq x.point W).symm zW
      have hcast : ∀ {α β : Type (u + 1)} (h : α = β) (a : β), cast h (cast h.symm a) = a := by
        intro α β h a
        cases h
        rfl
      have hcast' : ∀ {α β : Type (u + 1)} (h : α = β) (a : α), cast h.symm (cast h a) = a := by
        intro α β h a
        cases h
        rfl
      have h3 := explicitGeomFiber_cast_map_apply x.point r
        (cast (geometricPointEtaleFiber_obj_eq x.point Y).symm zY)
      simp only [hcast] at h3
      rw [hzY] at h3
      have h4 := congrArg (cast (geometricPointEtaleFiber_obj_eq x.point W).symm) h3
      simp only [hcast'] at h4
      exact h4)
    let U₂ : fib.Elements := IsCofiltered.eq m₁ m₂
    let q₂ : U₂ ⟶ U₁ := IsCofiltered.eqHom m₁ m₂
    have hq₂ : q₂ ≫ m₁ = q₂ ≫ m₂ := IsCofiltered.eq_condition m₁ m₂
    have hcomp_eq : (q₂.hom ≫ p₁.hom) ≫ f₀ = (q₂.hom ≫ p₂.hom) ≫ r := by
      have := congrArg Functor.Elements.Hom.hom hq₂
      simpa [m₁, m₂, Category.assoc] using this
    refine ⟨U₂.obj, q₂.hom ≫ p₁.hom, ?_, U₂.val, ?_⟩
    · rw [hcomp_eq]
      exact ⟨Y, q₂.hom ≫ p₂.hom, r, hrR₀, rfl⟩
    · change fib.map (q₂.hom ≫ p₁.hom) U₂.val = z'
      rw [CategoryTheory.Functor.map_comp]
      exact (congrArg (fib.map p₁.hom) q₂.map_val).trans p₁.map_val
  | top W =>
    intro W' f₀ z'
    exact ⟨W', 𝟙 W', trivial, z', by
      have hcast' : ∀ {α β : Type (u + 1)} (h : α = β) (a : α), cast h.symm (cast h a) = a := by
        intro α β h a
        cases h
        rfl
      have h3 := explicitGeomFiber_cast_map_apply x.point (𝟙 W') z'
      simp only [geometricPointEtaleFiberMap_id] at h3
      have h4 := congrArg (cast (geometricPointEtaleFiber_obj_eq x.point W').symm) h3
      simp only [hcast'] at h4
      exact h4⟩
  | pullback W S₀ hS₀ W₁ h ih =>
    intro W' f₀ z'
    obtain ⟨U, g, hg, y, hy⟩ := ih W' (f₀ ≫ h) z'
    exact ⟨U, g, by simpa [Sieve.pullback_apply, Category.assoc] using hg, y, hy⟩
  | transitive W S₀ R₀ hS₀ hR₀ ihS ihR =>
    intro W' f₀ z'
    obtain ⟨U, g, hgS, y, hy⟩ := ihS W' f₀ z'
    obtain ⟨U', k, hkR, y', hy'⟩ := ihR hgS U (𝟙 U) y
    refine ⟨U', k ≫ g, ?_, y', ?_⟩
    · simpa [Sieve.pullback_apply, Category.assoc] using hkR
    · change fib.map (k ≫ g) y' = z'
      rw [CategoryTheory.Functor.map_comp]
      exact (congrArg (fib.map g) hy').trans hy

/-- Lifting at every geometric site point makes the arrows in the sieve jointly surjective on
the points of the chart. -/
@[blueprint "stack_etale_geometric_points_conservative.sieve_criterion.points_part"]
theorem sieveCriterion_pointsPart {X : StackInGroupoids.{u}}
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (S : Sieve V)
    (hS : ∀ (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor)),
      (∃ x : GeometricPoint X, Nonempty (p.fiber ≅ geometricPointEtaleFiber x.point)) →
      ∀ t : p.fiber.obj V, ∃ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (f : W ⟶ V) (_ : S f) (y : p.fiber.obj W), p.fiber.map f y = t) :
    ∀ t : Points V.V.obj, ∃ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (f : W ⟶ V) (_ : S f) (y : Points W.V.obj),
      Points.map (EtaleSiteHom.φ f).hom y = t := by
  intro t
  classical
  obtain ⟨T, atlas, hatlas⟩ := V.V.property.exists_etaleAtlas
  obtain ⟨i, yAff, hyAff⟩ := exists_affineCover_point_lift hatlas t
  let yT : Points (yoneda.obj T) := Points.map (yoneda.map (T.affineCover.f i)) yAff
  have hyT : Points.map atlas yT = t := by
    dsimp [yT]
    rw [← pointsMap_comp (yoneda.map (T.affineCover.f i)) atlas yAff]
    exact hyAff
  obtain ⟨zRep, hzRep⟩ := Points.exists_rep yT
  obtain ⟨K, hK, ⟨eK⟩⟩ := zRep.isSpecOfField
  let _ : Field K := hK.toField
  let Ω := AlgebraicClosure K
  let SpecΩ : Scheme.{u} := Spec (CommRingCat.of Ω)
  let s : SpecΩ ⟶ T :=
    (yonedaEquiv.symm zRep.x).app (op SpecΩ)
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ eK.inv)
  have hs_point :
      Points.mk ⟨SpecΩ, IsSpecOfField.ofSpec (CommRingCat.of Ω) (Field.toIsField Ω), s⟩ = yT := by
    rw [← hzRep]
    apply Points.sound
    refine ⟨SpecΩ, IsSpecOfField.ofSpec (CommRingCat.of Ω) (Field.toIsField Ω), 𝟙 _,
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ eK.inv, ?_⟩
    exact yonedaEquiv_symm_app_apply zRep.x (op SpecΩ)
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ eK.inv)
  let atlasHom : AlgSpace.ofScheme.obj T ⟶ V.V := ObjectProperty.homMk atlas
  have hatlasEt : IsEtaleSpaceHom atlasHom := isEtaleSpaceHom_of_etaleAtlas atlasHom hatlas
  let T_v : StackInGroupoids.Hom (schemeStack T) X :=
    (CategoryTheory.Pseudofunctor.ofPresheafMap atlasHom.hom).vcomp V.v
  have hT_vEt : IsRepresentableWith (HoldsViaSome @Etale) T_v :=
    compositionRepresentableEtale _ V.v ((isEtaleSpaceHom_iff _).1 hatlasEt) V.isEtale
  let x : GeometricPoint X :=
    { K := Ω
      instField := inferInstance
      instIsAlgClosed := inferInstance
      point := (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp T_v }
  have : IsCofiltered (liftedSmallEtalePoint' s).fiber.Elements :=
    (liftedSmallEtalePoint' s).isCofiltered
  have : InitiallySmall.{u + 1} (liftedSmallEtalePoint' s).fiber.Elements :=
    (liftedSmallEtalePoint' s).initiallySmall
  have hιInitial : (chartPointToFiberElements T_v hT_vEt s).Initial :=
    Functor.initial_of_exists_of_isCofiltered (chartPointToFiberElements T_v hT_vEt s)
      (chartPointToFiberElements_dominance T_v hT_vEt s)
      (fun φ₁ φ₂ => chartPointToFiberElements_equalize T_v hT_vEt s φ₁ φ₂)
  have hCofiltered : IsCofiltered (explicitGeomFiber x.point).Elements :=
    IsCofiltered.of_initial (chartPointToFiberElements T_v hT_vEt s)
  have hInitSmall : InitiallySmall.{u + 1} (explicitGeomFiber x.point).Elements :=
    initiallySmall_of_initial_of_initiallySmall (chartPointToFiberElements T_v hT_vEt s)
  let p : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor) :=
    { fiber := explicitGeomFiber x.point
      isCofiltered := hCofiltered
      initiallySmall := hInitSmall
      jointly_surjective := fun {W} R hR z => by
        obtain ⟨U, g, hg, y, hy⟩ :=
          explicitGeomFiber_jointly_surjective x W R hR W (𝟙 W) z
        exact ⟨U, g, by simpa using hg, y, hy⟩ }
  let tFibV : geometricPointEtaleFiberValue x.point V :=
    { fst := Discrete.mk ()
      snd := ULift.up (Discrete.mk (atlas.app (op SpecΩ) s))
      iso := (V.v.app ⟨op SpecΩ⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun a => ULift.up (Discrete.mk a))
          (congrArg (atlas.app (op SpecΩ)) (Category.id_comp s)))) }
  let tFib : p.fiber.obj V := cast (geometricPointEtaleFiber_obj_eq x.point V).symm tFibV
  obtain ⟨W, f, hfS, y, hy⟩ :=
    hS p ⟨x, ⟨eqToIso ((explicitGeomFiber_eq_functor x.point).trans
      (geometricPointEtaleFiber_eq_functor x.point).symm)⟩⟩ tFib
  let yV : geometricPointEtaleFiberValue x.point W :=
    cast (geometricPointEtaleFiber_obj_eq x.point W) y
  let wY : W.V.obj.obj (op SpecΩ) := yV.snd.down.as
  let yPt : Points W.V.obj :=
    Points.mk ⟨SpecΩ, IsSpecOfField.ofSpec (CommRingCat.of Ω) (Field.toIsField Ω), wY⟩
  refine ⟨W, f, hfS, yPt, ?_⟩
  let z : (geometricPointEtaleFiber x.point).obj W :=
    cast (congrArg (fun F => F.obj W) (geometricPointEtaleFiber_eq_functor x.point).symm) yV
  have hzcast : cast (CategoryTheory.Functor.congr_obj
        (geometricPointEtaleFiber_eq_functor x.point) W) z = yV := by
    show cast (CategoryTheory.Functor.congr_obj (geometricPointEtaleFiber_eq_functor x.point) W)
        (cast (congrArg (fun F => F.obj W)
          (geometricPointEtaleFiber_eq_functor x.point).symm) yV) = yV
    rw [cast_cast]
    rfl
  have hcastW : cast (geometricPointEtaleFiber_obj_eq x.point W) z = yV := by
    show cast (geometricPointEtaleFiber_obj_eq x.point W)
        (cast (congrArg (fun F => F.obj W)
          (geometricPointEtaleFiber_eq_functor x.point).symm) yV) = yV
    rw [cast_cast]
    rfl
  have hsnd : (cast (geometricPointEtaleFiber_obj_eq x.point V)
        ((geometricPointEtaleFiber x.point).map f z)).snd.down.as =
      atlas.app (op SpecΩ) s := by
    have happ : ∀ {α β : Type (u + 1)} (h : α = β) (a : α), (eqToHom h) a = cast h a := by
      intro α β h a
      cases h
      rfl
    have hB : cast (geometricPointEtaleFiber_obj_eq x.point V)
          ((geometricPointEtaleFiber x.point).map f z) =
        geometricPointEtaleFiberMap x.point f yV := by
      have hnat := (eqToHom (geometricPointEtaleFiber_eq_functor x.point)).naturality f
      have h2 := ConcreteCategory.congr_hom hnat z
      simp only [types_comp_apply, CategoryTheory.eqToHom_app, happ] at h2
      rw [hzcast] at h2
      exact h2
    rw [hB]
    have hcast : ∀ {α β : Type (u + 1)} (h : α = β) (a : β), cast h (cast h.symm a) = a := by
      intro α β h a
      cases h
      rfl
    have hyV : geometricPointEtaleFiberMap x.point f yV = tFibV := by
      have h1 := congrArg (cast (geometricPointEtaleFiber_obj_eq x.point V)) hy
      change cast (geometricPointEtaleFiber_obj_eq x.point V) (p.fiber.map f y) =
        cast (geometricPointEtaleFiber_obj_eq x.point V)
          (cast (geometricPointEtaleFiber_obj_eq x.point V).symm tFibV) at h1
      rw [hcast] at h1
      change cast (geometricPointEtaleFiber_obj_eq x.point V) ((explicitGeomFiber x.point).map f y) =
        tFibV at h1
      rw [explicitGeomFiber_cast_map_apply] at h1
      exact h1
    exact congrArg (fun a => a.snd.down.as) hyV
  calc Points.map (EtaleSiteHom.φ f).hom yPt
      = Points.mk ⟨SpecΩ, IsSpecOfField.ofSpec (CommRingCat.of Ω) (Field.toIsField Ω),
          (cast (geometricPointEtaleFiber_obj_eq x.point V)
            ((geometricPointEtaleFiber x.point).map f z)).snd.down.as⟩ := by
        have hpm := geometricPointEtaleFiber_pointsMap x f z
        rw [hcastW] at hpm
        exact hpm
    _ = Points.mk ⟨SpecΩ, IsSpecOfField.ofSpec (CommRingCat.of Ω) (Field.toIsField Ω),
          atlas.app (op SpecΩ) s⟩ := by rw [hsnd]
    _ = Points.map atlas
          (Points.mk ⟨SpecΩ, IsSpecOfField.ofSpec (CommRingCat.of Ω) (Field.toIsField Ω), s⟩) :=
        (Points.map_mk atlas
          ⟨SpecΩ, IsSpecOfField.ofSpec (CommRingCat.of Ω) (Field.toIsField Ω), s⟩).symm
    _ = Points.map atlas yT := congrArg (Points.map atlas) hs_point
    _ = t := hyT

/-- A geometric point obtained from a representable étale chart determines a point of the
small étale site of the stack, with fiber functor the geometric-point lift functor of the
chart point. -/
@[blueprint "HodgeAtoms.Stack.sieveCriterion_pointsPart_point_exists_ofChart"]
theorem sieveCriterion_pointsPart_point_exists_ofChart {X : StackInGroupoids.{u}}
    {T : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack T) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ T) :
    ∃ p : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor),
      Nonempty (p.fiber ≅ geometricPointEtaleFiber
        ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp a)) := by
  let xgeom : GeometricPoint X :=
    { K := Ω
      point := (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp a }
  have hCofilteredLifted : IsCofiltered (liftedSmallEtalePoint' s).fiber.Elements :=
    (liftedSmallEtalePoint' s).isCofiltered
  have hInitSmallLifted : InitiallySmall.{u + 1} (liftedSmallEtalePoint' s).fiber.Elements :=
    (liftedSmallEtalePoint' s).initiallySmall
  have hιInitial : (chartPointToFiberElements a ha s).Initial :=
    Functor.initial_of_exists_of_isCofiltered (chartPointToFiberElements a ha s)
      (chartPointToFiberElements_dominance a ha s)
      (fun φ₁ φ₂ => chartPointToFiberElements_equalize a ha s φ₁ φ₂)
  have hCofiltered : IsCofiltered (explicitGeomFiber xgeom.point).Elements :=
    IsCofiltered.of_initial (chartPointToFiberElements a ha s)
  have hInitSmall : InitiallySmall.{u + 1} (explicitGeomFiber xgeom.point).Elements :=
    initiallySmall_of_initial_of_initiallySmall (chartPointToFiberElements a ha s)
  let p : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor) :=
    { fiber := explicitGeomFiber xgeom.point
      isCofiltered := hCofiltered
      initiallySmall := hInitSmall
      jointly_surjective := fun {W} R hR z => by
        obtain ⟨U, g, hg, y, hy⟩ :=
          explicitGeomFiber_jointly_surjective xgeom W R hR W (𝟙 W) z
        exact ⟨U, g, by simpa using hg, y, hy⟩ }
  refine ⟨p, ⟨?_⟩⟩
  exact eqToIso ((explicitGeomFiber_eq_functor xgeom.point).trans
    (geometricPointEtaleFiber_eq_functor xgeom.point).symm)

/-- The pushforward point of `p` along `g`, built from given étale charts and the
chart square with no flatness hypothesis: its fiber functor is the composite of
the section-pair functor with the fiber at `p`, it is identified with the
geometric-point fiber of the composite point by evaluating section pairs, its
commutative-ring sheaf fiber is identified with the fiber at `p` of the ringed
inverse image, and both identifications compute germs of sections as pullbacks
along section pairs. -/
theorem transportedPoint_sheafFiber_of_charts {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U)
    (η_f : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g))
    (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (htf : t ≫ f = s)
    (ebt : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) :
    ∃ (q : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor))
      (eq : q.fiber ≅ geometricPointEtaleFiber (x.point.vcomp g))
      (E : q.sheafFiber (A := CommRingCat.{u + 1}) ≅
        Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism g hX hX').geometric ⋙
          p.sheafFiber (A := CommRingCat.{u + 1}))
      (hq : q.fiber = sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1))),
      (∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W')),
        cast (congrArg (fun F => F.obj W) (geometricPointEtaleFiber_eq_functor (x.point.vcomp g)))
            (eq.hom.app W (cast (congrArg (fun F => F.obj W) hq.symm)
              (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))) =
          { fst := Discrete.mk ()
            snd := ULift.up (Discrete.mk (sp.1.hom.app (op (Spec (CommRingCat.of x.K)))
              ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).snd.down.as)))
            iso := (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
                ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).iso ≪≫ (W'.v.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
                  (eqToIso (ULift.up_down ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).snd)).symm)) ≪≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2
                  ⟨op (Spec (CommRingCat.of x.K))⟩)).app
                (ULift.up (Discrete.mk ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).snd.down.as)))).symm }) ∧
      (∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W'))
        (r : (structurePresheaf X.toSchPseudofunctor).obj (op W)),
        (((p.sheafFiber (A := CommRingCat.{u + 1})).map
            (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom)
          ((E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom
            (q.toPresheafFiber W
              (cast (congrArg (fun F => F.obj W) hq.symm)
                (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))
              (structureSheafCommRing X.toSchPseudofunctor).obj
              (((CategoryTheory.toSheafify (etaleTopology X.toSchPseudofunctor)
                (structurePresheaf X.toSchPseudofunctor)).app (op W)).hom r))) =
          (p.toPresheafFiber W' z (structureSheafCommRing X'.toSchPseudofunctor).obj).hom
            ((sectionwiseValue g hX hX' W r).hom.app (op W') sp)) := by
  let q := pushforwardPoint g hX hX' p x e a ha b hb f η_f s t htf ebt
  have hq : q.fiber = sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1)) := rfl
  let eqIso := evalNatIso g hX hX' p x e a ha b hb f η_f s t htf ebt ≪≫
    eqToIso ((explicitGeomFiber'_eq_functor (x.point.vcomp g)).trans
      (geometricPointEtaleFiber_eq_functor (x.point.vcomp g)).symm)
  obtain ⟨E, hE⟩ := transportedPoint_ringGerm g hX hX' p q hq
  refine ⟨q, eqIso, E, hq, ?_, hE⟩
  · intro W W' z sp
    have HcastX : ∀ {F G : AlgebraicSpaceEtaleObject X.toSchPseudofunctor ⥤ Type (u + 1)}
        (h : F = G) (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (β : F.obj W),
        cast (congrArg (fun K => K.obj W) h) β = (eqToIso h).hom.app W β := by
      rintro _ _ rfl _ β
      rfl
    have HcastX' : ∀ {F G : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor ⥤ Type (u + 1)}
        (h : F = G) (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (β : F.obj W'),
        cast (congrArg (fun K => K.obj W') h) β = (eqToIso h).hom.app W' β := by
      rintro _ _ rfl _ β
      rfl
    have HtransX : ∀ {F G H : AlgebraicSpaceEtaleObject X.toSchPseudofunctor ⥤ Type (u + 1)}
        (i : F ≅ G) (j : G ≅ H) (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (β : F.obj W),
        (i ≪≫ j).hom.app W β = j.hom.app W (i.hom.app W β) := by
      intro _ _ _ _ _ _ _
      rfl
    have HtransX' : ∀ {F G H : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor ⥤ Type (u + 1)}
        (i : F ≅ G) (j : G ≅ H) (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
        (β : F.obj W'),
        (i ≪≫ j).hom.app W' β = j.hom.app W' (i.hom.app W' β) := by
      intro _ _ _ _ _ _ _
      rfl
    have Heval : ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (β : (p.sheafFiber (A := Type (u + 1))).obj ((sectionPairFunctor g hX hX').obj W)),
        (evalNatIso g hX hX' p x e a ha b hb f η_f s t htf ebt).hom.app W β =
          cast (geometricPointEtaleFiber_obj_eq (x.point.vcomp g) W).symm
            (evalSectionPairGerm g hX hX' p x e W β) := by
      intro W β
      have happIso : ∀ {F G : AlgebraicSpaceEtaleObject X.toSchPseudofunctor ⥤ Type (u + 1)}
          (h : F = G) (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (a : F.obj W),
          (eqToIso h).hom.app W a = cast (congrArg (fun K => K.obj W) h) a := by
        intro F G h W a
        cases h
        rfl
      show (eqToIso (explicitGeomFiber'_eq_functor (x.point.vcomp g)).symm).hom.app W
          (evalSectionPairGerm g hX hX' p x e W β) = _
      rw [happIso]
    have ht : cast (congrArg (fun F => F.obj W')
          (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)
        = (e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point)).hom.app W' z := by
      rw [HcastX', HtransX']
    have hα : cast (congrArg (fun F => F.obj W) hq.symm)
          (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)
        = p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp := rfl
    have heqIso : eqIso = evalNatIso g hX hX' p x e a ha b hb f η_f s t htf ebt ≪≫
        eqToIso ((explicitGeomFiber'_eq_functor (x.point.vcomp g)).trans
          (geometricPointEtaleFiber_eq_functor (x.point.vcomp g)).symm) := rfl
    have stepCast : cast (congrArg (fun F => F.obj W)
          (geometricPointEtaleFiber_eq_functor (x.point.vcomp g)))
          (eqIso.hom.app W (cast (congrArg (fun F => F.obj W) hq.symm)
            (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)))
        = (eqToIso (geometricPointEtaleFiber_eq_functor (x.point.vcomp g))).hom.app W
          (eqIso.hom.app W (cast (congrArg (fun F => F.obj W) hq.symm)
            (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))) :=
      HcastX _ W _
    have stepTrans : eqIso.hom.app W (cast (congrArg (fun F => F.obj W) hq.symm)
          (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))
        = (eqToIso ((explicitGeomFiber'_eq_functor (x.point.vcomp g)).trans
            (geometricPointEtaleFiber_eq_functor (x.point.vcomp g)).symm)).hom.app W
          ((evalNatIso g hX hX' p x e a ha b hb f η_f s t htf ebt).hom.app W
            (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)) := by
      erw [heqIso, HtransX, hα]
    have stepEval : (evalNatIso g hX hX' p x e a ha b hb f η_f s t htf ebt).hom.app W
          (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)
        = cast (geometricPointEtaleFiber_obj_eq (x.point.vcomp g) W).symm
          (evalSectionPairGerm g hX hX' p x e W
            (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)) :=
      Heval W _
    have stepCancel : (eqToIso (geometricPointEtaleFiber_eq_functor (x.point.vcomp g))).hom.app W
          ((eqToIso ((explicitGeomFiber'_eq_functor (x.point.vcomp g)).trans
              (geometricPointEtaleFiber_eq_functor (x.point.vcomp g)).symm)).hom.app W
            (cast (geometricPointEtaleFiber_obj_eq (x.point.vcomp g) W).symm
              (evalSectionPairGerm g hX hX' p x e W
                (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))))
        = evalSectionPairGerm g hX hX' p x e W
          (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp) := by
      simp only [← HcastX, cast_cast]
      rfl
    erw [ht, stepCast, stepTrans, stepEval, stepCancel]
    exact evalSectionPairGerm_toPresheafFiber g hX hX' p x e W W' z sp

end HodgeAtoms.Stack
