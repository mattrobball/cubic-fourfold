module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.basic_setup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_functor
public import TauCeti.CategoryTheory.Sites.Sieves.Basic
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.Analysis.Complex.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v u₂ v₂ w

/-- A topology induced along an equivalence of categories from a topology with
cofinal small covers has cofinal small covers: transport the base family along
the equivalence; membership is detected by pushforward. -/
theorem hasCofinalSmallCovers_inducedTopology_of_equivalence {C : Type u} [Category.{v} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [F.IsEquivalence]
    (K : GrothendieckTopology D) [K.HasCofinalSmallCovers.{w}] :
    (F.inducedTopology K).HasCofinalSmallCovers.{w} where
  exists_ofArrows_mem X := by
    obtain ⟨ι, Y, f, hf⟩ :=
      GrothendieckTopology.HasCofinalSmallCovers.exists_ofArrows_mem.{w} (J := K) (F.obj X)
    refine ⟨ι, fun i => F.objPreimage (Y i),
      fun i => F.preimage ((F.objObjPreimageIso (Y i)).hom ≫ f i), fun R hR => ?_⟩
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense] at hR ⊢
    have hcov := hf _ hR
    refine K.superset_covering ((Sieve.ofArrows_le_iff).2 (fun ⟨i, hi⟩ => ?_)) hcov
    have hg : F.map (F.preimage ((F.objObjPreimageIso (Y i)).hom ≫ f i)) =
        (F.objObjPreimageIso (Y i)).hom ≫ f i := F.map_preimage _
    have hmemR : R.arrows (F.preimage ((F.objObjPreimageIso (Y i)).hom ≫ f i)) := by
      obtain ⟨Z, a, c, ha, hfi⟩ := hi
      have hgi : F.preimage ((F.objObjPreimageIso (Y i)).hom ≫ f i) =
          F.preimage ((F.objObjPreimageIso (Y i)).hom ≫ c) ≫ a := by
        apply F.map_injective
        rw [F.map_preimage, F.map_comp, F.map_preimage, hfi, ← Category.assoc]
      rw [hgi]
      exact R.downward_closed ha _
    have hmem : ((Sieve.ofArrows
        (fun i : {j // R.arrows (F.preimage ((F.objObjPreimageIso (Y j)).hom ≫ f j))}
          => F.objPreimage (Y i.1))
        (fun i => F.preimage ((F.objObjPreimageIso (Y i.1)).hom ≫ f i.1))).functorPushforward F)
        (F.map (F.preimage ((F.objObjPreimageIso (Y i)).hom ≫ f i))) :=
      Sieve.image_mem_functorPushforward F _
        ((Sieve.mem_ofArrows_iff _ _ _).2 ⟨⟨i, hmemR⟩, 𝟙 _, (Category.id_comp _).symm⟩)
    have hcomp := (Sieve.functorPushforward F _).downward_closed hmem
      (F.objObjPreimageIso (Y i)).inv
    rwa [hg, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hcomp

/-- On a site with cofinal 0-small covers, every fibre of the abelian quotient
stack of 0-small sheaves of abelian groups is locally 0-small. -/
theorem abelianQuotientStack_locallySmall {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [J.HasCofinalSmallCovers.{0}]
    (A B : Sheaf J AddCommGrpCat.{0}) (d : A ⟶ B) (U : Cᵒᵖ) :
    LocallySmall.{0} ((abelianQuotientStack J A B d).obj ⟨U⟩) :=
  SmoothAmbientConeQuotient.sliceQuotientObjects_locallySmall J A B d U.unop

/-- Hom-shrinking a groupoid-valued pseudofunctor keeps groupoid fibres. -/
theorem shrinkHoms_isGroupoid_of_isGroupoid {C : Type u} [Category.{v} C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₂, u₂})
    [∀ x : LocallyDiscrete Cᵒᵖ, LocallySmall.{0} (P.obj x)]
    [∀ x : LocallyDiscrete Cᵒᵖ, IsGroupoid (P.obj x)] (x : LocallyDiscrete Cᵒᵖ) :
    IsGroupoid ((Pseudofunctor.shrinkHoms.{0} P).obj x) := by
  refine ⟨fun {a b} f => ?_⟩
  have hIso : IsIso ((ShrinkHoms.inverse.{0} (P.obj x)).map f) :=
    @IsGroupoid.all_isIso _ _ _ _ _ ((ShrinkHoms.inverse.{0} (P.obj x)).map f)
  let gInv := @inv _ _ _ _ ((ShrinkHoms.inverse.{0} (P.obj x)).map f) hIso
  refine ⟨⟨(ShrinkHoms.functor.{0} (P.obj x)).map gInv, ?_, ?_⟩⟩
  · apply (ShrinkHoms.inverse.{0} (P.obj x)).map_injective
    erw [CategoryTheory.Functor.map_comp, shrinkHoms_inverse_map_functor_map]
    exact (@IsIso.hom_inv_id _ _ _ _ _ hIso).trans (CategoryTheory.Functor.map_id _ _).symm
  · apply (ShrinkHoms.inverse.{0} (P.obj x)).map_injective
    erw [CategoryTheory.Functor.map_comp, shrinkHoms_inverse_map_functor_map]
    exact (@IsIso.inv_hom_id _ _ _ _ _ hIso).trans (CategoryTheory.Functor.map_id _ _).symm

local notation "CSpec" => Spec (CommRingCat.of ℂ)

/-- The slice functor from the Grothendieck construction of `h_T` to schemes
over `T.left` is an equivalence of categories. -/
theorem bigSiteSliceFunctor_isEquivalence (T : Over CSpec) :
    (bigSiteSliceFunctor T).IsEquivalence := by
  haveI : (bigSiteSliceFunctor T).Faithful := by
    constructor
    intro X Y φ ψ h
    have hleft := congrArg (fun u => u.left) h
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _
      (Over.OverMorphism.ext hleft) (Subsingleton.elim _ _)
  haveI : (bigSiteSliceFunctor T).Full := by
    constructor
    intro X Y g
    have hg : g.left ≫ (pt (yoneda.obj T) Y.fiber).left =
        (pt (yoneda.obj T) X.fiber).left := Over.w g
    have h1 : (pt (yoneda.obj T) Y.fiber).left ≫ T.hom = Y.base.hom :=
      Over.w (pt (yoneda.obj T) Y.fiber)
    have h2 : (pt (yoneda.obj T) X.fiber).left ≫ T.hom = X.base.hom :=
      Over.w (pt (yoneda.obj T) X.fiber)
    have hw : g.left ≫ Y.base.hom = X.base.hom := by
      rw [← h1, ← Category.assoc, hg, h2]
    refine ⟨⟨(Over.homMk (U := X.base) (V := Y.base) g.left hw), eqToHom ?_⟩, ?_⟩
    · have hz : ∀ z : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op X.base⟩,
          z = ⟨⟨pt (yoneda.obj T) z⟩⟩ := fun z => by
        obtain ⟨⟨a⟩⟩ := z
        rfl
      have e1 : (Over.homMk (U := X.base) (V := Y.base) g.left hw) ≫
            pt (yoneda.obj T) Y.fiber = pt (yoneda.obj T) X.fiber :=
        Over.OverMorphism.ext hg
      have h2 : ∀ z : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op Y.base⟩,
          ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).map
            (Over.homMk (U := X.base) (V := Y.base) g.left hw).op.toLoc).toFunctor.obj z =
            ⟨⟨(Over.homMk (U := X.base) (V := Y.base) g.left hw) ≫
              pt (yoneda.obj T) z⟩⟩ := fun z => by
        obtain ⟨⟨b⟩⟩ := z
        rfl
      rw [h2, e1]
      exact (hz X.fiber).symm
    · apply Over.OverMorphism.ext
      rfl
  haveI : (bigSiteSliceFunctor T).EssSurj := by
    constructor
    intro Y
    exact ⟨⟨Over.mk (Y.hom ≫ T.hom), ⟨⟨Over.homMk Y.hom rfl⟩⟩⟩, ⟨Iso.refl Y⟩⟩
  exact {}

/-- Composing a sieve with the slice functor and then `Over.map T.hom` is the
pushforward along the total-category projection, transported along the
identification of the two base objects. -/
theorem bigSite_pushforward_comp_map (T : Over CSpec)
    (X : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).CoGrothendieck) (S : Sieve X) :
    S.functorPushforward
        (Pseudofunctor.CoGrothendieck.forget
          (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T))) =
      ((S.functorPushforward (bigSiteSliceFunctor T)).functorPushforward
        (Over.map T.hom)).pullback
          (eqToHom ((show (Over.map T.hom).obj ((bigSiteSliceFunctor T).obj X) = X.base from by
            show Over.mk ((pt (yoneda.obj T) X.fiber).left ≫ T.hom) = X.base
            rw [Over.w (pt (yoneda.obj T) X.fiber)]; rfl).symm)) := by
  have hobj : ∀ Z : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).CoGrothendieck,
      (Over.map T.hom).obj ((bigSiteSliceFunctor T).obj Z) = Z.base := by
    intro Z
    show Over.mk ((pt (yoneda.obj T) Z.fiber).left ≫ T.hom) = Z.base
    rw [Over.w (pt (yoneda.obj T) Z.fiber)]; rfl
  have hmapd : ∀ {Z X' : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).CoGrothendieck}
      (d : Z ⟶ X'),
      (Over.map T.hom).map ((bigSiteSliceFunctor T).map d) =
        eqToHom (hobj Z) ≫ d.base ≫ eqToHom (hobj X').symm := by
    intro Z X' d
    apply Over.OverMorphism.ext
    show d.base.left = (eqToHom (hobj Z)).left ≫ d.base.left ≫
      (eqToHom (hobj X').symm).left
    rw [Over.eqToHom_left, Over.eqToHom_left]
    simp [hobj, CategoryTheory.eqToHom_refl]
  have hfd : ∀ {Z X' : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).CoGrothendieck}
      (d : Z ⟶ X'), (Pseudofunctor.CoGrothendieck.forget
        (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T))).map d = d.base :=
    fun d => rfl
  ext W g
  constructor
  · rintro ⟨Z, a, d, hd, rfl⟩
    refine ⟨(bigSiteSliceFunctor T).obj Z, (bigSiteSliceFunctor T).map a,
      d ≫ eqToHom (hobj Z).symm, ⟨Z, a, 𝟙 _, hd, by simp⟩, ?_⟩
    simp only [hmapd]
    let d' : W ⟶ Z.base := d
    have hclean : ((d' ≫ a.base) ≫ eqToHom (hobj X).symm =
        (d' ≫ eqToHom (hobj Z).symm) ≫
          eqToHom (hobj Z) ≫ a.base ≫ eqToHom (hobj X).symm) := by
      rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, CategoryTheory.eqToHom_refl,
        Category.id_comp]
    exact hclean
  · intro h
    obtain ⟨Y, f, a, ⟨Z, d, c, hd, rfl⟩, heq⟩ := h
    refine ⟨Z, d, a ≫ (Over.map T.hom).map c ≫ eqToHom (hobj Z), hd, ?_⟩
    have hg : g = (a ≫ (Over.map T.hom).map (c ≫ (bigSiteSliceFunctor T).map d)) ≫
        eqToHom (hobj X) := by
      rw [← heq]
      let g' : W ⟶ X.base := g
      have hclean : ((g' ≫ eqToHom (hobj X).symm) ≫ eqToHom (hobj X) =
          g') := by
        rw [Category.assoc, eqToHom_trans, CategoryTheory.eqToHom_refl, Category.comp_id]
      exact hclean.symm
    rw [hg]
    have hclean : (a ≫ (Over.map T.hom).map (c ≫ (bigSiteSliceFunctor T).map d)) ≫
          eqToHom (hobj X) =
        (a ≫ (Over.map T.hom).map c ≫ eqToHom (hobj Z)) ≫ d.base := by
      rw [Functor.map_comp, hmapd, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, Category.assoc, eqToHom_trans, CategoryTheory.eqToHom_refl,
        Category.comp_id]
    exact hclean

/-- The induced topology on the Grothendieck construction of `h_T` is induced
along the slice functor from the big fppf topology over `T.left`. -/
theorem bigSiteTopology_eq_induced (T : Over CSpec) :
    (Pseudofunctor.CoGrothendieck.forget
        (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T))).inducedTopology
        (Scheme.fppfTopology.over CSpec) =
      (bigSiteSliceFunctor T).inducedTopology (Scheme.fppfTopology.over T.left) := by
  haveI : (bigSiteSliceFunctor T).IsEquivalence := bigSiteSliceFunctor_isEquivalence T
  ext X S
  rw [cotangentForget_mem_inducedTopology_iff,
    Functor.mem_inducedTopology_iff_of_isCoverDense,
    bigSite_pushforward_comp_map]
  have hS0 : S.functorPushforward (bigSiteSliceFunctor T) =
      (Sieve.overEquiv ((bigSiteSliceFunctor T).obj X)).symm
        (Sieve.overEquiv ((bigSiteSliceFunctor T).obj X)
          (S.functorPushforward (bigSiteSliceFunctor T))) :=
    (OrderIso.symm_apply_apply _ _).symm
  have key : (S.functorPushforward (bigSiteSliceFunctor T)) ∈
        (Scheme.fppfTopology.over T.left) ((bigSiteSliceFunctor T).obj X) ↔
      ((S.functorPushforward (bigSiteSliceFunctor T)).functorPushforward
        (Over.map T.hom)) ∈ (Scheme.fppfTopology.over CSpec)
        ((Over.map T.hom).obj ((bigSiteSliceFunctor T).obj X)) := by
    rw [hS0, Sieve.functorPushforward_over_map,
      GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
      OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    exact Iff.rfl
  rw [key]
  constructor
  · intro h
    have h2 := (Scheme.fppfTopology.over CSpec).pullback_stable
      (eqToHom (show (Over.map T.hom).obj ((bigSiteSliceFunctor T).obj X) = X.base from by
        show Over.mk ((pt (yoneda.obj T) X.fiber).left ≫ T.hom) = X.base
        rw [Over.w (pt (yoneda.obj T) X.fiber)]; rfl)) h
    simpa [← Sieve.pullback_comp, eqToHom_trans_assoc, CategoryTheory.eqToHom_refl, Sieve.pullback_id] using h2
  · intro h
    exact (Scheme.fppfTopology.over CSpec).pullback_stable _ h

/-- The induced topology on the Grothendieck construction of `h_T` from the big
fppf topology over `Spec C` has cofinal 0-small covers. -/
instance bigSite_hasCofinalSmallCovers (T : Over CSpec) :
    ((Pseudofunctor.CoGrothendieck.forget
        (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T))).inducedTopology
      (Scheme.fppfTopology.over CSpec)).HasCofinalSmallCovers.{0} := by
  haveI : (bigSiteSliceFunctor T).IsEquivalence := bigSiteSliceFunctor_isEquivalence T
  rw [bigSiteTopology_eq_induced]
  exact hasCofinalSmallCovers_inducedTopology_of_equivalence _ _

end HodgeAtoms.Stack
