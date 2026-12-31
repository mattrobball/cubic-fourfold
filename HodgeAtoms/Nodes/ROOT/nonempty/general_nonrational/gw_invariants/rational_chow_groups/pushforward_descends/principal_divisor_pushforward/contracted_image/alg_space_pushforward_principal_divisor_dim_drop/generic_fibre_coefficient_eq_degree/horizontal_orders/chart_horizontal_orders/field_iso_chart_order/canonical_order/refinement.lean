module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.Topology.Sober
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_swap_naturality
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory WithZero Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Precomposition with an isomorphism of scheme presheaves preserves representability with
flat projections. -/
private lemma isRepresentableWith_flat_precomp_iso
    {G : SchPseudofunctor.{u}} {P Q : SchemePresheaf.{u}}
    (e : P ≅ Q) {f : (Pseudofunctor.ofPresheaf.{u + 1} Q).StrongTrans G}
    (hf : IsRepresentableWith (HoldsViaSome @Flat) f) :
    IsRepresentableWith (HoldsViaSome @Flat)
      ((HodgeAtoms.Stack.ofPresheafHom e.hom).vcomp f) := by
  haveI hEe : ∀ b, ((HodgeAtoms.Stack.ofPresheafHom e.hom).app b).toFunctor.IsEquivalence := by
    intro b
    have hbij : Function.Bijective (e.hom.app b.as) := by
      constructor
      · intro x y hxy
        have h := congrArg (e.inv.app b.as) hxy
        have hleft : e.inv.app b.as (e.hom.app b.as x) = x := by
          have h' := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id b.as) x
          simpa using h'
        have hright : e.inv.app b.as (e.hom.app b.as y) = y := by
          have h' := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id b.as) y
          simpa using h'
        rw [hleft, hright] at h
        exact h
      · intro y
        refine ⟨e.inv.app b.as y, ?_⟩
        have h' := ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id b.as) y
        simpa using h'
    refine
      { faithful := inferInstance
        full := (Pseudofunctor.full_ofPresheafMap_app_iff e.hom b).mpr hbij.1
        essSurj := ⟨fun y => ?_⟩ }
    obtain ⟨x, hx⟩ := hbij.2 y.down.as
    refine ⟨(show ULift.{u + 1} (Discrete (P.obj b.as)) from ⟨⟨x⟩⟩), ?_⟩
    exact ⟨Pseudofunctor.ofPresheaf.isoMk hx⟩
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    (HodgeAtoms.Stack.ofPresheafHom e.hom)
  have h := IsRepresentableWith.comp_equivalence E hf
  rwa [CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h

/-- The generic-point morphism `Spec K(B) ⟶ B` followed by an open immersion into an algebraic
space is representable by algebraic spaces with flat projections. -/
private lemma isRepresentableWith_flat_genericResidueField
    {K : Type u} [Field K]
    (M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (B : Scheme.{u}) [IsIntegral B] (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hjB_open : (@IsOpenImmersion).presheaf jB) :
    IsRepresentableWith (HoldsViaSome @Flat)
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)) := by
  classical
  let fromSpec : Spec (B.residueField (genericPoint B)) ⟶ B :=
    B.fromSpecResidueField (genericPoint B)
  haveI : Flat fromSpec := by
    dsimp [fromSpec]
    infer_instance
  have hfrom : IsRepresentableWith (HoldsViaSome @Flat)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map fromSpec)) :=
    HodgeAtoms.Stack.schemeStackMap_representableFlat fromSpec
  have hjB_etale : MorphismProperty.presheaf @Etale jB := by
    refine MorphismProperty.relative_monotone
      (P := @IsOpenImmersion) (P' := @Etale) ?_ jB hjB_open
    intro X Y f hf
    haveI := hf
    infer_instance
  have hjB_rep_etale : IsRepresentableWith (HoldsViaSome @Etale)
      (HodgeAtoms.Stack.ofPresheafHom jB) :=
    HodgeAtoms.Stack.isRepresentableEtale_of_presheaf (W := M₂.left) jB hjB_etale
  have hjB_rep_flat : IsRepresentableWith (HoldsViaSome @Flat)
      (HodgeAtoms.Stack.ofPresheafHom jB) := by
    refine ⟨hjB_rep_etale.1, hjB_rep_etale.2.1, ?_⟩
    intro T t
    obtain ⟨R, hR⟩ := hjB_rep_etale.2.2 T t
    refine ⟨R, ?_⟩
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
    refine (holdsViaSome_iff_exists R.toBase).mpr ⟨π, ?_⟩
    haveI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    infer_instance
  have hcomp : IsRepresentableWith (HoldsViaSome @Flat)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map fromSpec)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom jB)) :=
    compositionRepresentable_of_comp (P₁ := @Flat) (P₂ := @Flat) (P₃ := @Flat)
      (fun k l hk hl => MorphismProperty.comp_mem @Flat k l hk hl)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map fromSpec))
      (HodgeAtoms.Stack.ofPresheafHom jB) hfrom hjB_rep_flat
  exact isRepresentableWith_of_iso
    (Pseudofunctor.ofPresheafMapComp.{u + 1} (yoneda.map fromSpec) jB).symm hcomp

/-- The first projection `h_F ⟶ S` of the represented 2-fibre product, transported along an
isomorphism `e : yoneda.obj F ≅ R.space`. -/
private noncomputable def firstProjectionMap {S : StackInGroupoids.{u}} {F : Scheme.{u}}
    {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {f : S.toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) (e : yoneda.obj F ≅ R.space) :
    StackInGroupoids.Hom (schemeStack F) S :=
  (HodgeAtoms.Stack.ofPresheafHom e.hom).vcomp
    (R.bicategoricalEquivalence.hom.vcomp
      (TauCeti.Stack.twoFiberProduct.fst _ _))

private lemma firstProjectionMap_point {S : StackInGroupoids.{u}} {F : Scheme.{u}}
    {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {f : S.toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) (e : yoneda.obj F ≅ R.space) (y : F) :
    StackPoints.ofScheme (firstProjectionMap R e) y =
      StackPoints.ofObj (R.objOf (e.hom.app (op F) (𝟙 F))).fst y := by
  rw [StackPoints.ofScheme_eq_ofObj]
  have hobj : ((firstProjectionMap R e).app (.mk (op F))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (F ⟶ F)) from ⟨⟨𝟙 F⟩⟩) =
      (R.objOf (e.hom.app (op F) (𝟙 F))).fst := by
    have h := SpaceRep.bicategoricalEquivalence_hom_app_obj R (op F)
      (show ULift.{u + 1} (Discrete (R.space.obj (op F))) from
        ⟨⟨e.hom.app (op F) (𝟙 F)⟩⟩)
    change ((R.bicategoricalEquivalence.hom.app ⟨op F⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op F))) from
        ⟨⟨e.hom.app (op F) (𝟙 F)⟩⟩)).fst = _
    rw [h]
    rfl
  exact congrArg (fun z => StackPoints.ofObj z y) hobj

/-- Common refinement of an étale chart and a flat representable morphism of stacks: the
2-fibre product is represented on an étale presentation by a scheme `W` with `π_F` étale,
`π_U` flat, a point over the given points, and modifications identifying both composites. -/
private lemma exists_flat_etale_refinement
    {S : StackInGroupoids.{u}} {U F : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) S)
    (Φ : StackInGroupoids.Hom (schemeStack F) S)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hΦ : IsRepresentableWith (HoldsViaSome @Flat) Φ)
    (u : U) (x : F) (hxy : StackPoints.ofScheme p u = StackPoints.ofScheme Φ x) :
    ∃ (W : Scheme.{u}) (πF : W ⟶ F) (πU : W ⟶ U) (w : W)
      (r : StackInGroupoids.Hom (schemeStack W) S),
      Etale πF ∧ Flat πU ∧ πU w = u ∧ πF w = x ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification r
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πF)).vcomp Φ)) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification r
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πU)).vcomp p)) := by
  classical
  -- The two representations of the common 2-fibre product: `O` from the étale chart, `O'`
  -- the swap on the same algebraic space, and `R'` from the flat projection.
  obtain ⟨O, π, hb₁⟩ := hEt.2.2 F Φ
  let b₁ : π.U ⟶ F := yoneda.preimage (π.a ≫ O.toBase)
  have hb₁_eq : yoneda.map b₁ = π.a ≫ O.toBase := yoneda.map_preimage _
  let swapFunctor : ∀ (b₀ : Scheme.{u}ᵒᵖ),
      CategoricalPullback (p.app ⟨b₀⟩).toFunctor (Φ.app ⟨b₀⟩).toFunctor ⥤
        CategoricalPullback (Φ.app ⟨b₀⟩).toFunctor (p.app ⟨b₀⟩).toFunctor := fun b₀ =>
    ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p Φ).app ⟨b₀⟩).toFunctor
  have swapIsEquiv : ∀ (b₀ : Scheme.{u}ᵒᵖ), (swapFunctor b₀).IsEquivalence := fun b₀ =>
    TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} p Φ ⟨b₀⟩
  have swapNat : ∀ {b₀ b₁' : Scheme.{u}ᵒᵖ} (u : b₀ ⟶ b₁'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p Φ u ⋙ swapFunctor b₁' ≅
        swapFunctor b₀ ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} Φ p u :=
    fun {b₀ b₁'} u => (pointedEtaleChartRefinementSwapNaturality p Φ u).choose
  let O' : SpaceRep Φ p :=
    { space := O.space
      isAlgebraicSpace := O.isAlgebraicSpace
      equiv := fun b₀ => O.equiv b₀ ⋙ swapFunctor b₀
      isEquivalence := fun b₀ =>
        @Functor.isEquivalence_trans _ _ _ _ _ _ (O.equiv b₀) (swapFunctor b₀)
          (O.isEquivalence b₀) (swapIsEquiv b₀)
      naturality := fun {b₀ b₁'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (O.naturality u) (swapFunctor b₁') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (O.equiv b₀) (swapNat u) ≪≫
          (Functor.associator _ _ _).symm }
  obtain ⟨R', π₀, ha₀⟩ := hΦ.2.2 U p
  obtain ⟨eSpace, heSpace⟩ := space_representation_iso_over_base R' O'
  let π' : EtalePresentation O.space :=
    ⟨π₀.U, π₀.a ≫ eSpace.hom, π₀.isEtaleAtlas.comp_iso eSpace⟩
  have hπ'_eq : π'.a ≫ O'.toBase = π₀.a ≫ R'.toBase := by
    simp [π', Category.assoc, heSpace]
  let a₂ : π'.U ⟶ U := yoneda.preimage (π'.a ≫ O'.toBase)
  have ha₂ : Flat a₂ := by
    change Flat (yoneda.preimage (π'.a ≫ O'.toBase))
    rw [hπ'_eq]
    exact ha₀
  have ha₂_eq : yoneda.map a₂ = π'.a ≫ O'.toBase := yoneda.map_preimage _
  -- Pull the two étale atlases back to a scheme `W` over `O.space`.
  let hrep := π.isEtaleAtlas.relativelyRepresentable
  let W : Scheme.{u} := hrep.pullback π'.a
  let f₁ : W ⟶ π.U := hrep.fst' π'.a
  let f₂ : W ⟶ π'.U := hrep.snd π'.a
  have hsq : IsPullback (yoneda.map f₁) (yoneda.map f₂) π.a π'.a := hrep.isPullback' π'.a
  have hf₂ : Etale f₂ := π.isEtaleAtlas.etale_snd π'.a
  have hf₁ : Etale f₁ := π'.isEtaleAtlas.etale.property π.a (yoneda.map f₂) f₁ hsq.flip
  have hf₁_surj : Surjective f₁ :=
    π'.isEtaleAtlas.surjective.property π.a (yoneda.map f₂) f₁ hsq.flip
  let πU : W ⟶ U := f₂ ≫ a₂
  let πF : W ⟶ F := f₁ ≫ b₁
  have hπU : Flat πU := by
    haveI : Etale f₂ := hf₂
    haveI : Flat a₂ := ha₂
    exact inferInstance
  have hπF : Etale πF := by
    haveI : Etale f₁ := hf₁
    haveI : Etale b₁ := hb₁
    exact inferInstance
  let φ : yoneda.obj W ⟶ O.space := yoneda.map f₁ ≫ π.a
  have hφ_F : φ ≫ O.toBase = yoneda.map πF := by
    rw [show φ = yoneda.map f₁ ≫ π.a from rfl, Category.assoc, ← hb₁_eq,
      ← Functor.map_comp]
  have hφ_U : φ ≫ O'.toBase = yoneda.map πU := by
    calc
      φ ≫ O'.toBase = (yoneda.map f₁ ≫ π.a) ≫ O'.toBase := rfl
      _ = (yoneda.map f₂ ≫ π'.a) ≫ O'.toBase := by rw [hsq.w]
      _ = yoneda.map f₂ ≫ (π'.a ≫ O'.toBase) := Category.assoc _ _ _
      _ = yoneda.map f₂ ≫ yoneda.map a₂ := by rw [← ha₂_eq]
      _ = yoneda.map πU := (Functor.map_comp _ _ _).symm
  -- Lift the common field-valued point to a point `w` of `W`.
  obtain ⟨L, hL, iU, jV, hiU, hjV, ⟨eL⟩⟩ :=
    pointedEtaleChartRefinementCommonFieldPoint p Φ u x hxy
  let cL : CategoricalPullback (p.app ⟨op L⟩).toFunctor (Φ.app ⟨op L⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk iU), ULift.up (Discrete.mk jV), eL⟩
  have : (O.equiv (op L)).IsEquivalence := O.isEquivalence (op L)
  obtain ⟨z_obj, ⟨hz_iso⟩⟩ := Functor.EssSurj.mem_essImage (F := O.equiv (op L)) cL
  let z : O.space.obj (op L) := pt O.space z_obj
  have hz_iso' : (O.equiv (op L)).obj (ULift.up (Discrete.mk z)) ≅ cL := hz_iso
  have hz_F : O.toBase.app (op L) z = jV := hom_eq (yoneda.obj F) hz_iso'.hom.snd
  have hz_U : O'.toBase.app (op L) z = iU := hom_eq (yoneda.obj U) hz_iso'.hom.fst
  let g : yoneda.obj L ⟶ O.space := yonedaEquiv.symm z
  have hg_F : g ≫ O.toBase = yoneda.map jV := by
    apply yonedaEquiv.injective
    change O.toBase.app (op L) (g.app (op L) (𝟙 L)) = 𝟙 L ≫ jV
    have hg0 : g.app (op L) (𝟙 L) = z := by simp [g, yonedaEquiv]
    rw [hg0, hz_F, Category.id_comp]
  have hg_U : g ≫ O'.toBase = yoneda.map iU := by
    apply yonedaEquiv.injective
    change O'.toBase.app (op L) (g.app (op L) (𝟙 L)) = 𝟙 L ≫ iU
    have hg0 : g.app (op L) (𝟙 L) = z := by simp [g, yonedaEquiv]
    rw [hg0, hz_U, Category.id_comp]
  let P₁ : Scheme.{u} := hrep.pullback g
  let t₁ : P₁ ⟶ π.U := hrep.fst' g
  let s₁ : P₁ ⟶ L := hrep.snd g
  have hs₁ : Surjective s₁ := π.isEtaleAtlas.surjective_snd g
  have hsq₁ : IsPullback (yoneda.map t₁) (yoneda.map s₁) π.a g := hrep.isPullback' g
  let a₁ : π.U ⟶ U := yoneda.preimage (π.a ≫ O'.toBase)
  have ha₁_eq : yoneda.map a₁ = π.a ≫ O'.toBase := yoneda.map_preimage _
  have ha_fac : f₁ ≫ a₁ = πU := by
    apply yoneda.map_injective
    rw [Functor.map_comp, ha₁_eq, ← Category.assoc]
    exact hφ_U
  have ht₁_a : t₁ ≫ a₁ = s₁ ≫ iU := by
    apply yoneda.map_injective
    rw [Functor.map_comp, ha₁_eq, ← Category.assoc, hsq₁.w, Category.assoc, hg_U,
      ← Functor.map_comp]
  have ht₁_b : t₁ ≫ b₁ = s₁ ≫ jV := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hb₁_eq, ← Category.assoc, hsq₁.w, Category.assoc, hg_F,
      ← Functor.map_comp]
  have fieldPoints : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun s₁ s₂ => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e s₁, ← Scheme.hom_inv_apply e s₂,
      Subsingleton.elim (e.hom s₁) (e.hom s₂)]
  obtain ⟨l₀⟩ := (fieldPoints hL).2
  obtain ⟨p₁, hp₁⟩ := hs₁.surj l₀
  obtain ⟨w, hw⟩ := hf₁_surj.surj (t₁ p₁)
  have hax : πU w = u := by
    rw [← ha_fac, Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, ht₁_a,
      Scheme.Hom.comp_apply, hp₁]
    exact hiU l₀
  have hby : πF w = x := by
    change (f₁ ≫ b₁) w = x
    rw [Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, ht₁_b,
      Scheme.Hom.comp_apply, hp₁]
    exact hjV l₀
  -- Assemble the refinement and the two modifications.
  let r : StackInGroupoids.Hom (schemeStack W) S :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map πU)).vcomp p
  have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification r
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πF)).vcomp Φ)) :=
    pointedEtaleChartRefinementModification p Φ πU πF O O' rfl (fun _ _ => rfl) φ hφ_F hφ_U
  exact ⟨W, πF, πU, w, r, hπF, hπU, hax, hby, hmod,
    ⟨Pseudofunctor.StrongTrans.Modification.id r⟩⟩

/-- Common pointed refinement of an étale chart and the generic-fibre scheme: the represented
2-fibre product of the chart `p : h_U ⟶ S` with the first projection `Φ : h_F ⟶ S` is
represented, on an étale presentation, by a scheme `W` with `π_F : W ⟶ F` étale, `π_U : W ⟶ U`
flat, a point `w` over the given points `u` and `x`, and modifications identifying both
composites to `S`. -/
@[blueprint "canonical_order.refinement"]
theorem genericFibre_horizontalOrders_chartHorizontalOrders_fieldIsoChartOrder_canonicalOrder_refinement
    {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [IsIntegral F] [IsLocallyNoetherian F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (ψS : substackFunctionField νM₁.source νM₁.sourceWhole ≃+* F.functionField)
    (θ : Spec F.functionField ⟶
      (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1)
    (hθ : letI : IsIntegral (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1 :=
        (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
      ∀ r : Γ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1, ⊤),
      ψS ((eqToIso (substackFunctionField_def νM₁.source νM₁.sourceWhole)).commRingCatIsoToRingEquiv.symm
        ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1.germToFunctionField
          ⊤ r)) =
        (Scheme.ΓSpecIso F.functionField).hom (θ.appTop r))
    (hθgeom :
      (ofPresheafHom (yoneda.map θ ≫
          (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.2.1) :
        (schemeStack (Spec F.functionField)).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace
            (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).1).X.toSchPseudofunctor) =
      (ofPresheafHom
          (yoneda.map (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F))).vcomp
        ((ofPresheafHom e.hom).vcomp
          ((R.bicategoricalEquivalence.hom.vcomp
              (TauCeti.Stack.twoFiberProduct.fst _ _)).vcomp
            ((νM₁.sourceWhole.W.lift
                (Pseudofunctor.StrongTrans.id νM₁.source.X.toSchPseudofunctor)
                (fun _ _ => by rw [νM₁.source_is_whole]; trivial)).vcomp
              (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.1.left)))) :
    ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) νM₁.source.X)
      (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
      (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) (u : U)
      [IsDomain (U.presheaf.stalk u)]
      [IsDiscreteValuationRing (U.presheaf.stalk u)]
      (x : {x : F // Order.coheight x = 1})
      (_ : dmFiniteTypeProperStacks.pointOfScheme νM₁.source.X U p u =
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1)),
      ∃ (W : Scheme.{u}) (πF : W ⟶ F) (πU : W ⟶ U) (w : W)
        (r : StackInGroupoids.Hom (schemeStack W) νM₁.source.X),
        Etale πF ∧ Flat πU ∧ πU w = u ∧ πF w = x.1 ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification r
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πF)).vcomp
              (((HodgeAtoms.Stack.ofPresheafHom e.hom).vcomp
                (R.bicategoricalEquivalence.hom.vcomp
                  (TauCeti.Stack.twoFiberProduct.fst _ _))) :
                (schemeStack F).toSchPseudofunctor.StrongTrans
                  νM₁.source.X.toSchPseudofunctor))) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification r
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πU)).vcomp p)) := by
  intro U p hEt hSurj u hUdom hUdvr x hxpts
  classical
  let Φ : StackInGroupoids.Hom (schemeStack F) νM₁.source.X := firstProjectionMap R e
  have ht : IsRepresentableWith (HoldsViaSome @Flat)
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)) :=
    isRepresentableWith_flat_genericResidueField M₂ B jB hjB_open
  have hfirst : IsRepresentableWith (HoldsViaSome @Flat)
      (R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst _ _)) :=
    R.firstProjection_isRepresentableWith νM₁.source.X.isGroupoid ht
  have hΦ : IsRepresentableWith (HoldsViaSome @Flat) Φ :=
    isRepresentableWith_flat_precomp_iso e hfirst
  have hΦpoint (y : F) : StackPoints.ofScheme Φ y =
      StackPoints.ofObj (R.objOf (e.hom.app (op F) (𝟙 F))).fst y :=
    firstProjectionMap_point R e y
  have hxy : StackPoints.ofScheme p u = StackPoints.ofScheme Φ x.1 := by
    have h1 : StackPoints.ofScheme p u =
        dmFiniteTypeProperStacks.pointOfScheme νM₁.source.X U p u :=
      (dmFiniteTypeProperStacks_pointOfScheme p u).symm
    exact h1.trans (hxpts.trans (hΦpoint x.1).symm)
  exact exists_flat_etale_refinement p Φ hEt hΦ u x.1 hxy

end HodgeAtoms.Stack
