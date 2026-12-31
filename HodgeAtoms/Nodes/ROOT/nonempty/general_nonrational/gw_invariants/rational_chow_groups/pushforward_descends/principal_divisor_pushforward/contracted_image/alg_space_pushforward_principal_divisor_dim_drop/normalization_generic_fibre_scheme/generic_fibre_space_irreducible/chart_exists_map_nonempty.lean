module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Sober
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Data.Int.Interval
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_points_quasisober
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.alg_space_transport_alg_point_public.stackToAlgSpacePoint
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_algebraic_space_points_closure_eq
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Transport of a scheme point of an algebraic-space stack to its presheaf point agrees
with mapping the scheme point along the underlying presheaf morphism. -/
private theorem transportOfScheme {A : AlgSpace.{u}} {W : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack W) (ofAlgSpace A)) (y : W) :
    stackToAlgSpacePoint A (StackPoints.ofScheme p y) =
      Points.map (homOfStrongTrans p) (schemePoint W y) := by
  rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
  have step1 := stackToAlgSpacePoint_mk A (Spec (W.residueField y))
    ⟨W.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩
    (((ofAlgSpace A).toSchPseudofunctor.map (W.fromSpecResidueField y).op.toLoc).toFunctor.obj
      ((p.app (.mk (op W))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)))
  refine step1.trans ?_
  rw [schemePoint_eq, Points.map_mk]
  apply Points.sound
  refine ⟨Spec (W.residueField y), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ?_⟩
  have hnat := NatTrans.naturality_apply (homOfStrongTrans p) (W.fromSpecResidueField y).op (𝟙 W)
  have hcomp : (yoneda.obj W).map (W.fromSpecResidueField y).op (𝟙 W) =
      W.fromSpecResidueField y := by
    change W.fromSpecResidueField y ≫ 𝟙 W = W.fromSpecResidueField y
    exact Category.comp_id _
  rw [hcomp] at hnat
  simp only [CategoryTheory.op_id, CategoryTheory.Functor.map_id]
  change pt A.obj (((ofAlgSpace A).toSchPseudofunctor.map (W.fromSpecResidueField y).op.toLoc).toFunctor.obj
      ((p.app (.mk (op W))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))) =
    (homOfStrongTrans p).app (op (Spec (W.residueField y))) (W.fromSpecResidueField y)
  erw [pt_map]
  rw [hnat]
  congr 1

/-- Passing to presheaf morphisms respects the fourfold composite associator: the two
groupings of a fourfold composite of strong transformations between discrete
pseudofunctors give the same presheaf morphism. -/
private theorem homOfStrongTrans_vcomp_assoc4 {X V : SchemePresheaf.{u}}
    {G H I : SchPseudofunctor.{u}}
    (f : Pseudofunctor.ofPresheaf.{u + 1} X ⟶ G)
    (g : G ⟶ H) (h : H ⟶ I)
    (i : I ⟶ Pseudofunctor.ofPresheaf.{u + 1} V) :
    HodgeAtoms.Stack.homOfStrongTrans (f.vcomp ((g.vcomp h).vcomp i)) =
      HodgeAtoms.Stack.homOfStrongTrans (((f.vcomp g).vcomp h).vcomp i) := by
  letI : Category (Pseudofunctor.StrongTrans (Pseudofunctor.ofPresheaf.{u + 1} X)
      (Pseudofunctor.ofPresheaf.{u + 1} V)) :=
    Pseudofunctor.StrongTrans.homCategory
  letI : Category (Pseudofunctor.StrongTrans G (Pseudofunctor.ofPresheaf.{u + 1} V)) :=
    Pseudofunctor.StrongTrans.homCategory
  apply HodgeAtoms.Stack.homOfStrongTrans_functorial.2.2
  exact (Bicategory.whiskerLeftIso f (α_ g h i)) ≪≫
    (α_ f g (h ≫ i)).symm ≪≫ (α_ (f ≫ g) h i).symm

/-- Nonemptiness step: the generic fibre `V` of the restricted atlas `X₁ → B` is
nonempty. A generic point of the normalization source lifts through its étale atlas
`U` to a point mapping to the generic point of `M₂`; the pullback square then gives a
point of `X₁` over the generic point of `B`, hence a point of `V`. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.generic_fibre_space_irreducible.chart_exists_map_nonempty"]
theorem normalizationGenericFibre_space_irreducible_chart_exists_map_nonempty {K : Type u} [Field K]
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
    (U : Scheme.{u}) (hUred : AlgebraicGeometry.IsReduced U)
    (pU : U ⟶ Spec (CommRingCat.of K)) (hpU : LocallyOfFiniteType pU)
    (a : StackInGroupoids.Hom (schemeStack U) νM₁.sourceWhole.W.toStack)
    (φ : yoneda.obj U ⟶ M₂.left.obj)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (hUdim : topologicalKrullDim U = ((k.toNat + 1 : ℕ) : WithBot ℕ∞))
    (hφ : φ = HodgeAtoms.Stack.homOfStrongTrans
        (((a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left).vcomp
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁)
              MW₁.W).left).vcomp
          gStack.left))
    (hφ_dense : DenseRange (Points.map φ))
    (X₁ : Scheme.{u}) (hX₁red : AlgebraicGeometry.IsReduced X₁)
    (i₁ : X₁ ⟶ U) (hi₁ : IsOpenImmersion i₁)
    (f₁ : X₁ ⟶ B) (hf₁ : IsDominant f₁)
    (pX₁ : X₁ ⟶ Spec (CommRingCat.of K)) (pB : B ⟶ Spec (CommRingCat.of K))
    (hpX₁ : LocallyOfFiniteType pX₁) (hpB : LocallyOfFiniteType pB)
    (hfp : f₁ ≫ pB = pX₁)
    (hsq : IsPullback (yoneda.map i₁) (yoneda.map f₁) φ jB)
    (hX₁dim : topologicalKrullDim X₁ = ((k.toNat + 1 : ℕ) : WithBot ℕ∞))
    (ha₁E : IsRepresentableWith (HoldsViaSome @Etale)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)).vcomp a)) :
    Nonempty ((CategoryTheory.Limits.pullback f₁
      (B.fromSpecResidueField (genericPoint B))) : Scheme.{u}) := by
  classical
  -- Generic points map to generic points under a continuous dense-range map.
  have gen_image_su : ∀ {α : Type u} {β : Type (u + 1)} [TopologicalSpace α] [TopologicalSpace β]
      {f : α → β} {x : α}, Continuous f → DenseRange f →
      IsGenericPoint x Set.univ → IsGenericPoint (f x) Set.univ := by
    intro α β _ _ f x hf hdense hx
    rw [IsGenericPoint] at hx ⊢
    have hrange : Set.range f ⊆ closure ({f x} : Set β) := by
      rintro _ ⟨z, rfl⟩
      have hz : z ∈ closure ({x} : Set α) := by rw [hx]; exact Set.mem_univ z
      have h1 : f z ∈ closure (f '' ({x} : Set α)) :=
        image_closure_subset_closure_image hf ⟨z, hz, rfl⟩
      simpa using h1
    have h2 : closure (Set.range f) ⊆ closure ({f x} : Set β) :=
      closure_minimal hrange isClosed_closure
    rw [hdense.closure_range] at h2
    exact Set.eq_univ_of_univ_subset h2
  have gen_image_uu : ∀ {α β : Type (u + 1)} [TopologicalSpace α] [TopologicalSpace β]
      {f : α → β} {x : α}, Continuous f → DenseRange f →
      IsGenericPoint x Set.univ → IsGenericPoint (f x) Set.univ := by
    intro α β _ _ f x hf hdense hx
    rw [IsGenericPoint] at hx ⊢
    have hrange : Set.range f ⊆ closure ({f x} : Set β) := by
      rintro _ ⟨z, rfl⟩
      have hz : z ∈ closure ({x} : Set α) := by rw [hx]; exact Set.mem_univ z
      have h1 : f z ∈ closure (f '' ({x} : Set α)) :=
        image_closure_subset_closure_image hf ⟨z, hz, rfl⟩
      simpa using h1
    have h2 : closure (Set.range f) ⊆ closure ({f x} : Set β) :=
      closure_minimal hrange isClosed_closure
    rw [hdense.closure_range] at h2
    exact Set.eq_univ_of_univ_subset h2
  -- Continuity of maps induced on presheaf points.
  have cont_pointsMap : ∀ {F G : SchemePresheaf.{u}} (α : F ⟶ G), Continuous (Points.map α) := by
    intro F G α
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    have hfun : (Points.map α) ∘ (fun y : U => Points.map u (schemePoint U y)) =
        fun y : U => Points.map (u ≫ α) (schemePoint U y) := by
      funext y
      simp only [Function.comp_apply]
      rw [← pointsMap_comp]
    rw [hfun]
    exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := u ≫ α) continuous_coinduced_rng)
  -- Surjectivity of the scheme-point map for a scheme.
  have schemePoint_surj : ∀ (V : Scheme.{u}), Function.Surjective (schemePoint V) := by
    intro V p
    obtain ⟨ξ, rfl⟩ := Points.exists_rep p
    obtain ⟨hsub, hne⟩ := isSpecOfField_subsingleton ξ.isSpecOfField
    let s : ξ.S := Classical.choice hne
    let m : ξ.S ⟶ V := yoneda.preimage (yonedaEquiv.symm ξ.x)
    refine ⟨m s, ?_⟩
    rw [← schemePoint_map, schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (ξ.S.residueField s), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      ξ.S.fromSpecResidueField s, ?_⟩
    simp [m, CategoryTheory.yonedaEquiv, CategoryTheory.yoneda]
  have cont_schemePoint : ∀ (V : Scheme.{u}), Continuous (schemePoint V) := by
    intro V
    have h : Continuous (fun y : V => Points.map (𝟙 (yoneda.obj V)) (schemePoint V y)) :=
      continuous_iSup_rng (i := V)
        (continuous_iSup_rng (i := 𝟙 (yoneda.obj V)) continuous_coinduced_rng)
    have heq : (fun y : V => Points.map (𝟙 (yoneda.obj V)) (schemePoint V y)) = schemePoint V :=
      funext fun y => pointsMap_id _ _
    rwa [heq] at h
  have denseRange_schemePoint : ∀ (V : Scheme.{u}), DenseRange (schemePoint V) := by
    intro V x
    rw [(schemePoint_surj V).range_eq, closure_univ]
    exact Set.mem_univ x
  -- The generic point of `B` gives a generic point of `|M₂|`.
  have hb_gen : IsGenericPoint (schemePoint B (genericPoint B)) Set.univ :=
    gen_image_su (cont_schemePoint B) (denseRange_schemePoint B) (genericPoint_spec B)
  have hηM₂_gen : IsGenericPoint (Points.map jB (schemePoint B (genericPoint B))) Set.univ :=
    gen_image_uu (cont_pointsMap jB) hjB_dense hb_gen
  -- A point of `U` over the generic point of the normalization source.
  have hWprops := closedSubstack_inherits_stack_properties νM₁.source νM₁.sourceWhole
  haveI : QuasiSober (StackPoints νM₁.sourceWhole.W.toStack) :=
    stackPoints_quasiSober (νM₁.sourceWhole.W.toStackOver νM₁.source)
      ⟨hWprops.1, hWprops.2.1, hWprops.2.2⟩
  haveI : IrreducibleSpace (StackPoints νM₁.sourceWhole.W.toStack) :=
    νM₁.sourceWhole.irreducible
  let ξ : StackPoints νM₁.sourceWhole.W.toStack :=
    genericPoint (StackPoints νM₁.sourceWhole.W.toStack)
  have hξgen : IsGenericPoint ξ Set.univ := genericPoint_spec _
  have hUne : Nonempty U := by
    by_contra h
    haveI : IsEmpty U := not_nonempty_iff.mp h
    have hdim : topologicalKrullDim U = ⊥ := by
      rw [topologicalKrullDim, Order.krullDim_eq_bot_iff]
      exact ⟨fun x => by
        obtain ⟨p, -⟩ := x.isIrreducible'.nonempty
        exact IsEmpty.elim inferInstance p⟩
    rw [hdim] at hUdim
    exact WithBot.bot_ne_coe hUdim
  obtain ⟨u0⟩ := hUne
  have hspec : ξ ⤳ StackPoints.ofScheme a u0 := genericPoint_specializes _
  obtain ⟨u', hu'spec, hu'ξ⟩ := etaleAtlas_lift_generization
    (νM₁.sourceWhole.W.toStackOver νM₁.source)
    ⟨hWprops.1, hWprops.2.1, hWprops.2.2⟩ a haE haS u0 ξ hspec
  -- The map from source points to `|M₂|`.
  let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
    show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
      νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
  let Ψ := ((ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left.vcomp
    iν.left).vcomp gStack.left
  obtain ⟨fΨ, hfΨcont, hfΨform⟩ := points_map_continuous_native Ψ
  let Ψbar : StackPoints νM₁.sourceWhole.W.toStack → Points M₂.left.obj :=
    fun ξ => stackToAlgSpacePoint M₂.left (fΨ ξ)
  have hΨcont : Continuous Ψbar := by
    refine continuous_iSup_dom.2 fun W => continuous_iSup_dom.2 fun t => ?_
    rw [continuous_coinduced_dom]
    have hfun : Ψbar ∘ StackPoints.ofScheme t =
        fun y : W => Points.map (homOfStrongTrans (Pseudofunctor.StrongTrans.vcomp t Ψ))
          (schemePoint W y) := by
      funext y
      show stackToAlgSpacePoint M₂.left (fΨ (StackPoints.ofScheme t y)) = _
      rw [hfΨform W t y]
      exact transportOfScheme (Pseudofunctor.StrongTrans.vcomp t Ψ) y
    rw [hfun]
    exact continuous_iSup_rng (i := W)
      (continuous_iSup_rng (i := homOfStrongTrans (Pseudofunctor.StrongTrans.vcomp t Ψ))
        continuous_coinduced_rng)
  have hhomΨ : HodgeAtoms.Stack.homOfStrongTrans
      (Pseudofunctor.StrongTrans.vcomp a Ψ) = φ := by
    rw [hφ]
    exact homOfStrongTrans_vcomp_assoc4 a
      (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left iν.left gStack.left
  have hΨform : ∀ c : U, Ψbar (StackPoints.ofScheme a c) =
      Points.map φ (schemePoint U c) := by
    intro c
    have h1 : Ψbar (StackPoints.ofScheme a c) =
        Points.map (homOfStrongTrans (Pseudofunctor.StrongTrans.vcomp a Ψ)) (schemePoint U c) := by
      show stackToAlgSpacePoint M₂.left (fΨ (StackPoints.ofScheme a c)) = _
      rw [hfΨform U a c]
      exact transportOfScheme (Pseudofunctor.StrongTrans.vcomp a Ψ) c
    rw [h1, hhomΨ]
  have hΨdense : DenseRange Ψbar := by
    have hrange : Set.range (fun c : U => Points.map φ (schemePoint U c)) ⊆
        Set.range Ψbar := by
      rintro _ ⟨c, rfl⟩
      exact ⟨StackPoints.ofScheme a c, hΨform c⟩
    have hdense1 : DenseRange (fun c : U => Points.map φ (schemePoint U c)) := by
      intro x
      have hx := hφ_dense x
      have hrange_eq : Set.range (fun c : U => Points.map φ (schemePoint U c)) =
          Set.range (Points.map φ) :=
        (schemePoint_surj U).range_comp (Points.map φ)
      rwa [hrange_eq]
    intro x
    exact closure_mono hrange (hdense1 x)
  have hpU_gen : IsGenericPoint (Points.map φ (schemePoint U u')) Set.univ := by
    have h := gen_image_uu hΨcont hΨdense hξgen
    have e1 : Ψbar ξ = Points.map φ (schemePoint U u') := by
      rw [← hu'ξ]
      exact hΨform u'
    rwa [e1] at h
  have heq : Points.map φ (schemePoint U u') =
      Points.map jB (schemePoint B (genericPoint B)) := by
    apply decent_algebraic_space_points_closure_eq M₂.left hM₂_int.1
    rw [hpU_gen.def, hηM₂_gen.def]
  -- Common field point from the pullback square.
  rw [schemePoint_eq, schemePoint_eq, Points.map_mk, Points.map_mk] at heq
  obtain ⟨L, hL, iL, jL, hLM⟩ := points_mk_eq_iff.mp heq
  let aL : L ⟶ U := iL ≫ U.fromSpecResidueField u'
  let bL : L ⟶ B := jL ≫ B.fromSpecResidueField (genericPoint B)
  have hcomp : yoneda.map aL ≫ φ = yoneda.map bL ≫ jB := by
    ext T t
    show φ.app T (t ≫ aL) = jB.app T (t ≫ bL)
    have hnatφ : ∀ {S T : Scheme.{u}} (s : S ⟶ T) (t' : T ⟶ U),
        φ.app (op S) (s ≫ t') = M₂.left.obj.map s.op (φ.app (op T) t') :=
      fun s t' => ConcreteCategory.congr_hom (φ.naturality s.op) t'
    have hnatj : ∀ {S T : Scheme.{u}} (s : S ⟶ T) (t' : T ⟶ B),
        jB.app (op S) (s ≫ t') = M₂.left.obj.map s.op (jB.app (op T) t') :=
      fun s t' => ConcreteCategory.congr_hom (jB.naturality s.op) t'
    have e1 : φ.app (op L) aL =
        M₂.left.obj.map iL.op (φ.app (op (Spec (U.residueField u')))
          (U.fromSpecResidueField u')) :=
      hnatφ iL (U.fromSpecResidueField u')
    have e2 : jB.app (op L) bL =
        M₂.left.obj.map jL.op (jB.app (op (Spec (B.residueField (genericPoint B))))
          (B.fromSpecResidueField (genericPoint B))) :=
      hnatj jL (B.fromSpecResidueField (genericPoint B))
    rw [hnatφ t aL, hnatj t bL, e1, e2, hLM]
  let ℓ : yoneda.obj L ⟶ yoneda.obj X₁ := hsq.lift (yoneda.map aL) (yoneda.map bL) hcomp
  have hℓ2 : ℓ ≫ yoneda.map f₁ = yoneda.map bL := hsq.lift_snd _ _ _
  let l : L ⟶ X₁ := yoneda.preimage ℓ
  have hl2 : l ≫ f₁ = bL := by
    apply CategoryTheory.Functor.map_injective yoneda
    rw [CategoryTheory.Functor.map_comp, yoneda.map_preimage]
    exact hℓ2
  obtain ⟨hsub, hne⟩ := isSpecOfField_subsingleton hL
  let t0 : L := Classical.choice hne
  obtain ⟨x, hfx⟩ : ∃ x : X₁, f₁ x = genericPoint B := by
    refine ⟨l t0, ?_⟩
    have h := congrArg (fun g : L ⟶ B => g t0) hl2
    simp only [Scheme.Hom.comp_apply] at h
    rw [h]
    show (jL ≫ B.fromSpecResidueField (genericPoint B)) t0 = genericPoint B
    rw [Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply _ _
  have key : ∀ y : B, ∀ e : f₁ x = y, X₁.fromSpecResidueField x ≫ f₁ =
      (Spec.map (f₁.residueFieldMap x) ≫
        eqToHom (congrArg (fun z : B => Spec (B.residueField z)) e)) ≫
        B.fromSpecResidueField y := by
    intro y e
    cases e
    show X₁.fromSpecResidueField x ≫ f₁ =
      (Spec.map (f₁.residueFieldMap x) ≫ 𝟙 _) ≫ B.fromSpecResidueField (f₁ x)
    rw [Category.comp_id]
    exact (f₁.SpecMap_residueFieldMap_fromSpecResidueField x).symm
  let w : Spec (X₁.residueField x) ⟶
      Limits.pullback f₁ (B.fromSpecResidueField (genericPoint B)) :=
    Limits.pullback.lift (X₁.fromSpecResidueField x)
      (Spec.map (f₁.residueFieldMap x) ≫
        eqToHom (congrArg (fun z : B => Spec (B.residueField z)) hfx))
      (key (genericPoint B) hfx)
  obtain ⟨s0⟩ : Nonempty (Spec (X₁.residueField x)) := inferInstance
  exact ⟨w s0⟩

end HodgeAtoms.Stack
