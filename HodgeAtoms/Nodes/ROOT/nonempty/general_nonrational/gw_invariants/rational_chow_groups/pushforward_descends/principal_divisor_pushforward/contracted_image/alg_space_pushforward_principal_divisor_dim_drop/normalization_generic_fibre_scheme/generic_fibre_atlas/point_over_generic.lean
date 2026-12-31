module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.Topology.PureDimension
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_map_injective_open_immersion_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_agreement_coarse_open_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Over the generic point: the restricted atlas scheme has a point over the generic
point of `B`: the generic point of the normalization source maps under the composite to
`M₂` to the generic point of `M₂`, which is the image of the generic point of `B`, and the
pullback square over `φ` and `j_B` lifts this to a point of `X₁`. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.atlas_fibre.generic_fibre_atlas.point_over_generic"]
theorem normalizationGenericFibre_atlas_genericFibre_point_over_generic {K : Type u} [Field K]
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
    ∃ x : X₁, f₁ x = genericPoint B := by
  classical
  haveI : IrreducibleSpace (StackPoints νM₁.sourceWhole.W.toStack) :=
    νM₁.sourceWhole.irreducible
  haveI : QuasiSober (StackPoints νM₁.sourceWhole.W.toStack) :=
    HodgeAtoms.Stack.stackPoints_quasiSober (νM₁.sourceWhole.W.toStackOver νM₁.source)
      (HodgeAtoms.Stack.closedSubstack_inherits_stack_properties νM₁.source
        νM₁.sourceWhole)
  set β : StackInGroupoids.Hom νM₁.sourceWhole.W.toStack (ofAlgSpace M₂.left) :=
    ((ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left.vcomp
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
        νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left).vcomp
      gStack.left with hβdef
  have hagree : ∀ {T : Scheme.{u}}
      (π : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace M₂.left)) (z : T),
      coarseOpenPointMap π
          (StackPoints.ofScheme
            (CategoryTheory.Pseudofunctor.StrongTrans.id
              (schemeStack T).toSchPseudofunctor) z)
        = Points.map (homOfStrongTrans π) (schemePoint T z) := by
    intro T π z
    simp only [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk,
      coarseOpenPointMap, StackPoints.lift, Quot.lift_mk, schemePoint_eq, Points.map_mk]
    simp [schemeStack_toSchPseudofunctor, homOfStrongTrans, pt,
      Pseudofunctor.ofPresheaf_map_obj]
    congr 1
  have hcoarse_vcomp : ∀ {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
      (g : StackInGroupoids.Hom Y (ofAlgSpace M₂.left)) (q : StackPoints X),
      coarseOpenPointMap g (stackPointsMap f q) = coarseOpenPointMap (f.vcomp g) q := by
    intro X Y f g q
    induction q using Quot.ind with
    | _ a =>
      obtain ⟨S, hS, x⟩ := a
      simp [coarseOpenPointMap, StackPoints.lift, stackPointsMap_mk, Quot.lift_mk]
      congr 1
  have hE : ∀ z : U, coarseOpenPointMap β (StackPoints.ofScheme a z)
      = Points.map φ (schemePoint U z) := by
    intro z
    calc coarseOpenPointMap β (StackPoints.ofScheme a z)
        = coarseOpenPointMap β (stackPointsMap a
            (StackPoints.ofScheme
              (CategoryTheory.Pseudofunctor.StrongTrans.id
                (schemeStack U).toSchPseudofunctor) z)) := by
          congr 1
          rw [stackPointsMap_ofScheme_comp]
          simp only [StackPoints.ofScheme_eq_ofObj]
          congr 1
      _ = coarseOpenPointMap (a.vcomp β)
            (StackPoints.ofScheme
              (CategoryTheory.Pseudofunctor.StrongTrans.id
                (schemeStack U).toSchPseudofunctor) z) :=
          hcoarse_vcomp a β _
      _ = Points.map (homOfStrongTrans (a.vcomp β)) (schemePoint U z) := hagree _ z
      _ = Points.map φ (schemePoint U z) := by
          congr 1
          rw [hφ]
          apply congrArg homOfStrongTrans
          apply strongTrans_eq_of_pt
          intro T x
          rw [hβdef]
          rfl
  have hΨcont : Continuous (coarseOpenPointMap β) := by
    rw [continuous_def]
    intro O hO
    rw [StackPoints.isOpen_iff_ofScheme]
    intro T t
    have heq : (StackPoints.ofScheme t) ⁻¹' ((coarseOpenPointMap β) ⁻¹' O)
        = (fun z : T => Points.map (homOfStrongTrans (t.vcomp β)) (schemePoint T z)) ⁻¹' O := by
      ext z
      simp only [Set.mem_preimage]
      have hcalc : coarseOpenPointMap β (StackPoints.ofScheme t z)
          = Points.map (homOfStrongTrans (t.vcomp β)) (schemePoint T z) := by
        calc coarseOpenPointMap β (StackPoints.ofScheme t z)
            = coarseOpenPointMap β (stackPointsMap t
                (StackPoints.ofScheme
                  (CategoryTheory.Pseudofunctor.StrongTrans.id
                    (schemeStack T).toSchPseudofunctor) z)) := by
              congr 1
              rw [stackPointsMap_ofScheme_comp]
              simp only [StackPoints.ofScheme_eq_ofObj]
              congr 1
          _ = coarseOpenPointMap (t.vcomp β)
                (StackPoints.ofScheme
                  (CategoryTheory.Pseudofunctor.StrongTrans.id
                    (schemeStack T).toSchPseudofunctor) z) :=
              hcoarse_vcomp t β _
          _ = Points.map (homOfStrongTrans (t.vcomp β)) (schemePoint T z) := hagree _ z
      rw [hcalc]
    rw [heq]
    have hO' := hO
    rw [isOpen_iSup_iff] at hO'
    specialize hO' T
    rw [isOpen_iSup_iff] at hO'
    specialize hO' (homOfStrongTrans (t.vcomp β))
    rw [isOpen_coinduced] at hO'
    exact hO'
  have hschemePoint_surj : ∀ (T : Scheme.{u}), Function.Surjective (schemePoint T) := by
    intro T p
    obtain ⟨ξp, rfl⟩ := Points.exists_rep p
    obtain ⟨hsub, hne⟩ := isSpecOfField_subsingleton ξp.isSpecOfField
    let s : ξp.S := Classical.choice hne
    let m : ξp.S ⟶ T := yoneda.preimage (yonedaEquiv.symm ξp.x)
    refine ⟨m s, ?_⟩
    rw [← schemePoint_map, schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (ξp.S.residueField s), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      ξp.S.fromSpecResidueField s, ?_⟩
    simp [m, CategoryTheory.yonedaEquiv, CategoryTheory.yoneda]
  have hΨdense : DenseRange (coarseOpenPointMap β) := by
    have hdense : Dense (Set.range (fun z : U => Points.map φ (schemePoint U z))) := by
      have hrange : Set.range (fun z : U => Points.map φ (schemePoint U z))
          = Set.range (Points.map φ) := by
        have hfun : (fun z : U => Points.map φ (schemePoint U z))
            = Points.map φ ∘ schemePoint U := rfl
        rw [hfun, Set.range_comp, (hschemePoint_surj U).range_eq, Set.image_univ]
      rwa [hrange]
    have hsub : Set.range (fun z : U => Points.map φ (schemePoint U z))
        ⊆ Set.range (coarseOpenPointMap β) := by
      rintro _ ⟨z, rfl⟩
      exact ⟨StackPoints.ofScheme a z, hE z⟩
    intro x
    exact closure_mono hsub (hdense x)
  set ξ := genericPoint (StackPoints νM₁.sourceWhole.W.toStack) with hξdef
  have hξclosure : closure {ξ} = Set.univ :=
    genericPoint_spec (α := StackPoints νM₁.sourceWhole.W.toStack)
  set qξ := coarseOpenPointMap β ξ with hqξdef
  have hqξ : closure {qξ} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    have hsub : Set.range (coarseOpenPointMap β) ⊆ closure {qξ} := by
      calc Set.range (coarseOpenPointMap β)
          = coarseOpenPointMap β '' closure {ξ} := by rw [hξclosure, Set.image_univ]
        _ ⊆ closure {qξ} := by
            simpa [hqξdef] using image_closure_subset_closure_image hΨcont (s := {ξ})
    have hy : y ∈ closure (Set.range (coarseOpenPointMap β)) := by
      rw [hΨdense.closure_range]; exact Set.mem_univ y
    exact closure_minimal hsub isClosed_closure hy
  have hspcont : Continuous (schemePoint B) := by
    have h : Continuous (fun y => Points.map (𝟙 (yoneda.obj B)) (schemePoint B y)) :=
      continuous_iSup_rng (i := B)
        (continuous_iSup_rng (i := 𝟙 (yoneda.obj B)) continuous_coinduced_rng)
    simpa [pointsMap_id] using h
  have hspgen : closure {schemePoint B (genericPoint B)} = Set.univ := by
    have h1 : schemePoint B '' closure ({genericPoint B} : Set B)
        ⊆ closure {schemePoint B (genericPoint B)} := by
      have h := image_closure_subset_closure_image hspcont
        (s := ({genericPoint B} : Set B))
      simpa using h
    have hgenB : closure ({genericPoint B} : Set B) = Set.univ := by
      have h := genericPoint_spec (α := B)
      simpa using isGenericPoint_def.mp h
    rw [hgenB] at h1
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨x, hx⟩ := hschemePoint_surj B q
    exact h1 ⟨x, Set.mem_univ x, hx⟩
  set q0 := Points.map jB (schemePoint B (genericPoint B)) with hq0def
  have hq0 : closure {q0} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    have hsub : Set.range (Points.map jB) ⊆ closure {q0} := by
      calc Set.range (Points.map jB)
          = Points.map jB '' closure {schemePoint B (genericPoint B)} := by
            rw [hspgen, Set.image_univ]
        _ ⊆ closure {q0} := by
            simpa [hq0def] using
              image_closure_subset_closure_image (pointsMap_continuous jB)
                (s := ({schemePoint B (genericPoint B)} : Set _))
    have hy : y ∈ closure (Set.range (Points.map jB)) := by
      rw [hjB_dense.closure_range]; exact Set.mem_univ y
    exact closure_minimal hsub isClosed_closure hy
  have hqξq0 : qξ = q0 := by
    obtain ⟨e, -⟩ := HodgeAtoms.Stack.pointsAgreement_coarseOpenPointMap M₂.left
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M₂.left)) :=
      dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M₂.left)
    apply e.injective
    have hξe : IsGenericPoint (e qξ) Set.univ := isGenericPoint_def.mpr (by
      rw [← Set.image_singleton, ← e.image_closure, hqξ, Set.image_univ,
        show Set.range ⇑e = Set.univ from e.surjective.range_eq])
    have hηe : IsGenericPoint (e q0) Set.univ := isGenericPoint_def.mpr (by
      rw [← Set.image_singleton, ← e.image_closure, hq0, Set.image_univ,
        show Set.range ⇑e = Set.univ from e.surjective.range_eq])
    exact HodgeAtoms.Stack.stackPoints_generic_eq_qs_base (StackOver.ofAlgSpace M₂) hM₂
      (e qξ) (e q0) hξe hηe
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) a := by
    refine ⟨haE.1, haE.2.1, fun T t => ?_⟩
    obtain ⟨R₁, π, hπ⟩ := haE.2.2 T t
    exact ⟨R₁, π, by letI := hπ; infer_instance⟩
  let A : SmoothAtlas νM₁.sourceWhole.W.toStack.toSchPseudofunctor :=
    { U := U, map := a, isSmooth := hsmooth, isSurjective := haS }
  obtain ⟨u, hu⟩ := smoothAtlas_pointOfScheme_surjective νM₁.sourceWhole.W.toStack A ξ
  have hu' : StackPoints.ofScheme a u = ξ := by
    have h : dmFiniteTypeProperStacks.pointOfScheme νM₁.sourceWhole.W.toStack U a u = ξ := hu
    rwa [dmFiniteTypeProperStacks_pointOfScheme] at h
  have heq : Points.map φ (schemePoint U u) =
      Points.map jB (schemePoint B (genericPoint B)) := by
    calc Points.map φ (schemePoint U u)
        = coarseOpenPointMap β (StackPoints.ofScheme a u) := (hE u).symm
      _ = qξ := congrArg (coarseOpenPointMap β) hu'
      _ = q0 := hqξq0
  obtain ⟨q, hq⟩ := HodgeAtoms.Stack.exists_points_lift_of_isPullback hsq
    (EtaleAtlas.of_isIso (𝟙 (yoneda.obj X₁))) (schemePoint U u)
    (schemePoint B (genericPoint B)) heq
  obtain ⟨x, hx⟩ := hschemePoint_surj X₁ q
  refine ⟨x, ?_⟩
  apply HodgeAtoms.Stack.schemePoint_injective B
  apply HodgeAtoms.Stack.pointsMap_injective_of_presheaf_isOpenImmersion hjB_open
  calc Points.map jB (schemePoint B (f₁ x))
      = Points.map (yoneda.map f₁ ≫ jB) (schemePoint X₁ x) := by
        simp only [schemePoint_map, pointsMap_comp, Function.comp_apply]
    _ = Points.map (yoneda.map i₁ ≫ φ) (schemePoint X₁ x) := by
        rw [hsq.w]
    _ = Points.map φ (schemePoint U u) := by
        simp only [pointsMap_comp, Function.comp_apply]
        congr 1
        have hq' : Points.map (yoneda.map i₁) q = schemePoint U u := by
          simpa using hq
        rw [← hx] at hq'
        exact hq'
    _ = Points.map jB (schemePoint B (genericPoint B)) := heq

end HodgeAtoms.Stack
