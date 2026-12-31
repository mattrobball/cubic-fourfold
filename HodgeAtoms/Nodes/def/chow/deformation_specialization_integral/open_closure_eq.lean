module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_generator_closure_open_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_complement_representable
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.disjoint_specialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.atlas_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.atlas_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The integral closure of an integral closed substack of the open complement of a closed
substack over a field: an integral closed substack of the ambient stack of the same dimension,
not contained in the closed substack, whose scheme-theoretic inverse image along the open
complement inclusion is exactly the original integral closed substack. -/
theorem openComplement_integralClosure_strict {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsSeparatedDMFiniteType X)
    (hU : IsSeparatedDMFiniteType (Z₀.openComplement X).1)
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (V₀ : IntegralSubstack.IntegralClosedSubstack (Z₀.openComplement X).1) :
    ∃ Vbar : IntegralSubstack.IntegralClosedSubstack X,
      Vbar.dimension = V₀.dimension ∧
      (¬ Vbar.W ≤ Z₀) ∧
      Vbar.W.inverseImage (Z₀.openComplement X).2.left = V₀.W := by
  classical
  open CategoryTheory Opposite in
  -- The open complement and its inclusion.
  let U : StackOver (Spec (CommRingCat.of K)) := (Z₀.openComplement X).1
  let j : StackOver.Hom U X := (Z₀.openComplement X).2
  let jleft : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom U.X X.X := j.left
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points U.X) :=
    dmFiniteTypeProperStacks.pointsTopology U.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points V₀.W.toStack) := V₀.irreducible
  -- The points map of `j`, the image of `|V₀|`, and its closure `T` in `|X|`.
  obtain ⟨φ, hφcont, hφmk⟩ := exists_continuous_points_map_mk jleft
  have hφeq : φ = stackPointsMap jleft := by
    funext q
    induction q using Quot.ind with
    | _ a =>
      rw [hφmk a, stackPointsMap_mk]
  have hφemb : @Topology.IsEmbedding _ _ (dmFiniteTypeProperStacks.pointsTopology U.X)
      (dmFiniteTypeProperStacks.pointsTopology X.X) φ := by
    rw [hφeq]
    exact (openComplementPointsMap_isOpenEmbedding X Z₀).isEmbedding
  let Sset : Set (dmFiniteTypeProperStacks.points X.X) :=
    φ '' Set.range V₀.W.pointsMap
  let Tset : Set (dmFiniteTypeProperStacks.points X.X) :=
    @closure _ (dmFiniteTypeProperStacks.pointsTopology X.X) Sset
  have hSirr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology X.X) Sset := by
    have hcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology X.X) (φ ∘ V₀.W.pointsMap) :=
      @Continuous.comp _ _ _ (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology U.X)
        (dmFiniteTypeProperStacks.pointsTopology X.X) _ _ hφcont
        V₀.W.pointsMap_embedding.continuous
    have h := @IsIrreducible.image _ _ (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology X.X) _
      (@IrreducibleSpace.isIrreducible_univ _
        (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack) _) (φ ∘ V₀.W.pointsMap)
      hcont.continuousOn
    show @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (φ '' Set.range V₀.W.pointsMap)
    rw [Set.image_univ] at h
    exact (Set.range_comp φ V₀.W.pointsMap).symm ▸ h
  have hTirr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology X.X) Tset :=
    hSirr.closure
  obtain ⟨Vbar, hVbar⟩ :=
    exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hX Tset
      (@isClosed_closure _ (dmFiniteTypeProperStacks.pointsTopology X.X) _) hTirr
  -- The morphism `|V₀| → X` through `U`.
  let : V₀.W.objects.IsClosedUnderMapObj := V₀.W.isClosedUnderMapObj
  let fW : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom V₀.W.toStack X.X :=
    Pseudofunctor.StrongTrans.vcomp V₀.W.objects.ι jleft
  -- `V₀` is contained in the inverse image of `Vbar`.
  have hcontW : IsContainedInInverseImage jleft Vbar.W V₀.W := by
    refine (isContainedInInverseImage_iff jleft Vbar.W V₀.W).mpr ?_
    intro T x hx
    rw [inverseImage_prop_iff]
    have h := IntegralClosedSubstack.map_mem_of_fieldPoints V₀ fW Vbar.W (fun a => ?_) T ⟨x, hx⟩
    · exact h
    · have hmem : (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (fW.app ⟨op a.S⟩).toFunctor.obj a.x⟩) ∈ Tset := by
        refine subset_closure ?_
        refine ⟨V₀.W.pointsMap (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩), ⟨_, rfl⟩, ?_⟩
        exact hφmk ⟨a.S, a.isSpecOfField, a.x.obj⟩
      exact (hVbar ⟨a.S, a.isSpecOfField, (fW.app ⟨op a.S⟩).toFunctor.obj a.x⟩).mpr hmem
  have hV₀_le : V₀.W ≤ Vbar.W.inverseImage jleft :=
    ClosedSubstack.le_iff.mpr fun T x hx =>
      (ClosedSubstack.mem_inverseImage_iff Vbar.W jleft T x).mpr
        (isContainedInInverseImage_apply hcontW T x hx)
  -- Field points of the inverse image of `Vbar` lie in `V₀`.
  have hfield : ∀ a : StackFieldPoint (Vbar.W.inverseImage jleft).toStack.toSchPseudofunctor,
        V₀.W.objects.prop ⟨op a.S⟩
          ((((Vbar.W.inverseImage jleft).inclusionOver U).left.app ⟨op a.S⟩).toFunctor.obj
            a.x) := by
    intro a
    have ha := a.x.property
    have hb : Vbar.W.objects.prop ⟨op a.S⟩
        ((jleft.app ⟨op a.S⟩).toFunctor.obj a.x.obj) :=
      (ClosedSubstack.mem_inverseImage_iff Vbar.W jleft _ a.x.obj).mp ha
    have hmemT : (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            (jleft.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩) ∈ Tset :=
      (hVbar ⟨a.S, a.isSpecOfField,
        (jleft.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩).mp hb
    have hpre : (show dmFiniteTypeProperStacks.points U.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈
        @closure _ (dmFiniteTypeProperStacks.pointsTopology U.X)
          (Set.range V₀.W.pointsMap) := by
      have h1 := hφemb.isInducing.closure_eq_preimage_closure_image
        (s := Set.range V₀.W.pointsMap)
      rw [h1]
      show φ (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ :
        dmFiniteTypeProperStacks.points U.X) ∈ Tset
      exact (hφmk ⟨a.S, a.isSpecOfField, a.x.obj⟩).symm ▸ hmemT
    rw [V₀.W.pointsMap_isClosed_range.closure_eq] at hpre
    rw [Set.mem_range] at hpre
    obtain ⟨p, hp⟩ := hpre
    induction p using Quot.ind with
    | _ b =>
      exact ClosedSubstack.mem_of_points_eq V₀.W
        ⟨a.S, a.isSpecOfField, a.x.obj⟩ ⟨b.S, b.isSpecOfField, b.x.obj⟩ hp.symm
        b.x.property
  -- The inverse image of `Vbar` is contained in `V₀`, via a reduced étale atlas of the
  -- inverse image pulled back from `Vbar`.
  have hle : Vbar.W.inverseImage jleft ≤ V₀.W := by
    -- An étale atlas of `Vbar`, and a closed-immersion style atlas of its inverse image.
    obtain ⟨T_cl, p_cl, hEt_cl, hSurj_cl⟩ := Vbar.etaleAtlas_exists
    have hRed_cl : IsReduced T_cl := Vbar.etaleAtlases_reduced T_cl p_cl hEt_cl hSurj_cl
    have := hRed_cl
    -- `j.left` is representable by open immersions.
    have hj_isRep : IsRepresentableWith
        (fun Z _ q => ∃ (U' : Scheme.{u}) (e : Z ≅ yoneda.obj U'),
          IsOpenImmersion (yoneda.preimage (e.inv ≫ q))) jleft :=
      (representableOpenImmersion_iff jleft).mp (chowLocalizationOpenComplementRepresentable X Z₀)
    -- The lift of the inverse image into `Vbar` is 2-cartesian.
    have : (Vbar.W.inverseImage jleft).objects.IsClosedUnderMapObj :=
      (Vbar.W.inverseImage jleft).isClosedUnderMapObj
    obtain ⟨v_cl, hCart_cl⟩ :
        ∃ v' : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom
            (Vbar.W.inverseImage jleft).toStack Vbar.W.toStack,
          IsTwoCartesian v' ((Vbar.W.inverseImage jleft).inclusionOver U).left
            (Vbar.W.inclusionOver X).left jleft :=
      ⟨_, cartier_inverseImage_lift_isTwoCartesian j Vbar.W⟩
    have hvc_rep : IsRepresentableWith
        (fun Z _ q => ∃ (U' : Scheme.{u}) (e : Z ≅ yoneda.obj U'),
          IsOpenImmersion (yoneda.preimage (e.inv ≫ q))) v_cl :=
      isRepresentableWith_fst_of_isTwoCartesian hCart_cl hj_isRep
    obtain ⟨R₀, hR₀⟩ := ((isRepresentableWith_iff v_cl).mp hvc_rep).2.2 T_cl p_cl
    obtain ⟨T_U, e₀, hopen₀⟩ := hR₀
    let h₀ : T_U ⟶ T_cl := yoneda.preimage (e₀.inv ≫ R₀.toBase)
    have := hopen₀
    have hRed_U : IsReduced T_U := isReduced_of_isOpenImmersion h₀
    have := hRed_U
    -- The atlas of the inverse image from the representation.
    let q_U : StackInGroupoids.Hom (schemeStack T_U) (Vbar.W.inverseImage jleft).toStack :=
      (HodgeAtoms.Stack.ofPresheafHom e₀.symm.hom :
        (schemeStack T_U).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
      R₀.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v_cl p_cl
    have hSpa : IsTwoCartesian q_U (schemeStackMap h₀) v_cl p_cl :=
      spaceRep_isTwoCartesian v_cl p_cl R₀ e₀.symm
    have hEt_U : IsRepresentableWith (HoldsViaSome @Etale) q_U :=
      isRepresentableWith_fst_of_isTwoCartesian hSpa hEt_cl
    have hSurj_U : IsRepresentableWith (HoldsViaSome @Surjective) q_U :=
      isRepresentableWith_fst_of_isTwoCartesian hSpa hSurj_cl
    -- Descend to the inverse image along its reduced étale atlas.
    have hpre' : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (t : (schemeStack T_U).toSchPseudofunctor.obj T),
        V₀.W.objects.prop T
          ((((Vbar.W.inverseImage jleft).inclusionOver U).left.app T).toFunctor.obj
            ((q_U.app T).toFunctor.obj t)) := by
      intro T t
      exact ClosedSubstack.map_mem_of_isReduced_of_fieldPoints
        (q_U.vcomp ((Vbar.W.inverseImage jleft).inclusionOver U).left) V₀.W (fun S hS g => by
          obtain ⟨⟨s⟩⟩ := g
          exact hfield ⟨S, hS, (q_U.app ⟨op S⟩).toFunctor.obj ⟨⟨s⟩⟩⟩) T t
    exact ClosedSubstack.le_iff.mpr fun T x hx =>
      ClosedSubstack.map_mem_of_etaleAtlas q_U hEt_U hSurj_U
        ((Vbar.W.inverseImage jleft).inclusionOver U).left V₀.W hpre' T ⟨x, hx⟩
  have hInv : Vbar.W.inverseImage jleft = V₀.W := le_antisymm hle hV₀_le
  -- The dimension is unchanged, by the flat pullback dimension formula in relative dimension 0.
  have hmax : ∀ Z' : IntegralClosedSubstack U,
      IsContainedInInverseImage jleft Vbar.W Z'.W →
        V₀.W ≤ Z'.W → Z'.W ≤ V₀.W := by
    intro Z' hZ' _
    rw [← hInv]
    exact ClosedSubstack.le_iff.mpr fun T x hx =>
      (ClosedSubstack.mem_inverseImage_iff Vbar.W jleft T x).mpr
        (isContainedInInverseImage_apply hZ' T x hx)
  have hcomp : IsInverseImageComponent j Vbar V₀ := ⟨hcontW, hmax⟩
  obtain ⟨d, hd⟩ := integralClosedSubstack_dimension_eq_natCast Vbar
  have hflat := flat_pullback_dimension_over_field K hU hX j hj 0 hjdim (d : ℤ) Vbar
    (show Vbar.dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) by
      rw [Int.toNat_natCast]
      exact hd)
    (Int.natCast_nonneg d) V₀ hcomp
  have hV₀dim : V₀.dimension = (d : WithBot ℕ∞) := by
    rw [Int.natCast_zero, Int.add_zero, Int.toNat_natCast] at hflat
    exact hflat
  have hdim : Vbar.dimension = V₀.dimension := hd.trans hV₀dim.symm
  -- `Vbar` is not contained in `Z₀`: take a geometric point of `V₀`.
  have hNotLe : ¬ Vbar.W ≤ Z₀ := by
    intro hle
    obtain ⟨pt⟩ := integralClosedSubstack_nonempty_geometricPoint_self V₀
    let u₀ := (pt.point.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩
    have mem₀ : (Vbar.W.inverseImage jleft).objects.prop
        ⟨op (Spec (CommRingCat.of pt.K))⟩ u₀.obj :=
      ClosedSubstack.le_iff.mp hV₀_le _ _ u₀.property
    have mem : Vbar.W.objects.prop ⟨op (Spec (CommRingCat.of pt.K))⟩
        ((jleft.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj u₀.obj) :=
      (ClosedSubstack.mem_inverseImage_iff Vbar.W jleft _ u₀.obj).mp mem₀
    have hZ₀ : Z₀.objects.prop ⟨op (Spec (CommRingCat.of pt.K))⟩
        ((jleft.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj u₀.obj) :=
      ClosedSubstack.le_iff.mp hle _ _ mem
    have hZ₀' : Z₀.objects.prop ⟨op (Spec (CommRingCat.of pt.K))⟩
        ((X.X.toSchPseudofunctor.map (𝟙 (Spec (CommRingCat.of pt.K))).op.toLoc).toFunctor.obj
          u₀.obj.obj) := by
      have hiso : (Z₀.objects.prop ⟨op (Spec (CommRingCat.of pt.K))⟩).IsClosedUnderIsomorphisms :=
        Z₀.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
      exact (Z₀.objects.prop _).prop_of_iso
        ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId _)).symm.app u₀.obj.obj) hZ₀
    exact u₀.obj.property pt.K (𝟙 (Spec (.of pt.K))) hZ₀'
  exact ⟨Vbar, hdim, hNotLe, hInv⟩

end HodgeAtoms.Stack
