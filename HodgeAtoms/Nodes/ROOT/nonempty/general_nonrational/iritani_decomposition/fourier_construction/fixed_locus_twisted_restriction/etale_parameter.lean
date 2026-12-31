module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_test
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.open_part
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_point_range
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.api
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "pt(" A ")" => StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack A).toSchPseudofunctor)

/-- On a proper stack a family of open chart conditions which holds over zero
covers over every parameter outside a closed subset missing zero. -/
theorem bigJFixed_etale_parameter {Q : StackOver S₀}
    (hq : IsSeparatedDMFiniteType Q) (pr : dmFiniteTypeProperStacks.IsProperStack Q)
    {ι : Type} (V : ι → Scheme.{0}) (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) Q.X)
    (et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (cov : ∀ x : StackPoints Q.X, ∃ i, ∃ y : V i, StackPoints.ofScheme (v i) y = x)
    {A : Scheme.{0}} (a : A ⟶ S₀) (z : ℤ → A) (P : ℤ → ∀ i, Set (V i))
    (hp : ∀ i y, y ∈ P 0 i)
    (ho : ∀ i (s : V i ⟶ S₀), ∃ O : Set ↥(pullback a s : Scheme), IsOpen O ∧
      ∀ m (w : (pullback a s : Scheme)), pullback.fst a s w = z m →
        (w ∈ O ↔ pullback.snd a s w ∈ P m i)) :
    ∃ Z : Set A, IsClosed Z ∧ z 0 ∉ Z ∧
      ∀ m, z m ∉ Z → ∀ x : StackPoints Q.X, ∃ i, ∃ y : V i,
        StackPoints.ofScheme (v i) y = x ∧ y ∈ P m i := by
  classical
  let f := (toBaseHomL Q).left
  let g := schemeStackMap a
  let W := twoFibreProductStack f g
  let π : StackInGroupoids.Hom W Q.X := TauCeti.Stack.twoFiberProduct.fst.{1,0} f g
  let r : StackInGroupoids.Hom W (schemeStack A) := TauCeti.Stack.twoFiberProduct.snd.{1,0} f g
  have sq : IsTwoCartesian r π g f := isTwoCartesian_snd_fst f g
  have hc : @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology W) (dmFiniteTypeProperStacks.pointsTopology (schemeStack A)) (stackPointsMap r) :=
    ((IsProperMorphismDMStacks.iff_stackPointsMap hq (baseStackL_dm ℂ) _).mp
      (properDMStack_hom_isProper hq (baseStackL_dm ℂ) pr (toBaseHomL Q))).2.2.2 A g
  choose s hs using fun i => exists_schemeStackMap_iso ((v i).vcomp f)
  let U := fun i => pullback a (s i)
  have charts := fun i => exists_isTwoCartesian_of_paste sq (t := v i) (hs i).some
    (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback a (s i)))
  choose c sqc ec using charts
  have left (i) (w : U i) :
      stackPointsMap r (StackPoints.ofScheme (c i) w) = pt(A) (pullback.fst a (s i) w) := by
    have h := congrFun (stackPointsMap_comp_of_iso (c i) r _ (ec i).some) (pt(U i) w)
    change stackPointsMap r (stackPointsMap (c i) _) = _ at h
    erw [stackPointsMap_ofScheme_id,stackPointsMap_ofScheme_id,schemeStackMap_ofScheme_id] at h
    exact h
  have right (i) (w : U i) :
      stackPointsMap π (StackPoints.ofScheme (c i) w) =
        StackPoints.ofScheme (v i) (pullback.snd a (s i) w) := by
    obtain ⟨cell,_⟩ := (sqc i).exists_lift_isEquivalence
    have h := congrFun (stackPointsMap_comp_of_iso (c i) π _ cell) (pt(U i) w)
    change stackPointsMap π (stackPointsMap (c i) _) = _ at h
    erw [stackPointsMap_ofScheme_id,stackPointsMap_vcomp_apply,stackPointsMap_ofScheme_id,
      schemeStackMap_ofScheme_id,stackPointsMap_ofScheme_id] at h
    exact h
  choose O hO ht using fun i => ho i (s i)
  let D := ⋃ i, StackPoints.ofScheme (c i) '' O i
  have hd : IsOpen D := isOpen_iUnion fun i =>
    etaleChart_isOpenMap (c i) (isRepresentableWith_fst_of_isTwoCartesian (sqc i) (et i)) _ (hO i)
  refine ⟨pt(A) ⁻¹' (stackPointsMap r '' Dᶜ),
    (hc _ hd.isClosed_compl).preimage (isHomeomorph_stackPointsOfScheme_id A).continuous,?_,?_⟩
  · rintro ⟨b,hb,hz⟩
    obtain ⟨i,y,hy⟩ := cov (stackPointsMap π b)
    obtain ⟨u,hu⟩ := (stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _ (sqc i) b).mp
      ⟨pt(V i) y,(stackPointsMap_ofScheme_id _ _).trans hy⟩
    obtain ⟨w,rfl⟩ := (isHomeomorph_stackPointsOfScheme_id (U i)).surjective u
    erw [stackPointsMap_ofScheme_id] at hu
    apply hb
    refine Set.mem_iUnion.mpr ⟨i,w,?_,hu⟩
    have he := (isHomeomorph_stackPointsOfScheme_id A).injective
      ((left i w).symm.trans ((congrArg (stackPointsMap r) hu).trans hz))
    exact (ht i 0 w he).mpr (hp i _)
  · intro m hm x
    obtain ⟨i,y,hy⟩ := cov x
    obtain ⟨w,hw,hw'⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := s i)
      (z m) y (Subsingleton.elim _ _)
    have hd' : StackPoints.ofScheme (c i) w ∈ D := by
      by_contra he
      exact hm ⟨_,he,(left i w).trans (congrArg pt(A) hw)⟩
    obtain ⟨j,u,hu,he⟩ := Set.mem_iUnion.mp hd'
    have hl := (isHomeomorph_stackPointsOfScheme_id A).injective
      ((left j u).symm.trans ((congrArg (stackPointsMap r) he).trans
        ((left i w).trans (congrArg pt(A) hw))))
    refine ⟨j,_,(right j u).symm.trans ((congrArg (stackPointsMap π) he).trans
      ((right i w).trans ?_)),(ht j m u hl).mp hu⟩
    rw [hw',hy]

end HodgeAtoms.Stack
