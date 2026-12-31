module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_cycle_exists_unique
public import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CapChernDivisorUnit
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.closed_atlas
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.scheme_components
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_coefficient
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_dim_cycle
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.le_of_range_pointsMap_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.strict_transform.substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericPointGeneralizing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.FiniteTypeTwiceDimension
import StacksFrontier.AlgebraicGeometry.Groupoids.More.Properties.GenericOrbitInvariantAffine
import StacksFrontier.AlgebraicGeometry.Intersection.MovingLemma.StalkDimensions
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
import TauCeti.Topology.PureDimension

/-! # Generic points of an atlas and the components of a closed substack -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The dimension of a point of a scheme over a field. -/
local notation "dimAt[" p "]" =>
  Stacks.Chow.relativeDimension
    (Stacks.Chow.ChowSituation.dimensionFunction (Stacks.Chow.fieldChowSituation _)) p

/-- The point of the stack `X` given by a point of a scheme with a map to a closed substack. -/
local notation "ptAt[" X ", " W ", " p "]" =>
  StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp p
    (CommaMorphism.left (ClosedSubstack.inclusionOver X W)))

/-- The points of a closed substack are points of every closed substack containing it. -/
theorem range_pointsMap_subset_of_le' {Y : StackInGroupoids.{u}} {V W : ClosedSubstack Y}
    (h : V ≤ W) : Set.range (ClosedSubstack.pointsMap V) ⊆
      Set.range (ClosedSubstack.pointsMap W) := by
  rintro _ ⟨v, rfl⟩
  induction v using Quot.ind with
  | mk a =>
    exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField,
      ⟨a.x.1, ClosedSubstack.le_iff.mp h ⟨op a.S⟩ a.x.1 a.x.2⟩⟩, rfl⟩

/-- Every closed substack of a separated Deligne–Mumford stack of finite type over a field has an
étale atlas which is locally of finite type over the field. -/
theorem ClosedSubstack.exists_etaleAtlas_locallyOfFiniteType {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X) (F : ClosedSubstack X.X) :
    ∃ (A : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack A) F.toStack)
      (pA : A ⟶ Spec (CommRingCat.of K)), LocallyOfFiniteType pA ∧
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p := by
  obtain ⟨U, q, hqE, hqS⟩ := hX.1.exists_etale_atlas
  obtain ⟨J, i, r, hi, hr⟩ := closedSubstackInverseImageSchemeRep F U q
  obtain ⟨pU, hU⟩ : ∃ pU : U ⟶ Spec (CommRingCat.of K), LocallyOfFiniteType pU :=
    ⟨_, IntegralSubstack.chart_locallyOfFiniteType X hX.2.2 U q hqE⟩
  exact ⟨J, r, i ≫ pU, inferInstance, isRepresentableWith_fst_of_isTwoCartesian hr hqE,
    isRepresentableWith_fst_of_isTwoCartesian hr hqS⟩

/-- A generic point of an étale atlas of an integral closed substack lies over its generic
point. -/
theorem closure_pointOfScheme_eq_univ_of_genericPoint {B : Scheme.{u}} {X : StackOver B}
    (Y : IntegralClosedSubstack X) {J : Scheme.{u}} [IsLocallyNoetherian J]
    (q : StackInGroupoids.Hom (schemeStack J) Y.W.toStack)
    (hqE : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqS : IsRepresentableWith (HoldsViaSome @Surjective) q) (j : J) (hj : j ∈ genericPoints J) :
    @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Y.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme Y.W.toStack J q j) Set.univ := by
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) q := by
    refine ⟨hqE.1, hqE.2.1, fun T s => ?_⟩
    obtain ⟨R', π, hπ⟩ := hqE.2.2 T s
    have : Etale (yoneda.preimage (π.a ≫ R'.toBase)) := hπ
    exact ⟨R', π, inferInstance⟩
  let At : SmoothAtlas Y.W.toStack.toSchPseudofunctor := ⟨J, q, hsm, hqS⟩
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Y.W.toStack
  haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points Y.W.toStack) := Y.irreducible
  let φ : J → dmFiniteTypeProperStacks.points Y.W.toStack :=
    dmFiniteTypeProperStacks.pointOfScheme Y.W.toStack J q
  have hφc : Continuous φ := smoothAtlas_pointOfScheme_continuous Y.W.toStack At
  have hφo : IsOpenMap φ := smoothAtlas_pointOfScheme_isOpenMap Y.W.toStack At
  have hmem : ∀ O : Set (dmFiniteTypeProperStacks.points Y.W.toStack),
      IsOpen O → O.Nonempty → φ j ∈ O := by
    intro O hO hne
    have hd : closure (φ ⁻¹' O) = Set.univ := by
      rw [← hφo.preimage_closure_eq_closure_preimage hφc,
        (hO.dense hne).closure_eq, Set.preimage_univ]
    exact Stacks.AlgebraicGeometry.mem_of_mem_closure_of_mem_genericPoints
      ⟨φ ⁻¹' O, hO.preimage hφc⟩ hj (by change j ∈ closure (φ ⁻¹' O); rw [hd]; trivial)
  change closure {φ j} = Set.univ
  refine Set.eq_univ_of_forall fun y => mem_closure_iff.mpr fun O hO hy => ?_
  exact ⟨φ j, hmem O hO ⟨y, hy⟩, rfl⟩

/-- The closure of the point under a generic point of an étale atlas of an integral closed substack
consists of the points of the substack. -/
theorem closure_ofScheme_eq_range_of_genericPoint {B : Scheme.{u}} {X : StackOver B}
    (Y : IntegralClosedSubstack X) {J : Scheme.{u}} [IsLocallyNoetherian J]
    (q : StackInGroupoids.Hom (schemeStack J) Y.W.toStack)
    (hqE : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqS : IsRepresentableWith (HoldsViaSome @Surjective) q) (j : J) (hj : j ∈ genericPoints J) :
    closure {StackPoints.ofScheme (q.vcomp (Y.W.inclusionOver X).left) j} =
      Set.range (ClosedSubstack.pointsMap Y.W) := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Y.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  have hgen' : closure ({dmFiniteTypeProperStacks.pointOfScheme Y.W.toStack J q j} :
      Set (dmFiniteTypeProperStacks.points Y.W.toStack)) = Set.univ :=
    closure_pointOfScheme_eq_univ_of_genericPoint Y q hqE hqS j hj
  have hemb : Topology.IsClosedEmbedding (ClosedSubstack.pointsMap Y.W) :=
    ⟨ClosedSubstack.pointsMap_embedding Y.W, ClosedSubstack.pointsMap_isClosed_range Y.W⟩
  rw [← ClosedSubstack.pointsMap_ofScheme X Y.W J q j]
  exact (congrArg closure Set.image_singleton.symm).trans
    ((hemb.closure_image_eq _).trans
      ((congrArg (Set.image (ClosedSubstack.pointsMap Y.W)) hgen').trans Set.image_univ))

/-- The étale atlas of a component which is a closed subscheme of an atlas, with its comparison on
points and the dimension of its generic points. -/
theorem exists_component_atlas {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (F : ClosedSubstack X.X)
    {A : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack A) F.toStack)
    (pA : A ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType pA]
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (V : IntegralClosedSubstack X) (hVF : V.W ≤ F) :
    ∃ (J : Scheme.{u}) (i : J ⟶ A) (q : StackInGroupoids.Hom (schemeStack J) V.W.toStack),
      AlgebraicGeometry.IsClosedImmersion i ∧ IsLocallyNoetherian J ∧
      IsRepresentableWith (HoldsViaSome @Etale) q ∧
      IsRepresentableWith (HoldsViaSome @Surjective) q ∧
      q.vcomp (V.W.inclusionOver X).left =
        (HodgeAtoms.schemeStackMap i).vcomp (p.vcomp (F.inclusionOver X).left) ∧
      (∀ j : J, StackPoints.ofScheme (q.vcomp (V.W.inclusionOver X).left) j =
        StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) (i.base j)) ∧
      (∀ a : A, StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) a ∈
        Set.range (ClosedSubstack.pointsMap V.W) → a ∈ Set.range i.base) ∧
      (∀ n : ℕ, V.dimension = (n : WithBot ℕ∞) → ∀ j ∈ genericPoints J,
        dimAt[pA] (i.base j) = n) ∧ (genericPoints J).Nonempty := by
  obtain ⟨J, i, q, hi, hqE, hqS, hq, hmem⟩ := exists_closedAtlas X F V.W hVF p hpE hpS
  have hJ : IsLocallyNoetherian J := LocallyOfFiniteType.isLocallyNoetherian (i ≫ pA)
  refine ⟨J, i, q, hi, hJ, hqE, hqS, hq, fun j => ?_, hmem, fun n hn j hj => ?_, ?_⟩
  · exact (congrArg (fun G : StackInGroupoids.Hom (schemeStack J) X.X =>
      StackPoints.ofScheme G j) hq).trans (StackPoints.ofScheme_precomp _ i j)
  · have hpure := IntegralSubstack.atlas_isPureDimensional K X V n hn J q hqE hqS
    have h₁ : topologicalKrullDim (closure ({j} : Set J)) = (n : WithBot ℕ∞) :=
      TauCeti.isPureDimensional_iff.mp hpure _ hj
    have h₂ := Stacks.AlgebraicGeometry.relativeDimension_eq_of_topologicalKrullDim_closure_eq K
      (i ≫ pA) h₁
    exact (Stacks.Chow.relativeDimension_comp_closedImmersion _ i pA j).symm.trans h₂
  · letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    obtain ⟨y⟩ := V.irreducible.toNonempty
    have hsm : IsRepresentableWith (HoldsViaSome @Smooth) q := by
      refine ⟨hqE.1, hqE.2.1, fun T s => ?_⟩
      obtain ⟨R', π, hπ⟩ := hqE.2.2 T s
      have : Etale (yoneda.preimage (π.a ≫ R'.toBase)) := hπ
      exact ⟨R', π, inferInstance⟩
    obtain ⟨u0, -⟩ := smoothAtlas_pointOfScheme_surjective V.W.toStack ⟨J, q, hsm, hqS⟩ y
    obtain ⟨α0, hα0, -⟩ := Stacks.AlgebraicGeometry.exists_mem_genericPoints_mem_closure u0
    exact ⟨α0, hα0⟩

variable {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
  (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X) (F : ClosedSubstack X.X)
  {A : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack A) F.toStack)
  (pA : A ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType pA]
  (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
  (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p)

include hX hpE hpS pA

/-- Every generic point of an étale atlas of a closed substack `F` lies over the generic point of an
integral closed substack which is maximal among those contained in `F`. -/
theorem exists_component_of_genericPoint (x : A) (hx : x ∈ genericPoints A) :
    ∃ V : IntegralClosedSubstack X, V.W ≤ F ∧
      (∀ Y : IntegralClosedSubstack X, Y.W ≤ F → V.W ≤ Y.W → Y.W ≤ V.W) ∧
      closure {StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) x} =
        Set.range (ClosedSubstack.pointsMap V.W) := by
  obtain ⟨V, hV⟩ := cyclePushforward_strict_transform_substack hX
    (StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) x)
  have hcl : closure {StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) x} =
      Set.range (ClosedSubstack.pointsMap V.W) := hV
  have hxV : StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) x ∈
      Set.range (ClosedSubstack.pointsMap V.W) := hcl ▸ subset_closure rfl
  have hVF : V.W ≤ F := by
    refine integralClosedSubstack_le_of_range_points_subset V F ?_
    rw [← hcl]
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_)
      (ClosedSubstack.pointsMap_isClosed_range F)
    exact ⟨StackPoints.ofScheme p x, ClosedSubstack.pointsMap_ofScheme X F A p x⟩
  refine ⟨V, hVF, fun Y hYF hVY => ?_, hcl⟩
  obtain ⟨J, i, q, hi, hJ, hqE, hqS, -, hpt, hmem, -, -⟩ :=
    exists_component_atlas F p pA hpE hpS Y hYF
  obtain ⟨j, rfl⟩ := hmem x (range_pointsMap_subset_of_le' hVY hxV)
  have hj : j ∈ genericPoints J := cartier_mem_genericPoints_of_finite i j hx
  refine integralClosedSubstack_le_of_range_points_subset Y V.W ?_
  rw [← closure_ofScheme_eq_range_of_genericPoint Y q hqE hqS j hj, hpt j, hcl]

/-- The dimension of a generic point of an étale atlas is the dimension of every integral closed
substack which contains the point below it. -/
theorem relativeDimension_eq_dimension_of_genericPoint (x : A) (hx : x ∈ genericPoints A)
    (V : IntegralClosedSubstack X) (hVF : V.W ≤ F) (n : ℕ)
    (hn : V.dimension = (n : WithBot ℕ∞))
    (hxV : StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) x ∈
      Set.range (ClosedSubstack.pointsMap V.W)) : dimAt[pA] x = n := by
  obtain ⟨J, i, q, hi, hJ, hqE, hqS, -, hpt, hmem, hdim, -⟩ :=
    exists_component_atlas F p pA hpE hpS V hVF
  obtain ⟨j, rfl⟩ := hmem x hxV
  exact hdim n hn j (cartier_mem_genericPoints_of_finite i j hx)

/-- If all components of a closed substack have dimension `n`, then all points of an étale atlas
have dimension at most `n`. -/
theorem relativeDimension_le_of_components (n : ℕ)
    (hF : ∀ V : IntegralClosedSubstack X, V.W ≤ F →
      (∀ Y : IntegralClosedSubstack X, Y.W ≤ F → V.W ≤ Y.W → Y.W ≤ V.W) →
      V.dimension = (n : WithBot ℕ∞)) (a : A) : dimAt[pA] a ≤ n := by
  obtain ⟨x, hx, hxa⟩ := Stacks.AlgebraicGeometry.exists_mem_genericPoints_mem_closure a
  obtain ⟨V, hVF, hmax, hcl⟩ := exists_component_of_genericPoint hX F p pA hpE hpS x hx
  have h := relativeDimension_eq_dimension_of_genericPoint hX F p pA hpE hpS x hx V hVF n
    (hF V hVF hmax) (hcl ▸ subset_closure rfl)
  exact (Stacks.Chow.relativeDimension_le_of_specializes (Stacks.Chow.fieldChowSituation K) pA
    (specializes_iff_mem_closure.mpr hxa)).trans h.le

/-- Let all points of an étale atlas of a closed substack `F` have dimension at most `n`, and let
`Z` be an integral closed substack of dimension `n` contained in `F`. Then `Z` is maximal in `F`,
and the atlas has a point of dimension `n` over the generic point of `Z`. -/
theorem exists_point_of_dimension_eq (n : ℕ) (hdim : ∀ a : A, dimAt[pA] a ≤ n)
    (Z : IntegralClosedSubstack X) (hZF : Z.W ≤ F) (hZ : Z.dimension = (n : WithBot ℕ∞)) :
    (∀ Y : IntegralClosedSubstack X, Y.W ≤ F → Z.W ≤ Y.W → Y.W ≤ Z.W) ∧
    ∃ a : A, dimAt[pA] a = n ∧
      closure {StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) a} =
        Set.range (ClosedSubstack.pointsMap Z.W) := by
  obtain ⟨J, i, q, hi, hJ, hqE, hqS, -, hpt, hmem, hd, j, hj⟩ :=
    exists_component_atlas F p pA hpE hpS Z hZF
  have hclZ : closure {StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) (i.base j)} =
      Set.range (ClosedSubstack.pointsMap Z.W) := by
    rw [← hpt j]
    exact closure_ofScheme_eq_range_of_genericPoint Z q hqE hqS j hj
  have hda := hd n hZ j hj
  refine ⟨fun Y hYF hZY => ?_, i.base j, hda, hclZ⟩
  have hgen : i.base j ∈ genericPoints A :=
    mem_genericPoints_of_relativeDimension_le pA _ fun y _ => (hdim y).trans hda.ge
  obtain ⟨V, hVF, hmax, hcl⟩ :=
    exists_component_of_genericPoint hX F p pA hpE hpS _ hgen
  have hVZ : V.W ≤ Z.W := integralClosedSubstack_le_of_range_points_subset V Z.W
    (hcl.symm.trans hclZ).subset
  have hZV : Z.W ≤ V.W := integralClosedSubstack_le_of_range_points_subset Z V.W
    (hclZ.symm.trans hcl).subset
  exact (hmax Y hYF (hVZ.trans hZY)).trans hVZ

/-- Let all points of an étale atlas of a closed substack `F` have dimension at most `k`. At an
integral closed substack `Z` of dimension `k` contained in `F`, the coefficient of the fundamental
cycle of `F` is the length of the local ring of the atlas at every point of dimension `k` over a
point of `Z`; such a point lies over the generic point of `Z`. -/
theorem fundamentalCycle_eq_length_of_dimension (k : ℤ) (hdim : ∀ a : A, dimAt[pA] a ≤ k)
    [IsLocallyNoetherian A]
    (Z : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) (hZF : Z.1.W ≤ F) (a : A)
    (ha : dimAt[pA] a = k)
    (haZ : StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) a ∈
      Set.range (ClosedSubstack.pointsMap Z.1.W)) :
    (closedSubstackFundamentalCycle_existsUnique X hX F k).exists.choose Z =
      ((SchemeFundamentalCyclePreparation.genericComponentLengthCycle A a : ℤ) : ℚ) ∧
    closure {StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) a} =
      Set.range (ClosedSubstack.pointsMap Z.1.W) := by
  have hkn : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg Z.2.2
  have hgen : a ∈ genericPoints A :=
    mem_genericPoints_of_relativeDimension_le pA _ fun y _ => (hdim y).trans ha.ge
  obtain ⟨V, hVF, hmax, hcl⟩ := exists_component_of_genericPoint hX F p pA hpE hpS a hgen
  have hVZ : V.W ≤ Z.1.W := by
    refine integralClosedSubstack_le_of_range_points_subset V Z.1.W ?_
    rw [← hcl]
    exact closure_minimal (Set.singleton_subset_iff.mpr haZ)
      (ClosedSubstack.pointsMap_isClosed_range Z.1.W)
  have hZV : Z.1.W ≤ V.W := hmax Z.1 hZF hVZ
  have hclZ : closure {StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) a} =
      Set.range (ClosedSubstack.pointsMap Z.1.W) :=
    hcl.trans ((range_pointsMap_subset_of_le' hVZ).antisymm (range_pointsMap_subset_of_le' hZV))
  refine ⟨?_, hclZ⟩
  obtain ⟨J, i, q, hi, hJ, hqE, hqS, -, hpt, hmem, -, -⟩ :=
    exists_component_atlas F p pA hpE hpS Z.1 hZF
  obtain ⟨j, rfl⟩ := hmem a haZ
  have hj : j ∈ genericPoints J := cartier_mem_genericPoints_of_finite i j hgen
  exact cartier_fundamentalCycle_eq_length_of_atlas hX F k Z
    ⟨hZF, fun Y hYF hZY => (hmax Y hYF (hVZ.trans hZY)).trans hVZ⟩ A inferInstance p hpE hpS
    (i.base j) hgen ⟨J, q, j, closure_pointOfScheme_eq_univ_of_genericPoint Z.1 q hqE hqS j hj,
      hpt j⟩

end HodgeAtoms.Stack
