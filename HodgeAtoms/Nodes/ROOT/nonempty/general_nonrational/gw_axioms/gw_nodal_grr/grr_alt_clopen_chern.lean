module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bounded_locally_free_complex_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bounded_locally_free_complex_map.cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bounded_locally_free_complex_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bounded_locally_free_complex_map.exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_clopen_chern_todd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_clopen_chern_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_clopen_chern_todd_independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_clopen_chern_todd.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_resolution_independence
import HodgeAtoms.Nodes.Concepts.clopen_rank_partition
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsFullyFaithful

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u v

/-- A finite locally free module whose small étale realization is zero is itself zero. -/
theorem stackFiniteLocallyFree_toEtale_isZero_of_carrier_isZero
    {Y : StackInGroupoids.{u}} {F : StackFiniteLocallyFreeModule Y}
    (hF : IsZero F.carrier) :
    IsZero (stackFiniteLocallyFree_toEtale F) := by
  rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero] at hF ⊢
  have h := congrArg (fun f : F.carrier ⟶ F.carrier =>
    stackFiniteLocallyFree_toEtaleMap f) hF
  simpa [stackFiniteLocallyFree_toEtaleMap_id,
    stackFiniteLocallyFree_toEtaleMap_zero] using h

/-- Pullback along a representable flat morphism of a module with zero small étale realization
again has zero small étale realization. -/
theorem stackFiniteLocallyFree_toEtale_pullback_isZero
    {Y Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Z Y)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g)
    (F : StackFiniteLocallyFreeModule Y)
    (hF : IsZero (stackFiniteLocallyFree_toEtale F)) :
    IsZero (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F)) := by
  let M := stackFiniteLocallyFree_toEtale F
  have hR1 : IsZero ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison Y).hom).obj M) :=
    Functor.map_isZero _ hF
  let φ := inducedEtaleRingedToposMorphism g hY hZ
  let Fmod := Sheaf.modulePullback
      (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing Z.toSchPseudofunctor) φ
  haveI : Fmod.IsLeftAdjoint :=
    (Sheaf.modulePullbackDirectImageAdjunction
      (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing Z.toSchPseudofunctor) φ).isLeftAdjoint
  have hFexact := representableFlat_modulePullback_exact g hY hZ hflat
  haveI : PreservesFiniteLimits Fmod := hFexact.1
  haveI : PreservesFiniteColimits Fmod := hFexact.2
  have hR2 : IsZero (Fmod.obj
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Y).hom).obj M)) :=
    Functor.map_isZero Fmod hR1
  have hR3 : IsZero (rationalSectionPullbackTarget g hZ hY M) :=
    Functor.map_isZero
      (SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Z).inv) hR2
  obtain ⟨e⟩ :=
    stackFiniteLocallyFree_toEtale_pullback_iso g hY hZ F
  exact IsZero.of_iso hR3 e.symm

/-- The componentwise Chern character operations of a module with zero carrier vanish on every
clopen rank partition piece. -/
theorem stackClopenChernTodd_zero_of_isZero
    {k : Type u} [Field k] {Y : StackOver (Spec (CommRingCat.of k))}
    {hY : IsSeparatedDMFiniteType Y}
    {ι : Type v} {F : ι → StackFiniteLocallyFreeModule Y.X}
    (R : StackBundleRankPartition Y hY F)
    (i : ι) (hF : IsZero (F i).carrier) (j : ℕ) (m : ℤ) :
    (stackClopenChernTodd R i j m).1 = 0 := by
  classical
  have htoEtZero : IsZero (stackFiniteLocallyFree_toEtale (F i)) :=
    stackFiniteLocallyFree_toEtale_isZero_of_carrier_isZero hF
  have hflat_of_open : ∀ {Z : StackInGroupoids.{u}} (rb : StackInGroupoids.Hom Z Y.X)
      (hOpen : representableOpenImmersion Y.X.toSchPseudofunctor Z.toSchPseudofunctor rb),
      IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) rb := by
    intro Z rb hOpen
    rcases hOpen with ⟨h1, h2, h3⟩
    have hRep : IsRepresentableWith
        (fun Z T (q : Z ⟶ yoneda.obj T) =>
          ∃ (V : Scheme.{u}) (e : yoneda.obj V ≅ Z) (p : V ⟶ T),
            e.hom ≫ q = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p) rb := by
      refine ⟨h1, h2, ?_⟩
      intro T t
      obtain ⟨Rspace, V, e, hV⟩ := h3 T t
      refine ⟨Rspace, V, e.symm,
        yoneda.preimage (e.inv ≫ Rspace.toBase), ?_, hV⟩
      rw [yoneda.map_preimage]
      rfl
    exact isRepresentableWith_holdsViaSome_of_isRepresentableOpenImmersion hRep
      (fun {S T} (p : S ⟶ T) [AlgebraicGeometry.IsOpenImmersion p] => by
        exact inferInstance)
  rw [stackClopenChernTodd_def]
  simp only [Prod.fst_sum]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply, LinearMap.zero_apply, LinearMap.comp_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  let U := (R.partition.piece b).toStackOver Y
  let r := (R.partition.piece b).inclusionOver Y
  let W := stackFiniteLocallyFree_pullback r.left (F i)
  let res : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup U.X m :=
    Eq.mp (congrArg (fun n => rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup U.X n)
      (show m + ((0 : ℕ) : ℤ) = m from add_zero m))
      (rationalChowFlatPullback (R.good b) hY r (R.flat b) 0 (R.relDim b) m)
  let push := chowProperPushforward k (m - (j : ℤ)) (R.good b) hY r (R.proper b)
  have hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) r.left :=
    hflat_of_open r.left (R.partition.isOpen b)
  have hWzero : IsZero (stackFiniteLocallyFree_toEtale W) :=
    stackFiniteLocallyFree_toEtale_pullback_isZero r.left hY.1 (R.good b).1
      hflat (F i) htoEtZero
  have hch := grrChernCharacter_zero_of_toEtale_isZero (R.good b) W
    (R.rank i b) (R.hasRank i b) hWzero j m
  change push ((dmStackChernCharacter U (R.good b)).1 W (R.rank i b)
    (R.hasRank i b) j m (res x)) = 0
  rw [LinearMap.congr_fun hch (res x)]
  simp

/-- Additivity of the componentwise Chern character operations on a direct sum of two
Cartesian finite locally free modules. -/
theorem stackClopenChernTodd_biprod_add
    {k : Type u} [Field k] {Y : StackOver (Spec (CommRingCat.of k))}
    (hY : IsSeparatedDMFiniteType Y)
    {ι : Type v} [Finite ι]
    (A B : ι → StackFiniteLocallyFreeModule Y.X)
    (RA : StackBundleRankPartition Y hY A)
    (RB : StackBundleRankPartition Y hY B)
    (RE : StackBundleRankPartition Y hY
      (fun i => stackFiniteLocallyFree_biprod (A i) (B i)))
    (i : ι) (j : ℕ) (m : ℤ) :
    (stackClopenChernTodd RE i j m).1 =
      (stackClopenChernTodd RA i j m).1 +
        (stackClopenChernTodd RB i j m).1 := by
  classical
  let F : (ι ⊕ ι ⊕ ι) → StackFiniteLocallyFreeModule Y.X := fun x =>
    match x with
    | Sum.inl i => A i
    | Sum.inr (Sum.inl i) => B i
    | Sum.inr (Sum.inr i) => stackFiniteLocallyFree_biprod (A i) (B i)
  obtain ⟨T⟩ := stackBundleRankPartition_nonempty Y hY F
  let RA0 : StackBundleRankPartition Y hY A :=
    { size := T.size
      partition := T.partition
      good := T.good
      proper := T.proper
      flat := T.flat
      relDim := T.relDim
      rank := fun i a => T.rank (Sum.inl i) a
      hasRank := fun i a x t => T.hasRank (Sum.inl i) a x t }
  let RB0 : StackBundleRankPartition Y hY B :=
    { size := T.size
      partition := T.partition
      good := T.good
      proper := T.proper
      flat := T.flat
      relDim := T.relDim
      rank := fun i a => T.rank (Sum.inr (Sum.inl i)) a
      hasRank := fun i a x t => T.hasRank (Sum.inr (Sum.inl i)) a x t }
  let RE0 : StackBundleRankPartition Y hY
      (fun i => stackFiniteLocallyFree_biprod (A i) (B i)) :=
    { size := T.size
      partition := T.partition
      good := T.good
      proper := T.proper
      flat := T.flat
      relDim := T.relDim
      rank := fun i a => T.rank (Sum.inr (Sum.inr i)) a
      hasRank := fun i a x t => T.hasRank (Sum.inr (Sum.inr i)) a x t }
  have hRA : stackClopenChernTodd RA i j m = stackClopenChernTodd RA0 i j m := by
    have h := stackClopenChernTodd_independent Y hY A
    exact (h.2 RA RA0).2 i j m
  have hRB : stackClopenChernTodd RB i j m = stackClopenChernTodd RB0 i j m := by
    have h := stackClopenChernTodd_independent Y hY B
    exact (h.2 RB RB0).2 i j m
  have hRE : stackClopenChernTodd RE i j m = stackClopenChernTodd RE0 i j m := by
    have h := stackClopenChernTodd_independent Y hY
      (fun i => stackFiniteLocallyFree_biprod (A i) (B i))
    exact (h.2 RE RE0).2 i j m
  rw [hRA, hRB, hRE]
  rw [stackClopenChernTodd_def, stackClopenChernTodd_def, stackClopenChernTodd_def]
  simp only [Prod.fst_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  let U := (T.partition.piece b).toStackOver Y
  let r := (T.partition.piece b).inclusionOver Y
  let res : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup U.X m :=
    Eq.mp (congrArg (fun n => rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup U.X n)
      (show m + ((0 : ℕ) : ℤ) = m from add_zero m))
      (rationalChowFlatPullback (T.good b) hY r (T.flat b) 0 (T.relDim b) m)
  let push := chowProperPushforward k (m - (j : ℤ)) (T.good b) hY r (T.proper b)
  let E' := stackFiniteLocallyFree_pullback r.left
    (stackFiniteLocallyFree_biprod (A i) (B i))
  let A' := stackFiniteLocallyFree_pullback r.left (A i)
  let B' := stackFiniteLocallyFree_pullback r.left (B i)
  obtain ⟨f, g, w, hSE⟩ := toEtale_biprod_shortExact r.left (A i) (B i)
  have hwhite := ((chernOperations_whitney U (T.good b)).2 A' E' B'
    (RA0.rank i b) (RE0.rank i b) (RB0.rank i b)
    (RA0.hasRank i b) (RE0.hasRank i b) (RB0.hasRank i b)
    f g w hSE).2 j m
  change push.comp (((dmStackChernCharacter U (T.good b)).1 E'
      (RE0.rank i b) (RE0.hasRank i b) j m).comp res) =
    push.comp (((dmStackChernCharacter U (T.good b)).1 A'
      (RA0.rank i b) (RA0.hasRank i b) j m).comp res) +
    push.comp (((dmStackChernCharacter U (T.good b)).1 B'
      (RB0.rank i b) (RB0.hasRank i b) j m).comp res)
  rw [hwhite]
  simp only [LinearMap.add_comp, LinearMap.comp_add]

/-- The alternating sum of the componentwise Chern character operations on the terms of a
bounded complex, indexed by its support interval. -/
def grrAltClopenChern
    {k : Type u} [Field k] {Y : StackOver (Spec (CommRingCat.of k))}
    {hY : IsSeparatedDMFiniteType Y} {K : StackBoundedLocallyFreeComplex Y.X}
    (R : StackBundleRankPartition Y hY
      (fun a : Finset.Icc K.lower K.upper => K.term a.val))
    (j : ℕ) (m : ℤ) :
    rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (j : ℤ)) :=
  ∑ a : Finset.Icc K.lower K.upper,
    ((a.val : ℤ).negOnePow) • (stackClopenChernTodd R a j m).1

/-- The alternating clopen Chern character of a mapping cone is the difference of those of its
source and target, independently of the chosen clopen rank partitions. -/
theorem grrAltClopenChern_mappingCone
    {k : Type u} [Field k] {Y : StackOver (Spec (CommRingCat.of k))}
    (hY : IsSeparatedDMFiniteType Y)
    {K L : StackBoundedLocallyFreeComplex Y.X}
    (f : StackBoundedLocallyFreeComplexMap K L)
    (RK : StackBundleRankPartition Y hY
      (fun a : Finset.Icc K.lower K.upper => K.term a.val))
    (RL : StackBundleRankPartition Y hY
      (fun b : Finset.Icc L.lower L.upper => L.term b.val))
    (RC : StackBundleRankPartition Y hY
      (fun c : Finset.Icc (StackBoundedLocallyFreeComplex.mappingCone f).lower
          (StackBoundedLocallyFreeComplex.mappingCone f).upper =>
        (StackBoundedLocallyFreeComplex.mappingCone f).term c.val))
    (j : ℕ) (m : ℤ) :
    grrAltClopenChern RC j m =
      grrAltClopenChern RL j m - grrAltClopenChern RK j m := by
  classical
  let C := StackBoundedLocallyFreeComplex.mappingCone f
  let IC := Finset.Icc C.lower C.upper
  let IL := Finset.Icc L.lower L.upper
  let IK := Finset.Icc K.lower K.upper
  let IA := Finset.Icc (K.lower - 1) K.upper
  have hClow : C.lower = min (K.lower - 1) L.lower :=
    StackBoundedLocallyFreeComplex.mappingCone_lower f
  have hCup : C.upper = max K.upper L.upper :=
    StackBoundedLocallyFreeComplex.mappingCone_upper f
  let A : IC → StackFiniteLocallyFreeModule Y.X := fun a => K.term (a.val + 1)
  let B : IC → StackFiniteLocallyFreeModule Y.X := fun a => L.term a.val
  let E : IC → StackFiniteLocallyFreeModule Y.X := fun a =>
    stackFiniteLocallyFree_biprod (A a) (B a)
  let RC_E : StackBundleRankPartition Y hY E :=
    { size := RC.size
      partition := RC.partition
      good := RC.good
      proper := RC.proper
      flat := RC.flat
      relDim := RC.relDim
      rank := fun i b => RC.rank i b
      hasRank := fun i b x t => by
        have h := RC.hasRank i b x t
        simpa only [C, E, A, B,
          StackBoundedLocallyFreeComplex.mappingCone_term f i] using h }
  have htransport : ∀ {U : StackOver (Spec (CommRingCat.of k))}
      (hU : IsSeparatedDMFiniteType U)
      (W W' : StackFiniteLocallyFreeModule U.X) (e : W = W')
      (r : ℕ)
      (hW : ∀ (x : U.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (W.pullback x).rank t = r)
      (hW' : ∀ (x : U.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (W'.pullback x).rank t = r)
      (j : ℕ) (m : ℤ),
      (dmStackChernCharacter U hU).1 W r hW j m =
        (dmStackChernCharacter U hU).1 W' r hW' j m := by
    intro U hU W W' e r hW hW' j m
    subst e
    rfl
  have htransportTodd : ∀ {U : StackOver (Spec (CommRingCat.of k))}
      (hU : IsSeparatedDMFiniteType U)
      (W W' : StackFiniteLocallyFreeModule U.X) (e : W = W')
      (r : ℕ)
      (hW : ∀ (x : U.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (W.pullback x).rank t = r)
      (hW' : ∀ (x : U.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (W'.pullback x).rank t = r)
      (j : ℕ) (m : ℤ),
      (dmStackChernCharacter U hU).2.1 W r hW j m =
        (dmStackChernCharacter U hU).2.1 W' r hW' j m := by
    intro U hU W W' e r hW hW' j m
    subst e
    rfl
  have hRC_E : ∀ a j m,
      stackClopenChernTodd RC a j m = stackClopenChernTodd RC_E a j m := by
    intro a j m
    rw [stackClopenChernTodd_def, stackClopenChernTodd_def]
    dsimp only [RC_E]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      let U := (RC.partition.piece b).toStackOver Y
      let r := (RC.partition.piece b).inclusionOver Y
      let res : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup U.X m :=
        Eq.mp (congrArg (fun n => rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup U.X n)
          (show m + ((0 : ℕ) : ℤ) = m from add_zero m))
          (rationalChowFlatPullback (RC.good b) hY r (RC.flat b) 0 (RC.relDim b) m)
      let push := chowProperPushforward k (m - (j : ℤ)) (RC.good b) hY r (RC.proper b)
      let W : StackFiniteLocallyFreeModule U.X :=
        stackFiniteLocallyFree_pullback r.left
          ((StackBoundedLocallyFreeComplex.mappingCone f).term a.val)
      let W' : StackFiniteLocallyFreeModule U.X :=
        stackFiniteLocallyFree_pullback r.left (E a)
      have eW : W = W' :=
        congrArg (fun M => stackFiniteLocallyFree_pullback r.left M)
          (StackBoundedLocallyFreeComplex.mappingCone_term f a.val)
      have hW' : ∀ (x : U.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (W'.pullback x).rank t = RC.rank a b :=
        fun x t => RC_E.hasRank a b x t
      change push.comp (((dmStackChernCharacter U (RC.good b)).1 W (RC.rank a b)
          (RC.hasRank a b) j m).comp res) =
        push.comp (((dmStackChernCharacter U (RC.good b)).1 W' (RC.rank a b)
          hW' j m).comp res)
      exact congrArg (fun L => push.comp (L.comp res))
        (htransport (RC.good b) W W' eW (RC.rank a b) (RC.hasRank a b) hW' j m)
    · simp only [Prod.snd_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      let U := (RC.partition.piece b).toStackOver Y
      let r := (RC.partition.piece b).inclusionOver Y
      let res : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup U.X m :=
        Eq.mp (congrArg (fun n => rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup U.X n)
          (show m + ((0 : ℕ) : ℤ) = m from add_zero m))
          (rationalChowFlatPullback (RC.good b) hY r (RC.flat b) 0 (RC.relDim b) m)
      let push := chowProperPushforward k (m - (j : ℤ)) (RC.good b) hY r (RC.proper b)
      let W : StackFiniteLocallyFreeModule U.X :=
        stackFiniteLocallyFree_pullback r.left
          ((StackBoundedLocallyFreeComplex.mappingCone f).term a.val)
      let W' : StackFiniteLocallyFreeModule U.X :=
        stackFiniteLocallyFree_pullback r.left (E a)
      have eW : W = W' :=
        congrArg (fun M => stackFiniteLocallyFree_pullback r.left M)
          (StackBoundedLocallyFreeComplex.mappingCone_term f a.val)
      have hW' : ∀ (x : U.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (W'.pullback x).rank t = RC.rank a b :=
        fun x t => RC_E.hasRank a b x t
      change push.comp (((dmStackChernCharacter U (RC.good b)).2.1 W (RC.rank a b)
          (RC.hasRank a b) j m).comp res) =
        push.comp (((dmStackChernCharacter U (RC.good b)).2.1 W' (RC.rank a b)
          hW' j m).comp res)
      exact congrArg (fun L => push.comp (L.comp res))
        (htransportTodd (RC.good b) W W' eW (RC.rank a b) (RC.hasRank a b) hW' j m)
  obtain ⟨PA⟩ := stackBundleRankPartition_nonempty Y hY A
  obtain ⟨PB⟩ := stackBundleRankPartition_nonempty Y hY B
  have hAdd : ∀ a : IC,
      (stackClopenChernTodd RC_E a j m).1 =
        (stackClopenChernTodd PA a j m).1 +
          (stackClopenChernTodd PB a j m).1 := by
    intro a
    exact stackClopenChernTodd_biprod_add hY A B PA PB RC_E a j m
  let SA : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (j : ℤ)) :=
    ∑ a : IC, ((a.val : ℤ).negOnePow) • (stackClopenChernTodd PA a j m).1
  let SB : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (j : ℤ)) :=
    ∑ a : IC, ((a.val : ℤ).negOnePow) • (stackClopenChernTodd PB a j m).1
  have hRC : grrAltClopenChern RC j m = SA + SB := by
    simp only [grrAltClopenChern, SA, SB]
    have h1 : (∑ a : IC, ((a.val : ℤ).negOnePow) •
        (stackClopenChernTodd RC a j m).1) =
        ∑ a : IC, ((a.val : ℤ).negOnePow) •
          (stackClopenChernTodd RC_E a j m).1 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hRC_E a j m]
    rw [h1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hAdd a, smul_add]
  have hLtermZero : ∀ (a : ℤ), (a < L.lower ∨ L.upper < a) →
      IsZero (L.term a).carrier := by
    intro a ha
    rcases ha with ha | ha
    · haveI : L.complex.IsStrictlyGE L.lower := L.ge
      exact IsZero.of_iso (L.complex.isZero_of_isStrictlyGE L.lower a ha) (L.termIso a)
    · haveI : L.complex.IsStrictlyLE L.upper := L.le
      exact IsZero.of_iso (L.complex.isZero_of_isStrictlyLE L.upper a ha) (L.termIso a)
  let ILtype := Finset.Icc L.lower L.upper
  let pL : IC → Prop := fun a => L.lower ≤ a.val ∧ a.val ≤ L.upper
  let eLsub : ILtype ≃ {a : IC // pL a} :=
    { toFun := fun b =>
        ⟨⟨b.val, by
            rw [Finset.mem_Icc]
            have hb := Finset.mem_Icc.mp b.property
            constructor <;> omega⟩,
          ⟨by have hb := Finset.mem_Icc.mp b.property; exact hb.1,
           by have hb := Finset.mem_Icc.mp b.property; exact hb.2⟩⟩
      invFun := fun a => ⟨a.val.val, Finset.mem_Icc.mpr a.property⟩
      left_inv := fun b => Subtype.ext rfl
      right_inv := fun a => Subtype.ext (Subtype.ext rfl) }
  let PBrest : StackBundleRankPartition Y hY
      (fun b : ILtype => L.term b.val) :=
    { size := PB.size
      partition := PB.partition
      good := PB.good
      proper := PB.proper
      flat := PB.flat
      relDim := PB.relDim
      rank := fun b c => PB.rank (eLsub b).val c
      hasRank := fun b c x t => PB.hasRank (eLsub b).val c x t }
  have hPBrest_ind : ∀ b : ILtype,
      stackClopenChernTodd PBrest b j m = stackClopenChernTodd RL b j m := by
    intro b
    have h := stackClopenChernTodd_independent Y hY
      (fun b : ILtype => L.term b.val)
    exact (h.2 PBrest RL).2 b j m
  have hSB : SB = grrAltClopenChern RL j m := by
    simp only [SB, grrAltClopenChern]
    have hfilter : (∑ a ∈ (Finset.univ : Finset IC).filter pL,
        ((a.val : ℤ).negOnePow) • (stackClopenChernTodd PB a j m).1) =
        ∑ a : IC, ((a.val : ℤ).negOnePow) • (stackClopenChernTodd PB a j m).1 := by
      refine Finset.sum_filter_of_ne ?_
      intro a _ ha
      by_contra hp
      apply ha
      have hnot : a.val < L.lower ∨ L.upper < a.val := by
        by_contra h
        push_neg at h
        exact hp ⟨h.1, h.2⟩
      rw [stackClopenChernTodd_zero_of_isZero PB a
        (hLtermZero a.val hnot) j m, smul_zero]
    rw [← hfilter]
    have hsub : (∑ a ∈ (Finset.univ : Finset IC).filter pL,
        ((a.val : ℤ).negOnePow) • (stackClopenChernTodd PB a j m).1) =
        ∑ a : {x : IC // pL x},
          (((a.val).val : ℤ).negOnePow) • (stackClopenChernTodd PB a.val j m).1 := by
      rw [Finset.sum_subtype (s := (Finset.univ : Finset IC).filter pL)]
      intro x
      simp
    rw [hsub]
    refine Fintype.sum_equiv eLsub.symm
      (fun a : {x : IC // pL x} =>
        (((a.val).val : ℤ).negOnePow) • (stackClopenChernTodd PB a.val j m).1)
      (fun b : ILtype =>
        ((b.val : ℤ).negOnePow) • (stackClopenChernTodd RL b j m).1)
      ?_
    intro a
    let b : ILtype := eLsub.symm a
    have hb : eLsub b = a := eLsub.apply_symm_apply a
    have hbval := congrArg (fun x : {x : IC // pL x} => x.val.val) hb
    have hb' : (eLsub b).val.val = b.val := by
      dsimp only [eLsub]
      rfl
    have hval : b.val = a.val.val := hb'.symm.trans hbval
    have hPB' : stackClopenChernTodd PB a.val j m =
        stackClopenChernTodd PBrest b j m := by
      rw [← hb, stackClopenChernTodd_def, stackClopenChernTodd_def]
      dsimp only [PBrest, B]
      rfl
    rw [hPB', hPBrest_ind b, hval]
  have hKtermZero : ∀ (a : ℤ), (a + 1 < K.lower ∨ K.upper < a + 1) →
      IsZero (K.term (a + 1)).carrier := by
    intro a ha
    rcases ha with ha | ha
    · haveI : K.complex.IsStrictlyGE K.lower := K.ge
      exact IsZero.of_iso (K.complex.isZero_of_isStrictlyGE K.lower (a + 1) ha)
        (K.termIso (a + 1))
    · haveI : K.complex.IsStrictlyLE K.upper := K.le
      exact IsZero.of_iso (K.complex.isZero_of_isStrictlyLE K.upper (a + 1) ha)
        (K.termIso (a + 1))
  let IKtype := Finset.Icc K.lower K.upper
  let pK : IC → Prop := fun a => K.lower - 1 ≤ a.val ∧ a.val ≤ K.upper - 1
  let eKsub : IKtype ≃ {a : IC // pK a} :=
    { toFun := fun b =>
        let aIC : IC := ⟨b.val - 1, by
          rw [Finset.mem_Icc]
          have hb := Finset.mem_Icc.mp b.property
          constructor
          · rw [hClow]
            exact le_trans (min_le_left _ _) (by omega)
          · rw [hCup]
            exact le_trans (by omega) (le_max_left _ _)⟩
        ⟨aIC, by
          dsimp only [pK, aIC]
          have hb := Finset.mem_Icc.mp b.property
          constructor <;> omega⟩
      invFun := fun a =>
        let iK : ℤ := a.val.val + 1
        ⟨iK, by
          rw [Finset.mem_Icc]
          have ha := a.property
          dsimp only [pK] at ha
          constructor <;> omega⟩
      left_inv := fun b => by
        apply Subtype.ext
        dsimp only
        omega
      right_inv := fun a => by
        apply Subtype.ext
        apply Subtype.ext
        have ha := a.property
        dsimp only [pK] at ha
        dsimp only
        omega }
  let PArest : StackBundleRankPartition Y hY
      (fun b : IKtype => K.term b.val) :=
    { size := PA.size
      partition := PA.partition
      good := PA.good
      proper := PA.proper
      flat := PA.flat
      relDim := PA.relDim
      rank := fun b c => PA.rank (eKsub b).val c
      hasRank := fun b c x t => by
        have h := PA.hasRank (eKsub b).val c x t
        have hval : (eKsub b).val.val = b.val - 1 := rfl
        have hterm : K.term ((eKsub b).val.val + 1) = K.term b.val := by
          rw [hval]
          have hb := Finset.mem_Icc.mp b.property
          congr 1
          omega
        simpa only [A, hterm] using h }
  have hPArest_ind : ∀ b : IKtype,
      stackClopenChernTodd PArest b j m = stackClopenChernTodd RK b j m := by
    intro b
    have h := stackClopenChernTodd_independent Y hY
      (fun b : IKtype => K.term b.val)
    exact (h.2 PArest RK).2 b j m
  have hSA : SA = - grrAltClopenChern RK j m := by
    simp only [SA, grrAltClopenChern]
    have hfilter : (∑ a ∈ (Finset.univ : Finset IC).filter pK,
        ((a.val : ℤ).negOnePow) • (stackClopenChernTodd PA a j m).1) =
        ∑ a : IC, ((a.val : ℤ).negOnePow) • (stackClopenChernTodd PA a j m).1 := by
      refine Finset.sum_filter_of_ne ?_
      intro a _ ha
      by_contra hp
      apply ha
      have hnot : a.val + 1 < K.lower ∨ K.upper < a.val + 1 := by
        by_contra h
        push_neg at h
        exact hp ⟨by omega, by omega⟩
      rw [stackClopenChernTodd_zero_of_isZero PA a
        (hKtermZero a.val hnot) j m, smul_zero]
    rw [← hfilter]
    have hsub : (∑ a ∈ (Finset.univ : Finset IC).filter pK,
        ((a.val : ℤ).negOnePow) • (stackClopenChernTodd PA a j m).1) =
        ∑ a : {x : IC // pK x},
          (((a.val).val : ℤ).negOnePow) • (stackClopenChernTodd PA a.val j m).1 := by
      rw [Finset.sum_subtype (s := (Finset.univ : Finset IC).filter pK)]
      intro x
      simp
    rw [hsub]
    have hreindex := Fintype.sum_equiv eKsub.symm
      (fun a : {x : IC // pK x} =>
        (((a.val).val : ℤ).negOnePow) • (stackClopenChernTodd PA a.val j m).1)
      (fun b : IKtype =>
        ((((eKsub b).val.val : ℤ).negOnePow) •
          (stackClopenChernTodd PA (eKsub b).val j m).1))
      (fun a => by
        have h : eKsub (eKsub.symm a) = a := eKsub.apply_symm_apply a
        rw [h])
    rw [hreindex]
    have hterm : ∀ b : IKtype,
        ((((eKsub b).val.val : ℤ).negOnePow) •
          (stackClopenChernTodd PA (eKsub b).val j m).1) =
        - (((b.val : ℤ).negOnePow) • (stackClopenChernTodd RK b j m).1) := by
      intro b
      have hPA : stackClopenChernTodd PA (eKsub b).val j m =
          stackClopenChernTodd RK b j m := by
        rw [← hPArest_ind b, stackClopenChernTodd_def, stackClopenChernTodd_def]
        have hv : (eKsub b).val.val = b.val - 1 := rfl
        have hidx : (eKsub b).val.val + 1 = b.val := by
          rw [hv]
          omega
        dsimp only [PArest, A]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          let U := (PA.partition.piece c).toStackOver Y
          let r := (PA.partition.piece c).inclusionOver Y
          let res : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup U.X m :=
            Eq.mp (congrArg (fun n => rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup U.X n)
              (show m + ((0 : ℕ) : ℤ) = m from add_zero m))
              (rationalChowFlatPullback (PA.good c) hY r (PA.flat c) 0 (PA.relDim c) m)
          let push := chowProperPushforward k (m - (j : ℤ)) (PA.good c) hY r (PA.proper c)
          let W : StackFiniteLocallyFreeModule U.X :=
            stackFiniteLocallyFree_pullback r.left (K.term ((eKsub b).val.val + 1))
          let W' : StackFiniteLocallyFreeModule U.X :=
            stackFiniteLocallyFree_pullback r.left (K.term b.val)
          have eW : W = W' :=
            congrArg (fun n => stackFiniteLocallyFree_pullback r.left (K.term n)) hidx
          have hW' : ∀ (x : U.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
              (W'.pullback x).rank t = PA.rank (eKsub b).val c :=
            fun x t => PArest.hasRank b c x t
          change push.comp (((dmStackChernCharacter U (PA.good c)).1 W
              (PA.rank (eKsub b).val c) (PA.hasRank (eKsub b).val c) j m).comp res) =
            push.comp (((dmStackChernCharacter U (PA.good c)).1 W'
              (PA.rank (eKsub b).val c) hW' j m).comp res)
          exact congrArg (fun L => push.comp (L.comp res))
            (htransport (PA.good c) W W' eW (PA.rank (eKsub b).val c)
              (PA.hasRank (eKsub b).val c) hW' j m)
        · simp only [Prod.snd_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          let U := (PA.partition.piece c).toStackOver Y
          let r := (PA.partition.piece c).inclusionOver Y
          let res : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup U.X m :=
            Eq.mp (congrArg (fun n => rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup U.X n)
              (show m + ((0 : ℕ) : ℤ) = m from add_zero m))
              (rationalChowFlatPullback (PA.good c) hY r (PA.flat c) 0 (PA.relDim c) m)
          let push := chowProperPushforward k (m - (j : ℤ)) (PA.good c) hY r (PA.proper c)
          let W : StackFiniteLocallyFreeModule U.X :=
            stackFiniteLocallyFree_pullback r.left (K.term ((eKsub b).val.val + 1))
          let W' : StackFiniteLocallyFreeModule U.X :=
            stackFiniteLocallyFree_pullback r.left (K.term b.val)
          have eW : W = W' :=
            congrArg (fun n => stackFiniteLocallyFree_pullback r.left (K.term n)) hidx
          have hW' : ∀ (x : U.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
              (W'.pullback x).rank t = PA.rank (eKsub b).val c :=
            fun x t => PArest.hasRank b c x t
          change push.comp (((dmStackChernCharacter U (PA.good c)).2.1 W
              (PA.rank (eKsub b).val c) (PA.hasRank (eKsub b).val c) j m).comp res) =
            push.comp (((dmStackChernCharacter U (PA.good c)).2.1 W'
              (PA.rank (eKsub b).val c) hW' j m).comp res)
          exact congrArg (fun L => push.comp (L.comp res))
            (htransportTodd (PA.good c) W W' eW (PA.rank (eKsub b).val c)
              (PA.hasRank (eKsub b).val c) hW' j m)
      have hval : (eKsub b).val.val = b.val - 1 := rfl
      have hpow : (((eKsub b).val.val : ℤ).negOnePow) =
          - ((b.val : ℤ).negOnePow) := by
        rw [hval]
        have hsucc := Int.negOnePow_succ (b.val - 1)
        rw [show b.val - 1 + 1 = b.val by ring] at hsucc
        rw [hsucc, neg_neg]
      rw [hPA, hpow, Units.neg_smul]
    simp only [hterm, Finset.sum_neg_distrib]
    rfl
  have hfinal :
      grrAltClopenChern RC j m = SA + SB := hRC
  calc
    grrAltClopenChern RC j m = SA + SB := hfinal
    _ = (- grrAltClopenChern RK j m) + grrAltClopenChern RL j m := by
      rw [hSA, hSB]
    _ = grrAltClopenChern RL j m - grrAltClopenChern RK j m := by
      abel

/-- The alternating clopen Chern character is unchanged under a quasi-isomorphism of bounded
complexes of Cartesian finite locally free modules. -/
theorem grrAltClopenChern_eq_of_quasiIso
    {k : Type u} [Field k] {Y : StackOver (Spec (CommRingCat.of k))}
    (hY : IsSeparatedDMFiniteType Y)
    {K L : StackBoundedLocallyFreeComplex Y.X}
    (f : StackBoundedLocallyFreeComplexMap K L)
    (hf : QuasiIso (StackBoundedLocallyFreeComplexMap.etaleMap f))
    (RK : StackBundleRankPartition Y hY
      (fun a : Finset.Icc K.lower K.upper => K.term a.val))
    (RL : StackBundleRankPartition Y hY
      (fun b : Finset.Icc L.lower L.upper => L.term b.val))
    (j : ℕ) (m : ℤ) :
    grrAltClopenChern RK j m = grrAltClopenChern RL j m := by
  classical
  let C := StackBoundedLocallyFreeComplex.mappingCone f
  obtain ⟨RC⟩ := stackBundleRankPartition_nonempty Y hY
    (fun c : Finset.Icc C.lower C.upper => C.term c.val)
  have hzero : grrAltClopenChern RC j m = 0 := by
    apply LinearMap.ext
    intro x
    have h := grrAltClopenChern_exact_bounded_zero hY C
      (StackBoundedLocallyFreeComplex.mappingCone_etale_exact f hf)
      RC j m x
    simpa [grrAltClopenChern, LinearMap.sum_apply, LinearMap.smul_apply] using h
  have hrel := grrAltClopenChern_mappingCone hY f RK RL RC j m
  rw [hzero] at hrel
  exact (sub_eq_zero.mp hrel.symm).symm

end HodgeAtoms.Stack
