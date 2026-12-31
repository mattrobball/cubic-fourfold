module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_cycle_exists_unique
public import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_witness_atlas_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericPointGeneralizing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.FiniteTypeTwiceDimension

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Stack.IntegralSubstack

/-- In a locally Noetherian scheme, a generic point in the closure of a set
specializes to a point of the set. -/
private theorem cartier_exists_specializes_of_mem_genericPoints {A : Scheme.{u}}
    [IsLocallyNoetherian A] {a : A} (ha : a ∈ genericPoints A) {S : Set A}
    (haS : a ∈ closure S) : ∃ b ∈ S, a ⤳ b := by
  obtain ⟨V, hV, haV, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := A) (x := a) (U := ⊤) trivial
  haveI : IsNoetherianRing Γ(A, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  haveI : TopologicalSpace.NoetherianSpace V := noetherianSpace_of_isAffineOpen V hV
  let a' : V := ⟨a, haV⟩
  have hcl : ∀ y : V, y ∈ closure ({a'} : Set V) ↔
      (y : A) ∈ closure ({a} : Set A) := by
    intro y
    have h := closure_subtype (x := y) (s := {a'})
    rw [Set.image_singleton] at h
    exact h
  have hcomp : closure ({a'} : Set V) ∈ irreducibleComponents V := by
    refine ⟨isIrreducible_singleton.closure, fun T hT hle => ?_⟩
    have hT' : IsIrreducible (closure (Subtype.val '' T : Set A)) :=
      (hT.image _ continuous_subtype_val.continuousOn).closure
    have hsub : closure ({a} : Set A) ⊆ closure (Subtype.val '' T : Set A) :=
      closure_minimal (Set.singleton_subset_iff.mpr
        (subset_closure ⟨a', hle (subset_closure rfl), rfl⟩)) isClosed_closure
    have hmax := ha.2 hT' hsub
    intro y hy
    exact (hcl y).mpr (hmax (subset_closure ⟨y, hy, rfl⟩))
  obtain ⟨o, ho, ⟨y, hy⟩, hsub⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
      _ hcomp
  have hao : a' ∈ o := by
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp (hsub hy) o ho hy
    exact Set.mem_singleton_iff.mp hz' ▸ hz
  have hO : IsOpen (Subtype.val '' o : Set A) :=
    V.isOpen.isOpenMap_subtype_val o ho
  obtain ⟨b, hbo, hbS⟩ := mem_closure_iff.mp haS _ hO ⟨a', hao, rfl⟩
  obtain ⟨b', hb', rfl⟩ := hbo
  exact ⟨b', hbS, specializes_iff_mem_closure.mpr ((hcl b').mp (hsub hb'))⟩

/-- Every étale atlas of a closed substack has a generic point over the generic
point of each maximal integral closed substack contained in it. -/
theorem cartier_exists_atlas_genericPoint_over {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W0 : ClosedSubstack X.X) (Z : IntegralClosedSubstack X)
    (hZW : Z.W ≤ W0)
    (hmax : ∀ Y : IntegralClosedSubstack X, Y.W ≤ W0 → Z.W ≤ Y.W → Y.W ≤ Z.W)
    (A0 : Scheme.{u}) [IsLocallyNoetherian A0]
    (q0 : StackInGroupoids.Hom (schemeStack A0) W0.toStack)
    (het : IsRepresentableWith (HoldsViaSome @Etale) q0)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) q0)
    (η : StackPoints X.X)
    (hη : ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) Z.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {η} = Set.range (StackPoints.ofScheme
        (t.vcomp (Z.W.inclusionOver X).left))) :
    ∃ a0 ∈ genericPoints A0,
      StackPoints.ofScheme (q0.vcomp (W0.inclusionOver X).left) a0 = η ∧
      ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack) (x : T),
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x) Set.univ ∧
        dmFiniteTypeProperStacks.pointOfScheme X.X T
            (t.vcomp (Z.W.inclusionOver X).left) x =
          dmFiniteTypeProperStacks.pointOfScheme X.X A0
            (q0.vcomp (W0.inclusionOver X).left) a0 := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W0.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W0.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  obtain ⟨A, hA, p, hpe, hps, a, ha, T, t, x, hgen, hxeq⟩ :=
    closedSubstack_witnessAtlas_exists hX W0 Z hZW hmax
  have hsm : ∀ {S : StackInGroupoids.{u}} {U : Scheme.{u}}
      (r : StackInGroupoids.Hom (schemeStack U) S),
      IsRepresentableWith (HoldsViaSome @Etale) r →
      IsRepresentableWith (HoldsViaSome @Smooth) r := by
    intro S U r hr
    refine ⟨hr.1, hr.2.1, fun T s => ?_⟩
    obtain ⟨R', π, hπ⟩ := hr.2.2 T s
    have : Etale (yoneda.preimage (π.a ≫ R'.toBase)) := hπ
    exact ⟨R', π, inferInstance⟩
  let At : SmoothAtlas W0.toStack.toSchPseudofunctor := ⟨A, p, hsm p hpe, hps⟩
  let At0 : SmoothAtlas W0.toStack.toSchPseudofunctor := ⟨A0, q0, hsm q0 het, hsurj⟩
  set ψ : A → dmFiniteTypeProperStacks.points W0.toStack :=
    dmFiniteTypeProperStacks.pointOfScheme W0.toStack A p with hψ
  set ψ0 : A0 → dmFiniteTypeProperStacks.points W0.toStack :=
    dmFiniteTypeProperStacks.pointOfScheme W0.toStack A0 q0 with hψ0
  have hψc : Continuous ψ := smoothAtlas_pointOfScheme_continuous W0.toStack At
  have hψo : IsOpenMap ψ := smoothAtlas_pointOfScheme_isOpenMap W0.toStack At
  have hψ0c : Continuous ψ0 := smoothAtlas_pointOfScheme_continuous W0.toStack At0
  obtain ⟨z0, hz0⟩ : ∃ z0, ψ0 z0 = ψ a :=
    smoothAtlas_pointOfScheme_surjective W0.toStack At0 (ψ a)
  obtain ⟨a0, ha0, hz⟩ :=
    Stacks.AlgebraicGeometry.exists_mem_genericPoints_mem_closure z0
  have h1 : ψ0 a0 ⤳ ψ a := by
    rw [← hz0]
    exact (specializes_iff_mem_closure.mpr hz).map hψ0c
  have h2 : ψ a ⤳ ψ0 a0 := by
    have haS : a ∈ closure (ψ ⁻¹' {ψ0 a0}) := by
      rw [← hψo.preimage_closure_eq_closure_preimage hψc]
      exact specializes_iff_mem_closure.mp h1
    obtain ⟨b, hb, hab⟩ := cartier_exists_specializes_of_mem_genericPoints ha haS
    have := hab.map hψc
    rwa [Set.mem_singleton_iff.mp hb] at this
  have hpm : ∀ {U : Scheme.{u}} (r : StackInGroupoids.Hom (schemeStack U) W0.toStack)
      (s : U), ClosedSubstack.pointsMap W0 (StackPoints.ofScheme r s) =
        StackPoints.ofScheme (r.vcomp (W0.inclusionOver X).left) s :=
    fun r s => ClosedSubstack.pointsMap_ofScheme X W0 _ r s
  have hpmZ : ∀ {U : Scheme.{u}} (r : StackInGroupoids.Hom (schemeStack U) Z.W.toStack)
      (s : U), ClosedSubstack.pointsMap Z.W (StackPoints.ofScheme r s) =
        StackPoints.ofScheme (r.vcomp (Z.W.inclusionOver X).left) s :=
    fun r s => ClosedSubstack.pointsMap_ofScheme X Z.W _ r s
  have hpmc : Continuous (ClosedSubstack.pointsMap W0) :=
    (ClosedSubstack.pointsMap_embedding W0).continuous
  have heq : StackPoints.ofScheme (p.vcomp (W0.inclusionOver X).left) a =
      StackPoints.ofScheme (q0.vcomp (W0.inclusionOver X).left) a0 := by
    have hins : Inseparable (ClosedSubstack.pointsMap W0 (ψ a))
        (ClosedSubstack.pointsMap W0 (ψ0 a0)) :=
      (h2.map hpmc).antisymm (h1.map hpmc)
    have h := rationalCycleBasisT0 X hX _ _ (inseparable_iff_closure_eq.mp hins)
    exact (hpm p a).symm.trans (h.trans (hpm q0 a0))
  obtain ⟨U, tZ, htZe, htZs, hcl⟩ := hη
  have hsurjZ : Function.Surjective (StackPoints.ofScheme tZ) :=
    smoothAtlas_pointOfScheme_surjective Z.W.toStack ⟨U, tZ, hsm tZ htZe, htZs⟩
  have hrange : Set.range (StackPoints.ofScheme (tZ.vcomp (Z.W.inclusionOver X).left)) =
      Set.range (ClosedSubstack.pointsMap Z.W) := by
    exact (congrArg Set.range (funext fun u => (hpmZ tZ u).symm)).trans
      (hsurjZ.range_comp (ClosedSubstack.pointsMap Z.W))
  have hZemb : Topology.IsClosedEmbedding (ClosedSubstack.pointsMap Z.W) :=
    ⟨ClosedSubstack.pointsMap_embedding Z.W, ClosedSubstack.pointsMap_isClosed_range Z.W⟩
  have hgen' : closure ({dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x} :
      Set (dmFiniteTypeProperStacks.points Z.W.toStack)) = Set.univ := hgen
  have hclx : closure ({StackPoints.ofScheme (t.vcomp (Z.W.inclusionOver X).left) x} :
      Set (StackPoints X.X)) = closure {η} := by
    rw [hcl, hrange, ← hpmZ t x]
    exact (congrArg closure Set.image_singleton.symm).trans
      ((hZemb.closure_image_eq _).trans
        ((congrArg (Set.image (ClosedSubstack.pointsMap Z.W)) hgen').trans Set.image_univ))
  have hxη : StackPoints.ofScheme (t.vcomp (Z.W.inclusionOver X).left) x = η :=
    rationalCycleBasisT0 X hX _ _ hclx
  exact ⟨a0, ha0, heq.symm.trans (hxeq.symm.trans hxη), T, t, x, hgen, hxeq.trans heq⟩

end HodgeAtoms.Stack
