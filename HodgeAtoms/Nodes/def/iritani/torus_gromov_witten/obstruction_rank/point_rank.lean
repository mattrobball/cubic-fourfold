module

public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.derived_iso_rank
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_stalk
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.ranked_module_stalk
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.split_ranks.stalk_ring_field
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.geometric_point_etale_point_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padded_rank.of_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import StacksFrontier.Homology.DerivedCategory.LocallySmall

/-!
# Ranks of modules and of two-term complexes on a stack with a geometric point

A module on a nonempty Deligne–Mumford stack has at most one constant rank. The rank difference of a
complex of two vector bundles depends only on its class in the derived category, and is unchanged by
derived pullback. Both are read off at the stalk at a geometric point.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Rank(" X "," M "," r ")" => EtaleModuleHasRank
  ((SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj M) r

/-- A module on a nonempty Deligne–Mumford stack has at most one constant rank. -/
theorem etaleModuleHasRank_eq {W : StackInGroupoids.{0}} (hW : IsDeligneMumford W)
    (hpt : Nonempty (GeometricPoint W)) (M : DifferentialStackModules W) {a b : ℕ}
    (ha : Rank(W, M, a)) (hb : Rank(W, M, b)) : a = b := by
  obtain ⟨x⟩ := hpt
  let _ := x.instField
  let _ := x.instIsAlgClosed
  have hT0 : IsDeligneMumford (schemeStack (Spec (CommRingCat.of x.K))) :=
    schemeStack_isDeligneMumford _
  obtain ⟨y, hy⟩ := exists_point_geometricPointEtaleFiber hT0
    (𝟙 (schemeStack (Spec (CommRingCat.of x.K))).toSchPseudofunctor)
  let S := structureSheafCommRing (schemeStack (Spec (CommRingCat.of x.K))).toSchPseudofunctor
  have hnt : Nontrivial ((y.presheafFiber (A := CommRingCat.{1})).obj S.obj) :=
    (isField_stalkRing_specField y hy).nontrivial
  let φ := inducedEtaleRingedToposMorphism x.point hW hT0
  obtain ⟨u⟩ := stalk_modulePullback_free_of_etaleModuleHasRank S φ y M a ha
  obtain ⟨v⟩ := stalk_modulePullback_free_of_etaleModuleHasRank S φ y M b hb
  simpa using (u.symm ≪≫ v).toLinearEquiv.finrank_eq

/-- Two complexes of vector bundles in degrees `-1` and `0`, whose derived pullbacks to the spectrum
of an algebraically closed field are isomorphic, have the same difference of ranks. -/
theorem rank_sub_eq_of_geometricPoint_iso {M N : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hN : IsDeligneMumford N) {k : Type} [Field k] [IsAlgClosed k]
    (hk : IsDeligneMumford (schemeStack (Spec (CommRingCat.of k))))
    (x : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of k))) M)
    (y : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of k))) N)
    (E : CochainComplex (DifferentialStackModules M) ℤ)
    (F : CochainComplex (DifferentialStackModules N) ℤ)
    [E.IsStrictlyGE (-1)] [E.IsStrictlyLE 0] [F.IsStrictlyGE (-1)] [F.IsStrictlyLE 0]
    {r₁ r₀ s₁ s₀ : ℕ} (hr₁ : Rank(M, E.X (-1), r₁)) (hr₀ : Rank(M, E.X 0, r₀))
    (hs₁ : Rank(N, F.X (-1), s₁)) (hs₀ : Rank(N, F.X 0, s₀))
    (e : (dmStackDerivedPullback x hM hk).obj (DerivedCategory.Q.obj E) ≅
      (dmStackDerivedPullback y hN hk).obj (DerivedCategory.Q.obj F)) :
    (r₀ : ℤ) - r₁ = (s₀ : ℤ) - s₁ := by
  obtain ⟨q, hq⟩ := exists_point_geometricPointEtaleFiber hk
    (𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor)
  let S := structureSheafCommRing (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor
  have hnt : Nontrivial ((q.presheafFiber (A := CommRingCat.{1})).obj S.obj) :=
    (isField_stalkRing_specField q hq).nontrivial
  let _ : HasDerivedCategory.{1} (ModuleCat.{1} ((q.presheafFiber (A := CommRingCat.{1})).obj
    S.obj)) := Stacks.ModuleCat.hasDerivedCategory
  obtain ⟨E', a₁, a₀, az, ⟨eE⟩⟩ := exists_stalk_pullback_of_ranks S
    (inducedEtaleRingedToposMorphism x hM hk) q E inferInstance inferInstance
    (isFiniteLocallyFree_of_etaleModuleHasRank _ _ hr₁)
    (isFiniteLocallyFree_of_etaleModuleHasRank _ _ hr₀) r₁ r₀ hr₁ hr₀
  obtain ⟨F', b₁, b₀, bz, ⟨eF⟩⟩ := exists_stalk_pullback_of_ranks S
    (inducedEtaleRingedToposMorphism y hN hk) q F inferInstance inferInstance
    (isFiniteLocallyFree_of_etaleModuleHasRank _ _ hs₁)
    (isFiniteLocallyFree_of_etaleModuleHasRank _ _ hs₀) s₁ s₀ hs₁ hs₀
  refine rank_sub_eq_of_derivedIso E' F' r₁ r₀ s₁ s₀ a₁ a₀ az b₁ b₀ bz ⟨eE.symm ≪≫
    (Stacks.derivedModuleFiber q S).mapIso
      ((eqToIso (dmStackDerivedPullback_eq x hM hk)).symm.app _ ≪≫ e ≪≫
        (eqToIso (dmStackDerivedPullback_eq y hN hk)).app _) ≪≫ eF⟩

/-- If a complex of two vector bundles on a nonempty stack is isomorphic in the derived category to
the derived pullback of another such complex, then both have the same difference of ranks. -/
theorem rank_sub_eq_of_derivedPullback_iso {W M : StackInGroupoids.{0}} (hW : IsDeligneMumford W)
    (hM : IsDeligneMumford M) (hpt : Nonempty (GeometricPoint W)) (w : StackInGroupoids.Hom W M)
    (E : CochainComplex (DifferentialStackModules M) ℤ)
    (F : CochainComplex (DifferentialStackModules W) ℤ)
    [E.IsStrictlyGE (-1)] [E.IsStrictlyLE 0] [F.IsStrictlyGE (-1)] [F.IsStrictlyLE 0]
    {r₁ r₀ s₁ s₀ : ℕ} (hr₁ : Rank(M, E.X (-1), r₁)) (hr₀ : Rank(M, E.X 0, r₀))
    (hs₁ : Rank(W, F.X (-1), s₁)) (hs₀ : Rank(W, F.X 0, s₀))
    (e : (dmStackDerivedPullback w hM hW).obj (DerivedCategory.Q.obj E) ≅ DerivedCategory.Q.obj F) :
    (r₀ : ℤ) - r₁ = (s₀ : ℤ) - s₁ := by
  obtain ⟨x⟩ := hpt
  let _ := x.instField
  let _ := x.instIsAlgClosed
  have hk : IsDeligneMumford (schemeStack (Spec (CommRingCat.of x.K))) :=
    schemeStack_isDeligneMumford _
  exact rank_sub_eq_of_geometricPoint_iso hM hW hk (x.point.vcomp w) x.point E F hr₁ hr₀ hs₁ hs₀
    ((dmDerivedPullbackCompIso w x.point hM hW hk).app _ ≪≫
      (dmStackDerivedPullback x.point hW hk).mapIso e)

/-- Two complexes of two vector bundles on a nonempty stack which are isomorphic in the derived
category have the same difference of ranks. -/
theorem rank_sub_eq_of_bundleComplex_iso {W : StackInGroupoids.{0}} (hW : IsDeligneMumford W)
    (hpt : Nonempty (GeometricPoint W))
    (E F : CochainComplex (DifferentialStackModules W) ℤ)
    [E.IsStrictlyGE (-1)] [E.IsStrictlyLE 0] [F.IsStrictlyGE (-1)] [F.IsStrictlyLE 0]
    {r₁ r₀ s₁ s₀ : ℕ} (hr₁ : Rank(W, E.X (-1), r₁)) (hr₀ : Rank(W, E.X 0, r₀))
    (hs₁ : Rank(W, F.X (-1), s₁)) (hs₀ : Rank(W, F.X 0, s₀))
    (e : DerivedCategory.Q.obj E ≅ DerivedCategory.Q.obj F) :
    (r₀ : ℤ) - r₁ = (s₀ : ℤ) - s₁ := by
  obtain ⟨x⟩ := hpt
  let _ := x.instField
  let _ := x.instIsAlgClosed
  have hk : IsDeligneMumford (schemeStack (Spec (CommRingCat.of x.K))) :=
    schemeStack_isDeligneMumford _
  exact rank_sub_eq_of_geometricPoint_iso hW hW hk x.point x.point E F hr₁ hr₀ hs₁ hs₀
    ((dmStackDerivedPullback x.point hW hk).mapIso e)

end HodgeAtoms.Stack
