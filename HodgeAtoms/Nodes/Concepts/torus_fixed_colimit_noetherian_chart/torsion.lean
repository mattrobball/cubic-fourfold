module

public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Conj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import HodgeAtoms.Nodes.«def».stack_layer.dm_automorphism_trivial_locus
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.affine_etale_atlas_presheaf

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Power-triviality loci have a common exponent on their union. -/
theorem dmEnd_torsion_bound {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {V : Scheme.{u}} [TopologicalSpace.NoetherianSpace V]
    {x : X.toSchPseudofunctor.obj ⟨op V⟩} (γ : End x) :
    ∃ N : ℕ, 0 < N ∧ ∀ (W : Scheme.{u}) (g : W ⟶ V) (m : ℕ), 0 < m →
      (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (γ ^ m).asHom = 𝟙 _ →
      (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (γ ^ N).asHom = 𝟙 _ := by
  classical
  choose O hO using fun n : ℕ => dmStackAut_trivialLocus hX (γ ^ (n+1)).asHom
  let U : ℕ → Set V := fun n => (O n : Set V)
  obtain ⟨s, hs⟩ := (TopologicalSpace.NoetherianSpace.isCompact (⋃ n, U n)).elim_finite_subcover
    U (fun n => (O n).isOpen) (Set.Subset.refl _)
  let N := ∏ n ∈ s, (n+1)
  have hN : 0 < N := Finset.prod_pos fun n _ => Nat.succ_pos n
  refine ⟨N, hN, ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  intro W g m hm h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [hk]
  apply (hO k W g).2
  intro v hv
  obtain ⟨j, hj, hvj⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_iUnion.mpr ⟨n, (hO n W g).1 h hv⟩))
  have hsub : Set.range (O j).ι ⊆ O k := by
    apply (hO k _ _).1
    have hj' := (hO j _ (O j).ι).2 (by rw [Scheme.Opens.range_ι])
    let F := (X.toSchPseudofunctor.map (O j).ι.op.toLoc).toFunctor
    have he : F.mapEnd x (γ ^ (j+1)) = 1 := End.ext hj'
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun n : ℕ => n+1) hj
    have hkr : k + 1 = (j+1)*r := hk.symm.trans hr
    have e : F.mapEnd x (γ ^ (k+1)) = 1 := by
      rw [hkr, pow_mul, map_pow, he, one_pow]
    exact congrArg End.asHom e
  rw [Scheme.Opens.range_ι] at hsub
  exact hsub hvj

open StacksBridge

/-- For an automorphism parametrized by an isomorphism-space point, the
power condition after restriction is the condition on its transported point. -/
theorem isomPointwise_pow_iff {X : StackInGroupoids.{u}} {U V W : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack U) X)
    (z : (isomPointwise t t).obj (op V)) (g : W ⟶ V) (n : ℕ) :
    (End.of ((isomPointwise t t).map g.op z).2.hom) ^ n = 1 ↔
      (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        ((End.of z.2.hom) ^ n).asHom = 𝟙 _ := by
  rw [isomPointwise_map_apply, transpIso_eq]
  let F := (X.toSchPseudofunctor.map g.op.toLoc).toFunctor
  let e := (appCompIso t g z.1).symm
  let γ := End.of z.2.hom
  change (e.conj (F.mapEnd _ γ)) ^ n = 1 ↔ _
  rw [← map_pow, ← map_pow, ← map_one e.conj, e.conj.injective.eq_iff]
  exact ⟨fun h => congrArg End.asHom h, fun h => End.ext h⟩

/-- On a Noetherian affine test of a quasi-separated DM stack, all torsion
automorphisms of all restrictions have a common positive exponent. -/
theorem dmChart_torsion_bound {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hQS : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    {U : Scheme.{u}} [IsAffine U] [IsLocallyNoetherian U]
    (t : StackInGroupoids.Hom (schemeStack U) X) :
    ∃ N : ℕ, 0 < N ∧ ∀ (W : Scheme.{u}) (w : W ⟶ U)
      (γ : End ((t.app ⟨op W⟩).toFunctor.obj (mapObj w))) (m : ℕ), 0 < m →
      γ ^ m = 1 → γ ^ N = 1 := by
  obtain ⟨R, hqc, -⟩ := hQS U t t
  obtain ⟨π, -, hπ⟩ := unramified_diagonal_of_dm X hX U t t R
  let M : Over (AlgSpace.ofScheme.obj U) :=
    Over.mk (⟨R.isomToBase⟩ : (⟨R.isomSpace, relativeDiagonalTest_isomSpace_algebraic R⟩ :
      AlgSpace.{u}) ⟶ AlgSpace.ofScheme.obj U)
  obtain ⟨V, a, -, ha, hV, hf⟩ := exists_affine_etale_atlas_presheaf M
    ((algebraic_space_agreement_finite_type M inferInstance inferInstance).mpr
      ⟨hqc, π, hπ⟩)
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian
    (yoneda.preimage (a ≫ M.hom.hom))
  have : AlgebraicGeometry.IsNoetherian V := .mk
  obtain ⟨e, -, -⟩ := isomSpace_iso_isomPointwise R
  let b : yoneda.obj V ⟶ isomPointwise t t := a ≫ e.hom
  let z := yonedaEquiv b
  obtain ⟨N, hN, hbound⟩ := dmEnd_torsion_bound hX (End.of z.2.hom)
  refine ⟨N, hN, ?_⟩
  intro W w γ m hm hγ
  have : IsIso γ.asHom := (X.isGroupoid W).all_isIso _
  let y : (isomPointwise t t).obj (op W) := ⟨w, asIso γ.asHom⟩
  let c : yoneda.obj W ⟶ R.isomSpace := yonedaEquiv.symm y ≫ e.inv
  have pb := ha.1.isPullback c
  let Q := ha.1.pullback c
  let p : Q ⟶ W := ha.1.snd c
  let q : Q ⟶ V := yoneda.preimage (ha.1.fst c)
  have hp : Surjective p := ha.2 _ _ _ pb
  have hq : yoneda.map q ≫ b = yoneda.map p ≫ yonedaEquiv.symm y := by
    unfold q b
    rw [yoneda.map_preimage, ← Category.assoc, pb.w, Category.assoc]
    simp [c, p]
  have he : (isomPointwise t t).map q.op z = (isomPointwise t t).map p.op y := by
    unfold z
    rw [yonedaEquiv_naturality, hq, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
  have hpow : (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map (γ ^ N).asHom = 𝟙 _ := by
    apply (isomPointwise_pow_iff t y p N).1
    rw [← he]
    apply (isomPointwise_pow_iff t z q N).2
    apply hbound Q q m hm
    apply (isomPointwise_pow_iff t z q m).1
    rw [he]
    apply (isomPointwise_pow_iff t y p m).2
    change (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map (γ ^ m).asHom = 𝟙 _
    rw [hγ, End.one_asHom, CategoryTheory.Functor.map_id]
  obtain ⟨O, hO⟩ := dmStackAut_trivialLocus hX (γ ^ N).asHom
  have htop := (hO Q p).1 hpow
  rw [Set.range_eq_univ.mpr hp.surj] at htop
  have hid := (hO W (𝟙 W)).2 ((Set.subset_univ _).trans htop)
  have hnat := (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op W⟩)).hom.naturality
    (γ ^ N).asHom
  apply End.ext
  let e := (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op W⟩)).app
    ((t.app ⟨op W⟩).toFunctor.obj (mapObj w))
  apply (cancel_epi e.hom).1
  exact hnat.symm.trans ((congrArg (· ≫ e.hom) hid).trans
    ((Category.id_comp e.hom).trans (Category.comp_id e.hom).symm))

end HodgeAtoms.Stack
