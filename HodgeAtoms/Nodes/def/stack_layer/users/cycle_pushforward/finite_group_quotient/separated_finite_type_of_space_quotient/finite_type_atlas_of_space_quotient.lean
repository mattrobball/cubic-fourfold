module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.qc_smooth_atlas_of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.lft_atlas_of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.is_finite_space_quotient_public.IsFiniteSpaceQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- A separated, quasi-compact, locally finite-type finite quotient `q : P ⟶ M` of a separated,
quasi-compact, locally finite-type `S`-scheme `P` by a finite smooth group scheme `G` over a
quasi-compact, locally Noetherian base `S` admits a single smooth atlas quasi-compact and locally of finite type
over `S`, hence `StackOver.ofAlgSpace M` is of finite type over `S` in the v1 predicate (Conrad,
Theorem 1.1(1) / Theorem 4.2). -/
@[blueprint "def.stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.finite_type_atlas_of_space_quotient"]
theorem finiteTypeStack_of_finiteSpaceQuotient_qc_lft {S : Scheme.{u}}
    [IsLocallyNoetherian S] [CompactSpace ↥S]
    (G P : Over S) [GrpObj G] [Smooth G.hom] [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom] [IsFinite G.hom] [ModObj G P]
    [IsSeparated P.hom] [QuasiCompact P.hom] [LocallyOfFiniteType P.hom]
    (M : Over (AlgSpace.ofScheme.obj S)) (q : (Over.post AlgSpace.ofScheme).obj P ⟶ M)
    (_hq : IsFiniteSpaceQuotient G P M q)
    (_hMSep : dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M))
    (_hMQc : IsQuasiCompactHom M.hom.hom)
    (_hMLft : HoldsViaSome @LocallyOfFiniteType M.hom.hom) :
    dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M) := by
  have hAlg : IsAlgebraicStack (StackOver.ofAlgSpace M).X :=
    (algebraic_space_agreement_dm M _hMLft).1.isAlgebraicStack
  have hfield : ∀ {T : Scheme.{u}}, IsSpecOfField T → Subsingleton T ∧ Nonempty T := by
    intro T hT
    obtain ⟨K, hK, ⟨e⟩⟩ := hT
    let _ := hK.toField
    let e : T ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  have hM_cpt : CompactSpace (Points M.left.obj) := by
    have hScover : Set.univ ⊆ ⋃ V : S.affineOpens, (V.1 : Set S) := by
      intro b _
      have hb : b ∈ ⨆ V : S.affineOpens, V.1 := by rw [iSup_affineOpens_eq_top]; trivial
      obtain ⟨V, hVb⟩ := TopologicalSpace.Opens.mem_iSup.mp hb
      exact Set.mem_iUnion.mpr ⟨V, hVb⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun V : S.affineOpens => (V.1 : Set S)) (fun V => V.1.isOpen) hScover
    have pcont : ∀ {A₁ A₂ : SchemePresheaf.{u}} (φ : A₁ ⟶ A₂), Continuous (Points.map φ) := by
      intro A₁ A₂ φ
      refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
      rw [continuous_coinduced_dom]
      have h : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
          fun y => Points.map (u ≫ φ) (schemePoint U y) :=
        funext fun y => (pointsMap_comp u φ _).symm
      rw [h]
      exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
    have hMcover : Set.univ ⊆
        ⋃ V ∈ t, Set.range (Points.map (pullback.fst M.hom.hom (yoneda.map V.1.ι))) := by
      intro p _
      refine Points.ind (fun ⟨T, hT, x⟩ => ?_) p
      let qT : T ⟶ S := M.hom.hom.app (op T) x
      have : Subsingleton T := (hfield hT).1
      obtain ⟨s₀⟩ := (hfield hT).2
      have hs₀ := ht (Set.mem_univ (qT s₀))
      rcases Set.mem_iUnion.1 hs₀ with ⟨V, hV⟩
      rcases Set.mem_iUnion.1 hV with ⟨hVt, hqV⟩
      have hrange : Set.range qT ⊆ Set.range V.1.ι := by
        rintro _ ⟨s', rfl⟩
        rw [Subsingleton.elim s' s₀, Scheme.Opens.range_ι]
        exact hqV
      let qV : T ⟶ V.1.toScheme := IsOpenImmersion.lift V.1.ι qT hrange
      have hqV_eq : qV ≫ V.1.ι = qT := IsOpenImmersion.lift_fac V.1.ι qT hrange
      have hpb := (Types.isPullback_iff _ _ _ _).1
        ((IsPullback.of_hasPullback M.hom.hom (yoneda.map V.1.ι)).app (op T))
      obtain ⟨z, hz₁, -⟩ := hpb.2.2 x qV hqV_eq.symm
      refine Set.mem_iUnion.mpr ⟨V, Set.mem_iUnion.mpr ⟨hVt,
        ⟨Points.mk ⟨T, hT, z⟩, ?_⟩⟩⟩
      rw [Points.map_mk]
      change Points.mk (⟨T, hT, (pullback.fst M.hom.hom (yoneda.map V.1.ι)).app (op T) z⟩ :
        FieldPoint M.left.obj) = Points.mk ⟨T, hT, x⟩
      rw [hz₁]
    rw [← isCompact_univ_iff]
    refine IsCompact.of_isClosed_subset
      (t.isCompact_biUnion fun V _ => ?_) isClosed_univ hMcover
    have : CompactSpace (Points (pullback M.hom.hom (yoneda.map V.1.ι))) :=
      _hMQc V.1.toScheme V.2 V.1.ι
    exact isCompact_range (pcont _)
  haveI : CompactSpace (Points M.left.obj) := hM_cpt
  obtain ⟨A, hAqc⟩ := exists_qc_smooth_atlas_of_alg_space M
  have hAlft := locally_finite_type_atlas_of_alg_space M _hMLft A
  exact ⟨hAlg, ⟨A, hAqc, hAlft⟩⟩

end HodgeAtoms.Stack
