module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_finite
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Generizations lift along a representable étale chart of a separated
finite-type Deligne–Mumford stack. The chart can be a nonsurjective one. -/
@[blueprint "etale_chart_generization_lift"]
theorem etaleChart_lift_generization {B : Scheme.{u}} (Z : StackOver B)
    (_hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    {U : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack U) Z.X)
    (_ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (x : U) (y : StackPoints Z.X) (_hy : y ⤳ StackPoints.ofScheme t x) :
    ∃ x' : U, x' ⤳ x ∧ StackPoints.ofScheme t x' = y := by
  have hopen : IsOpenMap (StackPoints.ofScheme t) := etaleChart_isOpenMap t _ht
  have hfin : ∀ (W : U.Opens), IsCompact (W : Set U) → ∀ y : StackPoints Z.X,
      {u : U | u ∈ W ∧ StackPoints.ofScheme t u = y}.Finite :=
    fun W hW y => etaleAtlas_fibre_inter_finite Z _hZ t _ht W hW y
  obtain ⟨W, hWa, hxW, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp U.isBasis_affineOpens)
    (show x ∈ (⊤ : U.Opens) from trivial)
  have hF := hfin W (IsAffineOpen.isCompact hWa) y
  by_contra h
  push Not at h
  have hsep : ∀ p ∈ {u : U | u ∈ W ∧ StackPoints.ofScheme t u = y},
      ∃ V : Set U, IsOpen V ∧ x ∈ V ∧ p ∉ V := by
    intro p hp
    have hpx : ¬ p ⤳ x := fun hpx => h p hpx hp.2
    rw [specializes_iff_forall_open] at hpx
    push Not at hpx
    obtain ⟨V, hVo, hxV, hpV⟩ := hpx
    exact ⟨V, hVo, hxV, hpV⟩
  choose! V hVo hxV hpV using hsep
  set O : Set U := (W : Set U) ∩
    ⋂ p ∈ {u : U | u ∈ W ∧ StackPoints.ofScheme t u = y}, V p with hO
  have hOo : IsOpen O := W.isOpen.inter (hF.isOpen_biInter hVo)
  have hxO : x ∈ O := ⟨hxW, Set.mem_iInter₂.mpr hxV⟩
  obtain ⟨u, huO, hu⟩ := specializes_iff_forall_open.mp _hy _ (hopen O hOo) ⟨x, hxO, rfl⟩
  have huF : u ∈ {u : U | u ∈ W ∧ StackPoints.ofScheme t u = y} := ⟨huO.1, hu⟩
  exact hpV u huF (Set.mem_iInter₂.mp huO.2 u huF)

/-- Generizations lift along an étale surjective scheme atlas of a separated Deligne–Mumford stack
of finite type over a scheme. -/
@[blueprint "dm_etale_atlas_lift_generization"]
theorem etaleAtlas_lift_generization {B : Scheme.{u}} (Z : StackOver B)
    (_hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    {U : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack U) Z.X)
    (_ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (_hs : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (x : U) (y : StackPoints Z.X) (_hy : y ⤳ StackPoints.ofScheme t x) :
    ∃ x' : U, x' ⤳ x ∧ StackPoints.ofScheme t x' = y := by
  exact etaleChart_lift_generization Z _hZ t _ht x y _hy

end HodgeAtoms.Stack
