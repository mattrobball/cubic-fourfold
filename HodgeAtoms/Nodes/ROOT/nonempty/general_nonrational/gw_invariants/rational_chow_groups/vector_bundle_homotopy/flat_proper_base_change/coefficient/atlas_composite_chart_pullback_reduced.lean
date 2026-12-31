module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_pullback_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.child1_2
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A scheme representing the pullback of the composite `aH ≫ q` along an
étale chart is reduced. The projection `ρ0 : P ⟶ H` is the top chart of
the 2-Cartesian square, hence representable étale by base change along
the chart; as a morphism of schemes under the scheme stacks it is then
étale, and an étale scheme over the integral (hence reduced) scheme `H`
is reduced. Step of `atlasCompositeChartPullbackScheme`; composite
analogue of `genericChartPullbackReduced` (whose proof goes through the
reduced étale atlases of the integral substack `W`; here the target of
the top chart is the scheme `H` itself). -/
@[blueprint "atlas_composite_chart_pullback_reduced"]
theorem atlasCompositeChartPullbackReduced {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (H : Scheme.{u}) (hHint : AlgebraicGeometry.IsIntegral H)
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (U_V : Scheme.{u})
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (P : Scheme.{u}) (h0 : P ⟶ U_V)
    (ρ0 : P ⟶ H)
    (hcart0 : IsTwoCartesian (HodgeAtoms.schemeStackMap ρ0)
      (HodgeAtoms.schemeStackMap h0) (aH.vcomp q.left) aV) :
    AlgebraicGeometry.IsReduced P := by
  classical
  -- The top chart `schemeStackMap ρ0` is representable étale.
  have haρ : IsRepresentableWith (HoldsViaSome @Etale)
      (HodgeAtoms.schemeStackMap ρ0) :=
    isRepresentableWith_etale_of_twoCartesian h0 (aH.vcomp q.left)
      (HodgeAtoms.schemeStackMap ρ0) aV haV hcart0
  -- Its representation over the identity test scheme `H` has étale
  -- projection on some étale presentation.
  obtain ⟨R, hR⟩ := haρ.2.2 H (HodgeAtoms.schemeStackMap (𝟙 H))
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
  -- Compare with the scheme-pullback representation of `ρ0` over `𝟙 H`.
  obtain ⟨R_P, eP, heP⟩ := spaceRep_schemePullback ρ0 (𝟙 H)
  obtain ⟨e_sp, he_sp⟩ := space_representation_iso_over_base R R_P
  let e_total : yoneda.obj (Limits.pullback ρ0 (𝟙 H)) ≅ R.space :=
    eP ≪≫ e_sp.symm
  have he_total : e_total.hom ≫ R.toBase =
      yoneda.map (Limits.pullback.snd ρ0 (𝟙 H)) := by
    have h1 : yoneda.map (Limits.pullback.snd ρ0 (𝟙 H)) =
        eP.hom ≫ R_P.toBase := by
      rw [← heP, yoneda.map_preimage]
    have h2 : e_sp.inv ≫ R.toBase = R_P.toBase := by
      rw [← he_sp, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    calc e_total.hom ≫ R.toBase
        = eP.hom ≫ (e_sp.inv ≫ R.toBase) := by simp [e_total]
      _ = eP.hom ≫ R_P.toBase := by rw [h2]
      _ = yoneda.map (Limits.pullback.snd ρ0 (𝟙 H)) := h1.symm
  -- Transport the étale presentation along `e_total`.
  have hπ' : Etale (yoneda.preimage
      ((π.a ≫ e_total.inv) ≫ yoneda.map (Limits.pullback.snd ρ0 (𝟙 H)))) := by
    have heq : (π.a ≫ e_total.inv) ≫
        yoneda.map (Limits.pullback.snd ρ0 (𝟙 H)) = π.a ≫ R.toBase := by
      rw [← he_total, Category.assoc,
        ← Category.assoc e_total.inv e_total.hom R.toBase, Iso.inv_hom_id,
        Category.id_comp]
    rwa [heq]
  have hholds : HoldsViaSome @Etale
      (yoneda.map (Limits.pullback.snd ρ0 (𝟙 H))) :=
    (holdsViaSome_iff_exists _).mpr
      ⟨⟨π.U, π.a ≫ e_total.inv, π.isEtaleAtlas.comp_iso e_total.symm⟩, hπ'⟩
  have het_snd : Etale (Limits.pullback.snd ρ0 (𝟙 H)) :=
    (holdsViaSome_etale_iff_scheme_etale_component _).mp hholds
  -- The first projection of `pullback ρ0 (𝟙 H)` is an isomorphism, and
  -- `ρ0` is its inverse composed with the second projection.
  haveI : Etale (Limits.pullback.snd ρ0 (𝟙 H)) := het_snd
  haveI : IsIso (Limits.pullback.fst ρ0 (𝟙 H)) := inferInstance
  have hρ0 : (asIso (Limits.pullback.fst ρ0 (𝟙 H))).inv ≫
      Limits.pullback.snd ρ0 (𝟙 H) = ρ0 := by
    have hcond : Limits.pullback.fst ρ0 (𝟙 H) ≫ ρ0 =
        Limits.pullback.snd ρ0 (𝟙 H) :=
      by rw [Limits.pullback.condition]; simp
    calc (asIso (Limits.pullback.fst ρ0 (𝟙 H))).inv ≫
          Limits.pullback.snd ρ0 (𝟙 H)
        = (asIso (Limits.pullback.fst ρ0 (𝟙 H))).inv ≫
          (Limits.pullback.fst ρ0 (𝟙 H) ≫ ρ0) := by rw [hcond]
      _ = ρ0 := by
          rw [← Category.assoc]; simp
  haveI : Etale ρ0 := hρ0 ▸ inferInstance
  haveI : AlgebraicGeometry.IsIntegral H := hHint
  exact Stacks.AlgebraicGeometry.isReduced_of_etale ρ0

end HodgeAtoms.Stack
