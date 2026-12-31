module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.api
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

/-- Localized cone comparison: on localized classes the moving virtual pullback of the
ambient virtual class equals the rankwise top Chern cap of the degree-one moving bundle
acting on the fixed virtual class. -/
theorem localizedConeComparison {k : Type} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D)
    (x : (equivariantChowTotalModule D.ambient : Type _))
    (y : (equivariantChowTotalModule D.fixed : Type _))
    (hx : ComponentwiseTruncatedVirtualClass D.ambient D.torus.val D.isogeny D.action
      D.theory.presentation D.theory.phi D.theory.descent x)
    (hy : FixedTruncatedVirtualClass R y) :
    ∃ N₁, IsDescendedMovingCoefficient R (-1) N₁ ∧
      localizedMovingVirtualPullback R (LocalizedEquivariantChow.tmul D.ambient 1 x) =
        localizedRankwiseTopChernCap D.fixed N₁
          (LocalizedEquivariantChow.tmul D.fixed 1 y) := by
  obtain ⟨N₁, hcoeff, z, hzpush, hzmov⟩ := movingPullbackConeComparison R x y hx hy
  refine ⟨N₁, hcoeff, ?_⟩
  have hpush : ∀ (s : ℕ) (w : LocalizedEquivariantChow (equivariantRankLocus D.fixed N₁ s).locus),
      localizedRankwiseTopChernCap D.fixed N₁
          (localizedEquivariantChowPushforward (equivariantRankLocus D.fixed N₁ s).locus
            D.fixed (equivariantRankLocus D.fixed N₁ s).inclusion
            (equivariantRankLocus D.fixed N₁ s).proper w) =
        localizedEquivariantChowPushforward (equivariantRankLocus D.fixed N₁ s).locus
          D.fixed (equivariantRankLocus D.fixed N₁ s).inclusion
          (equivariantRankLocus D.fixed N₁ s).proper
          (localizedEquivariantChernCap (equivariantRankLocus D.fixed N₁ s).locus
            (stackFiniteLocallyFree_pullback
              (equivariantQuotientMap (equivariantRankLocus D.fixed N₁ s).locus D.fixed
                (equivariantRankLocus D.fixed N₁ s).inclusion) N₁) s w) := by
    intro s w
    exact localizedRankwiseTopChernCap_push D.fixed N₁ s w
  have key : ∀ w : ⨁ s : ℕ, (equivariantChowTotalModule
        (equivariantRankLocus D.fixed N₁ s).locus : Type _),
      localizedRankwiseTopChernCap D.fixed N₁
          (LocalizedEquivariantChow.tmul D.fixed 1
            (DirectSum.toModule ℚ ℕ _ (fun s => equivariantChowTotalMap
              (equivariantRankLocus D.fixed N₁ s).locus D.fixed id
              (equivariantChowPushforward (equivariantRankLocus D.fixed N₁ s).locus D.fixed
                (equivariantRankLocus D.fixed N₁ s).inclusion
                (equivariantRankLocus D.fixed N₁ s).proper)) w)) =
        LocalizedEquivariantChow.tmul D.fixed 1
          (DirectSum.toModule ℚ ℕ _ (fun s =>
            (equivariantChowTotalMap (equivariantRankLocus D.fixed N₁ s).locus D.fixed id
              (equivariantChowPushforward (equivariantRankLocus D.fixed N₁ s).locus D.fixed
                (equivariantRankLocus D.fixed N₁ s).inclusion
                (equivariantRankLocus D.fixed N₁ s).proper)).comp
              (equivariantOpCap (equivariantRankLocus D.fixed N₁ s).locus
                ⟨(equivariantChowChernClass (equivariantRankLocus D.fixed N₁ s).locus
                    (stackFiniteLocallyFree_pullback
                      (equivariantQuotientMap (equivariantRankLocus D.fixed N₁ s).locus
                        D.fixed (equivariantRankLocus D.fixed N₁ s).inclusion) N₁) s).val,
                  equivariantOperationalChowClass_mem_ring
                    (equivariantRankLocus D.fixed N₁ s).locus s
                    (equivariantChowChernClass (equivariantRankLocus D.fixed N₁ s).locus
                      (stackFiniteLocallyFree_pullback
                        (equivariantQuotientMap (equivariantRankLocus D.fixed N₁ s).locus
                          D.fixed (equivariantRankLocus D.fixed N₁ s).inclusion) N₁)
                      s)⟩)) w) := by
    intro w
    induction w using DirectSum.induction_on with
    | zero =>
        simp only [map_zero, LocalizedEquivariantChow.tmul_zero]
    | of s w =>
        have hof : DirectSum.of (fun s => (equivariantChowTotalModule
              (equivariantRankLocus D.fixed N₁ s).locus : Type _)) s w =
            DirectSum.lof ℚ ℕ (fun s => (equivariantChowTotalModule
              (equivariantRankLocus D.fixed N₁ s).locus : Type _)) s w := rfl
        rw [hof, DirectSum.toModule_lof, DirectSum.toModule_lof]
        rw [← localizedEquivariantChowPushforward_tmul, hpush,
          localizedEquivariantChernCap_eq, localizedEquivariantChowCap_tmul,
          localizedEquivariantChowPushforward_tmul]
        rfl
    | add w₁ w₂ ih₁ ih₂ =>
        simp only [map_add, LocalizedEquivariantChow.tmul_add, ih₁, ih₂]
  rw [localizedMovingVirtualPullback_tmul, hzmov, ← key z, hzpush]

end HodgeAtoms
