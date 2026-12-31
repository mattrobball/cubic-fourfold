module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
import Mathlib.Algebra.DirectSum.Module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.algebra
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.degree_splitting
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.localize

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

universe u

variable {k : Type u} [Field k] {r : ℕ} (F : AffineEquivariantDMStack k r)
  (N : StackFiniteLocallyFreeModule (stackActionQuotient
    (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F.stack F.action).X)

local notation "L" s => equivariantRankLocus F N s
local notation "CHT" X:max => (equivariantChowTotalModule X : Type _)

/-- Proper pushforwards from the open and closed rank loci identify their direct sum with
the localized equivariant Chow homology of the whole stack. -/
@[blueprint "localized_rank_locus_chow_decomposition"]
theorem localizedRankLocusChowDecomposition :
    Function.Bijective (DirectSum.toModule (Localization (equivariantChowDenominators.{u} r)) ℕ (LocalizedEquivariantChow F)
      (fun s => localizedEquivariantChowPushforward (L s).locus F (L s).inclusion (L s).proper)) := by
  classical
  let A := (equivariantRankLocus_finite F N).toFinset
  have hA : ∀ s, s ∈ A ↔ Nonempty (GeometricPoint
      (equivariantRankLocus F N s).locus.toStackOver.X) := fun s => Set.Finite.mem_toFinset _
  choose p p1 p2 p3 using fun i => exists_degree_splitting F N A hA i
  let Z := fun s => (equivariantRankLocus F N s).locus
  let q := fun s => equivariantChowPushforward (Z s) F (equivariantRankLocus F N s).inclusion
    (equivariantRankLocus F N s).proper
  have hom_ext : ∀ (X W : AffineEquivariantDMStack k r) (g h : CHT X →ₗ[ℚ] CHT W)
      (H : ∀ (i : ℤ) (y : EquivariantChowGroup X i),
        g (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup X v) i y) =
          h (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup X v) i y))
      (x : CHT X), g x = h x := fun X W g h H x =>
    LinearMap.congr_fun (DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun y => H i y) x
  have comp_lof : ∀ (X Y W : AffineEquivariantDMStack k r)
      (g : ∀ i, EquivariantChowGroup X i →ₗ[ℚ] EquivariantChowGroup Y i)
      (h : ∀ i, EquivariantChowGroup Y i →ₗ[ℚ] EquivariantChowGroup W i)
      (i : ℤ) (y : EquivariantChowGroup X i),
      equivariantChowTotalMap Y W id h (equivariantChowTotalMap X Y id g
          (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup X v) i y)) =
        DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup W v) i (h i (g i y)) :=
    fun X Y W g h i y =>
      (congrArg (equivariantChowTotalMap Y W id h)
        (equivariantChowTotalMap_lof X Y id g i y)).trans
        (equivariantChowTotalMap_lof Y W id h i (g i y))
  refine bijective_localizedPushforward_of_splitting F Z
    (fun s => (equivariantRankLocus F N s).inclusion)
    (fun s => (equivariantRankLocus F N s).proper) A (fun s hs h => hs ((hA s).mpr h))
    (fun s => equivariantChowTotalMap F (Z s) id (fun i => p i s)) ?_ ?_ ?_
  · intro s hs z
    exact hom_ext (Z s) (Z s)
      (equivariantChowTotalMap F (Z s) id (fun i => p i s) ∘ₗ
        equivariantChowTotalMap (Z s) F id (q s)) LinearMap.id
      (fun i y => (comp_lof (Z s) F (Z s) (q s) (fun i => p i s) i y).trans
        (congrArg _ (p1 i s hs y))) z
  · intro s hs t ht hst z
    exact hom_ext (Z t) (Z s)
      (equivariantChowTotalMap F (Z s) id (fun i => p i s) ∘ₗ
        equivariantChowTotalMap (Z t) F id (q t)) 0
      (fun i y => (comp_lof (Z t) F (Z s) (q t) (fun i => p i s) i y).trans
        ((congrArg _ (p2 i s hs t ht hst y)).trans (map_zero _))) z
  · intro x
    have key := hom_ext F F
      (∑ s ∈ A, equivariantChowTotalMap (Z s) F id (q s) ∘ₗ
        equivariantChowTotalMap F (Z s) id (fun i => p i s)) LinearMap.id
      (fun i y =>
        (LinearMap.sum_apply A (fun s =>
            equivariantChowTotalMap (Z s) F id (q s) ∘ₗ
              equivariantChowTotalMap F (Z s) id (fun i => p i s))
          (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup F v) i y)).trans
          ((Finset.sum_congr rfl fun s _ =>
              comp_lof F (Z s) F (fun i => p i s) (q s) i y).trans
            ((map_sum (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup F v) i) _
              A).symm.trans (congrArg _ (p3 i y))))) x
    exact (LinearMap.sum_apply A (fun s =>
        equivariantChowTotalMap (Z s) F id (q s) ∘ₗ
          equivariantChowTotalMap F (Z s) id (fun i => p i s)) x).symm.trans key

end HodgeAtoms
