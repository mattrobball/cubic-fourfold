module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_principal
import HodgeAtoms.Nodes.«def».chow.ratequiv_finsum
import TauCeti.Algebra.BigOperators.Finprod
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cyclesChernCap

/-!
# The cap product with `c₁(L)` descends to Chow groups

[Stacks, Tag 02TI](https://stacks.math.columbia.edu/tag/02TI): the map
`c₁(L) ∩ - : Z_{n+1}(X) → CH_n(X)` kills the cycles rationally equivalent to zero, hence factors
through `CH_{n+1}(X)`. Stated here over a field on TauCeti's Chow groups. As in Stacks, the proof
reduces to the integral case `def.chow.first_chern_cap_principal` (whose proof, by the key formula
Stacks 0AYC, is open): a cycle rationally equivalent to zero is a locally finite sum of pieces
`(i_j)_* div(r_j)`, the cycle-level cap product is linear for that sum, and the pieces, each
rationally trivial on its own `W_j`, are summed by Stacks 02RZ (`def.chow.ratequiv_finsum`).

Statement after `Stacks.Chow.firstChernCapFactorsEverywhere` and `Stacks.Chow.firstChernClassCapChow`
in AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/KeyFormula/ChernCapFactors.lean, Apache-2.0.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] (L : X.Modules) [SheafOfModules.isInvertible X L]

/-- **The cap product with `c₁(L)` descends to Chow groups** (Stacks 02TI). For `X` locally of
finite type over a field `k` and `L` an invertible `𝒪_X`-module, `c₁(L) ∩ -` sends every
`(n + 1)`-cycle rationally equivalent to zero to `0` in `CH_n(X)`, so it induces
`CH_{n+1}(X) → CH_n(X)` (via `ChowGroup.lift`). -/
@[blueprint "def.chow.first_chern_cap_descends"]
theorem cyclesChernCap_ratEquiv_le_ker {n : ℤ} :
    RatEquiv X (n + 1) ≤ (cyclesChernCap k L (n := n)).ker := by
  intro α hα
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  rw [AddMonoidHom.mem_ker, cyclesChernCap, AddMonoidHom.comp_apply, cycleClass_eq_zero_iff]
  -- The integral case on each member `W_j` of the family.
  choose a ha hrep using fun j ↦ exists_chernCapCycle_map_div_eq_cyclesPushforward k L (F.i j)
    (F.genericPoint_mem j) (F.r j)
  -- The cap product of the locally finite sum is, pointwise, the sum of the cap products.
  have hsum : ∀ y : X, chernCapCycle L F.cycle y =
      ∑ᶠ j, chernCapCycle L (F.component j) y := by
    intro y
    simp only [chernCapCycle_apply, F.cycle_apply, finsum_mul]
    -- Only finitely many pairs `(j, x)` contribute at `y`.
    refine TauCeti.finsum_comm ?_
    -- A contributing `x` specializes to `y`, and `y` then lies in the image of `W_j`.
    have hspec : ∀ x, chernCapComponent L x y ≠ 0 → x ⤳ y := by
      intro x hx
      have hsupp : (chernCapComponent L x).support ⊆ closure {x} := by
        refine (AlgebraicCycle.support_map_subset_range _ _ _ _).trans ?_
        change Set.range (Scheme.IdealSheafData.vanishingIdeal
          (X := X) ⟨closure {x}, isClosed_closure⟩).subschemeι ⊆ _
        rw [Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal]
        exact subset_rfl
      exact specializes_iff_mem_closure.mpr (hsupp hx)
    obtain ⟨t, ht, hJ⟩ := F.locallyFinite y
    have hJ' : {j | y ∈ Set.range (F.i j)}.Finite :=
      hJ.subset fun j hj ↦ ⟨y, hj, mem_of_mem_nhds ht⟩
    have hX : ∀ j, {x | F.component j x ≠ 0 ∧ x ⤳ y}.Finite := by
      intro j
      obtain ⟨t', ht', hfin⟩ :=
        (F.component j).supportLocallyFiniteWithinDomain y (Set.mem_univ y)
      obtain ⟨O, hOt, hO, hyO⟩ := mem_nhds_iff.mp ht'
      exact hfin.subset fun x ⟨hx, hxy⟩ ↦ ⟨hOt (hxy.mem_open hO hyO), hx⟩
    unfold Function.HasFiniteSupport
    refine (hJ'.biUnion fun j _ ↦ (hX j).image fun x ↦ (x, j)).subset ?_
    rintro ⟨x, j⟩ hjx
    have hjx' : F.component j x * chernCapComponent L x y ≠ 0 := hjx
    have hx := left_ne_zero_of_mul hjx'
    have hxy := hspec x (right_ne_zero_of_mul hjx')
    have hxr : x ∈ Set.range (F.i j) := by
      by_contra h'
      exact hx (F.component_apply_eq_zero_of_notMem_range j h')
    have hy : y ∈ Set.range (F.i j) :=
      hxy.mem_closed (F.i j).isClosedEmbedding.isClosed_range hxr
    exact Set.mem_biUnion hy ⟨x, ⟨hx, hxy⟩, rfl⟩
  have key := locallyFiniteSum_cyclesPushforward_mem_ratEquiv F.W F.i F.locallyFinite a
    (fun _ ↦ 0) (fun j ↦ by simpa using ha j) (α := cyclesChernCapCycle k L α)
    (β := 0) (fun y ↦ ?_) (fun y ↦ by simp)
  · simpa using key
  · change chernCapCycle L α y = _
    rw [← hF, hsum y]
    exact finsum_congr fun j ↦ by rw [F.component_def, hrep j]

end HodgeAtoms.Chow
