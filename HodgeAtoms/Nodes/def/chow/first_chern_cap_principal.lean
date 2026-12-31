module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_closed_pushforward
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_unit
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_unit
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.chernCapComponent

/-!
# The cap product with `c₁(L)` of a principal divisor (integral case of Stacks 02TI)

Let `k` be a field, `X` a scheme locally of finite type over `k`, `L` an invertible
`𝒪_X`-module, `i : W ⟶ X` an integral closed subscheme of dimension `n + 2` and `r` a nonzero
rational function on `W`. The proof of [Stacks, Lemma 42.28.2 (Tag 02TI)](https://stacks.math.columbia.edu/tag/02TI)
reduces to this case: the cycle `c₁(L) ∩ i_* div(r)` (formed with the chosen sections of
`def.chow.first_chern_cap_cycles`) is the pushforward along `i` of an `n`-cycle on `W` that is
rationally equivalent to zero on `W`. Keeping the rational equivalence inside `W` is what lets
locally finite sums of such pieces be summed (Stacks 02RZ, `def.chow.ratequiv_finsum`).

Statement after `Stacks.Chow.firstChernCapKillsPrincipalDivisor` in AxiomMath/Stacks
(https://github.com/AxiomMath/Stacks), commit c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/KeyFormula/ChernCapFactors.lean, Apache-2.0. The proof
there is the key formula (Stacks 0AYC) through Stacks 02TH. Here, as in Stacks, it is reduced to
Stacks 02TH (`def.chow.first_chern_cap_commute`, proof open) with `N = 𝒪_W` and `t = r`, using
that `c₁(𝒪_W) ∩ -` vanishes (`def.chow.first_chern_cap_unit`), that `r` as a rational section of
`𝒪_W` has divisor `div(r)` (`def.chow.rational_section_divisor_unit`), and that the cap product
commutes with closed pushforward up to rational equivalence on `W`
(`def.chow.first_chern_cap_closed_pushforward`).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] (L : X.Modules) [SheafOfModules.isInvertible X L]

include k in
/-- **The integral case of Stacks 02TI.** Let `i : W ⟶ X` be a closed immersion of an integral
scheme `W` whose generic point has dimension `n + 2`, and `r` a nonzero rational function on `W`.
Then the cycle `c₁(L) ∩ i_* div(r)` (with the chosen sections of `cyclesChernCap`) is the
pushforward along `i` of an `n`-cycle on `W` rationally equivalent to zero on `W`. -/
@[blueprint "def.chow.first_chern_cap_principal"]
theorem exists_chernCapCycle_map_div_eq_cyclesPushforward {n : ℤ} {W : Scheme.{u}}
    [IsIntegral W] [IsLocallyNoetherian W] (i : W ⟶ X) [IsClosedImmersion i]
    (hW : genericPoint W ∈ pointsOfDimension W (n + 1 + 1)) (r : W.functionFieldˣ) :
    ∃ a ∈ RatEquiv W n, chernCapCycle L (AlgebraicCycle.map i height height (AlgebraicCycle.div r)) =
      (cyclesPushforward i a : AlgebraicCycle X ℤ) := by
  -- `W` is locally of finite type over `k` through `i`.
  let _ : W.Over (Spec (.of k)) := ⟨i ≫ X ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType (W ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (i ≫ X ↘ Spec (.of k)))
  have : i.IsOver (Spec (.of k)) := ⟨rfl⟩
  set M := (Scheme.Modules.pullback i).obj L
  -- A nonzero rational section `s` of `i^* L`, and `r` as a rational section of `𝒪_W`.
  obtain ⟨U, -, hU, ⟨e⟩⟩ := TauCeti.SheafOfModules.exists_dense_open_trivialization M
  obtain ⟨V, t, hV, ht⟩ := exists_rationalSectionDivisor_unit_eq_div r
  -- Stacks 02TH with `N = 𝒪_W`: `c₁(𝒪_W) ∩ div_M(s) = c₁(M) ∩ div(r)` in `CH_n(W)`.
  have hcomm := cyclesChernCap_rationalSectionDivisor_comm k M
    (_root_.SheafOfModules.unit W.ringCatSheaf) hW e hU t hV
  rw [cyclesChernCap_unit, AddMonoidHom.zero_apply, eq_comm] at hcomm
  have hβ : AlgebraicCycle.div r ∈ cyclesOfDimension W (n + 1) :=
    ht.2 ▸ rationalSectionDivisor_mem_cyclesOfDimension k _ t hV hW
  have hc : cyclesChernCapCycle k M ⟨_, hβ⟩ ∈ RatEquiv W n := by
    rw [← cycleClass_eq_zero_iff]
    have h : (⟨_, hβ⟩ : cyclesOfDimension W (n + 1)) =
        ⟨rationalSectionDivisor _ t hV, rationalSectionDivisor_mem_cyclesOfDimension k _ t hV hW⟩ :=
      Subtype.ext ht.2.symm
    rw [h]
    exact hcomm
  -- Push forward along `i`.
  obtain ⟨a', ha', hrep⟩ := exists_chernCapCycle_cyclesPushforward_eq k L i ⟨_, hβ⟩
  rw [coe_cyclesPushforward] at hrep
  exact ⟨_, add_mem hc ha', hrep⟩

end HodgeAtoms.Chow
