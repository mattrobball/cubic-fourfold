module

public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.inverse_action

public noncomputable section
open TauCeti
namespace HodgeAtoms

local notation "L" => LaurentSeries ℂ
local notation "𝒮(" p "," e ")" => NovikovSeries (SuperMvPowerSeries p (AlgHom.id L L)) _ e

/-- Linear substitution restricts to a block of rows, even after translating
the generators by a vector of constants fixed by that block. -/
theorem novikovSuperSubstitution_affine_block
    {K D J : Type} [LinearOrder K] [Fintype K] [AddCommMonoid D] [Fintype J]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d) (he : ∀ C : ℝ, {d | e d < C}.Finite)
    (U : Matrix K K ℂ) (hU : ∀ i j, U i j ≠ 0 → p i = p j)
    (ι : J → K) (hi : Function.Injective ι) (B : Matrix J J ℂ)
    (hb : ∀ i j, U (ι i) (ι j) = B i j)
    (hz : ∀ i j, j ∉ Set.range ι → U (ι i) j = 0) (c : J → L) :
    let scalar (x : L) : 𝒮(p,e) := NovikovSeries.single 0 (SuperMvPowerSeries.C p _ x)
    let gen (i : K) : 𝒮(p,e) := NovikovSeries.single 0 (SuperMvPowerSeries.X p _ i)
    let gv (i : K) := ∑ j, scalar (HahnSeries.C (U i j)) * gen j
    let u (i : J) := gen (ι i) + scalar (c i)
    (∀ i, ∑ j, scalar (HahnSeries.C (B i j)) * scalar (c j) = scalar (c i)) →
    ∀ i, NovikovSuperSubstitution p e gv (u i) (∑ j, scalar (HahnSeries.C (B i j)) * u j) := by
  intro scalar gen gv u hc i
  let A : Matrix K K L := U.map HahnSeries.C
  have ha : ∀ a b, A a b ≠ 0 → p a = p b := by
    intro a b h
    exact hU a b (fun h0 => h (by simp only [A, Matrix.map_apply, h0, map_zero]))
  have hg : ∀ a, gv a = ∑ b, A a b • gen b := by
    intro a
    refine Finset.sum_congr rfl fun b _ => ?_
    exact (novikovSuper_smul_eq_mul (par := p) (energy := e) (A a b) (gen b)).1.symm
  obtain ⟨h0, hpar, -⟩ := inverseAction_linear_combination p e A ha gv hg
  obtain ⟨σ, hσ, hlin, -⟩ := inverseAction_operator_of_parity p e hp he gv h0 hpar
  have hgen : σ (gen (ι i)) = gv (ι i) :=
    (NovikovSuperSubstitution_single_X_iff p e gv (ι i) _).mp (hσ (gen (ι i)))
  have hsc : σ (scalar (c i)) = scalar (c i) := by
    have h : c i • (1 : 𝒮(p,e)) = scalar (c i) := by
      rw [(novikovSuper_smul_eq_mul (par := p) (energy := e) (c i) (1 : 𝒮(p,e))).1, mul_one]
    rw [← h, hlin, map_one]
  have hrow : ∑ j, scalar (HahnSeries.C (B i j)) * gen (ι j) = gv (ι i) := by
    refine Fintype.sum_of_injective ι hi _ (fun j => scalar (HahnSeries.C (U (ι i) j)) * gen j)
      (fun j hj => ?_) (fun j => ?_)
    · rw [hz i j hj, map_zero]
      simp only [scalar, map_zero, NovikovSeries.single_zero, zero_mul]
    · rw [hb]
  have hout : ∑ j, scalar (HahnSeries.C (B i j)) * u j = σ (u i) := by
    simp only [u, mul_add, Finset.sum_add_distrib, hrow, hc, map_add, hgen, hsc]
  rw [hout]
  exact hσ _

end HodgeAtoms
