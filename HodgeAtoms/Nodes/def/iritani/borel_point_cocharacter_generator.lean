module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing
public import Mathlib.Topology.VectorBundle.Constructions
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.point_generator

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Bundle

namespace HodgeAtoms

/-- Existence of the positive cocharacter generator `σ₁ ∈ H_2(E_2 ×_T pt; ℤ)` whose pushforward
along any `ℂˣ`-fixed point `p ∈ Y` pairs to `1` with the weight-one trivial equivariant line
bundle `ℂ_{wt 1}` on `Y`. -/
@[blueprint "borel_point_cocharacter_generator"]
theorem borel_point_cocharacter_generator :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    ∃ σ₁ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2),
      ∀ (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
        (p : Y) (hp : ∀ u : ℂˣ, u • p = p)
        (hρ_one : ∀ (y : Y) (v : ℂ),
          (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : Y => ℂ)) = ⟨y, v⟩)
        (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : ℂ),
          (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : Y => ℂ)) =
            ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
              ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
        (hρ_cont : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) =>
          (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
            TotalSpace ℂ (fun _ : Y => ℂ)))),
        let secMap : borelApproximation PUnit.{1} 2 ⟶ borelApproximation Y 2 :=
          borelApproximationMap (ContinuousMap.const PUnit.{1} p) (fun u _ => (hp u).symm) 2
        let β := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map secMap).hom σ₁
        equivariantDivisorPairing Y (fun _ => ℂ)
          (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ)
          hρ_one hρ_mul hρ_cont β = 1 := by
  obtain ⟨σ₁, hσ⟩ := borelPoint_weightOne_pairing_generator
  refine ⟨σ₁, ?_⟩
  intro Y _ _ _ p hp hρ_one hρ_mul hρ_cont secMap β
  obtain ⟨h1, h2, h3, he⟩ :=
    equivariantDivisorPairing_fixedPoint_pushforward Y p hp hρ_one hρ_mul hρ_cont σ₁
  exact he.trans (hσ h1 h2 h3)

end HodgeAtoms
