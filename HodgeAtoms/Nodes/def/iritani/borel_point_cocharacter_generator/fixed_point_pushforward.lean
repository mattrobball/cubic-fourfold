module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing
public import Mathlib.Topology.VectorBundle.Constructions
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing.api
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.chern_class_restriction
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward

public noncomputable section

open CategoryTheory AlgebraicTopology Bundle

namespace HodgeAtoms

/-- The weight-one action on the trivial complex line over a point is an equivariant line
bundle. -/
private theorem weightOne_point_axioms :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    (∀ (y : PUnit.{1}) (v : ℂ),
        (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
          TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩) ∧
      (∀ (s t : ℂˣ) (y : PUnit.{1}) (v : ℂ),
        (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
          TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) =
          ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
            ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩) ∧
      Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
        (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
          TotalSpace ℂ (fun _ : PUnit.{1} => ℂ))) := by
  refine ⟨fun y v => ?_, fun s t y v => ?_, ?_⟩
  · simp
  · simp [mul_smul, mul_assoc]
  · have hsnd : Continuous (fun x : TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) => x.2) :=
      continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} ℂ).continuous
    refine (Bundle.Trivial.homeomorphProd PUnit.{1} ℂ).comp_continuous_iff.mp ?_
    refine Continuous.prodMk continuous_const ?_
    have h : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
        (q.1 : ℂ) * q.2.2) :=
      (Units.continuous_val.comp continuous_fst).mul (hsnd.comp continuous_snd)
    simpa using h

/-- The weight-one equivariant divisor pairing is compatible with pushforward along the Borel map
of a `ℂˣ`-fixed point: the weight-one action on the trivial line over the point is an equivariant
line bundle, and pairing on `Y` with the pushforward of `σ` equals pairing on the point with `σ`. -/
@[blueprint "HodgeAtoms.equivariantDivisorPairing_fixedPoint_pushforward"]
theorem equivariantDivisorPairing_fixedPoint_pushforward :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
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
          TotalSpace ℂ (fun _ : Y => ℂ))))
      (σ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2)),
      ∃ (hρ_one₀ : ∀ (y : PUnit.{1}) (v : ℂ),
          (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩)
        (hρ_mul₀ : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : ℂ),
          (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) =
            ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
              ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
        (hρ_cont₀ : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
          (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)))),
        equivariantDivisorPairing Y (fun _ => ℂ)
            (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one hρ_mul hρ_cont
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
              (borelApproximationMap (ContinuousMap.const PUnit.{1} p)
                (fun u _ => (hp u).symm) 2)).hom σ) =
          equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
            (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one₀ hρ_mul₀ hρ_cont₀ σ := by
  intro Y _ _ _ p hp hρ_one hρ_mul hρ_cont σ
  obtain ⟨h1, h2, h3⟩ := weightOne_point_axioms
  refine ⟨h1, h2, h3, ?_⟩
  rw [equivariantDivisorPairing_apply, equivariantDivisorPairing_apply,
    ← fixedPoint_equivariantFirstChernClass_restriction Y p hp hρ_one hρ_mul hρ_cont h1 h2 h3]
  exact (singularKronecker_integralToComplexHomology_naturality _ _ σ).symm

end HodgeAtoms
