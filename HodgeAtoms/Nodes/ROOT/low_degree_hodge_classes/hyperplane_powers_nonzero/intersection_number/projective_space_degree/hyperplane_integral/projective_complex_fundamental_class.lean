module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth

@[expose] public section

open AlgebraicTopology TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "CP" n => Projectivization ℂ (Fin (n + 1) → ℂ)
local notation "Z" => ModuleCat.of ℤ (ULift ℤ : Type)

local notation "Euc" n => EuclideanSpace ℂ (Fin n)

/-- The integral fundamental class selected by the complex orientation of projective space.
In dimension zero it is the positive class of the point `[1]`. -/
@[blueprint "projective_complex_fundamental_class"]
noncomputable def projectiveComplexFundamentalClass (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n)).obj Z).obj (TopCat.of (CP n)) := by
  cases n with
  | zero =>
    let p : CP 0 := Projectivization.mk ℂ (fun _ => 1) (by
      intro h
      simpa using congrFun h (0 : Fin 1))
    exact singularHomology₀Section Z p (ULift.up 1)
  | succ n =>
    let Φ := (EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm.toDiffeomorph
    -- the charts of `CP (n + 1)` followed by `Φ` (Tau Ceti's `Homeomorph.chartedSpaceComp`: the composite
    -- charts with the single chart `Φ` on `Fin (n + 1) → ℂ`)
    letI : ChartedSpace (Euc (n + 1)) (CP (n + 1)) := Φ.toHomeomorph.chartedSpaceComp (CP (n + 1))
    letI hComplex : IsManifold 𝓘(ℂ, Euc (n + 1)) 1 (CP (n + 1)) :=
      (Φ.isManifold_chartedSpaceComp (CP (n + 1))).of_le (by simp)
    letI : InnerProductSpace ℝ (Euc (n + 1)) := InnerProductSpace.complexToReal
    letI : IsManifold 𝓘(ℝ, Euc (n + 1)) 1 (CP (n + 1)) := hComplex.restrictScalars ℝ
    let o := complexManifoldOrientation (Euc (n + 1)) (CP (n + 1))
    have hdim : Module.finrank ℝ (Euc (n + 1)) = (2 * n + 1) + 1 := by
      rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
      omega
    let o' := o.reindex (finCongr (by rw [finrank_euclideanSpace_fin]; omega :
      2 * Module.finrank ℂ (Euc (n + 1)) = (2 * n + 1) + 1))
    exact (o'.toHomologicalOrientation hdim).fundamentalClass hdim

end HodgeAtoms
