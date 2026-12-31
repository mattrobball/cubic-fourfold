module

public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.Triangles
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectTwist
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.FlatAndRelativeDimension
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver derivedPushforwardModules)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open Stacks.Cohomology.PerfectComplexes (IsPerfect)

universe u
namespace HodgeAtoms.SchemeGRR
attribute [local instance 10000] HasDerivedCategory.standard

/-- Induction on a perfect complex by successively removing the pieces pulled back
from the base and twisted by 𝒪(-i). Acyclicity of the first i positive twists
is the invariant of the induction. -/
theorem projectionInduction (T : Scheme.{u}) (n : ℕ) :
    let X := projectiveSpaceOver n T
    let π := X ↘ T
    let test := fun (i : ℕ) (K : DerivedCategory X.Modules) =>
      (derivedPushforwardModules π).obj (derivedTwist K (twistOver n T (i : ℤ)))
    let gen := fun (i : ℕ) (E : DerivedCategory T.Modules) =>
      derivedTwist ((derivedPullback π.toLRSHom.toShHom).obj E) (twistOver n T (-(i : ℤ)))
    let perf := fun K => IsPerfect (X := X.toRingedSpace) K
    ∀ (detect : ∀ K, perf K → (∀ i ≤ n, IsZero (test i K)) → IsZero K)
      (step : ∀ (i : ℕ), i ≤ n → ∀ K, perf K → (∀ l < i, IsZero (test l K)) →
        ∃ (E : DerivedCategory T.Modules) (_ : IsPerfect (X := T.toRingedSpace) E)
          (_ : perf (gen i E)) (D : DerivedCategory X.Modules)
          (a : gen i E ⟶ K) (b : K ⟶ D) (c : D ⟶ (gen i E)⟦(1 : ℤ)⟧),
          Triangle.mk a b c ∈ distTriang _ ∧ ∀ l < i+1, IsZero (test l D))
      (P : DerivedCategory X.Modules → Prop)
      (zero : ∀ K, perf K → IsZero K → P K)
      (line : ∀ i ≤ n, ∀ E, IsPerfect (X := T.toRingedSpace) E → perf (gen i E) → P (gen i E))
      (add : ∀ Δ : Triangle (DerivedCategory X.Modules), Δ ∈ distTriang _ →
        perf Δ.obj₁ → perf Δ.obj₂ → perf Δ.obj₃ → P Δ.obj₁ → P Δ.obj₃ → P Δ.obj₂),
      ∀ K, perf K → P K := by
  intro X π test gen perf detect step P zero line add
  suffices h : ∀ (r i : ℕ), i + r = n+1 → ∀ K, perf K → (∀ l < i, IsZero (test l K)) → P K by
    exact fun K hK => h (n+1) 0 (by omega) K hK (fun l hl => by omega)
  intro r
  induction r with
  | zero =>
    intro i hi K hK h
    exact zero K hK (detect K hK (fun l hl => h l (by omega)))
  | succ r ih =>
    intro i hi K hK h
    obtain ⟨E, hE, hg, D, a, b, c, hΔ, hd⟩ := step i (by omega) K hK h
    have hD : perf D := Stacks.Cohomology.PerfectComplexTriangles.isPerfect_obj₃_of_distinguished
      (X := X.toRingedSpace) (show Triangle (DerivedCategory X.Modules) from Triangle.mk a b c) hΔ hg hK
    exact add (Triangle.mk a b c) hΔ hg hK hD (line i (by omega) E hE hg)
      (ih (i+1) (by omega) D hD hd)

end HodgeAtoms.SchemeGRR
