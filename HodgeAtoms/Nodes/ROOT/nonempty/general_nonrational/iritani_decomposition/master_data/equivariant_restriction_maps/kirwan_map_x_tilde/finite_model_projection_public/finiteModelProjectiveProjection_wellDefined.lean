module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Analysis.Normed.Module.Ball.Action
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.GroupTheory.Complement
import Mathlib.Order.SuccPred.Fin
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Bundle
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-! The canonical projections of the existing finite Borel quotient for a trivial action.
Reference: Hatcher, Algebraic Topology, §4.D (products with projective space). -/

/-- Rescaling a nonzero homogeneous vector does not change its normalized
projective class. Reference: Hatcher, Algebraic Topology, §4.D. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.projective_well_defined"]
theorem finiteModelProjectiveProjection_wellDefined (F : Type u) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (n : ℕ) :
    let v (p : ↥(Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) × F) : EuclideanSpace ℂ (Fin (n + 1)) :=
      WithLp.toLp 2 p.1.val
    let hv : Continuous v :=
      (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℂ)).comp
        (continuous_subtype_val.comp continuous_fst)
    let hv₀ (p : ↥(Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) × F) : v p ≠ 0 :=
      fun h => p.1.property (congrArg WithLp.ofLp h)
    let f : ↥(Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) × F →
        TauCeti.ComplexProjectiveSpace n := fun p =>
      TauCeti.ComplexProjectiveSpace.mk n (TauCeti.normalizeToSphere v hv hv₀ p)
    ∀ a b, MulAction.orbitRel ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) × F) a b → f a = f b := by
  intro v hv hv₀ f a b hab
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hab
  obtain ⟨t, ht⟩ := hab
  let va : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 a.1.val
  let vb : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 b.1.val
  have hvec : va = (t : ℂ) • vb := by
    have hfst := congrArg (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) × F => p.1.val) ht
    ext i
    have hi := congrFun hfst i
    change ((t : ℂ) * b.1.val i) = a.1.val i at hi
    change a.1.val i = (t : ℂ) * b.1.val i
    exact hi.symm
  have hvb : vb ≠ 0 := by
    intro h
    apply b.1.property
    exact congrArg WithLp.ofLp h
  have hva : va ≠ 0 := by
    rw [hvec]
    exact smul_ne_zero (Units.ne_zero t) hvb
  let phase : ℂ := ‖(t : ℂ)‖⁻¹ * (t : ℂ)
  have hphase : ‖phase‖ = 1 := by
    dsimp [phase]
    simp [norm_inv, Complex.norm_real,
      norm_ne_zero_iff.mpr (Units.ne_zero t)]
  let c : Metric.sphere (0 : ℂ) 1 := ⟨phase, by
    rw [mem_sphere_zero_iff_norm]
    exact hphase⟩
  let xa := TauCeti.normalizeToSphere v hv hv₀ a
  let xb := TauCeti.normalizeToSphere v hv hv₀ b
  change TauCeti.ComplexProjectiveSpace.mk n xa =
    TauCeti.ComplexProjectiveSpace.mk n xb
  have hnorm : ‖va‖ = ‖(t : ℂ)‖ * ‖vb‖ := by
    rw [hvec, norm_smul]
  have hxa : xa = c • xb := by
    apply Subtype.ext
    simp only [xa, xb, c, TauCeti.coe_normalizeToSphere_apply, NormedSpace.normalize,
      TauCeti.Sphere.coe_sphere_smul]
    change ‖va‖⁻¹ • va = phase • (‖vb‖⁻¹ • vb)
    rw [hnorm, hvec]
    ext i
    simp [phase, smul_eq_mul]
    ring
  rw [hxa, TauCeti.ComplexProjectiveSpace.mk_smul]



end HodgeAtoms
