module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

/-- Serre generation for ample twists: with the uniform power from the previous child,
every invertible sheaf becomes globally generated after a high twist by multiples of
that power. Follows from TauCeti's
`eventually_exists_generatingSections_tensor_tensorPow` at `L = A^⊗N`; the proof is
still pending. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree.eventual_twist_globally_generated"]
theorem ample_dominates_degree_eventual_twist_globally_generated
    {Y : Scheme.{u}} [CompactSpace Y] (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y)
    (hA : HodgeAtoms.IsAmple Y A) (N : ℕ) (hN : 0 < N)
    (hcover : ∀ x : Y, ∃ s : Γ((TauCeti.tensorPow A N).obj, ⊤),
      x ∈ (TauCeti.tensorPow A N).obj.nonvanishingLocus s ∧ IsAffineOpen ((TauCeti.tensorPow A N).obj.nonvanishingLocus s))
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) :
    ∃ n0 : ℕ, ∀ n ≥ n0,
      ((TauCeti.tensorPow A (N * n)).tensorProduct M).IsGloballyGenerated := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    (AlgebraicGeometry.Scheme.Modules.eventually_exists_generatingSections_tensor_tensorPow
      M.obj hcover)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨σ, _⟩ := hn₀ n hn
  obtain ⟨e1⟩ := TauCeti.AlgebraicGeometry.InvertibleSheaf.nonempty_tensorPow_tensorPow_iso A N n
  let e : M.obj ⊗ TauCeti.tensorPow (TauCeti.tensorPow A N).obj n ≅
      ((TauCeti.tensorPow A (N * n)).tensorProduct M).obj :=
    (β_ M.obj (TauCeti.tensorPow (TauCeti.tensorPow A N).obj n)) ≪≫
      (whiskerRightIso (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj (TauCeti.tensorPow A N) n).symm) M.obj) ≪≫
      (whiskerRightIso e1 M.obj) ≪≫
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso (TauCeti.tensorPow A (N * n)) M).symm
  exact TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff_nonempty_generatingSections.mpr
    ⟨_root_.SheafOfModules.GeneratingSections.equivOfIso e σ⟩

end HodgeAtoms
