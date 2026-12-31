module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.one_cycle_pairing_picard_hom
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import Hironaka.AnalyticSpace.KSpace

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-- The line-bundle laws for the Euler-degree pairing on one-cycles. -/
@[blueprint "ROOT.nonempty.general_nonrational.source_map_injective.numerical_degree_tensor_additive.one_cycle_pairing_laws"]
theorem oneCyclePairingLaws
    {k : Type u} [Field k] {V : Scheme.{u}}
    (f : V ⟶ Spec (.of k)) [IsProper f] :
    (∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf V),
      oneCyclePairing f (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M) =
        oneCyclePairing f L + oneCyclePairing f M) ∧
    (∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf V), Nonempty (L ≅ M) →
      oneCyclePairing f L = oneCyclePairing f M) ∧
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V),
      oneCyclePairing f (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L) =
        -oneCyclePairing f L) ∧
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V) (n : ℕ),
      oneCyclePairing f (TauCeti.tensorPow L n) = (n : ℤ) • oneCyclePairing f L) ∧
    oneCyclePairing f (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial V) = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := HodgeAtoms.BlowupCoefficientRings.oneCyclePairing_picardHom f
  refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
  · intro L M
    apply AddMonoidHom.ext
    intro z
    rw [← hφ (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M),
      LineBundleClass.mk_tensorProduct]
    change (φ (Additive.ofMul (LineBundleClass.mk L) +
      Additive.ofMul (LineBundleClass.mk M))) z = _
    rw [map_add, hφ L, hφ M]
  · intro L M hLM
    have hobj : Nonempty (L.obj ≅ M.obj) := hLM.map fun e =>
      { hom := e.hom.hom
        inv := e.inv.hom
        hom_inv_id := by
          simpa using congrArg InducedCategory.Hom.hom e.hom_inv_id
        inv_hom_id := by
          simpa using congrArg InducedCategory.Hom.hom e.inv_hom_id }
    have hclass : LineBundleClass.mk L = LineBundleClass.mk M :=
      LineBundleClass.mk_eq_mk_iff.mpr hobj
    rw [← hφ L, ← hφ M, hclass]
  · intro L
    apply AddMonoidHom.ext
    intro z
    rw [← hφ (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L),
      ← LineBundleClass.inv_mk, ← hφ L]
    change (φ (-Additive.ofMul (LineBundleClass.mk L))) z = _
    rw [map_neg]
  · intro L n
    apply AddMonoidHom.ext
    intro z
    rw [← hφ (TauCeti.tensorPow L n), LineBundleClass.mk_tensorPow, ← hφ L]
    simp
  · apply AddMonoidHom.ext
    intro z
    rw [← hφ (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial V),
      LineBundleClass.mk_trivial]
    simp

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
