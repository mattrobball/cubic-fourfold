module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.MvPowerSeries.Basic

@[expose] public section

open AlgebraicGeometry Opposite

noncomputable section

universe u

@[blueprint "def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus"]
def «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus»
    (k : Type u) [Field k] [IsAlgClosed k] (D : Scheme.{u})
    (g : D ⟶ Scheme.Spec.obj (op (CommRingCat.of k))) : Type u :=
  {q : D // IsClosed ({q} : Set D) ∧
    let R := D.presheaf.stalk q
    letI : (g q).asIdeal.IsPrime := (g q).isPrime
    letI : Algebra k R :=
      RingHom.toAlgebra ((g.stalkMap q).hom.comp
        ((Spec.stalkIso (CommRingCat.of k) (g q)).inv.hom.comp
          (algebraMap k (Localization.AtPrime (g q).asIdeal))))
    Nonempty
      (AlgEquiv k (AdicCompletion (IsLocalRing.maximalIdeal R) R)
        (MvPowerSeries (Fin 2) k ⧸
          Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
              Set (MvPowerSeries (Fin 2) k))))}

end
