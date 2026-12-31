module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pushout_kernel
public import StacksFrontier.AlgebraicGeometry.Pushout.ThickeningPushout
public import StacksFrontier.AlgebraicGeometry.Thickenings.KernelGlobalSections
public import StacksFrontier.Deformation.Artin.Versality.DiagonalFibreEffective

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

/-- Given a square-zero thickening `i : T ⟶ T'` and a morphism `a : T ⟶ U` of affine
schemes, the pushout of `i` and `a` is affine and the map from `U` to the pushout is again a
square-zero thickening. -/
theorem affinePushout_squareZero {T T' U : Scheme.{u}}
    [IsAffine T] [IsAffine T'] [IsAffine U]
    (i : T ⟶ T') (a : T ⟶ U) (hi : IsSquareZeroThickening i) :
    ∃ (V : Scheme.{u}) (_ : IsAffine V) (b : T' ⟶ V) (j : U ⟶ V),
      IsPushout i a b j ∧ IsSquareZeroThickening j := by
  haveI hci : IsClosedImmersion i := hi.1
  have hfirst_i : Stacks.Thickenings.IsFirstOrderThickening i := by
    refine ⟨hi.1, ?_⟩
    simpa using hi.2
  have hthick_i : Stacks.Thickenings.IsThickening i := hfirst_i.isThickening
  haveI : HasPushout i a :=
    Stacks.Pushout.hasPushout_of_isClosedImmersion_of_isAffine i a
  let V : Scheme.{u} := pushout i a
  let b : T' ⟶ V := pushout.inl i a
  let j : U ⟶ V := pushout.inr i a
  have hpush : IsPushout i a b j := IsPushout.of_hasPushout i a
  haveI : IsAffine V :=
    Stacks.Pushout.isAffine_pushout_of_isClosedImmersion_of_isAffine i a
  have hthick_j : Stacks.Thickenings.IsThickening j :=
    Stacks.Pushout.isThickening_pushout_inr_of_isAffine i a hthick_i
  have hci_j : IsClosedImmersion j := hthick_j.1
  have hsurj_j : Function.Surjective j.appTop :=
    (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine j).2
  have hker_i : RingHom.ker i.appTop.hom ^ 2 = ⊥ := by
    refine Stacks.AlgebraicGeometry.Scheme.ker_appTop_pow_eq_bot i ?_ ?_
    · infer_instance
    · simpa using hi.2
  have hker_j : RingHom.ker j.appTop.hom ^ 2 = ⊥ := by
    have hmul_i : RingHom.ker i.appTop.hom * RingHom.ker i.appTop.hom = ⊥ := by
      simpa [pow_two] using hker_i
    rw [pow_two]
    apply le_antisymm _ bot_le
    rw [Ideal.mul_le]
    intro r hr s hs
    have hbij := pushout_appTop_ker_bijective hi hpush
    let φ : RingHom.ker j.appTop.hom → RingHom.ker i.appTop.hom :=
      fun x => ⟨b.appTop x.1, appTop_ker_map hpush.w.symm x⟩
    have hφinj : Function.Injective φ := hbij.1
    have hrker : b.appTop.hom r ∈ RingHom.ker i.appTop.hom :=
      (appTop_ker_map hpush.w.symm ⟨r, hr⟩)
    have hsker : b.appTop.hom s ∈ RingHom.ker i.appTop.hom :=
      (appTop_ker_map hpush.w.symm ⟨s, hs⟩)
    have hprod_mem : b.appTop.hom r * b.appTop.hom s ∈ (⊥ : Ideal _) := by
      rw [← hmul_i]
      exact Ideal.mul_mem_mul hrker hsker
    have hprod0 : b.appTop.hom r * b.appTop.hom s = 0 := by
      simpa using hprod_mem
    have hrs_mem : r * s ∈ RingHom.ker j.appTop.hom := mul_mem hr hs
    have hzero : φ ⟨r * s, hrs_mem⟩ = φ ⟨0, by simp⟩ := by
      apply Subtype.ext
      change b.appTop.hom (r * s) = b.appTop.hom 0
      rw [map_mul, hprod0, map_zero]
    have heq : (⟨r * s, hrs_mem⟩ : RingHom.ker j.appTop.hom) = ⟨0, by simp⟩ :=
      hφinj hzero
    exact congrArg Subtype.val heq
  have hfirst_j : Stacks.Thickenings.IsFirstOrderThickening j :=
    Stacks.Deformation.Artin.isFirstOrderThickening_of_appTop j hsurj_j hker_j
  have hsq_j : IsSquareZeroThickening j := by
    refine ⟨hci_j, ?_⟩
    simpa using hfirst_j.2
  exact ⟨V, inferInstance, b, j, hpush, hsq_j⟩

end HodgeAtoms.Stack

