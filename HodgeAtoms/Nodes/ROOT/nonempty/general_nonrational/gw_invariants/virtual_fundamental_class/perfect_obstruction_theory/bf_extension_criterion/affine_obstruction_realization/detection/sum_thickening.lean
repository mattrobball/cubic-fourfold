module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ThickeningPushoutFlatFibreSquare
public import StacksFrontier.AlgebraicGeometry.Thickenings.KernelGlobalSections
public import StacksFrontier.Deformation.Artin.Versality.DiagonalFibreEffective
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pushout_square_zero

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

/-- For affine schemes `U`, `V`, `W` with square-zero thickenings `i : U ⟶ V` and `j : U ⟶ W`,
the pushout `P` is affine, `i ≫ b` is a square-zero thickening, and its global kernel is the
fibre product of the kernels of `i` and `j`. -/
@[blueprint "HodgeAtoms.Stack.affineObstruction_sum_thickening"]
theorem affineObstruction_sum_thickening {U V W : Scheme.{u}}
    [IsAffine U] [IsAffine V] [IsAffine W]
    {i : U ⟶ V} {j : U ⟶ W}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j) :
    ∃ (P : Scheme.{u}) (_ : IsAffine P) (b : V ⟶ P) (c : W ⟶ P),
      IsPushout i j b c ∧ IsSquareZeroThickening (i ≫ b) ∧
        ∀ x : RingHom.ker i.appTop.hom, ∀ y : RingHom.ker j.appTop.hom,
          ∃! z : RingHom.ker (i ≫ b).appTop.hom,
            b.appTop z.val = x.val ∧ c.appTop z.val = y.val := by
  have hci_i : IsClosedImmersion i := hi.1
  have hci_j : IsClosedImmersion j := hj.1
  obtain ⟨P, hP_aff, b, c, hpush, hc_sq⟩ := affinePushout_squareZero i j hi
  have hP_aff' : IsAffine P := hP_aff
  have hw : i ≫ b = j ≫ c := hpush.w
  have hp := (Stacks.Pushout.isPullback_appTop_of_isPushout hpush
    (Stacks.Thickenings.IsFirstOrderThickening.isThickening ⟨hi.1, hi.2⟩)).map
      (forget CommRingCat)
  have hker_i : RingHom.ker i.appTop.hom ^ 2 = ⊥ := by
    refine Stacks.AlgebraicGeometry.Scheme.ker_appTop_pow_eq_bot i ?_ ?_
    · infer_instance
    · simpa using hi.2
  have hker_j : RingHom.ker j.appTop.hom ^ 2 = ⊥ := by
    refine Stacks.AlgebraicGeometry.Scheme.ker_appTop_pow_eq_bot j ?_ ?_
    · infer_instance
    · simpa using hj.2
  have hmem_b : ∀ r : Γ(P, ⊤), (i ≫ b).appTop.hom r = 0 →
      b.appTop.hom r ∈ RingHom.ker i.appTop.hom := by
    intro r hr
    rw [RingHom.mem_ker]
    have hcomp : (i ≫ b).appTop.hom r = i.appTop.hom (b.appTop.hom r) := by
      rw [Scheme.Hom.comp_appTop]
      rfl
    rw [hcomp] at hr
    exact hr
  have hmem_c : ∀ r : Γ(P, ⊤), (i ≫ b).appTop.hom r = 0 →
      c.appTop.hom r ∈ RingHom.ker j.appTop.hom := by
    intro r hr
    rw [RingHom.mem_ker]
    have hcomp : (j ≫ c).appTop.hom r = j.appTop.hom (c.appTop.hom r) := by
      rw [Scheme.Hom.comp_appTop]
      rfl
    have hw_app : (i ≫ b).appTop.hom r = (j ≫ c).appTop.hom r :=
      congrArg (fun f : U ⟶ P => f.appTop.hom r) hw
    rw [hw_app, hcomp] at hr
    exact hr
  have hzero : ∀ r s : Γ(P, ⊤), (i ≫ b).appTop.hom r = 0 →
      (i ≫ b).appTop.hom s = 0 → r * s = 0 := by
    intro r s hr hs
    have hbr := hmem_b r hr
    have hbs := hmem_b s hs
    have hcr := hmem_c r hr
    have hcs := hmem_c s hs
    have hbprod : b.appTop.hom (r * s) = 0 := by
      rw [map_mul]
      have hmem : b.appTop.hom r * b.appTop.hom s ∈ RingHom.ker i.appTop.hom ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul hbr hbs
      rw [hker_i] at hmem
      simpa using hmem
    have hcprod : c.appTop.hom (r * s) = 0 := by
      rw [map_mul]
      have hmem : c.appTop.hom r * c.appTop.hom s ∈ RingHom.ker j.appTop.hom ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul hcr hcs
      rw [hker_j] at hmem
      simpa using hmem
    apply Types.ext_of_isPullback hp
    · change c.appTop.hom (r * s) = c.appTop.hom 0
      rw [map_zero]
      exact hcprod
    · change b.appTop.hom (r * s) = b.appTop.hom 0
      rw [map_zero]
      exact hbprod
  have hci_ib : IsClosedImmersion (i ≫ b) := by
    have hci_c : IsClosedImmersion c := hc_sq.1
    rw [hw]
    infer_instance
  have hsurj : Function.Surjective (i ≫ b).appTop :=
    (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine (i ≫ b)).2
  have hk : RingHom.ker (i ≫ b).appTop.hom ^ 2 = ⊥ := by
    rw [pow_two]
    apply le_antisymm _ bot_le
    rw [Ideal.mul_le]
    intro r hr s hs
    exact hzero r s hr hs
  have hfirst_ib : Stacks.Thickenings.IsFirstOrderThickening (i ≫ b) :=
    Stacks.Deformation.Artin.isFirstOrderThickening_of_appTop (i ≫ b) hsurj hk
  have hsq_ib : IsSquareZeroThickening (i ≫ b) :=
    ⟨hci_ib, by simpa using hfirst_ib.2⟩
  refine ⟨P, hP_aff, b, c, hpush, hsq_ib, ?_⟩
  intro x y
  have hcompat : j.appTop.hom y.val = i.appTop.hom x.val :=
    (RingHom.mem_ker.mp y.2).trans (RingHom.mem_ker.mp x.2).symm
  obtain ⟨z, hz_c, hz_b⟩ := Types.exists_of_isPullback hp y.val x.val hcompat
  have hz_b' : b.appTop.hom z = x.val := hz_b
  have hz_c' : c.appTop.hom z = y.val := hz_c
  have hz_ker : (i ≫ b).appTop.hom z = 0 := by
    have hcomp : (i ≫ b).appTop.hom z = i.appTop.hom (b.appTop.hom z) := by
      rw [Scheme.Hom.comp_appTop]
      rfl
    rw [hcomp, hz_b']
    exact x.2
  refine ⟨⟨z, hz_ker⟩, ⟨?_, ?_⟩, ?_⟩
  · exact hz_b
  · exact hz_c
  · intro z' hz'
    obtain ⟨hz'_b, hz'_c⟩ := hz'
    apply Subtype.ext
    apply Types.ext_of_isPullback hp
    · change c.appTop.hom z'.val = c.appTop.hom z
      exact hz'_c.trans hz_c'.symm
    · change b.appTop.hom z'.val = b.appTop.hom z
      exact hz'_b.trans hz_b'.symm

end HodgeAtoms.Stack
