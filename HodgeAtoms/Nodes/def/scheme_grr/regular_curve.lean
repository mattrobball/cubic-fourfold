module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.RegularSequence.ExtVanishingImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.FiberDimension
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.SyntomicIntoSmooth
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.LocalRing
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmoothInputs.FibreDimensionFormula
import StacksFrontier.AlgebraicGeometry.RegularImmersion.StalkDimension
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFlat
import StacksFrontier.AlgebraicGeometry.Duality.DualizingModuleMaximalDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Properties

/-! # The regular immersions of a nodal family -/

public section

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace HodgeAtoms.SchemeGRR

/-- A family of curves which is a flat local complete intersection, embedded in a smooth family of
dimension `r + 1`, is locally cut out by a regular sequence of length `r`. -/
theorem isRegularClosedImmersionOfCodim_curve {X P V : Scheme.{u}} [IsLocallyNoetherian V]
    (i : X ⟶ P) [IsClosedImmersion i] (p : P ⟶ V) (r : ℕ) [SmoothOfRelativeDimension (r + 1) p]
    (hf : Stacks.AlgebraicGeometry.SyntomicOfRelativeDimension 1 (i ≫ p)) :
    IsRegularClosedImmersionOfCodim i r := by
  have hsyn : Stacks.AlgebraicGeometry.Syntomic (i ≫ p) := hf.1
  haveI hsmooth : Smooth p := SmoothOfRelativeDimension.smooth (r + 1) p
  haveI hflatp : Flat p :=
    Stacks.AlgebraicGeometry.flat (Stacks.AlgebraicGeometry.syntomic_of_smooth p)
  haveI hflat : Flat (i ≫ p) := Stacks.AlgebraicGeometry.flat hsyn
  haveI hlfp : LocallyOfFinitePresentation (i ≫ p) :=
    Stacks.AlgebraicGeometry.locallyOfFinitePresentation hsyn
  haveI hPnoeth : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  haveI hXnoeth : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (i ≫ p)
  have hreg : IsRegularImmersion i :=
    Stacks.AlgebraicGeometry.isRegularImmersion_of_syntomic_of_smooth i p hsyn
  have hregP : IsRegularIdealSheaf P.toRingedSpace (definingIdealOfHom i) := by
    have hij : i.liftCoborder ≫ i.coborderRange.ι = i := i.liftCoborder_ι
    have hregU := (Stacks.AlgebraicGeometry.isRegularImmersion_iff_of_open i i.coborderRange
      i.liftCoborder hij).mp hreg
    have hci : IsClosedImmersion (i.liftCoborder ≫ i.coborderRange.ι) := by
      rw [hij]; infer_instance
    have h := (Stacks.AlgebraicGeometry.isRegularIdealSheaf_comp_open_iff i.liftCoborder
      i.coborderRange.ι).mpr hregU
    rwa [hij] at h
  refine fun x hx => ?_
  have hxr : x ∈ Set.range i.base :=
    (Stacks.AlgebraicGeometry.definingIdealQuotient_support_eq_range i).symm ▸ hx
  obtain ⟨z, rfl⟩ := hxr
  obtain ⟨U₀, hxU₀, s, g, hgreg, hgen⟩ := hregP (i z) (by
    rw [Stacks.AlgebraicGeometry.definingIdealQuotient_support_eq_range i]
    exact ⟨z, rfl⟩)
  have hdimP := Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat
    p (i z)
  have hdimX0 := Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat
    (i ≫ p) z
  have h02P := Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg
    p (i z)
  have h02X0 := Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg
    (i ≫ p) z
  have htopP := Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension
    p (r + 1) (p (i z)) (p.asFiber (i z))
  have htopX := hf.2 z
  letI : Algebra (V.residueField (p (i z))) (P.residueField (i z)) :=
    (p.residueFieldMap (i z)).hom.toAlgebra
  letI : Algebra (V.residueField (p (i z))) (X.residueField z) :=
    ((i ≫ p).residueFieldMap z).hom.toAlgebra
  have eP : ((r + 1 : ℕ) : WithBot ℕ∞) =
      ringKrullDim ((p.fiber (p (i z))).presheaf.stalk (p.asFiber (i z))) +
        (Cardinal.toENat (Algebra.trdeg (V.residueField (p (i z))) (P.residueField (i z))) :
          WithBot ℕ∞) := htopP.symm.trans h02P
  have eX : ((1 : ℕ) : WithBot ℕ∞) =
      ringKrullDim (((i ≫ p).fiber (p (i z))).presheaf.stalk ((i ≫ p).asFiber z)) +
        (Cardinal.toENat (Algebra.trdeg (V.residueField (p (i z))) (X.residueField z)) :
          WithBot ℕ∞) := htopX.symm.trans h02X0
  have htrdeg : Algebra.trdeg (V.residueField (p (i z))) (P.residueField (i z)) =
      Algebra.trdeg (V.residueField (p (i z))) (X.residueField z) := by
    have hiso : IsIso (i.residueFieldMap z) := inferInstance
    let e := (CategoryTheory.asIso (i.residueFieldMap z)).commRingCatIsoToRingEquiv
    have hcompat : ∀ a : V.residueField (p (i z)),
        e (algebraMap (V.residueField (p (i z))) (P.residueField (i z)) a) =
          algebraMap (V.residueField (p (i z))) (X.residueField z) a := by
      intro a
      show (i.residueFieldMap z).hom ((p.residueFieldMap (i z)).hom a) = _
      change (i.residueFieldMap z).hom ((p.residueFieldMap (i z)).hom a) =
        ((i ≫ p).residueFieldMap z).hom a
      rw [Scheme.residueFieldMap_comp]
      rfl
    exact AlgEquiv.trdeg_eq (AlgEquiv.ofCommutes e hcompat)
  have hdim : ringKrullDim (P.presheaf.stalk (i z)) =
      ringKrullDim (X.presheaf.stalk z) + (s : WithBot ℕ∞) := by
    set rs := List.ofFn (germFamily P.toLocallyRingedSpace.toRingedSpace U₀ g (i z) hxU₀) with hrsdef
    have hspan : Ideal.ofList rs = RingHom.ker (i.stalkMap z).hom := by
      rw [ideal_ofList_ofFn, ← stalkIdeal_definingIdealOfHom_eq_ker,
        stalkIdeal_eq_Jid_germFamily _ U₀ g hgen (i z) hxU₀]
      rfl
    have hrs : RingTheory.Sequence.IsRegular (P.presheaf.stalk (i z)) rs := by
      refine (RingTheory.Sequence.isRegular_iff _ _).mpr
        ⟨isWeaklyRegular_germFamily_of_isRegularSequenceOn _ U₀ g hgreg (i z) hxU₀, ?_⟩
      intro htop
      rw [show Ideal.ofList rs • (⊤ : Submodule (P.presheaf.stalk (i z))
          (P.presheaf.stalk (i z))) = Ideal.ofList rs from by simp, hspan] at htop
      exact RingHom.ker_ne_top _ htop.symm
    have h := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hrs
    rw [hspan, ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (i.stalkMap_surjective z)), List.length_ofFn] at h
    exact h.symm
  obtain ⟨dV, hdV⟩ := Stacks.Duality.exists_natCast_ringKrullDim_stalk (p (i z))
  have hcancel : ringKrullDim ((p.fiber (p (i z))).presheaf.stalk (p.asFiber (i z))) =
      ringKrullDim (((i ≫ p).fiber (p (i z))).presheaf.stalk ((i ≫ p).asFiber z)) +
        (s : WithBot ℕ∞) := by
    refine Stacks.AlgebraicGeometry.add_right_cancel_of_ne_top_of_ne_bot
      (c := ringKrullDim (V.presheaf.stalk (p (i z)))) ?_ ?_ ?_
    · rw [hdV]; exact Stacks.natCast_ne_top_withBot _
    · exact ringKrullDim_eq_bot_iff_subsingleton.not.mpr (not_subsingleton _)
    · have h1 : ringKrullDim ((p.fiber (p (i z))).presheaf.stalk (p.asFiber (i z))) +
          ringKrullDim (V.presheaf.stalk (p (i z))) =
        ringKrullDim (X.presheaf.stalk z) + (s : WithBot ℕ∞) := by
        rw [add_comm (ringKrullDim ((p.fiber (p (i z))).presheaf.stalk (p.asFiber (i z))))
          (ringKrullDim (V.presheaf.stalk (p (i z)))), ← hdimP]
        exact hdim
      have hdimX : ringKrullDim (X.presheaf.stalk z) =
          ringKrullDim (V.presheaf.stalk (p (i z))) +
            ringKrullDim (((i ≫ p).fiber (p (i z))).presheaf.stalk ((i ≫ p).asFiber z)) := hdimX0
      rw [h1, hdimX, add_assoc, add_comm (ringKrullDim (V.presheaf.stalk (p (i z))))]
  have ht : (Cardinal.toENat (Algebra.trdeg (V.residueField (p (i z))) (P.residueField (i z))) :
        WithBot ℕ∞) =
      (Cardinal.toENat (Algebra.trdeg (V.residueField (p (i z))) (X.residueField z)) :
        WithBot ℕ∞) :=
    congrArg (fun c => (Cardinal.toENat c : WithBot ℕ∞)) htrdeg
  have hsreq : ((r + 1 : ℕ) : WithBot ℕ∞) = ((1 + s : ℕ) : WithBot ℕ∞) := by
    calc ((r + 1 : ℕ) : WithBot ℕ∞)
        = ringKrullDim ((p.fiber (p (i z))).presheaf.stalk (p.asFiber (i z))) +
            (Cardinal.toENat (Algebra.trdeg (V.residueField (p (i z))) (P.residueField (i z))) :
              WithBot ℕ∞) := eP
      _ = (ringKrullDim (((i ≫ p).fiber (p (i z))).presheaf.stalk ((i ≫ p).asFiber z)) +
            (s : WithBot ℕ∞)) +
            (Cardinal.toENat (Algebra.trdeg (V.residueField (p (i z))) (P.residueField (i z))) :
              WithBot ℕ∞) := by rw [hcancel]
      _ = (ringKrullDim (((i ≫ p).fiber (p (i z))).presheaf.stalk ((i ≫ p).asFiber z)) +
            (Cardinal.toENat (Algebra.trdeg (V.residueField (p (i z))) (P.residueField (i z))) :
              WithBot ℕ∞)) + (s : WithBot ℕ∞) := by rw [add_right_comm]
      _ = (ringKrullDim (((i ≫ p).fiber (p (i z))).presheaf.stalk ((i ≫ p).asFiber z)) +
            (Cardinal.toENat (Algebra.trdeg (V.residueField (p (i z))) (X.residueField z)) :
              WithBot ℕ∞)) + (s : WithBot ℕ∞) := by rw [ht]
      _ = ((1 : ℕ) : WithBot ℕ∞) + (s : WithBot ℕ∞) := by rw [← eX]
      _ = ((1 + s : ℕ) : WithBot ℕ∞) := by rw [Nat.cast_add]
  have hs : s = r := by
    have h : r + 1 = 1 + s := by exact_mod_cast hsreq
    omega
  subst hs
  exact ⟨U₀, hxU₀, g, hgreg, hgen⟩

end HodgeAtoms.SchemeGRR
