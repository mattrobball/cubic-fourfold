module

import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.symbol_injective
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_pushout
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.Chart
import Mathlib.RingTheory.RingHom.Flat

public section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace HodgeAtoms.Stack

/-- The projection of the stabilized normal cone to the upper polynomial
ambient is flat when the generators realize the dimension drop. -/
theorem regularSpecialization_upperFlat {K : Type} [Field K]
    {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y] [IsIntegral X] [IsIntegral Y]
    (j : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion j]
    (p : Y ⟶ Spec (CommRingCat.of K)) [Smooth p]
    {m c : ℕ} (x : X) (hx : TauCeti.topologicalKrullDimAt X x = ↑(m : ℕ∞))
    (hy : TauCeti.topologicalKrullDimAt Y (j x) = ↑((m + c : ℕ) : ℕ∞))
    (v : Fin c → Γ(Y, ⊤))
    (hv : ∀ i, v i ∈ j.ker.ideal ⟨⊤, isAffineOpen_top Y⟩)
    (hgen : j.ker.ideal ⟨⊤, isAffineOpen_top Y⟩ ≤ Ideal.span (Set.range v)) (n : ℕ) :
    let I := j.ker.ideal ⟨⊤, isAffineOpen_top Y⟩
    let L := I.map (C : Γ(Y, ⊤) →+* MvPolynomial (Fin n) Γ(Y, ⊤))
    letI : CommRing L.AssociatedGraded := inferInstanceAs (CommRing L.AssociatedGraded)
    ∃ g : MvPolynomial (Fin n) Γ(X, ⊤) →+* L.AssociatedGraded, g.Flat ∧
      g.comp (MvPolynomial.map j.appTop.hom) = algebraMap _ L.AssociatedGraded := by
  intro I L
  let R := Γ(Y, ⊤)
  let f := j.appTop.hom
  have hf : Function.Surjective f := j.app_surjective ⊤ (isAffineOpen_top Y)
  have he : RingHom.ker f = I := j.ker_appTop_eq_ideal_ker
  let e : (R ⧸ I) ≃+* Γ(X, ⊤) := Ideal.quotEquivOfEq he.symm |>.trans
    (RingHom.quotientKerEquivOfSurjective hf)
  let : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
  let a := algebraMap (R ⧸ I) I.AssociatedGraded
  have ha : a.Flat := by
    let b := Ideal.AssociatedGraded.mvPolynomialHom I hv
    have hb : Function.Bijective b := ⟨regularSpecialization_symbolInjective_of_smooth j p x hx hy v hv hgen,
      Ideal.AssociatedGraded.mvPolynomialHom_surjective hv hgen⟩
    have h : (algebraMap (R ⧸ I) (MvPolynomial (Fin c) (R ⧸ I))).Flat :=
      RingHom.flat_algebraMap_iff.mpr inferInstance
    have eq : a = b.toRingHom.comp (algebraMap _ _) := RingHom.ext fun z => (b.commutes z).symm
    rw [eq]
    exact h.comp (RingHom.Flat.of_bijective hb)
  let b := a.comp e.symm.toRingHom
  have hb : b.Flat := (RingHom.Flat.of_bijective e.symm.bijective).comp ha
  have eq : b.comp f = algebraMap R I.AssociatedGraded := by
    refine RingHom.ext fun r => ?_
    have hh : e.symm (f r) = Ideal.Quotient.mk I r := e.symm_apply_eq.mpr rfl
    exact (congrArg a hh).trans (Ideal.AssociatedGraded.algebraMap_quotient_mk r)
  let t := (C : R →+* MvPolynomial (Fin n) R)
  have ht : t.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have big := regularSpecialization_gradedPushout I L t ht rfl Ideal.le_comap_map
  have small := Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map f (Fin n)
  have ec : CommRingCat.ofHom f ≫ CommRingCat.ofHom b =
      (CommRingCat.ofHom (algebraMap R I.AssociatedGraded) : CommRingCat.of R ⟶ _) :=
    CommRingCat.hom_ext eq
  rw [← ec] at big
  have sq := big.of_left' small
  refine ⟨_, CommRingCat.flat.of_isPushout sq.flip hb, ?_⟩
  exact congrArg CommRingCat.Hom.hom (small.inr_desc _ _ _)
end HodgeAtoms.Stack
