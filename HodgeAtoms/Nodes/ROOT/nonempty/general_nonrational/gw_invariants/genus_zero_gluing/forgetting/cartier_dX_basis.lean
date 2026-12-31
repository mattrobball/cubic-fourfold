module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import StacksFrontier.AlgebraicGeometry.DeRham.LineBundle.LaurentChartDifferentials
import Mathlib.RingTheory.Kaehler.Polynomial

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate differential freely generates relative differentials on
the affine line, including over a nonreduced base. -/
theorem forgettingCartier_dX_basis (A : Type u) [CommRing A] :
    let B := CommRingCat.of (Polynomial A)
    let Y := Spec B
    let x := (Scheme.ΓSpecIso B).inv Polynomial.X
    Function.Bijective (fun r : Γ(Y, ⊤) =>
      r • (Y.universalDerivation A).d (X := op ⊤) x) := by
  let B := CommRingCat.of (Polynomial A)
  let Y := Spec B
  let : Algebra A Γ(Y, ⊤) :=
    ((Y.baseRingToStructurePresheaf A).app (op ⊤)).hom.toAlgebra
  let U : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  let l := relativeDifferentialsSectionsEquiv A Y U
  let e : Polynomial A ≃ₐ[A] Γ(Y, ⊤) :=
    AlgEquiv.ofCommutes (RingEquiv.ofBijective (Scheme.ΓSpecIso B).inv.hom
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv)) (fun r =>
        (TauCeti.AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_Spec_app_apply
          A B (op ⊤) r).symm)
  have hb (R : Type u) [CommRing R] [Algebra A R] (E : Polynomial A ≃ₐ[A] R) :
      Function.Bijective (fun r : R => r • KaehlerDifferential.D A R (E Polynomial.X)) := by
    let : Algebra (Polynomial A) R := E.toRingEquiv.toRingHom.toAlgebra
    let : Module (Polynomial A) (KaehlerDifferential A R) :=
      Module.compHom _ E.toRingEquiv.toRingHom
    let k := Stacks.KaehlerDifferential.algEquivCongr E
    have h : (fun r : R => r • KaehlerDifferential.D A R (E Polynomial.X)) =
        fun r => k ((KaehlerDifferential.polynomialEquiv A).symm (E.symm r)) := by
      funext r
      rw [KaehlerDifferential.polynomialEquiv_symm, k.map_smul,
        Stacks.KaehlerDifferential.algEquivCongr_D]
      change _ = E (E.symm r) • KaehlerDifferential.D A R (E Polynomial.X)
      rw [E.apply_symm_apply]
    rw [h]
    exact k.bijective.comp
      ((KaehlerDifferential.polynomialEquiv A).symm.bijective.comp E.symm.bijective)
  convert l.bijective.comp (hb Γ(Y, ⊤) e) using 1
  funext r
  change r • (Y.universalDerivation A).d (X := op ⊤) (e Polynomial.X) =
    l (r • KaehlerDifferential.D A Γ(Y, ⊤) (e Polynomial.X))
  rw [l.map_smul, relativeDifferentialsSectionsEquiv_D]

end HodgeAtoms.Stack
