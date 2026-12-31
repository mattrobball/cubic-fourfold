module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineLinePolynomial
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineLineLocalEquation

public section

open CategoryTheory AlgebraicGeometry Stacks.Chow

namespace HodgeAtoms.Stack

universe u

/-- The constant affine-line section at a corresponds to evaluation at a. -/
theorem homOfVector_affineLine_eval (R : CommRingCat.{u}) (a : R) :
    AffineSpace.homOfVector (𝟙 (Spec R))
        (fun _ : ULift.{u} (Fin 1) ↦ (Scheme.ΓSpecIso R).inv a) ≫
      (affineLineSpecIsoSpecPolynomial R).hom =
        Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) := by
  symm
  apply (Iso.comp_inv_eq _).mp
  apply AffineSpace.hom_ext
  · have hc : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id R :=
      RingHom.ext fun _ ↦ Polynomial.eval_C
    rw [Category.assoc, affineLineSpecIsoSpecPolynomial_inv_over,
      AffineSpace.homOfVector_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      hc, CommRingCat.ofHom_id, Spec.map_id]
    rfl
  · intro i
    have nat {B D : CommRingCat.{u}} (φ : B ⟶ D) (x : B) :
        (Spec.map φ).appTop ((Scheme.ΓSpecIso B).inv x) =
          (Scheme.ΓSpecIso D).inv (φ x) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality φ).symm) x
    rw [AffineSpace.homOfVector_appTop_coord, affineLineSpecIsoSpecPolynomial_inv_eq,
      Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, AffineSpace.SpecIso_inv_appTop_coord, nat, nat,
      mvPolynomialULiftFinOneIso_hom_apply, mvPolynomialULiftFinOneAlgEquiv_X]
    exact congrArg (Scheme.ΓSpecIso R).inv (Polynomial.eval_X (x := a))

end HodgeAtoms.Stack
