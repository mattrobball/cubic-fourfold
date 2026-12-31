module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_etale
public import StacksFrontier.AlgebraicGeometry.Variety.Tangent.RationalPoint
public import StacksFrontier.AlgebraicGeometry.Variety.Tangent.Unramified
public import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Basic

public section
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Stacks.AlgebraicGeometry
local notation "S" => Spec (CommRingCat.of ℂ)

theorem seidelUnramifiedDual {X Y : Scheme.{0}} (f : X ⟶ Y)
    (p : X ⟶ S) (q : Y ⟶ S) (hf : f ≫ q = p)
    [LocallyOfFiniteType p] [LocallyOfFiniteType f]
    (ht : ∀ a b : Spec (.of (DualNumber ℂ)) ⟶ X,
      a ≫ p = dualNumberToBase ℂ →
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫ a =
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫ b →
      a ≫ f = b ≫ f → a = b) :
    FormallyUnramified f := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  apply formallyUnramified_of_unramifiedAt_closedPoints f
  intro x hx
  let y := (pointEquivClosedPoint p).symm ⟨x,hx⟩
  have he : y.val (IsLocalRing.closedPoint ℂ) = x :=
    congrArg Subtype.val ((pointEquivClosedPoint p).apply_symm_apply ⟨x,hx⟩)
  rw [← he]
  apply (subsingleton_dottedTangentArrow_iff_unramifiedAt f _).mp
  let z := y.val (IsLocalRing.closedPoint ℂ)
  let j : DottedTangentArrow f z → DottedTangentArrow p z := fun a =>
    ⟨a.val, a.property.1, by
      rw [← hf, ← Category.assoc, a.property.2, dualNumberBasePoint_eq_comp,
        dualNumberBasePoint_eq_comp]
      exact (Category.assoc (dualNumberToBase _) (X.fromSpecResidueField z ≫ f) q).trans
        (congrArg (dualNumberToBase _ ≫ ·) (Category.assoc _ _ _))⟩
  let e := dottedTangentArrowEquivDualNumberPoints p y.val y.property
  refine ⟨fun a b => ?_⟩
  have h : j a = j b := by
    apply e.injective
    apply Subtype.ext
    apply ht _ _ (e (j a)).property.1 ((e (j a)).property.2.trans (e (j b)).property.2.symm)
    change (Spec.map (CommRingCat.ofHom (dualNumberCongr
      (sectionResidueFieldEquiv p y.val y.property)).toRingHom) ≫ a.val) ≫ f =
      (Spec.map (CommRingCat.ofHom (dualNumberCongr
      (sectionResidueFieldEquiv p y.val y.property)).toRingHom) ≫ b.val) ≫ f
    rw [Category.assoc, Category.assoc, a.property.2, b.property.2]
  exact Subtype.ext (congrArg (fun w : DottedTangentArrow p z => w.val) h)
end HodgeAtoms
