module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

theorem fromSpecStalk_appTop_ext :
    ∀ {VW : Scheme.{u}} [AlgebraicGeometry.IsIntegral VW] [IsAffine VW]
      {L : Type u} [Field L]
      {g₁ g₂ : Spec (CommRingCat.of L) ⟶ Spec VW.functionField},
      g₁ ≫ VW.fromSpecStalk (genericPoint VW) =
        g₂ ≫ VW.fromSpecStalk (genericPoint VW) →
      g₁.appTop = g₂.appTop := by
  intro VW _ _ L _ g₁ g₂ hEq
  have : Nonempty (⊤ : VW.Opens) := by
    have : Nonempty VW := inferInstance
    exact ⟨⟨Classical.arbitrary VW, trivial⟩⟩
  have : IsFractionRing Γ(VW, ⊤) VW.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen (X := VW) ⊤
      (isAffineOpen_top VW)
  have hcomp_eq :
      g₁.appTop.hom.comp ((Scheme.ΓSpecIso VW.functionField).inv.hom.comp
        (VW.presheaf.germ ⊤ (genericPoint VW) trivial).hom) =
      g₂.appTop.hom.comp ((Scheme.ΓSpecIso VW.functionField).inv.hom.comp
        (VW.presheaf.germ ⊤ (genericPoint VW) trivial).hom) := by
    ext s
    have h1 := congrArg (fun k : Spec (CommRingCat.of L) ⟶ VW => k.appTop.hom s) hEq
    simp only [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop,
      CommRingCat.hom_comp, RingHom.comp_apply] at h1
    exact h1
  have hring :
      g₁.appTop.hom.comp (Scheme.ΓSpecIso VW.functionField).inv.hom =
      g₂.appTop.hom.comp (Scheme.ΓSpecIso VW.functionField).inv.hom :=
    IsLocalization.ringHom_ext (nonZeroDivisors Γ(VW, ⊤)) hcomp_eq
  apply CommRingCat.hom_ext
  ext y
  have hy := congrArg (fun f : VW.functionField →+* Γ(Spec (CommRingCat.of L), ⊤) =>
    f ((Scheme.ΓSpecIso VW.functionField).hom y)) hring
  simpa [RingHom.comp_apply] using hy

end HodgeAtoms.Stack
