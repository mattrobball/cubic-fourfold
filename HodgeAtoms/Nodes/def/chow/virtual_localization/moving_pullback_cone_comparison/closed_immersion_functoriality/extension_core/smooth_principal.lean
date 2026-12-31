module
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.ZeroScheme
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersionIntegral

public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_smoothPrincipal
    (A : CommRingCat.{0}) {V : Scheme.{0}} (eV : V ≅ Spec A)
    {Q : Scheme.{0}} [IsAffine Q] (s : Q ⟶ V) (a : Γ(Q, ⊤))
    [Algebra A Γ(Q, ⊤)]
    (hmap : algebraMap A Γ(Q, ⊤) = ((Scheme.ΓSpecIso A).inv ≫ (s ≫ eV.hom).appTop).hom)
    (h : Algebra.Smooth A (Γ(Q, ⊤) ⧸ Ideal.span {a})) :
    Smooth ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})).subschemeι ≫ s) := by
  let J := Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})
  let i := J.subschemeι
  have hk : RingHom.ker i.appTop.hom = Ideal.span {a} :=
    Stacks.AlgebraicGeometry.ker_appTop_subschemeι_ofIdealTop _
  rw [← hk] at h
  let e := RingHom.quotientKerEquivOfSurjective
    (Stacks.Pushout.surjective_appTop_of_isClosedImmersion i)
  have hg : (i.appTop.hom.comp (algebraMap A Γ(Q, ⊤))).Smooth := by
    have hr := (RingHom.smooth_algebraMap.mpr h).comp
      (RingHom.Smooth.of_bijective (f := e.toRingHom) e.bijective)
    exact hr
  have ha : IsAffine J.subscheme := isAffine_of_isAffineHom i
  have hf : Smooth (i ≫ s ≫ eV.hom) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @Smooth)]
    have hh := (RingHom.Smooth.of_bijective (f := (Scheme.ΓSpecIso A).hom.hom)
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom)).comp hg
    rw [hmap, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, ← Category.assoc,
      ← Category.assoc, Iso.hom_inv_id, Category.id_comp] at hh
    rw [Scheme.Hom.comp_appTop]
    exact hh
  have hh : Smooth ((i ≫ s ≫ eV.hom) ≫ eV.inv) := inferInstance
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hh

end HodgeAtoms.Stack
