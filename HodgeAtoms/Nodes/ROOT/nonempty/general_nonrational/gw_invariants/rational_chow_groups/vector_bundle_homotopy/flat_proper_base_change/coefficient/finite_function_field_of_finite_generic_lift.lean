module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.RingTheory.Finiteness.Comp

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A finite scheme over the generic field of B that maps compatibly to A
and hits its generic point witnesses finiteness of K(A) over K(B). -/
@[blueprint "finite_function_field_of_finite_generic_lift"]
theorem finiteDimensional_functionField_of_finite_generic_lift
    {A B T : Scheme.{u}} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    (g : A ⟶ B) [IsDominant g] (p : T ⟶ Spec B.functionField) [IsFinite p]
    (a : T ⟶ A) (w : T) (ha : a w = genericPoint A)
    (hcomm : a ≫ g = p ≫ B.fromSpecStalk (genericPoint B)) :
    letI : Algebra B.functionField A.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
    FiniteDimensional B.functionField A.functionField := by
  let F := AlgebraicGeometry.Scheme.Hom.functionFieldMap g
  letI : Algebra B.functionField A.functionField := F.hom.toAlgebra
  let i := B.fromSpecStalk (genericPoint B)
  let SA := A.presheaf.stalkSpecializes (specializes_of_eq ha)
  let L : A.functionField ⟶ T.residueField w := SA ≫ a.stalkMap w ≫ T.residue w
  have hpw : p w = IsLocalRing.closedPoint B.functionField := by
    have h : Subsingleton ↥(Spec B.functionField) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum B.functionField))
    exact h.elim _ _
  have hi : i (p w) = genericPoint B :=
    (congrArg i hpw).trans Scheme.fromSpecStalk_closedPoint
  let SI := B.presheaf.stalkSpecializes (specializes_of_eq hi)
  haveI : IsIso SI :=
    inferInstanceAs (IsIso (B.presheaf.stalkCongr (Inseparable.of_eq hi.symm)).hom)
  have hiIso : IsIso (i.stalkMap (p w)) := by
    rw [hpw]
    exact Stacks.AlgebraicGeometry.isIso_stalkMap_fromSpecStalk_closedPoint B (genericPoint B)
  have hfiso {R S : CommRingCat.{u}} (m : R ⟶ S) [IsIso m] : m.hom.Finite :=
    RingHom.Finite.of_surjective _ ((ConcreteCategory.isIso_iff_bijective m).mp inferInstance).2
  have hres : ((Spec B.functionField).residue (p w)).hom.Finite :=
    RingHom.Finite.of_surjective _ IsLocalRing.residue_surjective
  have hp : (p.residueFieldMap w).hom.Finite := by
    letI := (p.residueFieldMap w).hom.toAlgebra
    exact RingHom.finite_algebraMap.mpr (p.finite_residueField w)
  have hFin : (SI ≫ i.stalkMap (p w) ≫ (Spec B.functionField).residue (p w) ≫
      p.residueFieldMap w).hom.Finite :=
    RingHom.Finite.comp (RingHom.Finite.comp (hp.comp hres) (hfiso _)) (hfiso _)
  have hgen : g (genericPoint A) = genericPoint B := g.genericPoint_eq_of_isDominant
  have hw : (a ≫ g) w = genericPoint B := (congrArg g ha).trans hgen
  have hFL : F ≫ L = B.presheaf.stalkSpecializes (specializes_of_eq hw) ≫
      (a ≫ g).stalkMap w ≫ T.residue w := by
    dsimp only [F, L]
    rw [← g.stalkCongr_hom_stalkMap_genericPoint]
    simp only [Category.assoc, TopCat.Presheaf.stalkCongr_hom, SA, Scheme.Hom.stalkMap_comp]
    rw [← g.stalkSpecializes_stalkMap_assoc (a w) (genericPoint A) (specializes_of_eq ha)]
    rw [← Category.assoc]
    have hs := TopCat.Presheaf.stalkSpecializes_comp B.presheaf
      (g.base.hom.map_specializes (specializes_of_eq ha)) (specializes_of_eq hgen)
    exact (congrArg (fun m => m ≫ g.stalkMap (a w) ≫ a.stalkMap w ≫ T.residue w) hs).trans
      (congrArg (fun k => B.presheaf.stalkSpecializes (specializes_of_eq hw) ≫ k)
        (Category.assoc (g.stalkMap (a w)) (a.stalkMap w) (T.residue w)).symm)
  have htrans : B.presheaf.stalkSpecializes (specializes_of_eq hw) ≫
      (a ≫ g).stalkMap w = SI ≫ (p ≫ i).stalkMap w := by
    have compare {f₁ f₂ : T ⟶ B} (h₁ : f₁ w = genericPoint B)
        (h₂ : f₂ w = genericPoint B) (h : f₁ = f₂) :
        B.presheaf.stalkSpecializes (specializes_of_eq h₁) ≫ f₁.stalkMap w =
          B.presheaf.stalkSpecializes (specializes_of_eq h₂) ≫ f₂.stalkMap w := by
      subst f₂
      rfl
    exact compare (f₁ := a ≫ g) (f₂ := p ≫ i) hw hi hcomm
  have heq : F ≫ L = SI ≫ i.stalkMap (p w) ≫ (Spec B.functionField).residue (p w) ≫
      p.residueFieldMap w := by
    rw [hFL, ← Category.assoc, htrans, Scheme.Hom.stalkMap_comp]
    simp only [Category.assoc, Scheme.residue_residueFieldMap]
  have hcomp : (L.hom.comp F.hom).Finite := by
    change (F ≫ L).hom.Finite
    rw [heq]
    exact hFin
  exact RingHom.finite_algebraMap.mp
    (RingHom.Finite.of_comp_finite_of_injective L.hom.injective hcomp)

end HodgeAtoms.Stack
