module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.IntegralSubstack

/-- Pullback of rational functions along the normalization of an integral affine scheme in its
function field is a bijection of function fields. -/
@[blueprint "normalization_function_field_bijective"]
theorem normalization_function_field_bijective
    (Y : Scheme) [IsAffine Y] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsIntegral (Y.fromSpecStalk (genericPoint Y)).normalization]
    [IsDominant (Y.fromSpecStalk (genericPoint Y)).fromNormalization] :
    Function.Bijective
      ((Scheme.Hom.functionFieldMap (Y.fromSpecStalk (genericPoint Y)).fromNormalization).hom) := by
  set f := Y.fromSpecStalk (genericPoint Y) with hf
  have key : ∀ (h : Spec Y.functionField ⟶ Y) [IsDominant h], h = f →
      Function.Bijective (Scheme.Hom.functionFieldMap h).hom := by
    intro h _ e
    subst e
    have : IsIso (Scheme.Hom.stalkMap f (genericPoint (Spec Y.functionField))) :=
      Scheme.isIso_stalkMap_fromSpecStalk Y (genericPoint Y) _
    exact ConcreteCategory.bijective_of_isIso (Scheme.Hom.functionFieldMap f)
  have hcomp := key (f.toNormalization ≫ f.fromNormalization) f.toNormalization_fromNormalization
  rw [Scheme.Hom.functionFieldMap_comp] at hcomp
  have hcomp' : Function.Surjective
      ((Scheme.Hom.functionFieldMap f.toNormalization).hom ∘ (Scheme.Hom.functionFieldMap f.fromNormalization).hom) := by
    simpa using hcomp.2
  refine ⟨(Scheme.Hom.functionFieldMap f.fromNormalization).hom.injective, fun y => ?_⟩
  obtain ⟨x, hx⟩ := hcomp' ((Scheme.Hom.functionFieldMap f.toNormalization).hom y)
  exact ⟨x, (Scheme.Hom.functionFieldMap f.toNormalization).hom.injective hx⟩

end HodgeAtoms.IntegralSubstack
