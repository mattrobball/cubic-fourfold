module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.RelativeAssassinValuationRing
import StacksFrontier.AlgebraicGeometry.Spaces.GeometricEvaluationSections

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

/-- Pulling a parameter back along a prestable family gives a regular equation
of a reduced divisor on any open where the parameter has just one zero. -/
@[blueprint "HodgeAtoms.Stack.prestableParameterGerms"]
theorem prestableParameterGerms {X B : Scheme.{u}} (π : X ⟶ B)
    [TauCeti.AlgebraicGeometry.PrestableFamily π] {V : B.Opens} (b : Γ(B, V))
    {p : B} (hp : p ∈ V) [IsDomain (B.presheaf.stalk p)]
    [IsDiscreteValuationRing (B.presheaf.stalk p)]
    (hb : Irreducible (B.presheaf.germ V p hp b))
    (hz : ∀ t ∈ V, t ≠ p → t ∈ B.basicOpen b)
    {W : X.Opens} (hW : W ≤ π ⁻¹ᵁ V) (x : X) (hx : x ∈ W) :
    IsSMulRegular (X.presheaf.stalk x) (X.presheaf.germ W x hx (π.appLE V W hW b)) ∧
    (Ideal.span {X.presheaf.germ W x hx (π.appLE V W hW b)}).IsRadical := by
  by_cases he : π x = p
  · subst p
    let := (π.stalkMap x).hom.toAlgebra
    have : Module.Flat (B.presheaf.stalk (π x)) (X.presheaf.stalk x) := Flat.stalkMap π x
    have hr : (Stacks.AlgebraicGeometry.Scheme.Hom.stalkFibreIdeal π x).IsRadical := by
      have aux (t : B) (y : π.fiber t) :
          (Stacks.AlgebraicGeometry.Scheme.Hom.stalkFibreIdeal π (π.fiberι t y)).IsRadical := by
        have hgeom : GeometricallyReduced π :=
          TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.geometricallyReduced
            (inferInstance : TauCeti.AlgebraicGeometry.PrestableFamily π).atWorstNodalOfRelativeDimensionOne
        have : AlgebraicGeometry.IsReduced (π.fiber t) :=
          pullback_of_geometrically hgeom.geometrically_isReduced _ (B.fromSpecResidueField t)
        rw [← Stacks.AlgebraicGeometry.Scheme.Hom.ker_stalkMap_fiberι]
        rintro r ⟨n, hn⟩
        rw [RingHom.mem_ker, map_pow] at hn
        exact RingHom.mem_ker.mpr (IsNilpotent.eq_zero ⟨n, hn⟩)
      have hmem : x ∈ Set.range (π.fiberι (π x)) := by rw [Scheme.Hom.range_fiberι]; rfl
      obtain ⟨y, hy⟩ := hmem
      exact hy ▸ aux (π x) y
    rw [Stacks.AlgebraicGeometry.Scheme.Hom.stalkFibreIdeal, hb.maximalIdeal_eq,
      Ideal.map_span, Set.image_singleton] at hr
    erw [← Stacks.AlgebraicGeometry.germ_stalkMap_appLE_apply π hW hx b]
    exact ⟨(IsSMulRegular.of_ne_zero (M := B.presheaf.stalk (π x)) hb.ne_zero).of_flat
      (S := X.presheaf.stalk x), hr⟩
  · have hu : IsUnit (X.presheaf.germ W x hx (π.appLE V W hW b)) := by
      apply (X.mem_basicOpen _ x hx).mp
      rw [Scheme.basicOpen_appLE]
      exact ⟨hx, hz _ (hW hx) he⟩
    exact ⟨hu.isSMulRegular (X.presheaf.stalk x), by rw [Ideal.span_singleton_eq_top.mpr hu]; exact le_top⟩

end HodgeAtoms.Stack
