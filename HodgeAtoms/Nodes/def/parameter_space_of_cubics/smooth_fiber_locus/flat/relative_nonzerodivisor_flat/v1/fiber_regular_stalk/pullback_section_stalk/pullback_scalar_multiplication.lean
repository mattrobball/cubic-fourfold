module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# Pullback of multiplication by a global function

The multiplication morphisms are constructed from the compatible restrictions
of the global function using `unitHomEquiv`. Their components send `b` to
`b * a|_V`. The comparison with pullback uses the canonical adjoint unit map.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace HodgeAtoms

/-- Pullback intertwines multiplication by a global function and multiplication
by its image on global sections, through the canonical map of unit modules. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.pullback_scalar_multiplication"]
theorem pullback_scalar_multiplication
    {X Y : Scheme} (f : Y ⟶ X) (a : Γ(X, ⊤)) :
    let μ := fun (Z : Scheme) (c : Γ(Z, ⊤)) ↦
      (SheafOfModules.unit Z.ringCatSheaf).unitHomEquiv.symm
        (PresheafOfModules.sectionsMk
          (fun V ↦ Z.presheaf.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op c)
          (by
            intro U V i
            change Z.presheaf.map i
              (Z.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op c) = _
            rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
            rfl))
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
    let u : (Scheme.Modules.pullback f).obj OX ⟶ OY :=
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv OX OY).symm
        (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
    (Scheme.Modules.pullback f).map (μ X a) ≫ u = u ≫ μ Y (f.appTop a) := by
  dsimp only
  apply (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_right_square
  ext V b
  change Γ(X, V) at b
  change f.app V
    (b * X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op a) =
      f.app V b * Y.presheaf.map
        (homOfLE (show f ⁻¹ᵁ V ≤ ⊤ from le_top)).op (f.appTop a)
  rw [map_mul]
  congr 1
  exact ConcreteCategory.congr_hom
    (f.naturality (homOfLE (show V ≤ ⊤ from le_top)).op) a

end HodgeAtoms
