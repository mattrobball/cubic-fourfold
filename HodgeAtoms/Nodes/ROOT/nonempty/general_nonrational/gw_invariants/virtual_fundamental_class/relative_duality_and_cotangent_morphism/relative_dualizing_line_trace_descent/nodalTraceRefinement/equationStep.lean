module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Categorical assembly of the nodal trace refinement equation: associativity,
functoriality of `L` and `J_V`, the pullback unit comparison, naturality of the
native-to-etale derived pullback comparison, the scheme base-change equation, and the
already-proved refinement image equation imply the trace composite identity. -/
theorem nodalTraceRefinementEquation_assembly
    {C A D B : Type*} [Category C] [Category A] [Category D] [Category B]
    (J_U : C ⥤ A) (L : A ⥤ B) (Ls : C ⥤ D) (J_V : D ⥤ B)
    {X Y : C} (trU : X ⟶ Y)
    {X' Y' M : D} (trV : X' ⟶ Y') (a : Ls.obj X ⟶ M) (b : M ⟶ X')
    (q : Ls.obj Y ⟶ Y')
    {K UZ : A} (imageU : K ⟶ J_U.obj X) (nativeU : J_U.obj Y ⟶ UZ)
    {Z0 W : B} (triInv : Z0 ⟶ L.obj K) (imageV : Z0 ⟶ J_V.obj X')
    (pb : L.obj UZ ⟶ W) (nativeV : J_V.obj Y' ⟶ W)
    (compY : L.obj (J_U.obj Y) ⟶ J_V.obj (Ls.obj Y))
    (compX : L.obj (J_U.obj X) ⟶ J_V.obj (Ls.obj X))
    (hunit : L.map nativeU ≫ pb = compY ≫ J_V.map q ≫ nativeV)
    (hnat : (J_U ⋙ L).map trU ≫ compY = compX ≫ (Ls ⋙ J_V).map trU)
    (hsq : a ≫ b ≫ trV = Ls.map trU ≫ q)
    (himg : triInv ≫ L.map imageU ≫ compX ≫ J_V.map (a ≫ b) = imageV) :
    triInv ≫ L.map (imageU ≫ J_U.map trU ≫ nativeU) ≫ pb =
      imageV ≫ J_V.map trV ≫ nativeV := by
  simp only [Functor.comp_map] at hnat
  calc
    triInv ≫ L.map (imageU ≫ J_U.map trU ≫ nativeU) ≫ pb
        = triInv ≫ L.map imageU ≫ L.map (J_U.map trU) ≫ L.map nativeU ≫ pb := by
            simp only [L.map_comp, Category.assoc]
    _ = triInv ≫ L.map imageU ≫ L.map (J_U.map trU) ≫ (compY ≫ J_V.map q ≫ nativeV) := by
            rw [hunit]
    _ = triInv ≫ L.map imageU ≫ (L.map (J_U.map trU) ≫ compY) ≫ J_V.map q ≫ nativeV := by
            simp only [Category.assoc]
    _ = triInv ≫ L.map imageU ≫ (compX ≫ J_V.map (Ls.map trU)) ≫ J_V.map q ≫ nativeV := by
            rw [hnat]
    _ = triInv ≫ L.map imageU ≫ compX ≫ J_V.map (Ls.map trU) ≫ J_V.map q ≫ nativeV := by
            simp only [Category.assoc]
    _ = triInv ≫ L.map imageU ≫ compX ≫ J_V.map (Ls.map trU ≫ q) ≫ nativeV := by
            rw [J_V.map_comp]
            simp only [Category.assoc]
    _ = triInv ≫ L.map imageU ≫ compX ≫ J_V.map (a ≫ b ≫ trV) ≫ nativeV := by
            rw [← hsq]
    _ = triInv ≫ L.map imageU ≫ compX ≫ J_V.map a ≫ J_V.map b ≫ J_V.map trV ≫ nativeV := by
            simp only [J_V.map_comp, Category.assoc]
    _ = triInv ≫ L.map imageU ≫ compX ≫ J_V.map (a ≫ b) ≫ J_V.map trV ≫ nativeV := by
            rw [J_V.map_comp]
            simp only [Category.assoc]
    _ = imageV ≫ J_V.map trV ≫ nativeV := by
            rw [← himg]
            simp only [Category.assoc]

end HodgeAtoms
