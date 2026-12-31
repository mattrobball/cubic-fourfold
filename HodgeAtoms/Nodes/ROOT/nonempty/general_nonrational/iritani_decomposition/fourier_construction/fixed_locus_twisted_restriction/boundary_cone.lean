module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

public section
open CategoryTheory DerivedCategory CochainComplex
namespace HodgeAtoms.Stack

/-- Compare connecting morphisms via a cochain comparison and a map
from the termwise image to another exact sequence. Only the original
source and the final target must be short exact. -/
theorem bigJFixed_boundary_cone
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] (T : DerivedCategory A ⥤ DerivedCategory B)
    (N : Q ⋙ T ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    [T.CommShift ℤ] [NatTrans.CommShift N ℤ]
    {X : ShortComplex (CochainComplex A ℤ)} {Y : ShortComplex (CochainComplex B ℤ)}
    (hx : X.ShortExact) (hy : Y.ShortExact)
    (m : X.map (F.mapHomologicalComplex (ComplexShape.up ℤ)) ⟶ Y) :
    T.map (triangleOfSES hx).mor₃ ≫ (T.commShiftIso (1 : ℤ)).hom.app (Q.obj X.X₁) ≫
        (N.app X.X₁ ≫ Q.map m.τ₁)⟦(1 : ℤ)⟧' =
      N.app X.X₃ ≫ Q.map m.τ₃ ≫ (triangleOfSES hy).mor₃ := by
  let P := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let e := (mappingCone.mapHomologicalComplexIso X.f F).hom
  let c := mappingCone.map (X.map P).f Y.f m.τ₁ m.τ₂ m.comm₁₂.symm
  have hd : (e ≫ c) ≫ mappingCone.descShortComplex Y =
      P.map (mappingCone.descShortComplex X) ≫ m.τ₃ := by
    rw [Category.assoc, mappingCone.descShortComplex_naturality m, ← Category.assoc]
    exact congrArg (· ≫ m.τ₃) (mappingCone.mapHomologicalComplexIso_hom_descShortComplex F X)
  have ht : P.map (mappingCone.triangle X.f).mor₃ ≫
      (P.commShiftIso (1 : ℤ)).hom.app X.X₁ ≫ m.τ₁⟦(1 : ℤ)⟧' =
      (e ≫ c) ≫ (mappingCone.triangle Y.f).mor₃ := by
    rw [← Category.assoc, mappingCone.map_δ, Category.assoc, Category.assoc]
    exact congrArg (e ≫ ·)
      (mappingCone.triangleMap (X.map P).f Y.f m.τ₁ m.τ₂ m.comm₁₂.symm).comm₃
  have hn := N.naturality (mappingCone.descShortComplex X)
  have hm := N.naturality (mappingCone.triangle X.f).mor₃
  have hs := NatTrans.shift_app_comm N (1 : ℤ) X.X₁
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at hs
  have hq := (Q.commShiftIso (1 : ℤ)).hom.naturality m.τ₁
  simp only [Functor.comp_map, Functor.comp_obj, Category.assoc] at hn hm hs hq
  have := mappingCone.quasiIso_descShortComplex hx
  rw [triangleOfSES_mor₃, triangleOfSES_mor₃,
    ← cancel_epi (T.map (Q.map (mappingCone.descShortComplex X))),
    ← T.map_comp_assoc, descShortComplex_triangleOfSESδ, T.map_comp_assoc,
    Functor.map_comp, reassoc_of% hs]
  erw [reassoc_of% hm, reassoc_of% hn,
    ← hq, ← Q.map_comp_assoc, ← Q.map_comp_assoc, Category.assoc, ht, Q.map_comp_assoc,
    ← descShortComplex_triangleOfSESδ hy, ← Q.map_comp_assoc, hd, Q.map_comp_assoc]
  rfl

end HodgeAtoms.Stack
