module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Additive

public section

open CategoryTheory

namespace HodgeAtoms.SchemeEtaleZariski

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Limits.HasZeroMorphisms A] [Limits.HasZeroMorphisms B] [Limits.HasZeroMorphisms C]
  [Limits.HasZeroMorphisms D]
  {F : A ⥤ B} {G : B ⥤ D} {H : A ⥤ C} {K : C ⥤ D}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  [K.PreservesZeroMorphisms] {ι : Type*} {c : ComplexShape ι}

/-- The chain map given termwise by a comparison of two composite functors. -/
def squareApp (τ : F ⋙ G ⟶ H ⋙ K) (M : HomologicalComplex A c) :
    (G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj M) ⟶
      (K.mapHomologicalComplex c).obj ((H.mapHomologicalComplex c).obj M) where
  f n := τ.app (M.X n)
  comm' i j _ := (τ.naturality (M.d i j)).symm

/-- The components of `squareApp`. -/
theorem squareApp_f (τ : F ⋙ G ⟶ H ⋙ K) (M : HomologicalComplex A c) (n : ι) :
    (squareApp τ M).f n = τ.app (M.X n) := by
  rfl

end HodgeAtoms.SchemeEtaleZariski

end
