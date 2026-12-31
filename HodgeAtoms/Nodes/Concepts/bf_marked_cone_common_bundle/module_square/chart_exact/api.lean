module
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

public section
open CategoryTheory Limits DerivedCategory
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
universe u v
variable {A B C : Type v} [Category.{u} A] [Category.{u} B] [Category.{u} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{u} A] [HasDerivedCategory.{u} B] [HasDerivedCategory.{u} C]
  (P : A ⥤ B) (F : A ⥤ C) (G : B ⥤ C)
  [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

local notation "D[" F "]" => Functor.mapDerivedCategory F
local notation "QF[" F "]" => Functor.mapDerivedCategoryFactors F
local notation "C[" F "]" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

/-- An ordinary isomorphism to a composite of exact functors lifts to the
derived categories with prescribed components on localized complexes. -/
theorem markedChartDerivedIso (d : F ≅ P ⋙ G) :
    ∃ t : D[F] ≅ D[P] ⋙ D[G], ∀ X,
      t.hom.app (Q.obj X) ≫ (D[G]).map ((QF[P]).hom.app X) ≫
        (QF[G]).hom.app ((C[P]).obj X) =
      (QF[F]).hom.app X ≫ Q.map ((Functor.mapHomologicalComplexCompIso d.symm
        (ComplexShape.up ℤ)).inv.app X) := by
  let i : Q ⋙ (D[P] ⋙ D[G]) ≅ (C[P] ⋙ C[G]) ⋙ Q :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (QF[P]) (D[G]) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (C[P]) (QF[G]) ≪≫
      (Functor.associator _ _ _).symm
  let b := QF[F] ≪≫ Functor.isoWhiskerRight
    (Functor.mapHomologicalComplexCompIso d.symm (ComplexShape.up ℤ)).symm Q
  let W := Localization.fullyFaithfulWhiskeringLeft (Q (C := A))
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) (DerivedCategory C)
  refine ⟨W.preimageIso (X := D[F]) (Y := D[P] ⋙ D[G]) (b ≪≫ i.symm), ?_⟩
  intro X
  have h := NatTrans.congr_app (W.map_preimage (X := D[F]) (Y := D[P] ⋙ D[G])
    (b.hom ≫ i.inv)) X
  change (W.preimage (X := D[F]) (Y := D[P] ⋙ D[G]) (b.hom ≫ i.inv)).app (Q.obj X) = _ at h
  have hi : i.hom.app X = (D[G]).map ((QF[P]).hom.app X) ≫
      (QF[G]).hom.app ((C[P]).obj X) := by
    simp [i]
  rw [← hi]
  exact (i.app X).comp_inv_eq.mp h.symm |>.symm

end HodgeAtoms.Stack
