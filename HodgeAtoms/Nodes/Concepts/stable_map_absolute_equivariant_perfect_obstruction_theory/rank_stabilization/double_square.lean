module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padding_complex
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padding_chase

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- An additive functor followed by localization sends a homotopy equivalence of complexes to an
isomorphism of the derived category. -/
theorem isIso_Q_map_mapHomologicalComplex {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Abelian D] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
    {K L : CochainComplex C ℤ} (e : HomotopyEquiv K L) :
    IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map e.hom)) := by
  let e' := F.mapHomotopyEquiv e
  refine ⟨DerivedCategory.Q.map e'.inv, ?_, ?_⟩
  · refine (CategoryTheory.Functor.map_comp DerivedCategory.Q _ _).symm.trans ?_
    exact (DerivedCategory.Q_map_eq_of_homotopy _ e'.homotopyHomInvId).trans
      (CategoryTheory.Functor.map_id _ _)
  · refine (CategoryTheory.Functor.map_comp DerivedCategory.Q _ _).symm.trans ?_
    exact (DerivedCategory.Q_map_eq_of_homotopy _ e'.homotopyInvHomId).trans
      (CategoryTheory.Functor.map_id _ _)

/-- Transfer of the compatibility square of a two-term complex between a descent map `δ` and an
isomorphism of termwise images, along a map of two-term complexes that becomes an isomorphism after
localization and commutes with the isomorphisms in both degrees. -/
theorem double_presentation_square_transfer {C D C' D' : Type*}
    [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    [Category* D] [HasZeroMorphisms D] [HasZeroObject D] [Category* C'] [Category* D']
    (Q : CochainComplex C ℤ ⥤ C') (Q' : CochainComplex D ℤ ⥤ D') (LP LA : C' ⥤ D') (FP FA : C ⥤ D)
    [FP.PreservesZeroMorphisms] [FA.PreservesZeroMorphisms]
    (cP : Q ⋙ LP ⟶ FP.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q')
    (cA : Q ⋙ LA ⟶ FA.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q')
    (step : (ComplexShape.up ℤ).Rel (-1) 0) (distinct : (-1 : ℤ) ≠ 0)
    {a a' : Arrow C} (s : a' ⟶ a)
    [IsIso (HomologicalComplex.doubleToMapHomologicalComplex FP a.hom step distinct)]
    [IsIso (HomologicalComplex.doubleToMapHomologicalComplex FA a.hom step distinct)]
    [IsIso (HomologicalComplex.doubleToMapHomologicalComplex FP a'.hom step distinct)]
    [IsIso (HomologicalComplex.doubleToMapHomologicalComplex FA a'.hom step distinct)]
    (α : FP.mapArrow.obj a ≅ FA.mapArrow.obj a) (α' : FP.mapArrow.obj a' ≅ FA.mapArrow.obj a')
    (hl : FP.map s.left ≫ α.hom.left = α'.hom.left ≫ FA.map s.left)
    (hr : FP.map s.right ≫ α.hom.right = α'.hom.right ≫ FA.map s.right)
    {E : C'} (i : Q.obj ((cochainDoubleFunctor C (-1)).obj a) ≅ E)
    (i' : Q.obj ((cochainDoubleFunctor C (-1)).obj a') ≅ E)
    (hi : i'.hom = Q.map ((cochainDoubleFunctor C (-1)).map s) ≫ i.hom)
    (δ : LP.obj E ⟶ LA.obj E)
    (hmono : Mono (Q'.map ((FA.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((cochainDoubleFunctor C (-1)).map s))))
    (h : LP.map i.hom ≫ δ ≫ LA.map i.inv ≫ cA.app ((cochainDoubleFunctor C (-1)).obj a) =
      cP.app ((cochainDoubleFunctor C (-1)).obj a) ≫
        Q'.map ((asIso (HomologicalComplex.doubleToMapHomologicalComplex FP a.hom step
          distinct)).symm ≪≫ (cochainDoubleFunctor D (-1)).mapIso α ≪≫
          asIso (HomologicalComplex.doubleToMapHomologicalComplex FA a.hom step distinct)).hom) :
    LP.map i'.hom ≫ δ ≫ LA.map i'.inv ≫ cA.app ((cochainDoubleFunctor C (-1)).obj a') =
      cP.app ((cochainDoubleFunctor C (-1)).obj a') ≫
        Q'.map ((asIso (HomologicalComplex.doubleToMapHomologicalComplex FP a'.hom step
          distinct)).symm ≪≫ (cochainDoubleFunctor D (-1)).mapIso α' ≪≫
          asIso (HomologicalComplex.doubleToMapHomologicalComplex FA a'.hom step distinct)).hom := by
  have hα : FP.mapArrow.map s ≫ α.hom = α'.hom ≫ FA.mapArrow.map s := by
    apply Arrow.hom_ext
    · rw [Arrow.comp_left, Arrow.comp_left]
      exact hl
    · rw [Arrow.comp_right, Arrow.comp_right]
      exact hr
  have hχ := conj_iso_naturality
    (asIso (HomologicalComplex.doubleToMapHomologicalComplex FP a.hom step distinct))
    (asIso (HomologicalComplex.doubleToMapHomologicalComplex FP a'.hom step distinct))
    (asIso (HomologicalComplex.doubleToMapHomologicalComplex FA a.hom step distinct))
    (asIso (HomologicalComplex.doubleToMapHomologicalComplex FA a'.hom step distinct))
    ((cochainDoubleFunctor D (-1)).mapIso α) ((cochainDoubleFunctor D (-1)).mapIso α')
    ((FP.mapHomologicalComplex (ComplexShape.up ℤ)).map ((cochainDoubleFunctor C (-1)).map s))
    ((FA.mapHomologicalComplex (ComplexShape.up ℤ)).map ((cochainDoubleFunctor C (-1)).map s))
    ((cochainDoubleFunctor D (-1)).map (FP.mapArrow.map s))
    ((cochainDoubleFunctor D (-1)).map (FA.mapArrow.map s))
    (doubleToMapHomologicalComplex_natural FP s step distinct)
    (doubleToMapHomologicalComplex_natural FA s step distinct)
    (by rw [CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_hom,
      ← CategoryTheory.Functor.map_comp, hα, CategoryTheory.Functor.map_comp])
  have hπ : (i' ≪≫ i.symm).hom = Q.map ((cochainDoubleFunctor C (-1)).map s) := by
    rw [Iso.trans_hom, hi, Iso.symm_hom, Category.assoc, i.hom_inv_id, Category.comp_id]
  have hi' : (i' ≪≫ i.symm) ≪≫ i = i' := by
    ext
    simp
  have key := presentation_square_transfer Q Q' LP LA
    (FP.mapHomologicalComplex (ComplexShape.up ℤ)) (FA.mapHomologicalComplex (ComplexShape.up ℤ))
    cP cA ((cochainDoubleFunctor C (-1)).map s) (i' ≪≫ i.symm) hπ i δ _ _ hχ h
  rwa [hi'] at key

end HodgeAtoms
