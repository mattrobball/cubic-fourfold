module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Additive
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

public section

open CategoryTheory

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

/-- A map of extended complexes over an additive functor respects maps to one-term complexes when it
does so in the one degree that matters. -/
theorem extend_single_square {ι : Type*} {s : ComplexShape ι} {C C' : Type*} [Category* C] [Category* C']
    [Abelian C] [Abelian C'] (G : C' ⥤ C) [G.Additive] (e : s.Embedding (ComplexShape.up ℤ)) {i : ι}
    {i' : ℤ} (h : e.f i = i') {K : HomologicalComplex C s} {K' : HomologicalComplex C' s}
    (ψ : K ⟶ (G.mapHomologicalComplex s).obj K') {B : C} {B' : C'}
    (x : K.extend e ⟶ (CochainComplex.singleFunctor C i').obj B)
    (x' : K'.extend e ⟶ (CochainComplex.singleFunctor C' i').obj B') (b : B ⟶ G.obj B')
    (hx : ψ.f i ≫ G.map ((K'.extendXIso e h).inv ≫ x'.f i' ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i' B').hom) =
      ((K.extendXIso e h).inv ≫ x.f i' ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i' B).hom) ≫ b) :
    (HomologicalComplex.extendMap ψ e ≫
        (Stacks.HomologicalComplex.mapHomologicalComplexExtendIso G K' e).hom) ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map x' ≫
        (HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) i').hom.app B' =
      x ≫ (CochainComplex.singleFunctor C i').map b := by
  apply HomologicalComplex.to_single_hom_ext
  have h1 := Stacks.HomologicalComplex.extendMap_mapHomologicalComplexExtendIso_f G K' ψ e h
  have h2 := congrArg (fun z => (K.extendXIso e h).hom ≫ z ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i' (G.obj B')).inv) hx
  rw [HomologicalComplex.comp_f, h1]
  simp [CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self] at h2 ⊢
  exact h2

end HodgeAtoms
