module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison
public import TauCeti.Algebra.Homology.Adjunction

/-!
# Transposing maps between objects in degree zero across a derived adjunction

Let `F ⊣ G` be additive functors between abelian categories, and `L ⊣ R` an adjunction between the
derived categories whose unit is compatible, on complexes, with the unit of `F ⊣ G`. For a map
`k : F M ⟶ N`, the transpose of `L (M[0]) ⟶ F(M)[0] ⟶ N[0]` is the transpose `M ⟶ G N` of `k` in
degree zero, followed by the comparison `(G N)[0] ⟶ R (N[0])`.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

namespace HodgeAtoms

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- The transpose of a map out of `F M`, on complexes concentrated in degree zero. -/
private theorem single_unit_transpose {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
    (ord : F ⊣ G) {M : A} {N : B} (k : F.obj M ⟶ N) :
    (ord.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app
        ((single A (ComplexShape.up ℤ) 0).obj M) ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app M ≫
          (single B (ComplexShape.up ℤ) 0).map k) =
    (single A (ComplexShape.up ℤ) 0).map (ord.homEquiv M N k) ≫
      (singleMapHomologicalComplex G (ComplexShape.up ℤ) 0).inv.app N := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, Adjunction.mapHomologicalComplex_unit_app_f,
    Functor.mapHomologicalComplex_map_f, singleMapHomologicalComplex_hom_app_self,
    singleMapHomologicalComplex_inv_app_self, single_map_f_self, Adjunction.homEquiv_unit,
    Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  have h := ord.unit_naturality_assoc (singleObjXSelf (ComplexShape.up ℤ) 0 M).hom
    (G.map k ≫ G.map (singleObjXSelf (ComplexShape.up ℤ) 0 N).inv)
  simp only [← Functor.map_comp, Iso.inv_hom_id_assoc] at h ⊢
  exact h

variable [HasDerivedCategory A] [HasDerivedCategory B]

/-- For a functor `G` with a comparison from `G` on complexes to a functor `R` between derived
categories, the comparison from `G N` in degree zero to the value of `R` at `N` in degree zero. -/
@[blueprint "derived_single_direct_image_comparison"]
def derivedSingleDirectImageComparison (G : B ⥤ A) [G.Additive]
    (R : DerivedCategory B ⥤ DerivedCategory A)
    (β : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ R) (N : B) :
    (DerivedCategory.singleFunctor A 0).obj (G.obj N) ⟶
      R.obj ((DerivedCategory.singleFunctor B 0).obj N) :=
  DerivedCategory.Q.map ((singleMapHomologicalComplex G (ComplexShape.up ℤ) 0).inv.app N) ≫
    β.app ((single B (ComplexShape.up ℤ) 0).obj N)

/-- The comparison in degree zero is invertible when the comparison on complexes is invertible at
the complex concentrated in degree zero. -/
@[blueprint "derived_single_direct_image_comparison_is_iso"]
theorem isIso_derivedSingleDirectImageComparison (G : B ⥤ A) [G.Additive]
    (R : DerivedCategory B ⥤ DerivedCategory A)
    (β : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ R) (N : B)
    (h : IsIso (β.app ((single B (ComplexShape.up ℤ) 0).obj N))) :
    IsIso (derivedSingleDirectImageComparison G R β N) :=
  @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance h

private theorem map_id_comp_comp_id {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) {X : C}
    {Y Z W : D} (a : L.obj X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) :
    (L.map (𝟙 X) ≫ a ≫ b ≫ 𝟙 Z) ≫ c = a ≫ b ≫ c := by
  simp

/-- The comparison of a derived pullback with the pullback in degree zero, followed by a map in
degree zero, written with complexes. -/
private theorem derivedSingleCochainComparison_comp (F : A ⥤ B) [F.Additive]
    (L : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) {M : A} {N : B} (k : F.obj M ⟶ N) :
    derivedSingleCochainComparison F L α 0 M ≫ (DerivedCategory.singleFunctor B 0).map k =
      α.app ((single A (ComplexShape.up ℤ) 0).obj M) ≫
        DerivedCategory.Q.map ((singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app M ≫
          (single B (ComplexShape.up ℤ) 0).map k) := by
  exact (map_id_comp_comp_id L (α.app ((single A (ComplexShape.up ℤ) 0).obj M))
    (DerivedCategory.Q.map ((singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app M))
    (DerivedCategory.Q.map ((single B (ComplexShape.up ℤ) 0).map k))).trans
      (congrArg (α.app ((single A (ComplexShape.up ℤ) 0).obj M) ≫ ·)
        (DerivedCategory.Q.map_comp _ _).symm)

/-- Transposing a map between objects in degree zero across a derived adjunction whose unit is
compatible with the unit of the underived adjunction. -/
@[blueprint "derived_adjunction_transpose_degree_zero"]
theorem homEquiv_derivedSingleCochainComparison {F : A ⥤ B} {G : B ⥤ A} [F.Additive]
    [G.Additive] (ord : F ⊣ G) {L : DerivedCategory A ⥤ DerivedCategory B}
    {R : DerivedCategory B ⥤ DerivedCategory A} (adj : L ⊣ R)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    (β : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ R)
    (hsq : ∀ X : CochainComplex A ℤ,
      adj.unit.app (DerivedCategory.Q.obj X) ≫ R.map (α.app X) =
        DerivedCategory.Q.map ((ord.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app X) ≫
          β.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X))
    {M : A} {N : B} (k : F.obj M ⟶ N) :
    adj.homEquiv _ _ (derivedSingleCochainComparison F L α 0 M ≫
        (DerivedCategory.singleFunctor B 0).map k) =
      (DerivedCategory.singleFunctor A 0).map (ord.homEquiv M N k) ≫
        derivedSingleDirectImageComparison G R β N := by
  let X := (single A (ComplexShape.up ℤ) 0).obj M
  let t := (singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app M ≫
    (single B (ComplexShape.up ℤ) 0).map k
  rw [derivedSingleCochainComparison_comp, Adjunction.homEquiv_unit, Functor.map_comp]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R.map (DerivedCategory.Q.map t))
    (hsq X)).trans ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (DerivedCategory.Q.map
    ((ord.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app X) ≫ ·) (β.naturality t).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ β.app ((single B (ComplexShape.up ℤ) 0).obj N))
    ((DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Q.map (single_unit_transpose ord k)).trans
        (DerivedCategory.Q.map_comp _ _)))).trans ?_
  exact Category.assoc _ _ _

end HodgeAtoms
