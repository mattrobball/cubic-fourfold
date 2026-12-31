module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_two_term_restriction_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_two_term_restriction_iso.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.functor_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.double_cokernel

/-!
# The class of the target of an arrow after an exact functor

A map in the derived category from the two-term complex of an arrow, which is represented by a map of
complexes after a second map, is computed on homology in degree one by this map of complexes, also
after an exact functor.
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive]

/-- The inclusion of the target of an arrow in its two-term complex is the inverse of the
identification of the term in degree one with the target. -/
theorem doubleInclusion_eq (d : Arrow A) :
    doubleInclusion d = (HomologicalComplex.doubleXIso₁ d.hom
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)).inv :=
  (Iso.hom_comp_eq_id _).mp (doubleXIso₁_hom_doubleInclusion d)

/-- The comparison of the two-term complex of the image of an arrow with the image of its two-term
complex takes the inclusion of the target to the image of the inclusion of the target. -/
theorem doubleInclusion_mapComplex (a : Arrow A) :
    doubleInclusion (F.mapArrow.obj a) ≫
        ((cochainDoubleFunctor_mapComplex F 0).choose.hom.app a).f 1 =
      F.map (doubleInclusion a) := by
  have h := ((cochainDoubleFunctor_mapComplex F 0).choose_spec a).2
  refine (congrArg (doubleInclusion (F.mapArrow.obj a) ≫ ·) h).trans ?_
  rw [doubleInclusion_eq, doubleInclusion_eq]
  exact Iso.inv_hom_id_assoc _ _

/-- Let the complex `K` be isomorphic to the two-term complex of an arrow `b`, by an isomorphism whose
inverse is `n` on the target of `b`. Then the two-term complex of the image of `b` under `F` is
isomorphic to the image of `K`, by an isomorphism which is the image of `n` on the target. -/
theorem exists_twoTermIso_map {K : CochainComplex A ℤ} {b : Arrow A}
    (e : K ≅ (cochainDoubleFunctor A 0).obj b) {n : b.right ⟶ K.X 1}
    (hn : doubleInclusion b ≫ e.inv.f 1 = n) :
    ∃ ε : (cochainDoubleFunctor B 0).obj (F.mapArrow.obj b) ≅
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K,
      doubleInclusion (F.mapArrow.obj b) ≫ ε.hom.f 1 = F.map n := by
  subst hn
  refine ⟨(cochainDoubleFunctor_mapComplex F 0).choose.app b ≪≫
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso e.symm, ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map (e.inv.f 1))
    (doubleInclusion_mapComplex F b)).trans (F.map_comp _ _).symm)

variable [HasDerivedCategory A] [HasDerivedCategory B] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- Let `r` be a map from the two-term complex of an arrow `a` to `Z` in the derived category, and let
`r` followed by `φ` be a map of complexes `ε` to `K` followed by `ρ`. The class of the target of the
image of `a` under an exact functor `F`, followed by the images of `r` and `φ`, is given by the map in
degree one of `ε` and by the image of `ρ`. -/
theorem derivedTwoTermRestriction_class (a : Arrow A) {Z Z' : DerivedCategory A}
    (r : DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj a) ⟶ Z) (φ : Z ⟶ Z')
    {K : CochainComplex A ℤ} (ε : (cochainDoubleFunctor A 0).obj a ⟶ K)
    (ρ : DerivedCategory.Q.obj K ⟶ Z') (h : r ≫ φ = DerivedCategory.Q.map ε ≫ ρ)
    {T : A} (x : T ⟶ K.X 1) (hx : x ≫ K.d 1 2 = 0) (β : a.right ⟶ T)
    (hβ : β ≫ x = doubleInclusion a ≫ ε.f 1) :
    derivedCycleClass ((cochainDoubleFunctor B 0).obj (F.mapArrow.obj a))
          (doubleInclusion (F.mapArrow.obj a)) (doubleInclusion_d (F.mapArrow.obj a)) ≫
        (DerivedCategory.homologyFunctor B 1).map
          (((derivedTwoTermRestrictionIso F 0 (Iso.refl (F.mapArrow.obj a))).hom ≫
            F.mapDerivedCategory.map r) ≫ F.mapDerivedCategory.map φ) =
      F.map β ≫ derivedCycleClass ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (F.map x)
          (map_cycle_d F K x hx) ≫
        (DerivedCategory.homologyFunctor B 1).map
          (F.mapDerivedCategoryFactors.inv.app K ≫ F.mapDerivedCategory.map ρ) := by
  let c := (cochainDoubleFunctor_mapComplex F 0).choose.hom.app a
  let ε' := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map ε
  have h₁ : (derivedTwoTermRestrictionIso F 0 (Iso.refl (F.mapArrow.obj a))).hom =
      DerivedCategory.Q.map c ≫ F.mapDerivedCategoryFactors.inv.app _ := by
    rw [derivedTwoTermRestrictionIso_hom]
    refine congrArg (fun t => DerivedCategory.Q.map t ≫ F.mapDerivedCategoryFactors.inv.app _) ?_
    exact (congrArg (· ≫ c) ((cochainDoubleFunctor B 0).map_id _)).trans (Category.id_comp _)
  have h₂ : F.mapDerivedCategoryFactors.inv.app ((cochainDoubleFunctor A 0).obj a) ≫
      F.mapDerivedCategory.map (DerivedCategory.Q.map ε) =
        DerivedCategory.Q.map ε' ≫ F.mapDerivedCategoryFactors.inv.app K :=
    (F.mapDerivedCategoryFactors.inv.naturality ε).symm
  have h₃ : ((derivedTwoTermRestrictionIso F 0 (Iso.refl (F.mapArrow.obj a))).hom ≫
      F.mapDerivedCategory.map r) ≫ F.mapDerivedCategory.map φ =
        DerivedCategory.Q.map (c ≫ ε') ≫
          F.mapDerivedCategoryFactors.inv.app K ≫ F.mapDerivedCategory.map ρ := by
    rw [Category.assoc, ← F.mapDerivedCategory.map_comp, h, F.mapDerivedCategory.map_comp, h₁,
      Category.assoc, reassoc_of% h₂, DerivedCategory.Q.map_comp, Category.assoc]
  have hy : doubleInclusion (F.mapArrow.obj a) ≫ (c ≫ ε').f 1 = F.map β ≫ F.map x := by
    rw [HomologicalComplex.comp_f, ← Category.assoc, doubleInclusion_mapComplex, ← F.map_comp, hβ,
      F.map_comp]
    rfl
  have hz : (F.map β ≫ F.map x) ≫ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 1 2 = 0 := by
    rw [Category.assoc, map_cycle_d F K x hx, comp_zero]
  rw [h₃, Functor.map_comp, reassoc_of% (derivedCycleClass_map (c ≫ ε')
    (doubleInclusion (F.mapArrow.obj a)) (doubleInclusion_d (F.mapArrow.obj a)) hz hy),
    ← comp_derivedCycleClass, Category.assoc]

end HodgeAtoms.Stack
