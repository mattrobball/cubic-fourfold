module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import Mathlib.Algebra.Homology.Additive

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex

namespace HodgeAtoms

/-- Applying a zero-preserving functor degreewise to a two-term complex agrees
with first applying the functor to the differential: the canonical
isomorphism, exposed as data. -/
@[no_expose]
def cochainDoubleFunctorMapComplexIso
    {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms] (n : ℤ) :
    F.mapArrow ⋙ cochainDoubleFunctor D n ≅
      cochainDoubleFunctor C n ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) := by
  classical
  let h : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
  let hn : n ≠ n + 1 := by omega
  let comp : ∀ a : Arrow C,
      (F.mapArrow ⋙ cochainDoubleFunctor D n).obj a ≅
        (cochainDoubleFunctor C n ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)).obj a :=
    fun (a : Arrow C) => HomologicalComplex.Hom.isoOfComponents
      (fun i => by
        by_cases hi : i = n
        · subst i
          change (double (F.map a.hom) h).X n ≅ F.obj ((double a.hom h).X n)
          exact doubleXIso₀ (F.map a.hom) h ≪≫
            (F.mapIso (doubleXIso₀ a.hom h)).symm
        · by_cases hi' : i = n + 1
          · subst i
            change (double (F.map a.hom) h).X (n + 1) ≅
              F.obj ((double a.hom h).X (n + 1))
            exact doubleXIso₁ (F.map a.hom) h hn ≪≫
              (F.mapIso (doubleXIso₁ a.hom h hn)).symm
          · change (double (F.map a.hom) h).X i ≅ F.obj ((double a.hom h).X i)
            simpa [HomologicalComplex.double, hi, hi'] using F.mapZeroObject.symm)
      (by
        intro i j hij
        by_cases hi : i = n
        · subst i
          by_cases hj : j = n + 1
          · subst j
            simp [cochainDoubleFunctor, Functor.mapHomologicalComplex,
              HomologicalComplex.double_d, Functor.mapIso]
          · simp [cochainDoubleFunctor, Functor.mapHomologicalComplex,
              HomologicalComplex.double_d_eq_zero₁, hj]
        · simp [cochainDoubleFunctor, Functor.mapHomologicalComplex,
            HomologicalComplex.double_d_eq_zero₀, hi])
  let e : F.mapArrow ⋙ cochainDoubleFunctor D n ≅
      cochainDoubleFunctor C n ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) :=
    NatIso.ofComponents comp
    (by
      intro a b s
      apply HomologicalComplex.from_double_hom_ext (hi₀₁ := h)
      · simp [comp, HomologicalComplex.Hom.isoOfComponents_hom_f,
          cochainDoubleFunctor, Functor.mapHomologicalComplex, Functor.mapIso]
      · simp [comp, HomologicalComplex.Hom.isoOfComponents_hom_f,
          cochainDoubleFunctor, Functor.mapHomologicalComplex, Functor.mapIso])
  exact e

/-- The components of `cochainDoubleFunctorMapComplexIso` in the two degrees
are the canonical double-complex identifications. -/
theorem cochainDoubleFunctorMapComplexIso_spec
    {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms] (n : ℤ) :
    let h : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    let hn : n ≠ n + 1 := by omega
    ∀ a : Arrow C,
      ((cochainDoubleFunctorMapComplexIso F n).hom.app a).f n =
        (doubleXIso₀ (F.map a.hom) h).hom ≫ F.map (doubleXIso₀ a.hom h).inv ∧
      ((cochainDoubleFunctorMapComplexIso F n).hom.app a).f (n + 1) =
        (doubleXIso₁ (F.map a.hom) h hn).hom ≫ F.map (doubleXIso₁ a.hom h hn).inv := by
  classical
  intro _ _ a
  constructor
  · simp [cochainDoubleFunctorMapComplexIso, NatIso.ofComponents_hom_app,
      HomologicalComplex.Hom.isoOfComponents_hom_f, Functor.mapIso] <;> rfl
  · simp [cochainDoubleFunctorMapComplexIso, NatIso.ofComponents_hom_app,
      HomologicalComplex.Hom.isoOfComponents_hom_f, Functor.mapIso] <;> rfl

/-- Applying a zero-preserving functor degreewise to a two-term complex agrees
with first applying the functor to the differential. -/
@[blueprint "cochain_double_functor_map_complex"]
theorem cochainDoubleFunctor_mapComplex
    {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms] (n : ℤ) :
    let h : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    let hn : n ≠ n + 1 := by omega
    ∃ e : F.mapArrow ⋙ cochainDoubleFunctor D n ≅
        cochainDoubleFunctor C n ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ),
      ∀ a : Arrow C,
        (e.hom.app a).f n =
          (doubleXIso₀ (F.map a.hom) h).hom ≫ F.map (doubleXIso₀ a.hom h).inv ∧
        (e.hom.app a).f (n + 1) =
          (doubleXIso₁ (F.map a.hom) h hn).hom ≫ F.map (doubleXIso₁ a.hom h hn).inv :=
  ⟨cochainDoubleFunctorMapComplexIso F n, cochainDoubleFunctorMapComplexIso_spec F n⟩

/-- The left term of a cochain double complex is the left term of the arrow. -/
theorem cochainDoubleFunctor_obj_X_left {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] (n : ℤ) (f : Arrow C) :
    ((cochainDoubleFunctor C n).obj f).X n = f.left := by
  simp [cochainDoubleFunctor, HomologicalComplex.double]

/-- The right term of a cochain double complex is the right term of the arrow. -/
theorem cochainDoubleFunctor_obj_X_right {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] (n : ℤ) (f : Arrow C) :
    ((cochainDoubleFunctor C n).obj f).X (n + 1) = f.right := by
  simp [cochainDoubleFunctor, HomologicalComplex.double]

/-- The differential of a cochain double complex at the two degrees is the
arrow map, transported along the identifications of the two terms. -/
theorem cochainDoubleFunctor_obj_d {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] (n : ℤ) (f : Arrow C) :
    ((cochainDoubleFunctor C n).obj f).d n (n + 1) =
      eqToHom (cochainDoubleFunctor_obj_X_left n f) ≫ f.hom ≫
        eqToHom (cochainDoubleFunctor_obj_X_right n f).symm := by
  let hrel : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
  have h := HomologicalComplex.double_d f.hom hrel (show n ≠ n + 1 by omega)
  rw [show ((cochainDoubleFunctor C n).obj f).d n (n + 1) =
      (doubleXIso₀ f.hom hrel).hom ≫ f.hom ≫
        (doubleXIso₁ f.hom hrel (show n ≠ n + 1 by omega)).inv from h]
  simp only [HomologicalComplex.doubleXIso₀, HomologicalComplex.doubleXIso₁]
  rfl

end HodgeAtoms
