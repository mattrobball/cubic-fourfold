module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Double

public import TauCeti.Algebra.Homology.Adjunction
public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.mappingCone
namespace HodgeAtoms.Stack.CotangentLocal

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {F : A ⥤ B} {R : B ⥤ A} [F.Additive] [R.Additive] (adj : F ⊣ R)

include adj in
/-- A cochain map from the image of a complex to a complex concentrated
in degrees at least n descends through the image of the lower truncation. -/
theorem map_πTruncGE_desc {K : CochainComplex A ℤ} {T : CochainComplex B ℤ}
    (n : ℤ) [T.IsStrictlyGE n]
    (f : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ T) :
    ∃ r : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE n) ⟶ T,
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE n) ≫ r = f := by
  let U : CochainComplex A ℤ := (R.mapHomologicalComplex (ComplexShape.up ℤ)).obj T
  have : U.IsStrictlyGE n := by
    rw [isStrictlyGE_iff]
    intro i hi
    exact R.map_isZero (T.isZero_of_isStrictlyGE n i hi)
  have : IsIso (U.πTruncGE n) := inferInstance
  let a := adj.mapHomologicalComplex (ComplexShape.up ℤ)
  let g : K ⟶ U := a.homEquiv _ _ f
  refine ⟨(a.homEquiv _ _).symm (CochainComplex.truncGEMap g n ≫ inv (U.πTruncGE n)), ?_⟩
  apply (a.homEquiv _ _).injective
  rw [a.homEquiv_naturality_left, Equiv.apply_symm_apply, ← Category.assoc,
    CochainComplex.πTruncGE_naturality, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

include adj in
/-- A square from the termwise image of a cochain map gives a map of
truncated cones compatible with both inclusions. -/
theorem conormalCone_pullback {X Y : CochainComplex A ℤ} {X' Y' : CochainComplex B ℤ}
    (φ : X ⟶ Y) (ψ : X' ⟶ Y') :
    let P := F.mapHomologicalComplex (ComplexShape.up ℤ)
    ∀ (x : P.obj X ⟶ X') (y : P.obj Y ⟶ Y'),
    P.map φ ≫ y = x ≫ ψ →
    let π := (mappingCone φ).πTruncGE (-1)
    let π' := (mappingCone ψ).πTruncGE (-1)
    ∃ r : P.obj ((mappingCone φ).truncGE (-1)) ⟶ (mappingCone ψ).truncGE (-1),
      P.map (inr φ ≫ π) ≫ r = y ≫ inr ψ ≫ π' ∧
      F.map ((inl φ).v 0 (-1) rfl ≫ π.f (-1)) ≫ r.f (-1) =
        x.f 0 ≫ (inl ψ).v 0 (-1) rfl ≫ π'.f (-1) := by
  intro P x y sq π π'
  let b := mappingCone.map (P.map φ) ψ x y sq
  let i := mapHomologicalComplexIso φ F
  obtain ⟨r, hr⟩ := map_πTruncGE_desc adj (-1) (i.hom ≫ b ≫ π')
  refine ⟨r, ?_, ?_⟩
  · have h : inr (P.map φ) ≫ b = y ≫ inr ψ := by
      ext n
      simp [b]
    rw [P.map_comp, Category.assoc, hr, ← Category.assoc, map_inr, ← Category.assoc, h, Category.assoc]
  · have hi : F.map ((inl φ).v 0 (-1) rfl) ≫ i.hom.f (-1) =
        (inl (P.map φ)).v 0 (-1) rfl := by
      dsimp [i, mapHomologicalComplexIso]
      rw [mapHomologicalComplexXIso_eq φ F (-1) 0 rfl]
      simp only [mapHomologicalComplexXIso'_hom, Preadditive.comp_add,
        ← Category.assoc, ← F.map_comp, inl_v_fst_v, inl_v_snd_v, F.map_zero,
        F.map_id, Category.id_comp, zero_comp, add_zero]
      rfl
    have hf : F.map (π.f (-1)) ≫ r.f (-1) = i.hom.f (-1) ≫ b.f (-1) ≫ π'.f (-1) :=
      HomologicalComplex.congr_hom hr (-1)
    rw [F.map_comp, Category.assoc, hf, ← Category.assoc, hi, ← Category.assoc]
    simp [b]

end HodgeAtoms.Stack.CotangentLocal
