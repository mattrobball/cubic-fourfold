module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isTwoTermConormalTriangleWith
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w






/-- Compare the specified cotangent transitivity maps to the two-term conormal
triangle. The ambient and immersion maps and the chart comparison are inputs. -/
def isConormalTransitivityComparison {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {M G : E} (d : M ⟶ G)
    {LU LPpull LUtoSource LUP : DerivedCategory.{w} E}
    (etaleIso : LU ≅ LUtoSource) (ambientMap : LPpull ⟶ LUtoSource)
    (immersionMap : LUtoSource ⟶ LUP)
    (smoothIso : LPpull ≅ (DerivedCategory.singleFunctor E 0).obj G)
    (conormalTruncIso : (DerivedCategory.TStructure.t.truncGE (-1)).obj LUP ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧)
    (conormalMap : LU ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d))) :
    Prop :=
  let tEt := DerivedCategory.TStructure.t (C := E)
  let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d))
  let Gzero := (DerivedCategory.singleFunctor E 0).obj G
  let Mshift := ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧
  let boundary : LUP ⟶ LPpull⟦(1 : ℤ)⟧ :=
    (tEt.truncGEπ (-1)).app LUP ≫ conormalTruncIso.hom ≫
      ((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧' ≫ smoothIso.inv⟦(1 : ℤ)⟧'
  ∃ conormalTri : Triangle (DerivedCategory.{w} E),
    Triangle.mk ambientMap immersionMap boundary ∈ distTriang (DerivedCategory.{w} E) ∧
    ∃ (hc₁ : conormalTri.obj₁ = Gzero) (hc₂ : conormalTri.obj₂ = conormal)
      (hc₃ : conormalTri.obj₃ = Mshift),
      isTwoTermConormalTriangleWith d conormalTri (eqToIso hc₁) (eqToIso hc₂) (eqToIso hc₃) ∧
      ambientMap ≫ etaleIso.inv ≫ conormalMap ≫ eqToHom hc₂.symm =
        smoothIso.hom ≫ eqToHom hc₁.symm ≫ conormalTri.mor₁ ∧
      immersionMap ≫ (tEt.truncGEπ (-1)).app LUP ≫ conormalTruncIso.hom ≫ eqToHom hc₃.symm =
        etaleIso.inv ≫ conormalMap ≫ eqToHom hc₂.symm ≫ conormalTri.mor₂

/-- The conormal transitivity comparison only sees the composite of the inverse
étale isomorphism with the chart map, hence it is unchanged when both are
precomposed with an isomorphism of the source derived object. -/
theorem isConormalTransitivityComparison_of_iso {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {M G : E} (d : M ⟶ G)
    {LU LU' LPpull LUtoSource LUP : DerivedCategory.{w} E}
    (τ : LU' ≅ LU) (etaleIso : LU ≅ LUtoSource) (ambientMap : LPpull ⟶ LUtoSource)
    (immersionMap : LUtoSource ⟶ LUP)
    (smoothIso : LPpull ≅ (DerivedCategory.singleFunctor E 0).obj G)
    (conormalTruncIso : (DerivedCategory.TStructure.t.truncGE (-1)).obj LUP ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧)
    (conormalMap : LU ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d)))
    (h : isConormalTransitivityComparison d etaleIso ambientMap immersionMap
      smoothIso conormalTruncIso conormalMap) :
    isConormalTransitivityComparison d (τ ≪≫ etaleIso) ambientMap immersionMap
      smoothIso conormalTruncIso (τ.hom ≫ conormalMap) := by
  obtain ⟨conormalTri, hdist, hc₁, hc₂, hc₃, htri, h₁, h₂⟩ := h
  refine ⟨conormalTri, hdist, hc₁, hc₂, hc₃, htri, ?_, ?_⟩
  · simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id]
    exact h₁
  · simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id]
    exact h₂

end HodgeAtoms.Stack
