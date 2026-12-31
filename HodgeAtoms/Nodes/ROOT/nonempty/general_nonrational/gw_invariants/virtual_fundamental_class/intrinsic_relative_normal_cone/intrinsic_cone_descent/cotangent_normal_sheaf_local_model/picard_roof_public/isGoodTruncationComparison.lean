module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Order.SuccPred.Int
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGEResolutionTower
import StacksFrontier.Algebra.Homology.Embedding.TruncLEDegreewise
import StacksFrontier.Algebra.Homology.HomologyOfADegreewiseEpi

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w









/-- A two-term arrow identified with the good truncation of a representative
gives the canonical t-structure truncation comparison via the truncation maps. -/
def isGoodTruncationComparison {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory.{w} A] (K : CochainComplex A ℤ)
    (X : DerivedCategory.{w} A) (rep : DerivedCategory.Q.obj K ≅ X)
    (d : Arrow A) (e : d ≅ (goodTruncationArrow A).obj K)
    (iso : DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj d) ≅
      (DerivedCategory.TStructure.t.truncGE 0 ⋙ DerivedCategory.TStructure.t.truncLE 1).obj X) :
    Prop :=
  let t := DerivedCategory.TStructure.t (C := A)
  let d01 : (ComplexShape.up ℤ).Rel 0 1 := rfl
  ∃ (lower : DerivedCategory.Q.obj (K.truncGE 0) ≅ (t.truncGE 0).obj X)
    (inclusion : (cochainDoubleFunctor A 0).obj d ⟶ K.truncGE 0),
    DerivedCategory.Q.map (K.πTruncGE 0) ≫ lower.hom =
      rep.hom ≫ (t.truncGEπ 0).app X ∧
    cokernel.π (K.d (-1) 0) ≫ e.inv.left ≫
        (HomologicalComplex.doubleXIso₀ d.hom d01).inv ≫ inclusion.f 0 = (K.πTruncGE 0).f 0 ∧
    (HomologicalComplex.doubleXIso₁ d.hom d01 (by decide)).inv ≫ inclusion.f 1 =
      e.hom.right ≫ kernel.ι (K.d 1 2) ≫ (K.πTruncGE 0).f 1 ∧
    iso.hom ≫ (t.truncLEι 1).app ((t.truncGE 0).obj X) =
      DerivedCategory.Q.map inclusion ≫ lower.hom

/-- For every complex `K`, derived object `X` represented by `K`, arrow `d` and
identification `e` of `d` with the good truncation of `K`, there is a
comparison isomorphism satisfying `isGoodTruncationComparison`: the two-term
complex of `d` computes the `[0,1]`-truncation of `X`. -/
theorem exists_isGoodTruncationComparison {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory.{w} A] (K : CochainComplex A ℤ)
    (X : DerivedCategory.{w} A) (rep : DerivedCategory.Q.obj K ≅ X)
    (d : Arrow A) (e : d ≅ (goodTruncationArrow A).obj K) :
    ∃ iso : DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj d) ≅
        (DerivedCategory.TStructure.t.truncGE 0 ⋙
          DerivedCategory.TStructure.t.truncLE 1).obj X,
      isGoodTruncationComparison K X rep d e iso := by
  obtain ⟨eGE, heGE⟩ := Stacks.KInjectiveTower.exists_iso_truncGE_Q_obj K 0
  have hleft : e.inv.left ≫ e.hom.left =
      𝟙 (((goodTruncationArrow A).obj K).left) := by
    have h := congrArg Arrow.Hom.left e.inv_hom_id
    simpa using h
  have hright : e.inv.right ≫ e.hom.right =
      𝟙 (((goodTruncationArrow A).obj K).right) := by
    have h := congrArg Arrow.Hom.right e.inv_hom_id
    simpa using h
  have hleft' : e.hom.left ≫ e.inv.left = 𝟙 d.left := by
    have h := congrArg Arrow.Hom.left e.hom_inv_id
    simpa using h
  haveI : IsIso e.inv.left := ⟨e.hom.left, hleft, hleft'⟩
  have hgt : ((goodTruncationArrow A).obj K).hom =
      cokernel.desc (K.d (-1) 0) (kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2))
        (by
          apply (cancel_mono (kernel.ι (K.d 1 2))).1
          simp) := rfl
  set lower : DerivedCategory.Q.obj (K.truncGE 0) ≅
      (DerivedCategory.TStructure.t.truncGE 0).obj X :=
    eGE.symm ≪≫ (DerivedCategory.TStructure.t.truncGE 0).mapIso rep with hlower
  have cl1 : DerivedCategory.Q.map (K.πTruncGE 0) ≫ lower.hom =
      rep.hom ≫ (DerivedCategory.TStructure.t.truncGEπ 0).app X := by
    have h1 : DerivedCategory.Q.map (K.πTruncGE 0) ≫ eGE.inv =
        (DerivedCategory.TStructure.t.truncGEπ 0).app (DerivedCategory.Q.obj K) := by
      rw [← heGE, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    calc DerivedCategory.Q.map (K.πTruncGE 0) ≫ lower.hom
        = (DerivedCategory.TStructure.t.truncGEπ 0).app (DerivedCategory.Q.obj K) ≫
            (DerivedCategory.TStructure.t.truncGE 0).map rep.hom := by
          rw [hlower]
          simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ← Category.assoc, h1]
      _ = rep.hom ≫ (DerivedCategory.TStructure.t.truncGEπ 0).app X :=
          ((DerivedCategory.TStructure.t.truncGEπ 0).naturality rep.hom).symm
  have hzT : IsZero ((K.truncGE 0).X (-1)) :=
    (K.truncGE 0).isZero_X_of_isStrictlySupported (ComplexShape.embeddingUpIntGE 0) (-1)
      (fun n => by rw [ComplexShape.embeddingUpIntGE_f]; omega)
  set φ₀ : d.left ⟶ (K.truncGE 0).X 0 :=
    e.hom.left ≫ cokernel.desc (K.d (-1) 0) ((K.πTruncGE 0).f 0) (by
      rw [← (K.πTruncGE 0).comm (-1) 0, hzT.eq_of_src ((K.truncGE 0).d (-1) 0) 0,
        comp_zero]) with hφ₀
  set φ₁ : d.right ⟶ (K.truncGE 0).X 1 :=
    e.hom.right ≫ kernel.ι (K.d 1 2) ≫ (K.πTruncGE 0).f 1 with hφ₁
  have hπ0 : cokernel.π (K.d (-1) 0) ≫ e.inv.left ≫ φ₀ = (K.πTruncGE 0).f 0 := by
    rw [hφ₀]
    erw [← Category.assoc e.inv.left e.hom.left, hleft, Category.id_comp,
      cokernel.π_desc]
  have hcomm : φ₀ ≫ (K.truncGE 0).d 0 1 = d.hom ≫ φ₁ := by
    have hEpiπ : Epi (cokernel.π (K.d (-1) 0)) := inferInstance
    have hEpiLR : Epi e.inv.left := IsIso.epi_of_iso _
    haveI hEpi : Epi (cokernel.π (K.d (-1) 0) ≫ e.inv.left) :=
      epi_comp' (f := cokernel.π (K.d (-1) 0)) (g := e.inv.left) hEpiπ hEpiLR
    apply (cancel_epi (cokernel.π (K.d (-1) 0) ≫ e.inv.left)).1
    have hπ1 : cokernel.π (K.d (-1) 0) ≫ e.inv.left ≫ d.hom ≫ φ₁ =
        K.d 0 1 ≫ (K.πTruncGE 0).f 1 := by
      rw [hφ₁]
      calc cokernel.π (K.d (-1) 0) ≫ e.inv.left ≫ d.hom ≫
              (e.hom.right ≫ kernel.ι (K.d 1 2) ≫ (K.πTruncGE 0).f 1)
          = cokernel.π (K.d (-1) 0) ≫ ((goodTruncationArrow A).obj K).hom ≫
              kernel.ι (K.d 1 2) ≫ (K.πTruncGE 0).f 1 := by
            erw [← Category.assoc (Arrow.Hom.left e.inv) d.hom _, e.inv.w,
              Category.assoc ((goodTruncationArrow A).obj K).hom e.inv.right,
              ← Category.assoc e.inv.right e.hom.right (kernel.ι (K.d 1 2) ≫ (K.πTruncGE 0).f 1),
              hright, Category.id_comp]
            rfl
        _ = K.d 0 1 ≫ (K.πTruncGE 0).f 1 := by
            rw [hgt]
            erw [← Category.assoc (cokernel.π (K.d (-1) 0)) _ _, cokernel.π_desc,
              ← Category.assoc _ (kernel.ι (K.d 1 2)) ((K.πTruncGE 0).f 1), kernel.lift_ι]
    calc (cokernel.π (K.d (-1) 0) ≫ e.inv.left) ≫ (φ₀ ≫ (K.truncGE 0).d 0 1)
        = K.d 0 1 ≫ (K.πTruncGE 0).f 1 := by
          rw [← Category.assoc (cokernel.π (K.d (-1) 0) ≫ e.inv.left) φ₀ _,
            Category.assoc (cokernel.π (K.d (-1) 0)) e.inv.left φ₀, hπ0]
          exact (K.πTruncGE 0).comm 0 1
      _ = (cokernel.π (K.d (-1) 0) ≫ e.inv.left) ≫ (d.hom ≫ φ₁) := by
        erw [Category.assoc (cokernel.π (K.d (-1) 0)) e.inv.left (d.hom ≫ φ₁)]
        exact hπ1.symm
  have hφ : ∀ (k : ℤ), (ComplexShape.up ℤ).Rel 1 k →
      φ₁ ≫ (K.truncGE 0).d 1 k = 0 := by
    intro k hk
    have hk2 : k = 2 := by
      have h : (1 : ℤ) + 1 = k := hk
      omega
    subst hk2
    rw [hφ₁]
    erw [Category.assoc e.hom.right (kernel.ι (K.d 1 2) ≫ (K.πTruncGE 0).f 1) ((K.truncGE 0).d 1 2),
      Category.assoc (kernel.ι (K.d 1 2)) ((K.πTruncGE 0).f 1) ((K.truncGE 0).d 1 2),
      (K.πTruncGE 0).comm 1 2,
      ← Category.assoc (kernel.ι (K.d 1 2)) (K.d 1 2) ((K.πTruncGE 0).f 2),
      kernel.condition, zero_comp, comp_zero]
  have h01 : (0 : ℤ) ≠ 1 := by norm_num
  set inclusion : (cochainDoubleFunctor A 0).obj d ⟶ K.truncGE 0 :=
    HomologicalComplex.mkHomFromDouble (f := d.hom) (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
      h01 φ₀ φ₁ hcomm hφ with hinclusion
  have cl2 : cokernel.π (K.d (-1) 0) ≫ e.inv.left ≫
        (HomologicalComplex.doubleXIso₀ d.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)).inv ≫
        inclusion.f 0 = (K.πTruncGE 0).f 0 := by
    rw [hinclusion]
    erw [HomologicalComplex.mkHomFromDouble_f₀, Iso.inv_hom_id_assoc]
    exact hπ0
  have cl3 : (HomologicalComplex.doubleXIso₁ d.hom
        (show (ComplexShape.up ℤ).Rel 0 1 from rfl) h01).inv ≫
        inclusion.f 1 =
      e.hom.right ≫ kernel.ι (K.d 1 2) ≫ (K.πTruncGE 0).f 1 := by
    rw [hinclusion]
    erw [HomologicalComplex.mkHomFromDouble_f₁, Iso.inv_hom_id_assoc]
  have hLEdouble : ((cochainDoubleFunctor A 0).obj d).IsLE 1 := by
    rw [CochainComplex.isLE_iff]
    intro i hi
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ShortComplex.isZero_homology_of_isZero_X₂
      (((cochainDoubleFunctor A 0).obj d).sc i)
      (HomologicalComplex.isZero_double_X d.hom
        (show (ComplexShape.up ℤ).Rel 0 (0 + 1) from rfl) i (by omega) (by omega))
  have hGEdouble : ((cochainDoubleFunctor A 0).obj d).IsGE 0 := by
    rw [CochainComplex.isGE_iff]
    intro i hi
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ShortComplex.isZero_homology_of_isZero_X₂
      (((cochainDoubleFunctor A 0).obj d).sc i)
      (HomologicalComplex.isZero_double_X d.hom
        (show (ComplexShape.up ℤ).Rel 0 (0 + 1) from rfl) i (by omega) (by omega))
  haveI : (DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj d)).IsLE 1 :=
    (DerivedCategory.isLE_Q_obj_iff _ 1).2 hLEdouble
  haveI : (DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj d)).IsGE 0 :=
    (DerivedCategory.isGE_Q_obj_iff _ 0).2 hGEdouble
  set φmap := DerivedCategory.Q.map inclusion ≫ lower.hom with hφmap
  set iso'hom := (asIso ((DerivedCategory.TStructure.t.truncLEι 1).app
      (DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj d)))).inv ≫
    (DerivedCategory.TStructure.t.truncLE 1).map φmap with hiso'hom
  have hiso'eq : iso'hom ≫ (DerivedCategory.TStructure.t.truncLEι 1).app
        ((DerivedCategory.TStructure.t.truncGE 0).obj X) = φmap := by
    rw [hiso'hom, Category.assoc,
      (DerivedCategory.TStructure.t.truncLEι 1).naturality φmap]
    simp
  have hright' : e.hom.right ≫ e.inv.right = 𝟙 d.right := by
    have h := congrArg Arrow.Hom.right e.hom_inv_id
    simpa using h
  haveI : IsIso e.hom.right := ⟨e.inv.right, hright', hright⟩
  haveI : IsIso e.hom.left := ⟨e.inv.left, hleft', hleft⟩
  have hi0 : (ComplexShape.up ℤ).prev 0 = -1 := by simp
  have hk0 : (ComplexShape.up ℤ).next 0 = 1 := by simp
  have hi1 : (ComplexShape.up ℤ).prev 1 = 0 := by simp
  have hk1 : (ComplexShape.up ℤ).next 1 = 2 := by simp
  have hpi0 : (K.πTruncGE 0).f 0 = K.pOpcycles 0 ≫ (K.truncGEXIsoOpcycles 0).inv := by
    change ((ComplexShape.embeddingUpIntGE 0).liftExtend
      (K.restrictionToTruncGE' (ComplexShape.embeddingUpIntGE 0))
      (K.restrictionToTruncGE'_hasLift (ComplexShape.embeddingUpIntGE 0))).f 0 = _
    have h0 : (ComplexShape.embeddingUpIntGE 0).f 0 = 0 := by simp
    rw [(ComplexShape.embeddingUpIntGE 0).liftExtend_f _ _ h0,
      K.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv (ComplexShape.embeddingUpIntGE 0) h0
        (by rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff])]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  have hpi1 : (K.πTruncGE 0).f 1 = (K.truncGEXIso 0 1).inv := by
    change ((ComplexShape.embeddingUpIntGE 0).liftExtend
      (K.restrictionToTruncGE' (ComplexShape.embeddingUpIntGE 0))
      (K.restrictionToTruncGE'_hasLift (ComplexShape.embeddingUpIntGE 0))).f 1 = _
    have h1 : (ComplexShape.embeddingUpIntGE 0).f 1 = 1 := by simp
    rw [(ComplexShape.embeddingUpIntGE 0).liftExtend_f _ _ h1,
      K.restrictionToTruncGE'_f_eq_iso_hom_iso_inv (ComplexShape.embeddingUpIntGE 0) h1
        (by rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]; omega)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  have hT12 : (K.truncGE 0).d 1 2 = (K.truncGEXIso 0 1).hom ≫ K.d 1 2 ≫
      (K.truncGEXIso 0 2).inv := by
    have h12 : (ComplexShape.up ℕ).Rel 1 2 := by decide
    have hnotB : ¬ (ComplexShape.embeddingUpIntGE 0).BoundaryGE 1 := by
      rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]; omega
    have he : (K.truncGE 0).d 1 2 =
        ((K.truncGE' (ComplexShape.embeddingUpIntGE 0)).extend
          (ComplexShape.embeddingUpIntGE 0)).d 1 2 := rfl
    rw [he, HomologicalComplex.extend_d_eq _ (ComplexShape.embeddingUpIntGE 0)
      (i := 1) (j := 2) (i' := 1) (j' := 2) (by simp) (by simp)]
    rw [HomologicalComplex.truncGE'_d_eq K (ComplexShape.embeddingUpIntGE 0) h12
      (i' := 1) (j' := 2) (by simp) (by simp) hnotB]
    rw [show (K.truncGEXIso 0 1).hom =
        ((K.truncGE' (ComplexShape.embeddingUpIntGE 0)).extendXIso
            (ComplexShape.embeddingUpIntGE 0) (by simp : (ComplexShape.embeddingUpIntGE 0).f 1 = 1)).hom ≫
          (K.truncGE'XIso (ComplexShape.embeddingUpIntGE 0)
            (by simp : (ComplexShape.embeddingUpIntGE 0).f 1 = 1) hnotB).hom from rfl,
      show (K.truncGEXIso 0 2).inv =
        (K.truncGE'XIso (ComplexShape.embeddingUpIntGE 0)
            (by simp : (ComplexShape.embeddingUpIntGE 0).f 2 = 2)
            (by rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]; omega)).inv ≫
          ((K.truncGE' (ComplexShape.embeddingUpIntGE 0)).extendXIso
            (ComplexShape.embeddingUpIntGE 0) (by simp : (ComplexShape.embeddingUpIntGE 0).f 2 = 2)).inv
          from rfl]
    simp only [Category.assoc]
  haveI hdops : IsIso (cokernel.desc (K.d (-1) 0) (K.pOpcycles 0) (K.d_pOpcycles (-1) 0)) := by
    have hP := cokernelIsCokernel (K.d (-1) 0)
    have hQ := K.opcyclesIsCokernel (-1) 0 hi0
    set e' := IsColimit.coconePointUniqueUpToIso hP hQ with he'
    have hcomp : cokernel.π (K.d (-1) 0) ≫ e'.hom = K.pOpcycles 0 := by
      have h := IsColimit.comp_coconePointUniqueUpToIso_hom hP hQ WalkingParallelPair.one
      simpa using h
    have hdesc : e'.hom = cokernel.desc (K.d (-1) 0) (K.pOpcycles 0) (K.d_pOpcycles (-1) 0) := by
      apply (cancel_epi (cokernel.π (K.d (-1) 0))).1
      rw [hcomp, cokernel.π_desc]
    rw [← hdesc]
    infer_instance
  haveI hdesc0 : IsIso (cokernel.desc (K.d (-1) 0) ((K.πTruncGE 0).f 0)
      (by rw [← (K.πTruncGE 0).comm (-1) 0, hzT.eq_of_src ((K.truncGE 0).d (-1) 0) 0,
          comp_zero])) := by
    have hdesc : cokernel.desc (K.d (-1) 0) ((K.πTruncGE 0).f 0)
        (by rw [← (K.πTruncGE 0).comm (-1) 0, hzT.eq_of_src ((K.truncGE 0).d (-1) 0) 0,
          comp_zero]) =
        cokernel.desc (K.d (-1) 0) (K.pOpcycles 0) (K.d_pOpcycles (-1) 0) ≫
          (K.truncGEXIsoOpcycles 0).inv := by
      apply (cancel_epi (cokernel.π (K.d (-1) 0))).1
      rw [cokernel.π_desc, ← Category.assoc, cokernel.π_desc, hpi0]
    rw [hdesc]
    infer_instance
  haveI hIπ1 : IsIso ((K.πTruncGE 0).f 1) :=
    Stacks.CochainComplex.isIso_πTruncGE_f_of_lt K 0 1 (by norm_num)
  haveI hI0 : IsIso (inclusion.f 0) := by
    rw [hinclusion]
    erw [HomologicalComplex.mkHomFromDouble_f₀]
    rw [hφ₀]
    haveI hEhl : IsIso e.hom.left := CategoryTheory.Arrow.isIso_left e.hom
    exact IsIso.comp_isIso' (Iso.isIso_hom _)
      (IsIso.comp_isIso' hEhl hdesc0)
  haveI hI1mono : Mono (inclusion.f 1) := by
    rw [hinclusion]
    erw [HomologicalComplex.mkHomFromDouble_f₁]
    rw [hφ₁]
    haveI hM1 : Mono ((K.πTruncGE 0).f 1) := IsIso.mono_of_iso _
    haveI hM2 : Mono (kernel.ι (K.d 1 2) ≫ (K.πTruncGE 0).f 1) := inferInstance
    haveI hM0r : IsIso e.hom.right := CategoryTheory.Arrow.isIso_right e.hom
    haveI hM3 : Mono (e.hom.right ≫ kernel.ι (K.d 1 2) ≫ (K.πTruncGE 0).f 1) :=
      CategoryTheory.mono_comp' (IsIso.mono_of_iso _) hM2
    haveI hM4 : Mono ((HomologicalComplex.doubleXIso₁ d.hom
        (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
        h01).hom) :=
      @CategoryTheory.IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom _)
    exact CategoryTheory.mono_comp' hM4 hM3
  have hd12 : ((cochainDoubleFunctor A 0).obj d).d 1 2 = 0 :=
    HomologicalComplex.double_d_eq_zero₁ d.hom rfl 1 2 (by omega)
  haveI hisoIso : IsIso iso'hom := by
    rw [DerivedCategory.isIso_iff]
    intro i
    by_cases hi01 : i = 0 ∨ i = 1
    · have hφi : IsIso ((DerivedCategory.homologyFunctor A i).map φmap) := by
        haveI h1 : IsIso ((DerivedCategory.homologyFunctor A i).map
            (DerivedCategory.Q.map inclusion)) := by
          show IsIso ((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor A i).map inclusion)
          rw [NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors A i) inclusion]
          obtain rfl | rfl := hi01
          · rw [HomologicalComplex.homologyFunctor_map]
            refine Stacks.HomologicalComplex.isIso_homologyMap_of_epi_f inclusion 0 ?_ hI0 ?_
            · rw [hi0]
              exact hzT.epi (inclusion.f (-1))
            · rw [hk0]
              exact hI1mono
          · rw [HomologicalComplex.homologyFunctor_map]
            have hτ₁ : (((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                inclusion)).τ₁ = inclusion.f 0 := rfl
            have hτ₂ : (((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                inclusion)).τ₂ = inclusion.f 1 := rfl
            have hCM : IsIso (CategoryTheory.ShortComplex.cyclesMap
                ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                  inclusion)) := by
              set hK' := CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
                (((cochainDoubleFunctor A 0).obj d).sc' 0 1 2) with hhK
              set hL' := CategoryTheory.ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
                ((K.truncGE 0).sc' 0 1 2) with hhL
              have hKi : hK'.i = kernel.ι (((cochainDoubleFunctor A 0).obj d).d 1 2) := rfl
              have hLi : hL'.i = kernel.ι ((K.truncGE 0).d 1 2) := rfl
              have hxx : inclusion.f 1 ≫ (K.truncGEXIso 0 1).hom =
                  (HomologicalComplex.doubleXIso₁ d.hom
                      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) h01).hom ≫
                    e.hom.right ≫ kernel.ι (K.d 1 2) := by
                rw [hinclusion]
                simp only [HomologicalComplex.mkHomFromDouble_f₁, hφ₁]
                have hπx : (K.πTruncGE 0).f 1 ≫ (K.truncGEXIso 0 1).hom = 𝟙 _ :=
                  (congrArg (· ≫ (K.truncGEXIso 0 1).hom) hpi1).trans (Iso.inv_hom_id _)
                erw [Category.assoc (HomologicalComplex.doubleXIso₁ d.hom
                      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
                      h01).hom
                    (Arrow.Hom.right e.hom ≫ kernel.ι (K.d 1 2) ≫ (K.πTruncGE 0).f 1)
                    ((K.truncGEXIso 0 1).hom),
                  Category.assoc e.hom.right (kernel.ι (K.d 1 2) ≫ (K.πTruncGE 0).f 1)
                    ((K.truncGEXIso 0 1).hom),
                  Category.assoc (kernel.ι (K.d 1 2)) ((K.πTruncGE 0).f 1)
                    ((K.truncGEXIso 0 1).hom),
                  hπx, Category.comp_id]
              have w12 : (K.truncGE 0).d 1 2 ≫ (K.truncGEXIso 0 2).hom =
                  (K.truncGEXIso 0 1).hom ≫ K.d 1 2 := by
                rw [hT12]
                simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
              have kernIso_hom_ι : (kernel.mapIso ((K.truncGE 0).d 1 2) (K.d 1 2)
                  (K.truncGEXIso 0 1) (K.truncGEXIso 0 2) w12).hom ≫ kernel.ι (K.d 1 2) =
                  kernel.ι ((K.truncGE 0).d 1 2) ≫ (K.truncGEXIso 0 1).hom := by
                exact kernel.lift_ι _ _ _
              set ψ₃ : hL'.K ⟶ ((cochainDoubleFunctor A 0).obj d).X 1 :=
                (kernel.mapIso ((K.truncGE 0).d 1 2) (K.d 1 2) (K.truncGEXIso 0 1) (K.truncGEXIso 0 2) w12).hom ≫ e.inv.right ≫
                  (HomologicalComplex.doubleXIso₁ d.hom
                    (show (ComplexShape.up ℤ).Rel 0 1 from rfl) h01).inv
                with hψ₃
              set ψ' : hL'.K ⟶ hK'.K :=
                kernel.lift (((cochainDoubleFunctor A 0).obj d).d 1 2) ψ₃
                  (by rw [hd12]; exact comp_zero) with hψ'
              have hAO : CategoryTheory.ShortComplex.cyclesMap'
                  ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                    inclusion) hK' hL' ≫ ψ' = 𝟙 hK'.K := by
                apply (cancel_mono hK'.i).1
                have hstar : CategoryTheory.ShortComplex.cyclesMap'
                    ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                      inclusion) hK' hL' ≫ (kernel.mapIso ((K.truncGE 0).d 1 2) (K.d 1 2) (K.truncGEXIso 0 1) (K.truncGEXIso 0 2) w12).hom =
                    hK'.i ≫ (HomologicalComplex.doubleXIso₁ d.hom
                        (show (ComplexShape.up ℤ).Rel 0 1 from rfl) h01).hom ≫
                      e.hom.right := by
                  apply (cancel_mono (kernel.ι (K.d 1 2))).1
                  erw [Category.assoc (CategoryTheory.ShortComplex.cyclesMap'
                        ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                          inclusion) hK' hL') (kernel.mapIso ((K.truncGE 0).d 1 2) (K.d 1 2) (K.truncGEXIso 0 1) (K.truncGEXIso 0 2) w12).hom (kernel.ι (K.d 1 2)),
                    kernIso_hom_ι, ← hLi,
                    ← Category.assoc (CategoryTheory.ShortComplex.cyclesMap'
                        ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                          inclusion) hK' hL') hL'.i ((K.truncGEXIso 0 1).hom),
                    CategoryTheory.ShortComplex.cyclesMap'_i, hτ₂,
                    Category.assoc hK'.i (inclusion.f 1) ((K.truncGEXIso 0 1).hom),
                    hxx]
                  erw [Category.assoc hK'.i
                      ((HomologicalComplex.doubleXIso₁ d.hom
                        (show (ComplexShape.up ℤ).Rel 0 1 from rfl) h01).hom ≫
                        Arrow.Hom.right e.hom) (kernel.ι (K.d 1 2)),
                    Category.assoc
                      (HomologicalComplex.doubleXIso₁ d.hom
                        (show (ComplexShape.up ℤ).Rel 0 1 from rfl) h01).hom
                      e.hom.right (kernel.ι (K.d 1 2))]
                erw [hKi,
                  Category.assoc (CategoryTheory.ShortComplex.cyclesMap'
                    ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                      inclusion) hK' hL') ψ'
                    (kernel.ι (((cochainDoubleFunctor A 0).obj d).d 1 2)),
                  hψ', kernel.lift_ι, Category.id_comp,
                  hψ₃, ← Category.assoc (CategoryTheory.ShortComplex.cyclesMap'
                    ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                      inclusion) hK' hL')
                    (kernel.mapIso ((K.truncGE 0).d 1 2) (K.d 1 2)
                      (K.truncGEXIso 0 1) (K.truncGEXIso 0 2) w12).hom
                    (Arrow.Hom.right e.inv ≫ (HomologicalComplex.doubleXIso₁ d.hom
                      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) h01).inv),
                  hstar,
                  Category.assoc hK'.i
                    ((HomologicalComplex.doubleXIso₁ d.hom
                      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) h01).hom ≫ e.hom.right)
                    (Arrow.Hom.right e.inv ≫ (HomologicalComplex.doubleXIso₁ d.hom
                      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) h01).inv),
                  Category.assoc
                    (HomologicalComplex.doubleXIso₁ d.hom
                      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) h01).hom
                    e.hom.right (Arrow.Hom.right e.inv ≫ (HomologicalComplex.doubleXIso₁ d.hom
                      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) h01).inv),
                  ← Category.assoc e.hom.right e.inv.right
                    ((HomologicalComplex.doubleXIso₁ d.hom
                      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
                      h01).inv),
                  hright', Category.id_comp, Iso.hom_inv_id, Category.comp_id]
                exact hKi
              have hBO : ψ' ≫ CategoryTheory.ShortComplex.cyclesMap'
                  ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                    inclusion) hK' hL' = 𝟙 hL'.K := by
                apply (cancel_mono hL'.i).1
                erw [Category.assoc ψ'
                    (CategoryTheory.ShortComplex.cyclesMap'
                      ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                        inclusion) hK' hL') hL'.i,
                  CategoryTheory.ShortComplex.cyclesMap'_i, hτ₂,
                  ← Category.assoc ψ' hK'.i (inclusion.f 1), hKi, hψ', kernel.lift_ι, hψ₃,
                  Category.assoc (kernel.mapIso ((K.truncGE 0).d 1 2) (K.d 1 2)
                    (K.truncGEXIso 0 1) (K.truncGEXIso 0 2) w12).hom
                    (Arrow.Hom.right e.inv ≫ (HomologicalComplex.doubleXIso₁ d.hom
                      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) h01).inv) (inclusion.f 1),
                  Category.assoc (Arrow.Hom.right e.inv)
                    ((HomologicalComplex.doubleXIso₁ d.hom
                      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) h01).inv) (inclusion.f 1),
                  cl3,
                  ← Category.assoc e.inv.right e.hom.right
                    (kernel.ι (K.d 1 2) ≫ (K.πTruncGE 0).f 1),
                  hright, Category.id_comp,
                  ← Category.assoc (kernel.mapIso ((K.truncGE 0).d 1 2) (K.d 1 2)
                    (K.truncGEXIso 0 1) (K.truncGEXIso 0 2) w12).hom (kernel.ι (K.d 1 2))
                    ((K.πTruncGE 0).f 1),
                  kernIso_hom_ι, Category.assoc (kernel.ι ((K.truncGE 0).d 1 2))
                    ((K.truncGEXIso 0 1).hom) ((K.πTruncGE 0).f 1),
                  hpi1, Iso.hom_inv_id, Category.comp_id]
                rw [← hLi]
                exact (Category.id_comp _).symm
              haveI hCM' : IsIso (CategoryTheory.ShortComplex.cyclesMap'
                  ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                    inclusion) hK' hL') := ⟨ψ', hAO, hBO⟩
              have eCM := CategoryTheory.ShortComplex.LeftHomologyMapData.cyclesMap_eq
                (CategoryTheory.ShortComplex.leftHomologyMapData
                  ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                    inclusion) hK' hL')
              rw [eCM]
              exact IsIso.comp_isIso' (Iso.isIso_hom _)
                (IsIso.comp_isIso' hCM' (Iso.isIso_inv _))
            have hEpiτ₁ : Epi (((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                inclusion)).τ₁ := by
              show Epi (inclusion.f 0)
              infer_instance
            haveI hscIsIso : IsIso (CategoryTheory.ShortComplex.homologyMap
                ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                  inclusion)) :=
              CategoryTheory.ShortComplex.isIso_homologyMap_of_isIso_cyclesMap_of_epi hCM hEpiτ₁
            have hnat1 : (((cochainDoubleFunctor A 0).obj d).homologyIsoSc' 0 1 2 hi1 hk1).hom ≫
                CategoryTheory.ShortComplex.homologyMap
                  ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                    inclusion) =
                HomologicalComplex.homologyMap inclusion 1 ≫
                  ((K.truncGE 0).homologyIsoSc' 0 1 2 hi1 hk1).hom := by
              simp [HomologicalComplex.homologyIsoSc', HomologicalComplex.homologyMap,
                ← CategoryTheory.ShortComplex.homologyMap_comp]
            have hHM1 : HomologicalComplex.homologyMap inclusion 1 =
                (((cochainDoubleFunctor A 0).obj d).homologyIsoSc' 0 1 2 hi1 hk1).hom ≫
                  CategoryTheory.ShortComplex.homologyMap
                    ((HomologicalComplex.shortComplexFunctor' A (ComplexShape.up ℤ) 0 1 2).map
                      inclusion) ≫
                  ((K.truncGE 0).homologyIsoSc' 0 1 2 hi1 hk1).inv := by
              rw [← Category.assoc, hnat1, Category.assoc, Iso.hom_inv_id,
                Category.comp_id]
            rw [hHM1]
            infer_instance
        rw [hφmap, Functor.map_comp]
        infer_instance
      haveI hι : IsIso ((DerivedCategory.homologyFunctor A i).map
          ((DerivedCategory.TStructure.t.truncLEι 1).app
            ((DerivedCategory.TStructure.t.truncGE 0).obj X))) :=
        Stacks.DerivedCategory.isIso_homologyFunctor_map_truncLTι 2 i (by omega) _
      haveI hcomp : IsIso ((DerivedCategory.homologyFunctor A i).map iso'hom ≫
          (DerivedCategory.homologyFunctor A i).map
            ((DerivedCategory.TStructure.t.truncLEι 1).app
              ((DerivedCategory.TStructure.t.truncGE 0).obj X))) := by
        rw [← Functor.map_comp, hiso'eq]
        exact hφi
      have ha : (DerivedCategory.homologyFunctor A i).map iso'hom =
          ((DerivedCategory.homologyFunctor A i).map iso'hom ≫
            (DerivedCategory.homologyFunctor A i).map
              ((DerivedCategory.TStructure.t.truncLEι 1).app
                ((DerivedCategory.TStructure.t.truncGE 0).obj X))) ≫
            CategoryTheory.inv ((DerivedCategory.homologyFunctor A i).map
              ((DerivedCategory.TStructure.t.truncLEι 1).app
                ((DerivedCategory.TStructure.t.truncGE 0).obj X))) := by
        rw [Category.assoc, CategoryTheory.IsIso.hom_inv_id, Category.comp_id]
      rw [ha]
      infer_instance
    · haveI hz1 : IsZero ((DerivedCategory.homologyFunctor A i).obj
          (DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj d))) := by
        by_cases hi : 1 < i
        · exact DerivedCategory.isZero_of_isLE _ 1 i hi
        · have hi' : i < 0 := by omega
          exact DerivedCategory.isZero_of_isGE _ 0 i hi'
      haveI hz2 : IsZero ((DerivedCategory.homologyFunctor A i).obj
          ((DerivedCategory.TStructure.t.truncGE 0 ⋙
            DerivedCategory.TStructure.t.truncLE 1).obj X)) := by
        show IsZero ((DerivedCategory.homologyFunctor A i).obj
          ((DerivedCategory.TStructure.t.truncLE 1).obj
            ((DerivedCategory.TStructure.t.truncGE 0).obj X)))
        by_cases hi : 1 < i
        · exact DerivedCategory.isZero_of_isLE _ 1 i hi
        · have hi' : i < 0 := by omega
          haveI hisoι : IsIso ((DerivedCategory.homologyFunctor A i).map
              ((DerivedCategory.TStructure.t.truncLEι 1).app
                ((DerivedCategory.TStructure.t.truncGE 0).obj X))) :=
            Stacks.DerivedCategory.isIso_homologyFunctor_map_truncLTι 2 i (by omega) _
          exact (DerivedCategory.isZero_of_isGE
            ((DerivedCategory.TStructure.t.truncGE 0).obj X) 0 i hi').of_iso
            (asIso ((DerivedCategory.homologyFunctor A i).map
              ((DerivedCategory.TStructure.t.truncLEι 1).app
                ((DerivedCategory.TStructure.t.truncGE 0).obj X))))
      exact CategoryTheory.Limits.IsZero.isIso hz1 hz2 _
  have hbody : ∃ (lower : DerivedCategory.Q.obj (K.truncGE 0) ≅
        (DerivedCategory.TStructure.t.truncGE 0).obj X)
      (inclusion : (cochainDoubleFunctor A 0).obj d ⟶ K.truncGE 0),
      DerivedCategory.Q.map (K.πTruncGE 0) ≫ lower.hom =
        rep.hom ≫ (DerivedCategory.TStructure.t.truncGEπ 0).app X ∧
      cokernel.π (K.d (-1) 0) ≫ e.inv.left ≫
          (HomologicalComplex.doubleXIso₀ d.hom
            (show (ComplexShape.up ℤ).Rel 0 1 from rfl)).inv ≫ inclusion.f 0 =
        (K.πTruncGE 0).f 0 ∧
      (HomologicalComplex.doubleXIso₁ d.hom
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)).inv ≫ inclusion.f 1 =
        e.hom.right ≫ kernel.ι (K.d 1 2) ≫ (K.πTruncGE 0).f 1 ∧
      (asIso iso'hom).hom ≫ (DerivedCategory.TStructure.t.truncLEι 1).app
          ((DerivedCategory.TStructure.t.truncGE 0).obj X) =
        DerivedCategory.Q.map inclusion ≫ lower.hom :=
    ⟨lower, inclusion, cl1, cl2, cl3, by rw [asIso_hom]; exact hiso'eq⟩
  exact ⟨asIso iso'hom, hbody⟩
end HodgeAtoms.Stack
