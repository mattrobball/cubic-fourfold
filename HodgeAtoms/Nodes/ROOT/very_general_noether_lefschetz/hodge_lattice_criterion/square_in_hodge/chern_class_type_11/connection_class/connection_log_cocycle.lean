module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
public import Mathlib.Analysis.Complex.BranchLogRoot
public import TauCeti.Geometry.Manifold.SmoothGoodCover.Basic
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Grade
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.UniformSpace.Closeds
public import Std.Sat.CNF.Basic
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
import StacksFrontier.Algebra.Category.Grp.Products
import TauCeti.Algebra.Category.Grp.Preadditive

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Transition logarithms determine the integer Čech two-cocycle on a smooth good cover. -/
@[blueprint "connection_log_cocycle"]
theorem connectionLogCocycle {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
    {ι : Type} (Z : VectorBundleCore ℂ Y ℂ ι)
    (hZ : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω)
    (C : TauCeti.SmoothGoodCover (𝓘(ℝ, Fin n → ℂ)) (M := Y))
    (r : C.Index → ι)
    (hr : ∀ j, (C.openSet j : Set Y) ⊆ Z.baseSet (r j))
    (f : C.Index → C.Index → Y → ℂ)
    (hsmooth : ∀ j k, ∀ y ∈ C.openSet j ⊓ C.openSet k,
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ (f j k) y)
    (hexp : ∀ j k, ∀ y ∈ C.openSet j ⊓ C.openSet k,
      Complex.exp (f j k y) = Z.coordChange (r j) (r k) y (1 : ℂ)) :
    let X := TopCat.of Y
    let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
    ∃ z : (((cechComplexFunctor C.openSet).obj F.obj).cycles 2),
      ∀ s : Fin 3 → C.Index, let W := ∏ᶜ (C.openSet ∘ s)
      ∀ (y : Y) (hy : y ∈ W),
        let zₛ := Pi.π (fun a : Fin 3 → C.Index ↦ F.obj.obj (op (∏ᶜ (C.openSet ∘ a)))) s
          (((cechComplexFunctor C.openSet).obj F.obj).iCycles 2 z)
        let m : ℤ :=
          (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
            (TopCat.Presheaf.germ F.obj W y hy zₛ)
        f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
          (2 * Real.pi * Complex.I) * (m : ℂ) := by
  classical
  let X := TopCat.of Y
  let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
  have hprod : ∀ {k : ℕ} (s : Fin k → C.Index),
      (∏ᶜ (C.openSet ∘ s) : Opens Y) = ⨅ i, C.openSet (s i) :=
    fun s => le_antisymm (le_iInf fun i => (Pi.π (C.openSet ∘ s) i).le)
      (Pi.lift (fun i => homOfLE (iInf_le _ i))).le
  have hmem : ∀ {k : ℕ} (s : Fin k → C.Index) (y : Y),
      y ∈ ∏ᶜ (C.openSet ∘ s) ↔ ∀ i, y ∈ C.openSet (s i) := by
    intro k s y
    rw [hprod s]
    constructor
    · intro hy i
      exact iInf_le (fun i => C.openSet (s i)) i hy
    · intro h
      rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
      exact Set.mem_iInter.mpr h
  have hWset : ∀ {k : ℕ} (s : Fin k → C.Index),
      ((∏ᶜ (C.openSet ∘ s) : Opens Y) : Set Y) =
        (((Finset.univ.image s).inf C.openSet : Opens Y) : Set Y) := by
    intro k s
    ext y
    simp only [SetLike.mem_coe, hmem s, C.mem_inf_openSet]
    constructor
    · intro h j hj
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
      exact h i
    · intro h i
      exact h (s i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hexpD : ∀ (s : Fin 3 → C.Index) (y : Y) (hy : y ∈ ∏ᶜ (C.openSet ∘ s)),
      Complex.exp (f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y) = 1 := by
    intro s y hy
    have hm := (hmem s y).mp hy
    have e01 := hexp (s 0) (s 1) y ⟨hm 0, hm 1⟩
    have e02 := hexp (s 0) (s 2) y ⟨hm 0, hm 2⟩
    have e12 := hexp (s 1) (s 2) y ⟨hm 1, hm 2⟩
    have htriple : y ∈ Z.baseSet (r (s 0)) ∩ Z.baseSet (r (s 1)) ∩
        Z.baseSet (r (s 2)) :=
      ⟨⟨hr _ (hm 0), hr _ (hm 1)⟩, hr _ (hm 2)⟩
    have hcomp := Z.coordChange_comp (r (s 0)) (r (s 1)) (r (s 2)) y htriple (1 : ℂ)
    have hlin : Z.coordChange (r (s 1)) (r (s 2)) y
        (Z.coordChange (r (s 0)) (r (s 1)) y (1 : ℂ)) =
        Z.coordChange (r (s 0)) (r (s 1)) y (1 : ℂ) *
          Z.coordChange (r (s 1)) (r (s 2)) y (1 : ℂ) := by
      have hsmul := (Z.coordChange (r (s 1)) (r (s 2)) y).map_smul
        (Z.coordChange (r (s 0)) (r (s 1)) y (1 : ℂ)) (1 : ℂ)
      simpa [smul_eq_mul] using hsmul
    have hg : Z.coordChange (r (s 0)) (r (s 1)) y (1 : ℂ) *
        Z.coordChange (r (s 1)) (r (s 2)) y (1 : ℂ) =
        Z.coordChange (r (s 0)) (r (s 2)) y (1 : ℂ) := by
      rw [← hlin]; exact hcomp
    have hne : Z.coordChange (r (s 0)) (r (s 2)) y (1 : ℂ) ≠ 0 := by
      rw [← e02]; exact Complex.exp_ne_zero _
    rw [Complex.exp_add, Complex.exp_sub, e12, e02, e01,
      div_mul_eq_mul_div, mul_comm (Z.coordChange (r (s 1)) (r (s 2)) y (1 : ℂ)), hg]
    exact div_self hne
  have hmexists : ∀ s : Fin 3 → C.Index, ∃ m : ℤ,
      ∀ (y : Y) (hy : y ∈ ∏ᶜ (C.openSet ∘ s)),
        f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
          (2 * Real.pi * Complex.I) * (m : ℂ) := by
    intro s
    by_cases hne : ((∏ᶜ (C.openSet ∘ s) : Opens Y) : Set Y).Nonempty
    · obtain ⟨y0, hy0⟩ := hne
      have hSnon : (Finset.univ.image s).Nonempty :=
        ⟨s 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
      have hVnon : (((Finset.univ.image s).inf C.openSet : Opens Y) : Set Y).Nonempty := by
        rw [← hWset s]; exact ⟨y0, hy0⟩
      have hconn := C.isConnected_inf (Finset.univ.image s) hSnon hVnon
      have hpreW : _root_.IsPreconnected ((∏ᶜ (C.openSet ∘ s) : Opens Y) : Set Y) := by
        rw [hWset s]; exact hconn.isPreconnected
      have hcont : ContinuousOn
          (fun y => f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y)
          ((∏ᶜ (C.openSet ∘ s) : Opens Y) : Set Y) := by
        intro y hy
        have hm := (hmem s y).mp hy
        exact (((hsmooth (s 1) (s 2) y ⟨hm 1, hm 2⟩).continuousAt.sub
          (hsmooth (s 0) (s 2) y ⟨hm 0, hm 2⟩).continuousAt).add
          (hsmooth (s 0) (s 1) y ⟨hm 0, hm 1⟩).continuousAt).continuousWithinAt
      have hpreImg := hpreW.image _ hcont
      obtain ⟨m0, hm0⟩ := Complex.exp_eq_one_iff.mp (hexpD s y0 hy0)
      refine ⟨m0, fun y hy => ?_⟩
      have heq : (fun y => f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y) y =
          (fun y => f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y) y0 :=
        TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one hpreImg
          (by rintro w ⟨x, hx, rfl⟩; exact hexpD s x hx)
          ⟨y, hy, rfl⟩ ⟨y0, hy0, rfl⟩
      show f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
        (2 * Real.pi * Complex.I) * (m0 : ℂ)
      have heq2 : f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
          f (s 1) (s 2) y0 - f (s 0) (s 2) y0 + f (s 0) (s 1) y0 := heq
      rw [heq2, hm0]
      exact mul_comm _ _
    · refine ⟨0, fun y hy => ?_⟩
      exact (hne ⟨y, hy⟩).elim
  let m : (Fin 3 → C.Index) → ℤ := fun s => Classical.choose (hmexists s)
  have hm_spec : ∀ (s : Fin 3 → C.Index) (y : Y) (hy : y ∈ ∏ᶜ (C.openSet ∘ s)),
      f (s 1) (s 2) y - f (s 0) (s 2) y + f (s 0) (s 1) y =
        (2 * Real.pi * Complex.I) * ((m s : ℤ) : ℂ) :=
    fun s => Classical.choose_spec (hmexists s)
  let A : AddCommGrpCat := AddCommGrpCat.of ℤ
  let P : TopCat.Presheaf AddCommGrpCat X := TopCat.Presheaf.const X A
  let J := Opens.grothendieckTopology X
  let secTop : ∀ s : Fin 3 → C.Index, ↑(F.obj.obj (op ⊤)) :=
    fun s => (toSheafify J P).app (op ⊤) (m s)
  let sec : ∀ s : Fin 3 → C.Index, ↑(F.obj.obj (op (∏ᶜ (C.openSet ∘ s)))) :=
    fun s => F.obj.map
      (homOfLE (show (∏ᶜ (C.openSet ∘ s) : Opens Y) ≤ ⊤ from le_top)).op (secTop s)
  have hgerm : ∀ (s : Fin 3 → C.Index) (y : Y) (hy : y ∈ ∏ᶜ (C.openSet ∘ s)),
      TopCat.Presheaf.germ F.obj (∏ᶜ (C.openSet ∘ s)) y hy (sec s) =
        (TopCat.Sheaf.constantSheafStalkIso (X := X) A y).hom (m s) := by
    intro s y hy
    have h1 := TopCat.Presheaf.germ_res_apply F.obj
      (homOfLE (show (∏ᶜ (C.openSet ∘ s) : Opens Y) ≤ ⊤ from le_top)) y hy (secTop s)
    have h2 := TopCat.Presheaf.stalkFunctor_map_germ_apply (⊤ : Opens X) y (by trivial)
      (toSheafify J P) (m s)
    have hiso : (TopCat.Sheaf.constantSheafStalkIso (X := X) A y).hom (m s) =
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map (toSheafify J P)).hom
          (TopCat.Presheaf.germ P ⊤ y (by trivial) (m s)) := by
      simp only [TopCat.Sheaf.constantSheafStalkIso, Iso.trans_hom, asIso_hom,
        CategoryTheory.ConcreteCategory.comp_apply]
      rfl
    show TopCat.Presheaf.germ F.obj (∏ᶜ (C.openSet ∘ s)) y hy
        (F.obj.map (homOfLE (show (∏ᶜ (C.openSet ∘ s) : Opens Y) ≤ ⊤ from le_top)).op
          ((toSheafify J P).app (op ⊤) (m s))) = _
    exact h1.trans (h2.symm.trans hiso.symm)
  let K := (cechComplexFunctor C.openSet).obj F.obj
  let G2 : (Fin 3 → C.Index) → AddCommGrpCat :=
    fun a => F.obj.obj (op (∏ᶜ (C.openSet ∘ a)))
  let G3 : (Fin 4 → C.Index) → AddCommGrpCat :=
    fun a => F.obj.obj (op (∏ᶜ (C.openSet ∘ a)))
  let w : ↑(K.X 2) := (Stacks.AddCommGrpCat.piIsoPi G2).inv (fun s => sec s)
  have hwπ : ∀ s : Fin 3 → C.Index, (Pi.π G2 s).hom w = sec s := by
    intro s
    show (Pi.π G2 s).hom ((Stacks.AddCommGrpCat.piIsoPi G2).inv (fun s => sec s)) = sec s
    rw [← CategoryTheory.ConcreteCategory.comp_apply, Stacks.AddCommGrpCat.piIsoPi_inv_comp_π]
    simp
  have hdw : (K.d 2 3).hom w = 0 := by
    have hinj : Function.Injective (Stacks.AddCommGrpCat.piIsoPi G3).hom.hom :=
      ((ConcreteCategory.isIso_iff_bijective _).mp
        (Stacks.AddCommGrpCat.piIsoPi G3).isIso_hom).1
    apply hinj
    funext t
    have happly := Stacks.AddCommGrpCat.piIsoPi_hom_apply G3 ((K.d 2 3).hom w) t
    rw [happly]
    change (Pi.π G3 t).hom ((K.d 2 3).hom w) = (Pi.π G3 t).hom 0
    rw [map_zero]
    have eq1 : (K.d 2 3) ≫ Pi.π G3 t =
        ∑ m : Fin 4, (-1 : ℤ) ^ (m : ℕ) • (Pi.π G2 (t ∘ m.succAbove) ≫
          F.obj.map (Pi.lift (fun x => Pi.π (fun j => C.openSet (t j)) (m.succAbove x))).op) :=
      TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π C.openSet F.obj 2 t
    apply TopCat.Presheaf.section_ext F (∏ᶜ (C.openSet ∘ t)) _ 0
    intro y hy
    have happ := CategoryTheory.ConcreteCategory.congr_hom eq1 w
    have hcomp : ((K.d 2 3) ≫ Pi.π G3 t).hom w =
        (Pi.π G3 t).hom ((K.d 2 3).hom w) :=
      CategoryTheory.ConcreteCategory.comp_apply _ _ _
    rw [hcomp] at happ
    rw [happ]
    let w2 : ↑(∏ᶜ G2) := w
    show TopCat.Presheaf.germ F.obj (∏ᶜ (C.openSet ∘ t)) y hy
        ((∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • (Pi.π G2 (t ∘ j.succAbove) ≫
          F.obj.map (Pi.lift (fun x => Pi.π (fun j => C.openSet (t j))
            (j.succAbove x))).op)).hom w2) =
      TopCat.Presheaf.germ F.obj (∏ᶜ (C.openSet ∘ t)) y hy 0
    have hyface : ∀ j : Fin 4, y ∈ ∏ᶜ (C.openSet ∘ (t ∘ j.succAbove)) := by
      intro j
      rw [hmem]
      intro i
      exact (hmem t y).mp hy _
    have hInt : ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • m (t ∘ j.succAbove) = 0 := by
      have hne2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      have hmul : (2 * Real.pi * Complex.I) *
          ((∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • m (t ∘ j.succAbove) : ℤ) : ℂ) = 0 := by
        have htermC : ∀ j : Fin 4,
            (2 * Real.pi * Complex.I) *
              (((-1 : ℤ) ^ (j : ℕ) • m (t ∘ j.succAbove) : ℤ) : ℂ) =
            (-1 : ℤ) ^ (j : ℕ) •
              (f ((t ∘ j.succAbove) 1) ((t ∘ j.succAbove) 2) y -
                f ((t ∘ j.succAbove) 0) ((t ∘ j.succAbove) 2) y +
                f ((t ∘ j.succAbove) 0) ((t ∘ j.succAbove) 1) y) := by
          intro j
          rw [hm_spec (t ∘ j.succAbove) y (hyface j)]
          simp only [zsmul_eq_mul]
          push_cast
          ring
        have stepA : (2 * Real.pi * Complex.I) *
              ((∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • m (t ∘ j.succAbove) : ℤ) : ℂ) =
            ∑ j : Fin 4, (2 * Real.pi * Complex.I) *
              (((-1 : ℤ) ^ (j : ℕ) • m (t ∘ j.succAbove) : ℤ) : ℂ) := by
          push_cast
          rw [Finset.mul_sum]
        have stepB : (∑ j : Fin 4, (2 * Real.pi * Complex.I) *
              (((-1 : ℤ) ^ (j : ℕ) • m (t ∘ j.succAbove) : ℤ) : ℂ)) =
            ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) •
              (f ((t ∘ j.succAbove) 1) ((t ∘ j.succAbove) 2) y -
                f ((t ∘ j.succAbove) 0) ((t ∘ j.succAbove) 2) y +
                f ((t ∘ j.succAbove) 0) ((t ∘ j.succAbove) 1) y) :=
          Finset.sum_congr rfl fun j _ => htermC j
        have stepC : (∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) •
              (f ((t ∘ j.succAbove) 1) ((t ∘ j.succAbove) 2) y -
                f ((t ∘ j.succAbove) 0) ((t ∘ j.succAbove) 2) y +
                f ((t ∘ j.succAbove) 0) ((t ∘ j.succAbove) 1) y)) = 0 := by
          rw [Fin.sum_univ_four]
          simp only [Function.comp_apply, zsmul_eq_mul]
          norm_num [Fin.succAbove]
          ring
        exact stepA.trans (stepB.trans stepC)
      have hC : ((∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • m (t ∘ j.succAbove) : ℤ) : ℂ) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hne2
      exact_mod_cast hC
    have hwπ2 : ∀ s : Fin 3 → C.Index, (Pi.π G2 s).hom w2 = sec s := hwπ
    simp only [AddCommGrpCat.sum_apply, AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply,
      CategoryTheory.ConcreteCategory.comp_apply, hwπ2, map_sum, map_zsmul, map_zero]
    have hterm : ∀ x : Fin 4,
        (-1 : ℤ) ^ (x : ℕ) • TopCat.Presheaf.germ F.obj (∏ᶜ (C.openSet ∘ t)) y hy
            ((F.obj.map (Pi.lift (fun x_1 => Pi.π (fun j => C.openSet (t j))
              (x.succAbove x_1))).op) (sec (t ∘ x.succAbove))) =
          (-1 : ℤ) ^ (x : ℕ) •
            (TopCat.Sheaf.constantSheafStalkIso (X := X) A y).hom (m (t ∘ x.succAbove)) := by
      intro x
      have step2 : TopCat.Presheaf.germ F.obj (∏ᶜ (C.openSet ∘ t)) y hy
            ((F.obj.map (Pi.lift (fun x_1 => Pi.π (fun j => C.openSet (t j))
              (x.succAbove x_1))).op) (sec (t ∘ x.succAbove))) =
          TopCat.Presheaf.germ F.obj (∏ᶜ (C.openSet ∘ (t ∘ x.succAbove))) y (hyface x)
            (sec (t ∘ x.succAbove)) :=
        TopCat.Presheaf.germ_res_apply F.obj _ y hy _
      have step3 : TopCat.Presheaf.germ F.obj (∏ᶜ (C.openSet ∘ (t ∘ x.succAbove))) y (hyface x)
            (sec (t ∘ x.succAbove)) =
          (TopCat.Sheaf.constantSheafStalkIso (X := X) A y).hom (m (t ∘ x.succAbove)) :=
        hgerm (t ∘ x.succAbove) y (hyface x)
      exact congrArg _ (step2.trans step3)
    have hfin : (TopCat.Sheaf.constantSheafStalkIso (X := X) A y).hom
          (∑ x : Fin 4, (-1 : ℤ) ^ (x : ℕ) • m (t ∘ x.succAbove)) = 0 := by
      rw [hInt]; exact map_zero _
    exact (Finset.sum_congr rfl fun x _ => hterm x).trans
      (((Finset.sum_congr rfl fun x _ => (map_zsmul _ _ _).symm).trans
        (map_sum _ _ _).symm).trans hfin)
  obtain ⟨z, hz⟩ := K.addCommGrpCat_exists_iCycles_eq (n := 2) (m := 3)
    (by simp [CochainComplex.next]) w hdw
  refine ⟨z, fun s y hy => ?_⟩
  have hzπ : (Pi.π G2 s).hom ((K.iCycles 2).hom z) = sec s := by
    rw [hz]; exact hwπ s
  have hmgoal : (TopCat.Sheaf.constantSheafStalkIso (X := X) A y).inv
      (TopCat.Presheaf.germ F.obj (∏ᶜ (C.openSet ∘ s)) y hy
        ((Pi.π G2 s).hom ((K.iCycles 2).hom z))) = m s := by
    rw [hzπ, hgerm s y hy]
    have hcc := CategoryTheory.ConcreteCategory.congr_hom
      (TopCat.Sheaf.constantSheafStalkIso (X := X) A y).hom_inv_id (m s)
    exact hcc
  exact (hm_spec s y hy).trans
    (congrArg (fun k : ℤ => (2 * Real.pi * Complex.I) * (k : ℂ)) hmgoal).symm

end HodgeAtoms
