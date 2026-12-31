module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso.fixed_rank_determinant_short_exact_iso

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- The sixth exterior power of the direct sum of six copies of the pulled-back hyperplane
twist is the sixth negative pullback twist, for an arbitrary scheme over projective five-space. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.canonical_sheaf.euler_determinant.euler_middle_determinant"]
theorem cubicEulerMiddleDeterminant
    (T : Scheme) (f : T ⟶ Proj A) :
    let O_T : ℤ → T.Modules := fun k =>
      (Scheme.Modules.pullback f).obj (Proj.twistingSheaf A k)
    let S_T : T.Modules := ∐ fun (_ : Fin 6) => O_T (-1 : ℤ)
    Nonempty ((SheafOfModules.exteriorPower T.sheaf 6).obj S_T ≅ O_T (-6)) := by
  classical
  dsimp only
  let O (k : ℤ) := (Scheme.Modules.pullback f).obj (Proj.twistingSheaf A k)
  let L := O (-1)
  let coord := MvPolynomial.X (R := ℂ) (σ := Fin 6)
  have hcoord (j : Fin 6) : coord j ∈ A 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X ℂ j)
  have hcover : ⨆ j, Proj.basicOpen A (coord j) = ⊤ :=
    Proj.iSup_basicOpen_eq_top A coord (MvPolynomial.irrelevant_eq_span_X (Fin 6) ℂ).le
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A)
      (Proj.twistingSheaf A (-1)) :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top coord hcoord hcover (-1)
  let line : InvertibleSheaf T :=
    ⟨L, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback f _⟩
  let E₁ := (InvertibleSheaf.toFixedRankOne T).obj line
  have e₁ : E₁.obj.obj = L :=
    congrArg (fun M : FiniteLocallyFreeSheaf T => M.obj)
      (InvertibleSheaf.toFixedRankOne_obj_obj T line)
  have det₁ : ((FiniteLocallyFreeSheaf.determinant T 1).obj E₁).obj ≅ L :=
    eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj E₁) ≪≫
      (SheafOfModules.exteriorPowerOneIso T.sheaf).app E₁.obj.obj ≪≫ eqToIso e₁
  have mult (a b : ℤ) : O a ⊗ O b ≅ O (a + b) :=
    Functor.Monoidal.μIso (Scheme.Modules.pullback f) _ _ ≪≫
      (Scheme.Modules.pullback f).mapIso
        (Proj.twistingSheaf.tensorObjIso coord hcoord hcover a b)
  let S (r : ℕ) : T.Modules := ∐ fun _ : Fin r => L
  have splitSum (r : ℕ) : S (r + 1) ≅ L ⊞ S r :=
    (colimit.isColimit _).coconePointUniqueUpToIso
      (extendCofanIsColimit (fun _ : Fin (r + 1) => L)
        (colimit.isColimit _) (BinaryBiproduct.isColimit L (S r)))
  -- Peel off one summand at a time using the split short exact sequence.
  have assemble (n : ℕ) : ∃ E : FiniteLocallyFreeSheaf.FixedRank T (n + 1),
      Nonempty (S (n + 1) ≅ E.obj.obj) ∧
      Nonempty (((FiniteLocallyFreeSheaf.determinant T (n + 1)).obj E).obj ≅
        O (-((n + 1 : ℕ) : ℤ))) := by
    induction n with
    | zero =>
      exact ⟨E₁, ⟨coproductUniqueIso (fun _ : Fin 1 => L) ≪≫ (eqToIso e₁).symm⟩, ⟨det₁⟩⟩
    | succ n ih =>
      obtain ⟨E, ⟨sumIso⟩, ⟨detIso⟩⟩ := ih
      let B := E.biprod E₁
      let e := E.biprodObjIso E₁
      let u : E.obj.obj ⟶ B.obj.obj := biprod.inl ≫ e.inv
      let v : B.obj.obj ⟶ E₁.obj.obj := e.hom ≫ biprod.snd
      have huv : u ≫ v = 0 := by simp [u, v, Category.assoc]
      have short : (ShortComplex.mk u v huv).ShortExact := by
        apply ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk
          (biprod.inl : E.obj.obj ⟶ E.obj.obj ⊞ E₁.obj.obj) biprod.snd (by simp))
        · exact ShortComplex.isoMk (Iso.refl _) e.symm (Iso.refl _)
            (by simp [u]) (by simp [v])
        · exact (ShortComplex.Splitting.ofHasBinaryBiproduct E.obj.obj E₁.obj.obj).shortExact
      obtain ⟨detB⟩ := fixedRankDeterminantShortExactIso rfl E B E₁ u v huv short
      refine ⟨B, ⟨splitSum (n + 1) ≪≫ biprod.mapIso (eqToIso e₁).symm sumIso ≪≫
        biprod.braiding _ _ ≪≫ e.symm⟩, ⟨?_⟩⟩
      exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T).ι.mapIso detB ≪≫
        InvertibleSheaf.tensorProductObjIso _ _ ≪≫ (detIso ⊗ᵢ det₁) ≪≫
        mult (-((n + 1 : ℕ) : ℤ)) (-1) ≪≫ eqToIso (congrArg O (by push_cast; ring))
  obtain ⟨E, ⟨sumIso⟩, ⟨detIso⟩⟩ := assemble 5
  exact ⟨(SheafOfModules.exteriorPower T.sheaf 6).mapIso sumIso ≪≫
    (eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj E)).symm ≪≫ detIso⟩

end HodgeAtoms
