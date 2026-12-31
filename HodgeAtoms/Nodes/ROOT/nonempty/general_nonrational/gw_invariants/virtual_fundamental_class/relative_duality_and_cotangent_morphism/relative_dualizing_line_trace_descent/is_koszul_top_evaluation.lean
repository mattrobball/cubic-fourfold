module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationChainMap
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Matrix.Dual

public section

open CategoryTheory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- In the coordinates given by the ordered conormal basis and a lift of the
coefficient section, the affine Koszul trace is represented by top-wedge evaluation. -/
@[blueprint "is_koszul_top_evaluation"]
noncomputable def IsKoszulTopEvaluation (A : Type u) [CommRing A] {c : ℕ}
    (r : Fin c → A) (T : ModuleCat.{u} A) (t : T) :
    let φ := dotProductEquiv A (Fin c) r
    let B := ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range φ)))
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj B ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj T) → Prop :=
  fun τ =>
    let φ := dotProductEquiv A (Fin c) r
    let B := ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range φ)))
    let e := ComplexShape.embeddingDownNat
    let K := TauCeti.koszulComplex φ
    let K' := K.extend e
    let α := e.extendFunctor (ModuleCat.{u} A) |>.map
      (koszulAugmentationChainMap A (Fin c → A) φ)
    let β := HomologicalComplex.extendSingleIso e B 0 0 rfl
    let k : ℤ := -(c : ℤ)
    let D := DerivedCategory (ModuleCat.{u} A)
    let s := DerivedCategory.singleFunctors (ModuleCat.{u} A)
    let shift := shiftFunctor D (1 : ℤ)
    let b := (s.shiftIso 1 (-1) 0 (by omega)).hom.app B
    let t' := (s.shiftIso 1 (-1 - c) k (by dsimp [k]; omega)).hom.app T
    let γ := K.extendXIso e (i := c) (i' := k) rfl
    let T' := (CochainComplex.singleFunctor (ModuleCat.{u} A) k).obj T
    ∃ q : K' ⟶ T',
      (γ.inv ≫ q.f k ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k T).hom)
          (exteriorPower.ιMulti A c (fun j ↦ Pi.single j 1)) = t ∧
      IsIso (DerivedCategory.Q.map (α ≫ β.hom)) ∧
      shift.map (DerivedCategory.Q.map (α ≫ β.hom)) ≫ b ≫ τ =
        shift.map (DerivedCategory.Q.map q) ≫ t'

end HodgeAtoms
