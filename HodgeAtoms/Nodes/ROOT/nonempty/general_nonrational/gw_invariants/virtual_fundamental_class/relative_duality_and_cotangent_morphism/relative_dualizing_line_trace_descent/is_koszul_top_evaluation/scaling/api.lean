module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation.api
import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation.matrixRule.api
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

public section

open CategoryTheory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Multiplying the target of a Koszul class by a ring element multiplies its top value. -/
theorem IsKoszulTopEvaluation.comp_smul {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    (T : ModuleCat.{u} A) (t : T) (x : A)
    (τ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj T)
    (hτ : IsKoszulTopEvaluation A r T t τ) :
    IsKoszulTopEvaluation A r T (x • t)
      (τ ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).map (x • 𝟙 T)) := by
  obtain ⟨q, hq, hi, hτ⟩ := hτ
  let s := DerivedCategory.singleFunctors (ModuleCat.{u} A)
  let q' := q ≫ (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) (-(c : ℤ))).map (x • 𝟙 T)
  refine ⟨q', ?_, hi, ?_⟩
  · have h1 : q'.f (-(c : ℤ)) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(c : ℤ)) T).hom =
        (q.f (-(c : ℤ)) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(c : ℤ)) T).hom) ≫
          (x • 𝟙 T) := by
      dsimp only [q']
      rw [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hq]
    refine (congrArg (fun z => (((TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).extendXIso
      ComplexShape.embeddingDownNat (i := c) (i' := -(c : ℤ)) rfl).inv ≫ z).hom
        (exteriorPower.ιMulti A c (fun j ↦ Pi.single j 1))) h1).trans ?_
    rfl
  · have hn := (s.shiftIso 1 (-1 - c) (-(c : ℤ)) (by omega)).hom.naturality (x • 𝟙 T)
    have h3 : (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map
          (DerivedCategory.Q.map q') =
        (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map (DerivedCategory.Q.map q) ≫
          (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map
            ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (-(c : ℤ))).map (x • 𝟙 T)) :=
      (congrArg (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map
        (DerivedCategory.Q.map_comp q _)).trans (Functor.map_comp _ _ _)
    have h4 := congrArg (· ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).map (x • 𝟙 T)) hτ
    simp only [Category.assoc] at h4
    refine h4.trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ (s.shiftIso 1 (-1 - c) (-(c : ℤ)) (by omega)).hom.app T) h3).symm
    exact (congrArg (_ ≫ ·) hn.symm).trans (Category.assoc _ _ _).symm

/-- Multiplication by a ring element commutes with every map between one-term complexes in the
derived category. -/
theorem derivedSingle_smul_comm {A : Type u} [CommRing A] {m n : ℤ} {B T : ModuleCat.{u} A}
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) m).obj B ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).obj T) (x : A) :
    (DerivedCategory.singleFunctor (ModuleCat.{u} A) m).map (x • 𝟙 B) ≫ σ =
      σ ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).map (x • 𝟙 T) := by
  rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- Change of the regular sequence and of the frames for Koszul classes: if `r' = r ∘ G`, then the
class of `r` with top value `t`, multiplied by `x` on the target, is the class of `r'` with top value
`t`, multiplied by `x * det G` on the source. -/
theorem IsKoszulTopEvaluation.frameChange {A : Type u} [CommRing A] {c : ℕ} (r r' : Fin c → A)
    (G : (Fin c → A) →ₗ[A] (Fin c → A))
    (hG : (dotProductEquiv A (Fin c) r) ∘ₗ G = dotProductEquiv A (Fin c) r')
    (hr' : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r'))
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r')) ≤
      Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
    (T : ModuleCat.{u} A) (t : T) (x : A)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj T)
    (hσ : IsKoszulTopEvaluation A r T t σ)
    (σ' : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r'))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj T)
    (hσ' : IsKoszulTopEvaluation A r' T t σ') :
    (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).map ((x * LinearMap.det G) • 𝟙 _) ≫ σ' =
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).map (koszulQuotientMap hI) ≫ σ) ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).map (x • 𝟙 T) := by
  rw [derivedSingle_smul_comm]
  have h1 := hσ'.comp_smul r' T t (x * LinearMap.det G) σ'
  have h2 := (hσ.of_linearMap r r' G hG hr' hI T t σ).comp_smul r' T _ x _
  rw [← mul_smul] at h2
  exact (IsKoszulTopEvaluation.existsUnique r' hr' T _).unique h1 h2

end HodgeAtoms
