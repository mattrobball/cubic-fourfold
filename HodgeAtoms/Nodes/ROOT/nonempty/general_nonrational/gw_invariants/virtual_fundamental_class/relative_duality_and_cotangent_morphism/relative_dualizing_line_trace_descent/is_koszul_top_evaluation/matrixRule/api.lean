module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation.api
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationChainMap.api
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulDegreeZeroAugmentation.api
import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.LinearAlgebra.Determinant

public section

open CategoryTheory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The map of quotients `A/J → A/I` for `J ≤ I`, in the form used by the Koszul evaluation. -/
noncomputable abbrev koszulQuotientMap {A : Type u} [CommRing A] {J I : Ideal A} (h : J ≤ I) :
    ModuleCat.of A (ULift.{u} (A ⧸ J)) ⟶ ModuleCat.of A (ULift.{u} (A ⧸ I)) :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
    (Submodule.mapQ J I LinearMap.id h) ∘ₗ ULift.moduleEquiv.toLinearMap)

/-- The quotient augmentation of Koszul complexes is natural in the sequence. -/
private theorem koszulAugmentation_natural {A : Type u} [CommRing A] {c : ℕ}
    {φ φ' : Module.Dual A (Fin c → A)} (G : (Fin c → A) →ₗ[A] (Fin c → A)) (hG : φ ∘ₗ G = φ')
    (hI : Ideal.span (Set.range φ') ≤ Ideal.span (Set.range φ)) :
    koszulAugmentationChainMap A (Fin c → A) φ' ≫
        (ChainComplex.single₀ (ModuleCat.{u} A)).map (koszulQuotientMap hI) =
      TauCeti.koszulComplex.map G hG ≫ koszulAugmentationChainMap A (Fin c → A) φ := by
  apply HomologicalComplex.to_single_hom_ext
  apply ModuleCat.hom_ext
  refine exteriorPower.linearMap_ext ?_
  ext v
  apply ULift.ext
  have h1 : (exteriorPower.map 0 G) (exteriorPower.ιMulti A 0 v) =
      exteriorPower.ιMulti A 0 (G ∘ v) := exteriorPower.map_apply_ιMulti G v
  have e : ∀ (ψ : Module.Dual A (Fin c → A)) (w : Fin 0 → (Fin c → A)),
      koszulDegreeZeroAugmentation A (Fin c → A) (Ideal.span (Set.range ψ))
        (exteriorPower.ιMulti A 0 w) = 1 := by
    intro ψ w
    simp [koszulDegreeZeroAugmentation_def, exteriorPower.ιMulti_apply_coe]
  refine Eq.trans (b := Ideal.Quotient.factor hI (1 : A ⧸ Ideal.span (Set.range φ'))) ?_ ?_
  · rw [← e φ' v]
    rfl
  · rw [map_one, ← e φ (G ∘ v), ← h1]
    change _ = (((koszulAugmentationChainMap A (Fin c → A) φ).f 0).hom
      (((TauCeti.koszulComplex.map G hG).f 0).hom (exteriorPower.ιMulti A 0 v))).down
    rw [TauCeti.koszulComplex.map_f]
    rfl

/-- If the sequence `r'` is the image of `r` under an endomorphism `G` of the free module, then the
Koszul class of `r` with top value `t` restricts to the class of `r'` with top value `det G • t`. -/
theorem IsKoszulTopEvaluation.of_linearMap {A : Type u} [CommRing A] {c : ℕ} (r r' : Fin c → A)
    (G : (Fin c → A) →ₗ[A] (Fin c → A))
    (hG : (dotProductEquiv A (Fin c) r) ∘ₗ G = dotProductEquiv A (Fin c) r')
    (hr' : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r'))
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r')) ≤
      Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
    (T : ModuleCat.{u} A) (t : T)
    (τ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj T)
    (hτ : IsKoszulTopEvaluation A r T t τ) :
    IsKoszulTopEvaluation A r' T (LinearMap.det G • t)
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).map (koszulQuotientMap hI) ≫ τ) := by
  obtain ⟨σ', ⟨-, -, hiso, -⟩, -⟩ := IsKoszulTopEvaluation.existsUnique r' hr' T t
  obtain ⟨q, hq, hi, hτ⟩ := hτ
  let m := TauCeti.koszulComplex.map G hG
  let M' := (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).map m
  refine ⟨M' ≫ q, ?_, hiso, ?_⟩
  · have hM : M'.f (-(c : ℤ)) =
        ((TauCeti.koszulComplex (dotProductEquiv A (Fin c) r')).extendXIso ComplexShape.embeddingDownNat (i := c)
          (i' := -(c : ℤ)) rfl).hom ≫ m.f c ≫
        ((TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).extendXIso ComplexShape.embeddingDownNat (i := c)
          (i' := -(c : ℤ)) rfl).inv := HomologicalComplex.extendMap_f m ComplexShape.embeddingDownNat rfl
    have hd : (m.f c).hom (exteriorPower.ιMulti A c (fun j ↦ Pi.single j 1)) =
        LinearMap.det G • exteriorPower.ιMulti A c (fun j ↦ Pi.single j 1) := by
      rw [TauCeti.koszulComplex.map_f]
      exact LinearMap.congr_fun ((Pi.basisFun A (Fin c)).map_exteriorPower_top_eq_det_smul G) _
    rw [HomologicalComplex.comp_f, hM]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← hq]
    obtain ⟨F, hF⟩ : ∃ F, F = ((TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).extendXIso
        ComplexShape.embeddingDownNat (i := c) (i' := -(c : ℤ)) rfl).inv ≫ q.f (-(c : ℤ)) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(c : ℤ)) T).hom := ⟨_, rfl⟩
    rw [← hF]
    exact (congrArg F.hom hd).trans (map_smul F.hom _ _)
  · let J := DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)
    let s := DerivedCategory.singleFunctors (ModuleCat.{u} A)
    have hn := (s.shiftIso 1 (-1) 0 (by omega)).hom.naturality (koszulQuotientMap hI)
    have ha := koszulAugmentation_natural G hG hI
    have hb := HomologicalComplex.extendSingleIso_hom_naturality ComplexShape.embeddingDownNat
      (koszulQuotientMap hI) 0 0 rfl
    have hc : ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).map (koszulAugmentationChainMap A (Fin c → A)
          (dotProductEquiv A (Fin c) r')) ≫ (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat _ 0 0 rfl).hom) ≫
          (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).map
            (koszulQuotientMap hI) =
        M' ≫ (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).map (koszulAugmentationChainMap A (Fin c → A)
          (dotProductEquiv A (Fin c) r)) ≫ (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat _ 0 0 rfl).hom := by
      rw [Category.assoc, ← hb, ← Category.assoc]
      refine (congrArg (· ≫ _) ((ComplexShape.embeddingDownNat.extendFunctor
        (ModuleCat.{u} A)).map_comp _ _).symm).trans ?_
      refine (congrArg (fun x => (ComplexShape.embeddingDownNat.extendFunctor
        (ModuleCat.{u} A)).map x ≫ _) ha).trans ?_
      rw [Functor.map_comp, Category.assoc]
    have hc'' : (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map
          (DerivedCategory.Q.map ((ComplexShape.embeddingDownNat.extendFunctor
            (ModuleCat.{u} A)).map (koszulAugmentationChainMap A (Fin c → A)
              (dotProductEquiv A (Fin c) r')) ≫
            (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat _ 0 0 rfl).hom)) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map
          ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map (koszulQuotientMap hI)) =
        (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map (DerivedCategory.Q.map M') ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map
          (DerivedCategory.Q.map ((ComplexShape.embeddingDownNat.extendFunctor
            (ModuleCat.{u} A)).map (koszulAugmentationChainMap A (Fin c → A)
              (dotProductEquiv A (Fin c) r)) ≫
            (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat _ 0 0 rfl).hom)) := by
      exact (((shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map_comp _ _).symm.trans
        (congrArg (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map
          ((DerivedCategory.Q.map_comp _ _).symm.trans
            ((congrArg DerivedCategory.Q.map hc).trans (DerivedCategory.Q.map_comp _ _))))).trans
        ((shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map_comp _ _)
    have hfin := congrArg (· ≫ (s.shiftIso 1 (-1) 0 (by omega)).hom.app _ ≫ τ) hc''
    simp only [Category.assoc] at hfin
    have h3 : (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map
          (DerivedCategory.Q.map (M' ≫ q)) ≫
          (s.shiftIso 1 (-1 - c) (-(c : ℤ)) (by omega)).hom.app T =
        (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map (DerivedCategory.Q.map M') ≫
          (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)).map (DerivedCategory.Q.map q) ≫
          (s.shiftIso 1 (-1 - c) (-(c : ℤ)) (by omega)).hom.app T := by
      rw [DerivedCategory.Q.map_comp, Functor.map_comp, Category.assoc]
    refine Eq.trans ?_ (hfin.trans ((congrArg (_ ≫ ·) hτ).trans h3.symm))
    exact congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ τ) hn.symm)).trans (Category.assoc _ _ _))

end HodgeAtoms
