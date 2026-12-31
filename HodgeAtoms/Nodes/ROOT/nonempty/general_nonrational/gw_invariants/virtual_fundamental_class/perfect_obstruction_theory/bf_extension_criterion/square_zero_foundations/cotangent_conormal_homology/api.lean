module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology
public import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseCotangentSheafification
public import StacksFrontier.Cotangent.SheavesOfRings.CotangentComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)

open Simplicial Stacks.CategoryTheory.Sheaf
open Stacks.CommAlgCat (standardTower standardResolution_obj_eq_standardTower)
open TauCeti.PolynomialResolution (stage)

local notation "P" => presheafCotangentAugmentedStages φ.hom
local notation "Ω" => cotangentSimplicialModule τ φ

/-- The comparison of cochain complexes sends polynomial differentials to
the corresponding differentials in the standard resolution in every degree,
with comparison maps respecting coefficients and faces. -/
theorem cotangentComplexComparison_with_faces :
    ∃ (h : ∀ (U : Cᵒᵖ) (n : ℕ), stage (A.obj.obj U) (sectionsAlgebra τ φ U) n =
        standardTower.{w,w} (A.obj.obj U) (sectionsAlgebra τ φ U) n)
      (q : ∀ n : ℕ, ((P).obj (op ⦋n⦌)).left.right ⟶ (resolutionTerm τ φ (op ⦋n⦌)).obj)
      (c : cotangentCochainComplexOfSheafMap φ ≅ cotangentComplex τ φ),
      (∀ (n : ℕ) (U : Cᵒᵖ) (x : ((P).obj (op ⦋n⦌)).left.right.obj U),
        (q n).app U x = (sectionsResolutionComparison τ φ (op ⦋n⦌)).app U
          (eqToHom (standardResolution_obj_eq_standardTower.{w,w} _ (sectionsAlgebra τ φ U) n).symm
            (eqToHom (h U (n+1)) (PresheafPolynomial.stageEquiv φ.hom U (n+1) x)))) ∧
      (∀ n, ((P).obj (op ⦋n⦌)).left.hom ≫ q n = (resolutionBase τ φ (op ⦋n⦌)).hom) ∧
      (∀ (n : ℕ) (i : Fin (n+2)), ((P).δ i).left.right ≫ q n =
        q (n+1) ≫ ((standardResolution τ φ).left.δ i).right.hom) ∧
      ∀ (n : ℕ) (V : C) (x : ((P).obj (op ⦋n⦌)).left.right.obj (op V)),
        ((((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
            (ComplexShape.embeddingDownNat_f n)).inv ≫ c.hom.f (-(n : ℤ)) ≫
          (cotangentComplex_degreeIso τ φ n).hom).val.app (op V) (cotangentSheafGenerator φ n V x) =
          ((Ω).universalDerivation (op ⦋n⦌)).d ((q n).app (op V) x) := by
  obtain ⟨h, q, e, hq, hb, hf, he, hface⟩ := cotangentFaceComparison_exists φ
  let K := cotangentCochainComplexOfSheafMap φ
  let L : CochainComplex (SheafOfModules.{w} (ringCatSheaf B)) ℤ := cotangentComplex τ φ
  let Y : SimplicialObject (SheafOfModules.{w} (ringCatSheaf B)) :=
    (Ω).object
  let a (n : ℕ) : (cotangentSimplicialModuleOfSheafMap φ).obj (op ⦋n⦌) ≅
      Y.obj (op ⦋n⦌) := e n
  let u (n : ℕ) : K.X (-(n : ℤ)) ≅ (cotangentSimplicialModuleOfSheafMap φ).obj (op ⦋n⦌) :=
    ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f n = -(n : ℤ) by rfl)
  let v (n : ℕ) : L.X (-(n : ℤ)) ≅ Y.obj (op ⦋n⦌) := cotangentComplex_degreeIso τ φ n
  let t (n : ℕ) := u n ≪≫ a n ≪≫ (v n).symm
  have hd (n : ℕ) :
      (a (n+1)).hom ≫ AlgebraicTopology.AlternatingFaceMapComplex.objD Y n =
        ((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).d (n+1) n ≫ (a n).hom := by
    have hD : ((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (cotangentSimplicialModuleOfSheafMap φ)).d (n+1) n =
        ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • (cotangentSimplicialModuleOfSheafMap φ).δ i :=
      AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ n
    rw [hD, AlgebraicTopology.AlternatingFaceMapComplex.objD,
      Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    exact congrArg (fun z => (-1 : ℤ) ^ (i : ℕ) • z) (hface n i)
  have comm (n : ℕ) :
      (t (n+1)).hom ≫ L.d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) =
        K.d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) ≫ (t n).hom := by
    have hk : K.d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) = (u (n+1)).hom ≫
        ((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).d (n+1) n ≫ (u n).inv :=
      HomologicalComplex.extend_d_eq _ _ _ _
    have hl : L.d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) = (v (n+1)).hom ≫
        AlgebraicTopology.AlternatingFaceMapComplex.objD Y n ≫ (v n).inv :=
      cotangentComplex_d τ φ n
    rw [hk, hl]
    simp only [t, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (a (n+1)).hom, hd, Category.assoc]
  let z (i : ℤ) (hi : 0 < i) : IsZero (L.X i) := cotangentComplex_isZero_pos τ φ i hi
  let w (i : ℤ) : K.X i ≅ L.X i :=
    if hi : 0 < i then
      have hz : IsZero (K.X i) :=
        HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingDownNat i fun n hn => by
          simp only [ComplexShape.embeddingDownNat_f] at hn
          omega
      hz.iso (z i hi)
    else
      have eq : -((-i).toNat : ℤ) = i := by omega
      eqToIso (congrArg K.X eq.symm) ≪≫ t (-i).toNat ≪≫ eqToIso (congrArg L.X eq)
  have hw (n : ℕ) : w (-(n : ℤ)) = t n := by
    dsimp only [w]
    rw [dite_eq_right fun hi => by omega]
    have aux (m : ℕ) (eq : -(m : ℤ) = -(n : ℤ)) :
        eqToIso (congrArg K.X eq.symm) ≪≫ t m ≪≫ eqToIso (congrArg L.X eq) = t n := by
      obtain rfl : m = n := by omega
      simp
    exact aux _ (by omega)
  have hc (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
      (w i).hom ≫ L.d i j = K.d i j ≫ (w j).hom := by
    change i + 1 = j at hij
    by_cases hj : 0 < j
    · exact (z j hj).eq_of_tgt _ _
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
    have hi : i = -((n + 1 : ℕ) : ℤ) := by omega
    subst hi
    rw [hw, hw]
    exact comm n
  refine ⟨h, q, HomologicalComplex.Hom.isoOfComponents w hc, hq, hb, hf, ?_⟩
  intro n V x
  have hm : (u n).inv ≫ (w (-(n : ℤ))).hom ≫ (v n).hom = (a n).hom := by
    rw [hw]
    simp only [t, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  exact (congrArg (fun f => f.val.app (op V) (cotangentSheafGenerator φ n V x)) hm).trans
    (he n V x)

/-- The comparison of cochain complexes sends polynomial differentials to
the corresponding differentials in the standard resolution in every degree. -/
theorem cotangentComplexComparison_generators :
    ∃ (h : ∀ (U : Cᵒᵖ) (n : ℕ), stage (A.obj.obj U) (sectionsAlgebra τ φ U) n =
        standardTower.{w,w} (A.obj.obj U) (sectionsAlgebra τ φ U) n)
      (q : ∀ n : ℕ, ((P).obj (op ⦋n⦌)).left.right ⟶ (resolutionTerm τ φ (op ⦋n⦌)).obj)
      (c : cotangentCochainComplexOfSheafMap φ ≅ cotangentComplex τ φ),
      (∀ (n : ℕ) (U : Cᵒᵖ) (x : ((P).obj (op ⦋n⦌)).left.right.obj U),
        (q n).app U x = (sectionsResolutionComparison τ φ (op ⦋n⦌)).app U
          (eqToHom (standardResolution_obj_eq_standardTower.{w,w} _ (sectionsAlgebra τ φ U) n).symm
            (eqToHom (h U (n+1)) (PresheafPolynomial.stageEquiv φ.hom U (n+1) x)))) ∧
      ∀ (n : ℕ) (V : C) (x : ((P).obj (op ⦋n⦌)).left.right.obj (op V)),
        ((((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
            (ComplexShape.embeddingDownNat_f n)).inv ≫ c.hom.f (-(n : ℤ)) ≫
          (cotangentComplex_degreeIso τ φ n).hom).val.app (op V) (cotangentSheafGenerator φ n V x) =
          ((Ω).universalDerivation (op ⦋n⦌)).d ((q n).app (op V) x) := by
  obtain ⟨h, q, c, hq, _, _, he⟩ := cotangentComplexComparison_with_faces φ
  exact ⟨h, q, c, hq, he⟩

end HodgeAtoms.Stack
