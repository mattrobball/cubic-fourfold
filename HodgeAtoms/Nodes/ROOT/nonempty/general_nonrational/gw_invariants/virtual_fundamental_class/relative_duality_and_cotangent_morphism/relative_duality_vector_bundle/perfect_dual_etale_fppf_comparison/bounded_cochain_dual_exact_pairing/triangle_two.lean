module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.CategoryTheory.Monoidal.Preadditive
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms

universe u

/-- The second triangle identity for the chain maps with signed termwise components.
The hypothesis `hdual` says the canonical dual-tensor comparison
`TauCeti.dualTensorIhom (K.X i)`, the natural transformation from tensoring the internal
hom `(K.X i ⟶ 𝟙_ A)` with an object `Z` to the internal hom `(K.X i ⟶ Z)`, is an isomorphism. -/
@[blueprint "bounded_cochain_dual_triangle_two"]
theorem boundedCochainDual_triangleTwo
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hK : ∀ i, (i < a ∨ b < i) → IsZero (K.X i))
    (hdual : ∀ i, a ≤ i → i ≤ b → IsIso (TauCeti.dualTensorIhom (K.X i))) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let D := (sheafCochainDual R).obj (op K)
    let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
    let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
    let dual := (MonoidalClosed.internalHom.flip).obj (𝟙_ A)
    let dIso : ∀ i, D.X (-i) ≅ dual.obj (op (K.X i)) := fun i ↦
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
        (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
    let hterm : ∀ i, a ≤ i → i ≤ b → ExactPairing (dual.obj (op (K.X i))) (K.X i) :=
      fun i hi hib ↦
        have := hdual i hi hib
        TauCeti.exactPairingOfIsIsoDualTensorIhom
    ∀ (eval : HomologicalComplex.tensorObj K D ⟶ I)
    (coeval : I ⟶ HomologicalComplex.tensorObj D K)
    (hcomponents : (∀ i, (hi : a ≤ i) → (hib : i ≤ b) →
      ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ eval.f 0 ≫ unit₀.hom =
        ((-1 : ℤ) ^ i.natAbs) •
          ((𝟙 (K.X i) ⊗ₘ (dIso i).hom) ≫
          @ExactPairing.evaluation A _ _
            (dual.obj (op (K.X i)))
            (K.X i) (hterm i hi hib))) ∧
      unit₀.inv ≫ coeval.f 0 =
      ∑ i ∈ (Finset.Icc a b).attach,
        ((-1 : ℤ) ^ i.1.natAbs) •
        (@ExactPairing.coevaluation A _ _
          (dual.obj (op (K.X i.1)))
          (K.X i.1)
          (hterm i.1
            (by have hi := Finset.mem_Icc.mp i.2; omega)
            (by have hi := Finset.mem_Icc.mp i.2; omega)) ≫
          ((dIso i.1).inv ⊗ₘ 𝟙 (K.X i.1)) ≫
          ιTensorObj D K (-i.1) i.1 0 (neg_add_cancel i.1))),
    coeval ▷ D ≫ (α_ D K D).hom ≫ D ◁ eval = (λ_ D).hom ≫ (ρ_ D).inv := by
  intro A D I unit₀ dual dIso hterm eval coeval hcomponents
  obtain ⟨heval, hcoeval⟩ := hcomponents
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  refine mapBifunctor.hom_ext (K₁ := I) (K₂ := D) (F := curriedTensor A)
    (c₁ := ComplexShape.up ℤ) (c₂ := ComplexShape.up ℤ) (c := ComplexShape.up ℤ)
    fun p q h => ?_
  by_cases hp : p = 0
  · subst hp
    have hqn : n = q := by simpa using h.symm
    subst hqn
    have hRHS : ιTensorObj I D 0 n n (zero_add n) ≫ ((λ_ D).hom ≫ (ρ_ D).inv).f n =
        ((unit₀.hom ▷ D.X n) ≫ (λ_ (D.X n)).hom ≫ (ρ_ (D.X n)).inv ≫
          (D.X n ◁ unit₀.inv)) ≫ ιTensorObj D I n 0 n (add_zero n) := by
      have h1 : ιTensorObj I D 0 n n (zero_add n) ≫ (λ_ D).hom.f n =
          (unit₀.hom ▷ D.X n) ≫ (λ_ (D.X n)).hom :=
        ι_leftUnitor_hom_f D n
      have h2 : (ρ_ D).inv.f n =
          (ρ_ (D.X n)).inv ≫ (D.X n ◁ unit₀.inv) ≫ ιTensorObj D I n 0 n (add_zero n) :=
        rightUnitor_inv_f D n
      calc ιTensorObj I D 0 n n (zero_add n) ≫ ((λ_ D).hom ≫ (ρ_ D).inv).f n
          = (ιTensorObj I D 0 n n (zero_add n) ≫ (λ_ D).hom.f n) ≫ (ρ_ D).inv.f n := by
            simp [comp_f, Category.assoc]
        _ = ((unit₀.hom ▷ D.X n) ≫ (λ_ (D.X n)).hom) ≫ (ρ_ D).inv.f n := by
            rw [h1]
        _ = ((unit₀.hom ▷ D.X n) ≫ (λ_ (D.X n)).hom ≫ (ρ_ (D.X n)).inv ≫
              (D.X n ◁ unit₀.inv)) ≫ ιTensorObj D I n 0 n (add_zero n) := by
            rw [h2]
            simp only [Category.assoc]
    have hLHS : ιTensorObj I D 0 n n (zero_add n) ≫
          (coeval ▷ D ≫ (α_ D K D).hom ≫ D ◁ eval).f n =
        (unit₀.hom ▷ D.X n) ≫
          (∑ j ∈ (Finset.Icc a b).attach,
            (((-1 : ℤ) ^ j.1.natAbs) •
              ((@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X j.1))) (K.X j.1)
                  (hterm j.1
                    (by have hj := Finset.mem_Icc.mp j.2; omega)
                    (by have hj := Finset.mem_Icc.mp j.2; omega)) ≫
                ((dIso j.1).inv ⊗ₘ 𝟙 (K.X j.1)) ≫
                ιTensorObj D K (-j.1) j.1 0 (neg_add_cancel j.1)) ▷ D.X n) ≫
              ιTensorObj (HomologicalComplex.tensorObj D K) D 0 n n (zero_add n) ≫
              (α_ D K D).hom.f n ≫ (D ◁ eval).f n)) := by
      have hcoe0 : coeval.f 0 = unit₀.hom ≫
          ∑ j ∈ (Finset.Icc a b).attach,
            ((-1 : ℤ) ^ j.1.natAbs) •
              ((@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X j.1))) (K.X j.1)
                  (hterm j.1
                    (by have hj := Finset.mem_Icc.mp j.2; omega)
                    (by have hj := Finset.mem_Icc.mp j.2; omega)) ≫
                ((dIso j.1).inv ⊗ₘ 𝟙 (K.X j.1)) ≫
                ιTensorObj D K (-j.1) j.1 0 (neg_add_cancel j.1))) := by
        rw [← hcoeval, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      have hw : ιTensorObj I D 0 n n (zero_add n) ≫ (coeval ▷ D).f n =
          (coeval.f 0 ▷ D.X n) ≫
            ιTensorObj (HomologicalComplex.tensorObj D K) D 0 n n (zero_add n) :=
        ι_whiskerRight coeval D 0 n n (zero_add n)
      calc ιTensorObj I D 0 n n (zero_add n) ≫
            (coeval ▷ D ≫ (α_ D K D).hom ≫ D ◁ eval).f n
          = (ιTensorObj I D 0 n n (zero_add n) ≫ (coeval ▷ D).f n) ≫
              ((α_ D K D).hom.f n ≫ (D ◁ eval).f n) := by
            simp [comp_f, Category.assoc]
        _ = ((coeval.f 0 ▷ D.X n) ≫
              ιTensorObj (HomologicalComplex.tensorObj D K) D 0 n n (zero_add n)) ≫
              ((α_ D K D).hom.f n ≫ (D ◁ eval).f n) := by
            rw [hw]
        _ = (unit₀.hom ▷ D.X n) ≫
              (∑ j ∈ (Finset.Icc a b).attach,
                (((-1 : ℤ) ^ j.1.natAbs) •
                  ((@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X j.1))) (K.X j.1)
                      (hterm j.1
                        (by have hj := Finset.mem_Icc.mp j.2; omega)
                        (by have hj := Finset.mem_Icc.mp j.2; omega)) ≫
                    ((dIso j.1).inv ⊗ₘ 𝟙 (K.X j.1)) ≫
                    ιTensorObj D K (-j.1) j.1 0 (neg_add_cancel j.1)) ▷ D.X n) ≫
                  ιTensorObj (HomologicalComplex.tensorObj D K) D 0 n n (zero_add n) ≫
                  (α_ D K D).hom.f n ≫ (D ◁ eval).f n)) := by
            rw [hcoe0]
            simp only [comp_whiskerRight, sum_whiskerRight, zsmul_whiskerRight,
              Preadditive.zsmul_comp, Preadditive.sum_comp, Preadditive.comp_sum,
              Category.assoc]
    rw [hLHS, hRHS]
    simp only [Category.assoc]
    rw [cancel_epi (unit₀.hom ▷ D.X n)]
    obtain ⟨i, rfl⟩ : ∃ i, -i = n := ⟨-n, by simp⟩
    have hT : ∀ (j : {x // x ∈ Finset.Icc a b}) (qr : ℤ) (hqr : j.1 + -i = qr),
        ((((-1 : ℤ) ^ j.1.natAbs) •
          ((@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X j.1))) (K.X j.1)
              (hterm j.1
                (by have hj := Finset.mem_Icc.mp j.2; omega)
                (by have hj := Finset.mem_Icc.mp j.2; omega)) ≫
            ((dIso j.1).inv ⊗ₘ 𝟙 (K.X j.1)) ≫
            ιTensorObj D K (-j.1) j.1 0 (neg_add_cancel j.1)) ▷ D.X (-i)) ≫
          ιTensorObj (HomologicalComplex.tensorObj D K) D 0 (-i) (-i) (zero_add (-i)) ≫
          (α_ D K D).hom.f (-i) ≫ (D ◁ eval).f (-i)) =
        ((-1 : ℤ) ^ j.1.natAbs) •
          (((@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X j.1))) (K.X j.1)
              (hterm j.1
                (by have hj := Finset.mem_Icc.mp j.2; omega)
                (by have hj := Finset.mem_Icc.mp j.2; omega)) ≫
            ((dIso j.1).inv ⊗ₘ 𝟙 (K.X j.1))) ▷ D.X (-i)) ≫
            (α_ (D.X (-j.1)) (K.X j.1) (D.X (-i))).hom ≫
            (D.X (-j.1) ◁ (ιTensorObj K D j.1 (-i) qr hqr ≫ eval.f qr)) ≫
            ιTensorObj D I (-j.1) qr (-i) (by omega))) := by
      intro j qr hqr
      have hAssoc : (ιTensorObj D K (-j.1) j.1 0 (neg_add_cancel j.1) ▷ D.X (-i)) ≫
          ιTensorObj (HomologicalComplex.tensorObj D K) D 0 (-i) (-i) (zero_add (-i)) ≫
          (α_ D K D).hom.f (-i) =
        (α_ (D.X (-j.1)) (K.X j.1) (D.X (-i))).hom ≫
          (D.X (-j.1) ◁ ιTensorObj K D j.1 (-i) qr hqr) ≫
          ιTensorObj D (HomologicalComplex.tensorObj K D) (-j.1) qr (-i) (by omega) :=
        ι_ι_associator_hom D K D (-j.1) j.1 (-i) 0 qr (-i) (neg_add_cancel j.1) hqr
          (zero_add (-i)) (by omega)
      have hWhisk : ιTensorObj D (HomologicalComplex.tensorObj K D) (-j.1) qr (-i) (by omega) ≫
          (D ◁ eval).f (-i) =
        (D.X (-j.1) ◁ eval.f qr) ≫ ιTensorObj D I (-j.1) qr (-i) (by omega) :=
        ι_whiskerLeft D eval (-j.1) qr (-i) (by omega)
      calc ((((-1 : ℤ) ^ j.1.natAbs) •
            ((@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X j.1))) (K.X j.1)
                (hterm j.1
                  (by have hj := Finset.mem_Icc.mp j.2; omega)
                  (by have hj := Finset.mem_Icc.mp j.2; omega)) ≫
              ((dIso j.1).inv ⊗ₘ 𝟙 (K.X j.1)) ≫
              ιTensorObj D K (-j.1) j.1 0 (neg_add_cancel j.1)) ▷ D.X (-i)) ≫
            ιTensorObj (HomologicalComplex.tensorObj D K) D 0 (-i) (-i) (zero_add (-i)) ≫
            (α_ D K D).hom.f (-i) ≫ (D ◁ eval).f (-i))) =
          ((-1 : ℤ) ^ j.1.natAbs) •
            (((( @ExactPairing.coevaluation A _ _ (dual.obj (op (K.X j.1))) (K.X j.1)
                  (hterm j.1
                    (by have hj := Finset.mem_Icc.mp j.2; omega)
                    (by have hj := Finset.mem_Icc.mp j.2; omega)) ≫
                ((dIso j.1).inv ⊗ₘ 𝟙 (K.X j.1))) ▷ D.X (-i)) ≫
              ((ιTensorObj D K (-j.1) j.1 0 (neg_add_cancel j.1) ▷ D.X (-i)) ≫
                ιTensorObj (HomologicalComplex.tensorObj D K) D 0 (-i) (-i)
                  (zero_add (-i)) ≫ (α_ D K D).hom.f (-i)) ≫ (D ◁ eval).f (-i))) := by
            simp only [comp_whiskerRight, Category.assoc]
        _ = ((-1 : ℤ) ^ j.1.natAbs) •
            (((( @ExactPairing.coevaluation A _ _ (dual.obj (op (K.X j.1))) (K.X j.1)
                  (hterm j.1
                    (by have hj := Finset.mem_Icc.mp j.2; omega)
                    (by have hj := Finset.mem_Icc.mp j.2; omega)) ≫
                ((dIso j.1).inv ⊗ₘ 𝟙 (K.X j.1))) ▷ D.X (-i)) ≫
              (((α_ (D.X (-j.1)) (K.X j.1) (D.X (-i))).hom ≫
                (D.X (-j.1) ◁ ιTensorObj K D j.1 (-i) qr hqr) ≫
                ιTensorObj D (HomologicalComplex.tensorObj K D) (-j.1) qr (-i) (by omega)) ≫
                (D ◁ eval).f (-i)))) := by
            rw [hAssoc]
        _ = ((-1 : ℤ) ^ j.1.natAbs) •
            (((@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X j.1))) (K.X j.1)
                (hterm j.1
                  (by have hj := Finset.mem_Icc.mp j.2; omega)
                  (by have hj := Finset.mem_Icc.mp j.2; omega)) ≫
              ((dIso j.1).inv ⊗ₘ 𝟙 (K.X j.1))) ▷ D.X (-i)) ≫
              (α_ (D.X (-j.1)) (K.X j.1) (D.X (-i))).hom ≫
              (D.X (-j.1) ◁ (ιTensorObj K D j.1 (-i) qr hqr ≫ eval.f qr)) ≫
              ιTensorObj D I (-j.1) qr (-i) (by omega)) := by
            simp only [Category.assoc]
            rw [hWhisk]
            simp only [← whiskerLeft_comp_assoc]
    have hvanish : ∀ j : {x // x ∈ Finset.Icc a b}, j.1 ≠ i →
        ((((-1 : ℤ) ^ j.1.natAbs) •
          ((@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X j.1))) (K.X j.1)
              (hterm j.1
                (by have hj := Finset.mem_Icc.mp j.2; omega)
                (by have hj := Finset.mem_Icc.mp j.2; omega)) ≫
            ((dIso j.1).inv ⊗ₘ 𝟙 (K.X j.1)) ≫
            ιTensorObj D K (-j.1) j.1 0 (neg_add_cancel j.1)) ▷ D.X (-i)) ≫
          ιTensorObj (HomologicalComplex.tensorObj D K) D 0 (-i) (-i) (zero_add (-i)) ≫
          (α_ D K D).hom.f (-i) ≫ (D ◁ eval).f (-i))) = 0 := by
      intro j hj
      rw [hT j (j.1 + -i) rfl]
      have hj0 : j.1 + -i ≠ 0 := by
        intro hh
        exact hj (by omega)
      have he0 : eval.f (j.1 + -i) = 0 :=
        (isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ A) (j.1 + -i) hj0).eq_zero_of_tgt _
      simp [he0]
    by_cases hi : a ≤ i ∧ i ≤ b
    · have hmem : i ∈ Finset.Icc a b := Finset.mem_Icc.mpr hi
      rw [Finset.sum_eq_single ⟨i, hmem⟩
        (fun j _ hjne ↦ hvanish j (fun hj1 ↦ hjne (Subtype.ext hj1))) (by simp)]
      rw [hT ⟨i, hmem⟩ 0 (by ring)]
      dsimp only
      have hev0 : ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ eval.f 0 =
          ((-1 : ℤ) ^ i.natAbs) •
            (((𝟙 (K.X i) ⊗ₘ (dIso i).hom) ≫
              @ExactPairing.evaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                (hterm i hi.1 hi.2)) ≫ unit₀.inv) := by
        have h := heval i hi.1 hi.2
        calc ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ eval.f 0
            = (ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ eval.f 0 ≫ unit₀.hom) ≫
                unit₀.inv := by
              simp [Category.assoc]
          _ = ((-1 : ℤ) ^ i.natAbs) •
                (((𝟙 (K.X i) ⊗ₘ (dIso i).hom) ≫
                  @ExactPairing.evaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                    (hterm i hi.1 hi.2)) ≫ unit₀.inv) := by
              rw [h]
              simp [Category.assoc]
      rw [hev0]
      have hmid : (((( @ExactPairing.coevaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
              (hterm i hi.1 hi.2) ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i))) ▷ D.X (-i)) ≫
            (α_ (D.X (-i)) (K.X i) (D.X (-i))).hom) ≫
            (D.X (-i) ◁ (((𝟙 (K.X i) ⊗ₘ (dIso i).hom)) ≫
              @ExactPairing.evaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                (hterm i hi.1 hi.2)))) =
          (λ_ (D.X (-i))).hom ≫ (ρ_ (D.X (-i))).inv := by
        have hρ' : (dIso i).hom ≫
            ((ρ_ (dual.obj (op (K.X i)))).inv ≫ ((dIso i).inv ⊗ₘ 𝟙 (𝟙_ A))) =
            (ρ_ (D.X (-i))).inv := by
          have hρ : (dIso i).hom ≫ (ρ_ (dual.obj (op (K.X i)))).inv =
              (ρ_ (D.X (-i))).inv ≫ ((dIso i).hom ▷ 𝟙_ A) := by
            rw [Iso.comp_inv_eq, Category.assoc, MonoidalCategory.rightUnitor_naturality,
              ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          rw [← Category.assoc, hρ, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
            Iso.hom_inv_id, Category.id_comp, tensorHom_id, id_whiskerRight, Category.comp_id]
        calc (((( @ExactPairing.coevaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                (hterm i hi.1 hi.2) ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i))) ▷ D.X (-i)) ≫
              (α_ (D.X (-i)) (K.X i) (D.X (-i))).hom) ≫
              (D.X (-i) ◁ (((𝟙 (K.X i) ⊗ₘ (dIso i).hom)) ≫
                @ExactPairing.evaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                  (hterm i hi.1 hi.2)))) =
            ((@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                (hterm i hi.1 hi.2) ▷ D.X (-i)) ≫
              ((((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ▷ D.X (-i)) ≫
                ((α_ (D.X (-i)) (K.X i) (D.X (-i))).hom ≫
                  (D.X (-i) ◁ (((𝟙 (K.X i) ⊗ₘ (dIso i).hom)) ≫
                    @ExactPairing.evaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                      (hterm i hi.1 hi.2)))))) := by
              rw [comp_whiskerRight]
              simp only [Category.assoc]
          _ = (@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                (hterm i hi.1 hi.2) ▷ D.X (-i)) ≫
              (((α_ (dual.obj (op (K.X i))) (K.X i) (D.X (-i))).hom ≫
                ((dIso i).inv ▷ (K.X i ⊗ D.X (-i)))) ≫
                (D.X (-i) ◁ (((𝟙 (K.X i) ⊗ₘ (dIso i).hom)) ≫
                  @ExactPairing.evaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                    (hterm i hi.1 hi.2)))) := by
              simp only [Category.assoc, tensorHom_id, associator_naturality_left_assoc]
          _ = (@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                (hterm i hi.1 hi.2) ▷ D.X (-i)) ≫
              ((α_ (dual.obj (op (K.X i))) (K.X i) (D.X (-i))).hom ≫
                (((dual.obj (op (K.X i))) ◁ (((𝟙 (K.X i) ⊗ₘ (dIso i).hom)) ≫
                  @ExactPairing.evaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                    (hterm i hi.1 hi.2))) ≫ ((dIso i).inv ▷ 𝟙_ A))) := by
              simp only [Category.assoc, - whisker_exchange_assoc, ← whisker_exchange]
          _ = (@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                (hterm i hi.1 hi.2) ▷ D.X (-i)) ≫
              ((α_ (dual.obj (op (K.X i))) (K.X i) (D.X (-i))).hom ≫
                (((dual.obj (op (K.X i))) ◁ (K.X i ◁ (dIso i).hom)) ≫
                  (((dual.obj (op (K.X i))) ◁
                    @ExactPairing.evaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                      (hterm i hi.1 hi.2)) ≫ ((dIso i).inv ▷ 𝟙_ A)))) := by
              simp only [Category.assoc, whiskerLeft_comp, id_tensorHom]
          _ = (@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                (hterm i hi.1 hi.2) ▷ D.X (-i)) ≫
              ((((dual.obj (op (K.X i))) ⊗ K.X i) ◁ (dIso i).hom) ≫
                ((α_ (dual.obj (op (K.X i))) (K.X i) (dual.obj (op (K.X i)))).hom ≫
                  (((dual.obj (op (K.X i))) ◁
                    @ExactPairing.evaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                      (hterm i hi.1 hi.2)) ≫ ((dIso i).inv ▷ 𝟙_ A)))) := by
              simp only [← associator_naturality_right_assoc]
          _ = ((𝟙_ A ◁ (dIso i).hom) ≫
              ((@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                  (hterm i hi.1 hi.2) ▷ dual.obj (op (K.X i))) ≫
                ((α_ (dual.obj (op (K.X i))) (K.X i) (dual.obj (op (K.X i)))).hom ≫
                  (((dual.obj (op (K.X i))) ◁
                    @ExactPairing.evaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
                      (hterm i hi.1 hi.2)) ≫ ((dIso i).inv ▷ 𝟙_ A))))) := by
              simp only [← whisker_exchange_assoc]
          _ = (𝟙_ A ◁ (dIso i).hom) ≫
              ((((λ_ (dual.obj (op (K.X i)))).hom ≫
                (ρ_ (dual.obj (op (K.X i)))).inv)) ≫ ((dIso i).inv ▷ 𝟙_ A)) := by
              simp only [Category.assoc, ExactPairing.evaluation_coevaluation_assoc]
          _ = (𝟙 (𝟙_ A) ⊗ₘ (dIso i).hom) ≫
              ((((λ_ (dual.obj (op (K.X i)))).hom ≫
                (ρ_ (dual.obj (op (K.X i)))).inv)) ≫ ((dIso i).inv ⊗ₘ 𝟙 (𝟙_ A))) := by
              simp only [← id_tensorHom, ← tensorHom_id]
          _ = (λ_ (D.X (-i))).hom ≫ (ρ_ (D.X (-i))).inv := by
              simp only [Category.assoc, id_tensorHom,
                MonoidalCategory.leftUnitor_naturality_assoc, hρ']
      have hsign : ((-1 : ℤ) ^ i.natAbs) * ((-1 : ℤ) ^ i.natAbs) = 1 := by
        rw [← mul_pow]
        simp
      simp only [whiskerLeft_zsmul, Preadditive.zsmul_comp,
        Preadditive.comp_zsmul, smul_smul, Category.assoc, hsign, one_zsmul]
      simp only [← Category.assoc]
      rw [whiskerLeft_comp]
      simp only [← Category.assoc]
      rw [hmid]
    · have hzK : IsZero (K.X i) := hK i (by omega)
      have hzE : IsZero (dual.obj (op (K.X i))) := by
        rw [IsZero.iff_id_eq_zero, ← dual.map_id, (IsZero.iff_id_eq_zero _).mp hzK.op]
        simp
      have hzD : IsZero (D.X (-i)) := hzE.of_iso (dIso i)
      rw [Finset.sum_eq_zero (fun j hj ↦ hvanish j (fun hj1 ↦ hi (by
        have hjm := Finset.mem_Icc.mp j.2
        omega)))]
      have hι0 : ιTensorObj D I (-i) 0 (-i) (add_zero (-i)) = 0 := by
        have hz : IsZero (D.X (-i) ⊗ I.X 0) := by
          rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, ← id_tensorHom,
            (IsZero.iff_id_eq_zero _).mp hzD]
          simp
        exact hz.eq_zero_of_src _
      simp [hι0]
  · have hzI : IsZero (I.X p) := isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ A) p hp
    have hz : IsZero (I.X p ⊗ D.X q) := by
      rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, (IsZero.iff_id_eq_zero _).mp hzI]
      simp
    have hι : ιMapBifunctor I D (curriedTensor A) (ComplexShape.up ℤ) p q n h = 0 :=
      hz.eq_zero_of_src _
    rw [hι, zero_comp, zero_comp]

end HodgeAtoms
