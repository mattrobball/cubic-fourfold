module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms

universe u

/-- The first triangle identity for the chain maps with signed termwise components. -/
@[blueprint "bounded_cochain_dual_triangle_one"]
theorem boundedCochainDual_triangleOne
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
    K ◁ coeval ≫ (α_ K D K).inv ≫ eval ▷ K = (ρ_ K).hom ≫ (λ_ K).inv := by
  intro A D I unit₀ dual dIso hterm eval coeval hcomponents
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j hij => ?_
  by_cases hj : j = 0
  · subst hj
    have hi : i = n := by simpa using hij
    subst hi
    simp only [HomologicalComplex.comp_f]
    have hL : GradedObject.Monoidal.ιTensorObj K.X I.X i 0 i hij ≫ (K ◁ coeval).f i =
        (K.X i ◁ coeval.f 0) ≫
          GradedObject.Monoidal.ιTensorObj K.X (HomologicalComplex.tensorObj D K).X i 0 i
            (add_zero i) := by
      change HomologicalComplex.ιMapBifunctor K I (curriedTensor A) (ComplexShape.up ℤ) i 0 i _ ≫
        (HomologicalComplex.mapBifunctorMap (𝟙 K) coeval (curriedTensor A) (ComplexShape.up ℤ)).f i = _
      rw [HomologicalComplex.ι_mapBifunctorMap]
      simp
      rfl
    have hE : ∀ (p t : ℤ) (h : p + t = i),
        GradedObject.Monoidal.ιTensorObj (HomologicalComplex.tensorObj K D).X K.X p t i h ≫
            (eval ▷ K).f i =
          (eval.f p ▷ K.X t) ≫ GradedObject.Monoidal.ιTensorObj I.X K.X p t i h := by
      intro p t h
      change HomologicalComplex.ιMapBifunctor (HomologicalComplex.tensorObj K D) K
          (curriedTensor A) (ComplexShape.up ℤ) p t i _ ≫
        (HomologicalComplex.mapBifunctorMap eval (𝟙 K) (curriedTensor A)
          (ComplexShape.up ℤ)).f i = _
      rw [HomologicalComplex.ι_mapBifunctorMap]
      simp
      rfl
    have hA : ∀ t : ℤ,
        GradedObject.Monoidal.ιTensorObj₃ K.X D.X K.X i (-t) t i (by ring) ≫
            (α_ K D K).inv.f i =
          (α_ (K.X i) (D.X (-t)) (K.X t)).inv ≫
            GradedObject.Monoidal.ιTensorObj₃' K.X D.X K.X i (-t) t i (by ring) := by
      intro t
      exact GradedObject.Monoidal.ιTensorObj₃_associator_inv K.X D.X K.X i (-t) t i _
    have hΛ : (λ_ K).inv.f i =
        (λ_ (K.X i)).inv ≫ (unit₀.inv ▷ K.X i) ≫
          GradedObject.Monoidal.ιTensorObj I.X K.X 0 i i (zero_add i) := by
      exact HomologicalComplex.leftUnitor'_inv K i
    have hΡ : GradedObject.Monoidal.ιTensorObj K.X I.X i 0 i hij ≫ (ρ_ K).hom.f i =
        (K.X i ◁ unit₀.hom) ≫ (ρ_ (K.X i)).hom := by
      have hinv := HomologicalComplex.rightUnitor'_inv K i
      have hhom : (ρ_ K).hom.f i = (HomologicalComplex.rightUnitor' K).hom i := rfl
      refine (cancel_mono ((HomologicalComplex.rightUnitor' K).inv i)).mp ?_
      rw [hhom, hinv]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← hinv]
      simp
      refine Eq.trans (Category.comp_id _) ?_
      rw [← Category.assoc, ← whiskerLeft_comp,
        show unit₀.hom ≫
            (singleObjXSelf (ComplexShape.up ℤ) 0
              (_root_.SheafOfModules.unit (ringCatSheaf R))).inv = 𝟙 _ from
          Iso.hom_inv_id _]
      simp only [whiskerLeft_id]
      rw [Category.id_comp]
      rfl
    haveI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    haveI : MonoidalLinear ℤ A :=
      { whiskerLeft_smul := by
          intro X Y Z r f
          exact map_zsmul ((tensoringLeft A).obj X).mapAddHom r f
        smul_whiskerRight := by
          intro r X Y f Z
          exact map_zsmul ((tensoringRight A).obj Z).mapAddHom r f }
    have hι3 : ∀ t : ℤ,
        (K.X i ◁ ιTensorObj D K (-t) t 0 (neg_add_cancel t)) ≫
            GradedObject.Monoidal.ιTensorObj K.X (HomologicalComplex.tensorObj D K).X i 0 i
              (add_zero i) =
          GradedObject.Monoidal.ιTensorObj₃ K.X D.X K.X i (-t) t i (by ring) :=
        fun t => (GradedObject.Monoidal.ιTensorObj₃_eq K.X D.X K.X i (-t) t i (by ring) 0
          (neg_add_cancel t)).symm
    have hι3' : ∀ t : ℤ,
        (ιTensorObj K D i (-t) (i - t) (by ring) ▷ K.X t) ≫
            GradedObject.Monoidal.ιTensorObj (HomologicalComplex.tensorObj K D).X K.X (i - t) t i
              (by ring) =
          GradedObject.Monoidal.ιTensorObj₃' K.X D.X K.X i (-t) t i (by ring) :=
        fun t => (GradedObject.Monoidal.ιTensorObj₃'_eq K.X D.X K.X i (-t) t i (by ring) (i - t)
          rfl).symm
    simp only [← Category.assoc]
    rw [hL, hΡ, hΛ,
      show coeval.f 0 = unit₀.hom ≫ (unit₀.inv ≫ coeval.f 0) from by
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp],
      hcomponents.2]
    simp only [Category.assoc, whiskerLeft_comp, whiskerLeft_sum,
      MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum, Preadditive.sum_comp,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    have htermF : ∀ t ∈ (Finset.Icc a b).attach,
        ((-1 : ℤ) ^ t.1.natAbs) • ((K.X i ◁ unit₀.hom) ≫
            (K.X i ◁ @ExactPairing.coevaluation A _ _ (dual.obj (op (K.X t.1))) (K.X t.1)
              (hterm t.1 (Finset.mem_Icc.mp t.2).1 (Finset.mem_Icc.mp t.2).2)) ≫
            (K.X i ◁ ((dIso t.1).inv ⊗ₘ 𝟙 (K.X t.1))) ≫
            (K.X i ◁ ιTensorObj D K (-t.1) t.1 0 (neg_add_cancel t.1)) ≫
            GradedObject.Monoidal.ιTensorObj K.X (HomologicalComplex.tensorObj D K).X i 0 i
              (add_zero i) ≫
            (α_ K D K).inv.f i ≫ (eval ▷ K).f i) =
          ((-1 : ℤ) ^ t.1.natAbs) • ((K.X i ◁ unit₀.hom) ≫
            (K.X i ◁ @ExactPairing.coevaluation A _ _ (dual.obj (op (K.X t.1))) (K.X t.1)
              (hterm t.1 (Finset.mem_Icc.mp t.2).1 (Finset.mem_Icc.mp t.2).2)) ≫
            (K.X i ◁ ((dIso t.1).inv ⊗ₘ 𝟙 (K.X t.1))) ≫
            (α_ (K.X i) (D.X (-t.1)) (K.X t.1)).inv ≫
            ((ιTensorObj K D i (-t.1) (i - t.1) (by ring) ≫ eval.f (i - t.1)) ▷ K.X t.1) ≫
            GradedObject.Monoidal.ιTensorObj I.X K.X (i - t.1) t.1 i (by ring)) := by
      intro t ht
      rw [reassoc_of% (hι3 t.1), reassoc_of% (hA t.1), ← hι3' t.1,
        Category.assoc (ιTensorObj K D i (-t.1) (i - t.1) (by ring) ▷ K.X t.1),
        hE (i - t.1) t.1 (by ring), ← comp_whiskerRight_assoc]
    by_cases hib : a ≤ i ∧ i ≤ b
    · refine Eq.trans (Finset.sum_congr rfl fun t ht => htermF t ht) ?_
      refine Eq.trans (Finset.sum_eq_single ⟨i, Finset.mem_Icc.mpr hib⟩ ?_ ?_) ?_
      · intro t ht hti
        have htne : t.1 ≠ i := fun hcon => hti (Subtype.ext hcon)
        have hev : eval.f (i - t.1) = 0 :=
          (isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ A) (i - t.1) (by
            intro h
            exact htne (eq_of_sub_eq_zero h).symm)).eq_of_tgt _ _
        simp [hev]
      · intro hnot
        exact absurd (Finset.mem_attach _ _) hnot
      · have htri := @ExactPairing.coevaluation_evaluation A _ _ (dual.obj (op (K.X i)))
          (K.X i) (hterm i hib.1 hib.2)
        have hinv0 : (ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ eval.f 0) =
            (ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ eval.f 0 ≫ unit₀.hom) ≫
              unit₀.inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        dsimp only
        refine Eq.trans (b := ((-1 : ℤ) ^ i.natAbs) • ((K.X i ◁ unit₀.hom) ≫
            (K.X i ◁ @ExactPairing.coevaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
              (hterm i hib.1 hib.2)) ≫
            (K.X i ◁ ((dIso i).inv ⊗ₘ 𝟙 (K.X i))) ≫
            (α_ (K.X i) (D.X (-i)) (K.X i)).inv ≫
            ((ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ eval.f 0) ▷ K.X i) ≫
            GradedObject.Monoidal.ιTensorObj I.X K.X 0 i i (zero_add i))) ?_ ?_
        · congr 2
          congr 3
          congr 2
          all_goals (try simp)
          have h0 : i - i = 0 := sub_self i
          exact @Eq.rec ℤ (i - i) (fun j hj => @HEq (K.X i ⊗ D.X (-i) ⟶ I.X (i - i))
              (ιTensorObj K D i (-i) (i - i) (by ring) ≫ eval.f (i - i))
              (K.X i ⊗ D.X (-i) ⟶ I.X j) (ιTensorObj K D i (-i) j hj ≫ eval.f j))
            HEq.rfl 0 h0
        ·
          rw [hinv0, comp_whiskerRight, hcomponents.1 i hib.1 hib.2]
          simp only [MonoidalLinear.smul_whiskerRight, Category.assoc, Preadditive.zsmul_comp,
            Preadditive.comp_zsmul, smul_smul, ← mul_pow]
          rw [show ((-1 : ℤ) * -1) = 1 from by norm_num, one_pow, one_smul]
          simp only [Category.assoc, tensorHom_id, associator_inv_naturality_middle_assoc,
            ← comp_whiskerRight_assoc, id_tensorHom]
          rw [← whiskerLeft_comp_assoc (K.X i) (dIso i).inv (dIso i).hom,
            Iso.inv_hom_id (dIso i)]
          rw [whiskerLeft_id, Category.id_comp, comp_whiskerRight]
          simp only [Category.assoc]
          simp only [reassoc_of% htri]
    · refine Eq.trans (Finset.sum_congr rfl fun t ht => htermF t ht) ?_
      have hzero : ∀ t ∈ (Finset.Icc a b).attach,
          ((-1 : ℤ) ^ t.1.natAbs) • ((K.X i ◁ unit₀.hom) ≫
            (K.X i ◁ @ExactPairing.coevaluation A _ _ (dual.obj (op (K.X t.1))) (K.X t.1)
              (hterm t.1 (Finset.mem_Icc.mp t.2).1 (Finset.mem_Icc.mp t.2).2)) ≫
            (K.X i ◁ ((dIso t.1).inv ⊗ₘ 𝟙 (K.X t.1))) ≫
            (α_ (K.X i) (D.X (-t.1)) (K.X t.1)).inv ≫
            ((ιTensorObj K D i (-t.1) (i - t.1) (by ring) ≫ eval.f (i - t.1)) ▷ K.X t.1) ≫
            GradedObject.Monoidal.ιTensorObj I.X K.X (i - t.1) t.1 i (by ring)) = 0 := by
        intro t ht
        have htne : t.1 ≠ i := by
          intro hcon
          exact hib ⟨hcon ▸ (Finset.mem_Icc.mp t.2).1, hcon ▸ (Finset.mem_Icc.mp t.2).2⟩
        have hev : eval.f (i - t.1) = 0 :=
          (isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ A) (i - t.1) (by
            intro h
            exact htne (eq_of_sub_eq_zero h).symm)).eq_of_tgt _ _
        simp [hev]
      rw [Finset.sum_eq_zero hzero]
      have hzK : IsZero (K.X i) := hK i (by omega)
      have hz : IsZero (K.X i ⊗ I.X 0) := Functor.map_isZero (tensorRight (I.X 0)) hzK
      exact (hz.eq_of_src _ _).symm
  · have hzI : IsZero (I.X j) :=
      isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ A) j hj
    have hz : IsZero (K.X i ⊗ I.X j) :=
      Functor.map_isZero (tensorLeft (K.X i)) hzI
    exact hz.eq_of_src _ _

end HodgeAtoms
