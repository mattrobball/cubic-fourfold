module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.flat_roof
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing.evaluation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free.natural

/-! # Existence, uniqueness and naturality of evaluation maps to derived duals -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms.Stack

universe u w

/-- Two maps into duals correspond under precomposition if their pairings agree after the same
isomorphism. -/
private theorem comp_eq_comp_pre_of_pairing {A : Type*} [Category* A] [MonoidalCategory A]
    [MonoidalClosed A] {X X' N N' P₀ D₀ : A} (a : P₀ ⟶ X') (b : D₀ ⟶ N) (ha : IsIso a)
    (hb : IsIso b) (φ : X' ⟶ X) (δ : N ⟶ N') (e : N ⟶ (ihom X).obj (𝟙_ A))
    (e' : N' ⟶ (ihom X').obj (𝟙_ A)) {a' : P₀ ⟶ X} {b' : D₀ ⟶ N'} (ha' : a' = a ≫ φ)
    (hb' : b' = b ≫ δ) (h : (a ⊗ₘ b') ≫ uncurry e' = (a' ⊗ₘ b) ≫ uncurry e) :
    δ ≫ e' = e ≫ (pre φ).app (𝟙_ A) := by
  subst ha' hb'
  apply uncurry_injective
  rw [← cancel_epi (a ⊗ₘ b)]
  have h₁ : uncurry (δ ≫ e') = X' ◁ δ ≫ uncurry e' := uncurry_natural_left _ _
  have h₂ : uncurry (e ≫ (pre φ).app (𝟙_ A)) = φ ▷ N ≫ uncurry e := by
    rw [uncurry_eq, uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      id_tensor_pre_app_comp_ev, whisker_exchange_assoc]
  rw [h₁, h₂, ← Category.assoc, ← Category.assoc, ← id_tensorHom, ← tensorHom_id,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.comp_id]
  exact h

/-- The evaluation pairing does not change when the dualized object is renamed. -/
theorem ihom_ev_eqToHom {A : Type*} [Category* A] [MonoidalCategory A] [MonoidalClosed A]
    {Y Y' N : A} (h : Y' = Y) (t : N ≅ ((internalHom.flip).obj (𝟙_ A)).obj (op Y')) :
    (eqToHom h.symm ⊗ₘ t.hom) ≫ (ihom.ev Y').app (𝟙_ A) =
      (𝟙 Y ⊗ₘ (t ≪≫ (((internalHom.flip).obj (𝟙_ A)).mapIso (eqToIso h).op).symm).hom) ≫
        (ihom.ev Y).app (𝟙_ A) := by
  subst h
  simp

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- The signed termwise evaluation of a complex on its signed dual is dinatural, on maps from
other complexes. -/
private theorem evaluation_dinatural
    {P P' P₀ D₀ : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (φ : P' ⟶ P)
    (p : P₀ ⟶ P') (d : D₀ ⟶ (sheafCochainDual R).obj (op P)) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
    ∀ (ev : HomologicalComplex.tensorObj P ((sheafCochainDual R).obj (op P)) ⟶ I)
      (ev' : HomologicalComplex.tensorObj P' ((sheafCochainDual R).obj (op P')) ⟶ I)
      (_ : ∀ i : ℤ,
        let e : P.X i ⟶ P.X (-(-i)) := eqToHom (congrArg P.X (neg_neg i).symm)
        let dualTerm : ((sheafCochainDual R).obj (op P)).X (-i) ≅ (ihom (P.X (-(-i)))).obj (𝟙_ A) :=
          CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)
        HomologicalComplex.ιTensorObj P _ i (-i) 0 (add_neg_cancel i) ≫ ev.f 0 ≫ unit₀.hom =
          (((-1 : ℤ) ^ i.natAbs) • ((e ⊗ₘ dualTerm.hom) ≫
            (ihom.ev (P.X (-(-i)))).app (𝟙_ A))))
      (_ : ∀ i : ℤ,
        let e : P'.X i ⟶ P'.X (-(-i)) := eqToHom (congrArg P'.X (neg_neg i).symm)
        let dualTerm : ((sheafCochainDual R).obj (op P')).X (-i) ≅
            (ihom (P'.X (-(-i)))).obj (𝟙_ A) :=
          CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)
        HomologicalComplex.ιTensorObj P' _ i (-i) 0 (add_neg_cancel i) ≫ ev'.f 0 ≫ unit₀.hom =
          (((-1 : ℤ) ^ i.natAbs) • ((e ⊗ₘ dualTerm.hom) ≫
            (ihom.ev (P'.X (-(-i)))).app (𝟙_ A)))),
      HomologicalComplex.tensorHom p (d ≫ (sheafCochainDual R).map φ.op) ≫ ev' =
        HomologicalComplex.tensorHom (p ≫ φ) d ≫ ev := by
  intro A I unit₀ ev ev' hev hev'
  let _ : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  have h := sheafCochainDual_evaluation_dinatural R φ ev' ev
    (fun i => (hev' i).trans (congrArg (fun t => ((-1 : ℤ) ^ i.natAbs) • t)
      (ihom_ev_eqToHom (congrArg P'.X (Int.neg_neg i)) _)))
    (fun i => (hev i).trans (congrArg (fun t => ((-1 : ℤ) ^ i.natAbs) • t)
      (ihom_ev_eqToHom (congrArg P.X (Int.neg_neg i)) _)))
  have h₁ : HomologicalComplex.tensorHom (p ≫ 𝟙 P') (d ≫ (sheafCochainDual R).map φ.op) =
      HomologicalComplex.tensorHom p d ≫
        HomologicalComplex.tensorHom (𝟙 P') ((sheafCochainDual R).map φ.op) :=
    HomologicalComplex.mapBifunctorMap_comp (F := curriedTensor A) (c := ComplexShape.up ℤ) _ _ _ _
  have h₂ : HomologicalComplex.tensorHom (p ≫ φ) (d ≫ 𝟙 _) =
      HomologicalComplex.tensorHom p d ≫
        HomologicalComplex.tensorHom φ (𝟙 ((sheafCochainDual R).obj (op P))) :=
    HomologicalComplex.mapBifunctorMap_comp (F := curriedTensor A) (c := ComplexShape.up ℤ) _ _ _ _
  rw [Category.comp_id] at h₁ h₂
  rw [h₁, h₂, Category.assoc, Category.assoc, h]

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]

/-- Evaluation maps from signed duals to derived duals are natural in the complex. -/
theorem isDerivedCochainDualEvaluation_naturality
    {P P' : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (φ : P' ⟶ P) :
    letI := derived_monoidal_structure R
    letI := (derivedSheafMonoidalClosed R).some
    let Q := DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))
    ∀ (e : Q.obj ((sheafCochainDual R).obj (op P)) ⟶ (ihom (Q.obj P)).obj (𝟙_ _))
      (_ : isDerivedCochainDualEvaluation R P e)
      (e' : Q.obj ((sheafCochainDual R).obj (op P')) ⟶ (ihom (Q.obj P')).obj (𝟙_ _))
      (_ : isDerivedCochainDualEvaluation R P' e'),
      Q.map ((sheafCochainDual R).map φ.op) ≫ e' = e ≫ (pre (Q.map φ)).app (𝟙_ _) := by
  intro Q e he e' he'
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let _ := derived_monoidal_structure R
  let _ := (derivedSheafMonoidalClosed R).some
  let _ : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  obtain ⟨ev, -, D₀, -, d, -, hd, -, hdi, hev, -⟩ :=
    Eq.mp (isDerivedCochainDualEvaluation_eq R P e) he
  obtain ⟨ev', P₀, -, p, -, hp, -, hpi, -, hev', -⟩ :=
    Eq.mp (isDerivedCochainDualEvaluation_eq R P' e') he'
  have h₁ := isDerivedCochainDualEvaluation_pairing R P' e' he' P₀ D₀ hp hd p
    (d ≫ (sheafCochainDual R).map φ.op) ev' hev'
  have h₂ := isDerivedCochainDualEvaluation_pairing R P e he P₀ D₀ hp hd (p ≫ φ) d ev hev
  have h₃ := evaluation_dinatural R φ p d ev ev' hev hev'
  exact comp_eq_comp_pre_of_pairing (Q.map p) (Q.map d) hpi hdi (Q.map φ) _ e e'
    (Q.map_comp p φ) (Q.map_comp d _)
    (h₁.trans (.trans (congrArg (fun t => _ ≫ Q.map t ≫ _) h₃) h₂.symm))

/-- There is only one evaluation map from the signed dual of a complex to its derived dual. -/
theorem isDerivedCochainDualEvaluation_unique
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :
    letI := derived_monoidal_structure R
    letI := (derivedSheafMonoidalClosed R).some
    let Q := DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))
    ∀ (e e' : Q.obj ((sheafCochainDual R).obj (op P)) ⟶ (ihom (Q.obj P)).obj (𝟙_ _))
      (_ : isDerivedCochainDualEvaluation R P e) (_ : isDerivedCochainDualEvaluation R P e'),
      e = e' := by
  intro Q e e' he he'
  let _ := derived_monoidal_structure R
  let _ := (derivedSheafMonoidalClosed R).some
  have h := isDerivedCochainDualEvaluation_naturality R (𝟙 P) e he e' he'
  have h₁ : Q.map ((sheafCochainDual R).map (𝟙 P).op) = 𝟙 _ := by
    rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have h₂ : (pre (Q.map (𝟙 P))).app (𝟙_ _) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, pre_id, NatTrans.id_app]
  exact ((congrArg (fun t => t ≫ e') h₁).trans (Category.id_comp e')).symm.trans
    (h.trans ((congrArg (fun t => e ≫ t) h₂).trans (Category.comp_id e))) |>.symm

/-- Every complex has an evaluation map from its signed dual to its derived dual. -/
theorem exists_isDerivedCochainDualEvaluation
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :
    ∃ e, isDerivedCochainDualEvaluation R P e := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let _ := derived_monoidal_structure R
  let _ := (derivedSheafMonoidalClosed R).some
  let _ : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  let Q := DerivedCategory.Q (C := A)
  let D := (sheafCochainDual R).obj (op P)
  have hid : ∀ K : CochainComplex A ℤ, IsIso (Q.map (𝟙 K)) := fun K => inferInstance
  obtain ⟨P₀, p, -, hp, hpi, -⟩ := exists_flat_roof R (𝟙 P) (𝟙 P) (hid P)
  obtain ⟨D₀, d, -, hd, hdi, -⟩ := exists_flat_roof R (𝟙 D) (𝟙 D) (hid D)
  obtain ⟨ev, hev⟩ := boundedCochainDual_evaluationMap R P
  let unitIso : 𝟙_ (DerivedCategory.{w} A) ≅ Q.obj (HomologicalComplex.tensorUnit A
      (ComplexShape.up ℤ)) :=
    (DerivedCategory.quotientCompQhIso A).app (HomologicalComplex.tensorUnit A (ComplexShape.up ℤ))
  let v := (ringedSiteDerivedFlatTensorIso R P₀ D₀ hp hd).hom ≫
    Q.map (HomologicalComplex.tensorHom p d ≫ ev) ≫ unitIso.inv
  have hpd : IsIso (Q.map p ⊗ₘ Q.map d) := inferInstance
  refine ⟨curry (inv (Q.map p ⊗ₘ Q.map d) ≫ v), ?_⟩
  refine Eq.mpr (isDerivedCochainDualEvaluation_eq R P _) ?_
  refine ⟨ev, P₀, D₀, p, d, hp, hd, hpi, hdi, fun i => ?_, ?_⟩
  · exact (hev i).trans (congrArg (fun t => ((-1 : ℤ) ^ i.natAbs) • t)
      (ihom_ev_eqToHom (congrArg P.X (Int.neg_neg i)) _).symm)
  · rw [uncurry_curry]
    exact IsIso.hom_inv_id_assoc _ _

end HodgeAtoms.Stack
