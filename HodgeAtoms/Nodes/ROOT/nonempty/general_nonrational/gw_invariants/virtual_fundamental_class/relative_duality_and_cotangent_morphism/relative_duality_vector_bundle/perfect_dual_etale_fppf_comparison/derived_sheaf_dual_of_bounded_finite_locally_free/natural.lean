module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing.evaluation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
import TauCeti.Algebra.Homology.Monoidal.Summand

/-!
# Naturality of the derived dual of a bounded finite locally free complex

The computation of the derived dual by the signed termwise dual is natural in the complex: both
composites are determined by evaluation, and the signed termwise evaluation is dinatural.
-/

public noncomputable section

set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u w

/-- Isomorphisms from internal Homs into the unit are natural when their evaluations are
dinatural. -/
private theorem ihomUnit_iso_natural {C : Type*} [Category* C] [MonoidalCategory C]
    [MonoidalClosed C] {D Y D' Y' : C} (e : (ihom Y).obj (𝟙_ C) ≅ D)
    (e' : (ihom Y').obj (𝟙_ C) ≅ D') (g : Y ⟶ Y') (g' : D' ⟶ D)
    (h : Y ◁ g' ≫ Y ◁ e.inv ≫ (ihom.ev Y).app (𝟙_ C) =
      g ▷ D' ≫ Y' ◁ e'.inv ≫ (ihom.ev Y').app (𝟙_ C)) :
    (pre g).app (𝟙_ C) ≫ e.hom = e'.hom ≫ g' := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, h,
    id_tensor_pre_app_comp_ev, whisker_exchange_assoc]

/-- Evaluation of internal Homs is dinatural along a square with precomposition. -/
private theorem whiskerLeft_comp_ev_of_comp_eq_pre {C : Type*} [Category* C] [MonoidalCategory C]
    [MonoidalClosed C] {X Y A B W : C} (f : X ⟶ Y) (m : B ⟶ A) (a : A ⟶ (ihom X).obj W)
    (b : B ⟶ (ihom Y).obj W) (h : m ≫ a = b ≫ (pre f).app W) :
    X ◁ m ≫ X ◁ a ≫ (ihom.ev X).app W = f ▷ B ≫ Y ◁ b ≫ (ihom.ev Y).app W := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, id_tensor_pre_app_comp_ev, whisker_exchange_assoc]

/-- Two naturality squares over a functor glue along a common corner. -/
private theorem map_naturality_squares_glue {A B : Type*} [Category* A] [Category* B] (Q : A ⥤ B)
    {T₀ T₁ T₂ E : A} {P S₁ S₂ V : B} (m₁ : T₀ ⟶ T₁) (m₂ : T₀ ⟶ T₂) (e₁ : T₁ ⟶ E) (e₂ : T₂ ⟶ E)
    (a : P ⟶ S₁) (b : P ⟶ S₂) (t₀ : P ⟶ Q.obj T₀) (t₁ : S₁ ⟶ Q.obj T₁) (t₂ : S₂ ⟶ Q.obj T₂)
    (v : Q.obj E ⟶ V) (h₁ : a ≫ t₁ = t₀ ≫ Q.map m₁) (h₂ : b ≫ t₂ = t₀ ≫ Q.map m₂)
    (h : m₁ ≫ e₁ = m₂ ≫ e₂) :
    a ≫ t₁ ≫ Q.map e₁ ≫ v = b ≫ t₂ ≫ Q.map e₂ ≫ v := by
  rw [← Category.assoc, h₁, ← Category.assoc b, h₂, Category.assoc, Category.assoc,
    ← Q.map_comp_assoc, ← Q.map_comp_assoc, h]

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- The signed termwise evaluation of a complex on its signed dual is dinatural. -/
theorem sheafCochainDual_evaluation_dinatural
    {K L : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (f : K ⟶ L) :
    let dual := (MonoidalClosed.internalHom.flip).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
    let dIso : ∀ (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (i : ℤ),
        ((sheafCochainDual R).obj (op K)).X (-i) ≅ dual.obj (op (K.X i)) := fun K i ↦
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
        (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
    ∀ (eK : HomologicalComplex.tensorObj K ((sheafCochainDual R).obj (op K)) ⟶
        HomologicalComplex.tensorUnit (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ))
      (eL : HomologicalComplex.tensorObj L ((sheafCochainDual R).obj (op L)) ⟶
        HomologicalComplex.tensorUnit (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)),
      (∀ i,
      HomologicalComplex.ιTensorObj K ((sheafCochainDual R).obj (op K)) i (-i) 0 (add_neg_cancel i) ≫
          eK.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom =
        ((-1 : ℤ) ^ i.natAbs) •
          ((𝟙 (K.X i) ⊗ₘ (dIso K i).hom) ≫ (ihom.ev (K.X i)).app (𝟙_ _))) →
      (∀ i,
      HomologicalComplex.ιTensorObj L ((sheafCochainDual R).obj (op L)) i (-i) 0 (add_neg_cancel i) ≫
          eL.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom =
        ((-1 : ℤ) ^ i.natAbs) •
          ((𝟙 (L.X i) ⊗ₘ (dIso L i).hom) ≫ (ihom.ev (L.X i)).app (𝟙_ _))) →
      HomologicalComplex.tensorHom (𝟙 K) ((sheafCochainDual R).map f.op) ≫ eK =
        HomologicalComplex.tensorHom f (𝟙 ((sheafCochainDual R).obj (op L))) ≫ eL := by
  intro dual dIso eK eL heK heL
  apply HomologicalComplex.to_single_hom_ext
  rw [← cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom]
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  change i + j = 0 at hij
  obtain rfl : j = -i := by omega
  have hK := heK i
  have hL := heL i
  have hn := sheafCochainDual_map_degree R f i
  dsimp only at hK hL hn
  change HomologicalComplex.ιTensorObj K _ i (-i) 0 _ ≫
      ((HomologicalComplex.tensorHom _ _).f 0 ≫ eK.f 0) ≫ _ =
    HomologicalComplex.ιTensorObj K _ i (-i) 0 _ ≫
      ((HomologicalComplex.tensorHom _ _).f 0 ≫ eL.f 0) ≫ _
  rw [Category.assoc, Category.assoc, ← Category.assoc, HomologicalComplex.ι_tensorHom,
    ← Category.assoc (HomologicalComplex.ιTensorObj K _ i (-i) 0 _),
    HomologicalComplex.ι_tensorHom, Category.assoc, Category.assoc]
  refine (congrArg (fun t => (_ ⊗ₘ _) ≫ t) hK).trans (Eq.trans ?_
    (congrArg (fun t => (_ ⊗ₘ _) ≫ t) hL).symm)
  simp only [Preadditive.comp_zsmul]
  congr 1
  simp only [HomologicalComplex.id_f, id_tensorHom, tensorHom_id]
  exact whiskerLeft_comp_ev_of_comp_eq_pre _ _ _ _ hn

/-- The computation of the derived dual of a bounded finite locally free complex by its signed
termwise dual is natural in the complex. -/
theorem derivedSheafDual_of_bounded_finite_locally_free_naturality
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    {K L : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (f : K ⟶ L) (a b : ℤ)
    (hK : ∀ i, (i < a ∨ b < i) → IsZero (K.X i))
    (hKf : ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (K.X i))
    (hL : ∀ i, (i < a ∨ b < i) → IsZero (L.X i))
    (hLf : ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (L.X i)) :
    letI := derived_monoidal_structure R
    letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derivedSheafMonoidalClosedData R
    ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))))).map
          (DerivedCategory.Q.map f).op ≫
        (derivedSheafDual_of_bounded_finite_locally_free R K a b hK hKf).hom =
      (derivedSheafDual_of_bounded_finite_locally_free R L a b hL hLf).hom ≫
        DerivedCategory.Q.map ((sheafCochainDual R).map f.op) := by
  let := derived_monoidal_structure R
  let : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
    derivedSheafMonoidalClosedData R
  have hk := (boundedFiniteLocallyFree_dual_flat R K a b hK hKf).2
  have hl := (boundedFiniteLocallyFree_dual_flat R L a b hL hLf).2
  obtain ⟨eK, heK⟩ := boundedCochainDual_evaluationMap R K
  obtain ⟨eL, heL⟩ := boundedCochainDual_evaluationMap R L
  have cK := derivedSheafDual_of_bounded_finite_locally_free_evaluation R K a b hK hKf eK heK
    hk.1 hk.2
  have cL := derivedSheafDual_of_bounded_finite_locally_free_evaluation R L a b hL hLf eL heL
    hl.1 hl.2
  have n₁ := ringedSiteDerivedFlatTensorIso_naturality R (𝟙 K) ((sheafCochainDual R).map f.op)
    hk.1 hl.2 hk.1 hk.2
  have n₂ := ringedSiteDerivedFlatTensorIso_naturality R f
    (𝟙 ((sheafCochainDual R).obj (op L))) hk.1 hl.2 hl.1 hl.2
  rw [CategoryTheory.Functor.map_id, id_tensorHom] at n₁
  rw [CategoryTheory.Functor.map_id, tensorHom_id] at n₂
  refine ihomUnit_iso_natural _ _ (DerivedCategory.Q.map f)
    (DerivedCategory.Q.map ((sheafCochainDual R).map f.op)) ?_
  refine (congrArg (fun t => _ ◁ _ ≫ t) cK).trans (Eq.trans ?_
    (congrArg (fun t => _ ▷ _ ≫ t) cL).symm)
  exact map_naturality_squares_glue DerivedCategory.Q _ _ _ _ _ _ _ _ _ _ n₁ n₂
    (sheafCochainDual_evaluation_dinatural R f eK eL heK heL)

end HodgeAtoms
