module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import TauCeti.CategoryTheory.Monoidal.Rigid.Braided
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_q_exact_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.bounded_above_flat

public noncomputable section

open CategoryTheory MonoidalCategory

set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u w

/-- For a bounded complex of finite locally free modules, every term has invertible dual-tensor
comparison, and the complex and its signed termwise dual are K-flat with flat terms. -/
theorem boundedFiniteLocallyFree_dual_flat
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (_hK : ∀ i, (i < a ∨ b < i) → IsZero (K.X i))
    (_hKfree : ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (K.X i)) :
    (∀ i, IsIso (TauCeti.dualTensorIhom (K.X i))) ∧
      (K.IsKFlat ∧ ∀ i, Flat R (K.X i)) ∧
      (((sheafCochainDual R).obj (op K)).IsKFlat ∧
        ∀ i, Flat R (((sheafCochainDual R).obj (op K)).X i)) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  have hihom : ∀ M : A, IsZero M → ∀ N : A, IsZero ((ihom M).obj N) := by
    intro M hM N
    rw [IsZero.iff_id_eq_zero]
    apply MonoidalClosed.uncurry_injective
    exact ((tensorRight _).map_isZero hM).eq_of_src _ _
  have hzero : ∀ M : A, IsZero M → IsIso (TauCeti.dualTensorIhom M) := by
    intro M hM
    rw [NatTrans.isIso_iff_isIso_app]
    intro Z
    have hs : IsZero (((ihom M).obj (𝟙_ A)) ⊗ Z) :=
      (tensorRight Z).map_isZero (hihom M hM _)
    have ht : IsZero ((ihom M).obj Z) := hihom M hM Z
    have e : (TauCeti.dualTensorIhom M).app Z = (hs.iso ht).hom := hs.eq_of_src _ _
    rw [e]
    infer_instance
  have hdual : ∀ i, IsIso (TauCeti.dualTensorIhom (K.X i)) := by
    intro i
    by_cases h : i < a ∨ b < i
    · exact hzero _ (_hK i h)
    · push Not at h
      exact isIso_dualTensorIhom_of_isFiniteLocallyFree R _ (_hKfree i h.1 h.2)
  have hflat : ∀ {X Y : A}, ExactPairing X Y → Flat R X := by
    intro X Y p
    have adj₁ := tensorLeftAdjunction X Y
    have adj₂ := @tensorLeftAdjunction _ _ _ Y X (CategoryTheory.BraidedCategory.exactPairing_swap X Y)
    have := adj₁.isRightAdjoint
    have := adj₂.isLeftAdjoint
    exact ⟨inferInstance, inferInstance⟩
  have hpair : ∀ i, ExactPairing ((ihom (K.X i)).obj (𝟙_ A)) (K.X i) := by
    intro i
    have := hdual i
    exact TauCeti.exactPairingOfIsIsoDualTensorIhom
  have hKf : ∀ i, Flat R (K.X i) := fun i =>
    @hflat _ _ (@CategoryTheory.BraidedCategory.exactPairing_swap _ _ _ _ _ _ (hpair i))
  have hFlatIso : ∀ {X Y : A}, (X ≅ Y) → Flat R X → Flat R Y := by
    intro X Y e hX
    let η : tensorLeft X ≅ tensorLeft Y :=
      NatIso.ofComponents (fun Z => whiskerRightIso e Z)
        (fun f => by simp [whisker_exchange])
    have h₁ : PreservesFiniteLimits (tensorLeft X) := hX.1
    have h₂ : PreservesFiniteColimits (tensorLeft X) := hX.2
    exact ⟨preservesFiniteLimits_of_natIso η, preservesFiniteColimits_of_natIso η⟩
  have eD : ∀ i, ((sheafCochainDual R).obj (op K)).X i ≅ (ihom (K.X (-i))).obj (𝟙_ A) :=
    fun i => CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
  have hDf : ∀ i, Flat R (((sheafCochainDual R).obj (op K)).X i) := fun i =>
    hFlatIso (eD i).symm (hflat (hpair (-i)))
  have hKk : CochainComplex.IsKFlat K :=
    FlatKResolution.bounded_above_flat R K b (fun i hi => _hK i (Or.inr hi)) hKf
  have hDk : CochainComplex.IsKFlat ((sheafCochainDual R).obj (op K)) :=
    FlatKResolution.bounded_above_flat R _ (-a)
      (fun i hi => (hihom _ (_hK (-i) (Or.inl (by omega))) _).of_iso (eD i)) hDf
  exact ⟨hdual, ⟨hKk, hKf⟩, ⟨hDk, hDf⟩⟩

/-- The exact pairing in the derived category of a bounded finite locally free complex with its
signed sheaf-Hom dual, induced by the pairing of cochain complexes. -/
@[instance_reducible]
def derivedQExactPairingOfBoundedFiniteLocallyFree
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (_hK : ∀ i, (i < a ∨ b < i) → IsZero (K.X i))
    (_hKfree : ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (K.X i)) :
    letI := derived_monoidal_structure R
    ExactPairing (DerivedCategory.Q.obj ((sheafCochainDual R).obj (op K)))
      (DerivedCategory.Q.obj K) :=
  have hf := boundedFiniteLocallyFree_dual_flat R K a b _hK _hKfree
  derivedQExactPairing R _ K hf.2.2.1 hf.2.2.2 hf.2.1.1 hf.2.1.2
    (boundedCochainDualExactPairing R K a b _hK (fun i _ _ => hf.1 i))

/-- A bounded finite locally free cochain complex and its signed sheaf-Hom dual form an exact
pairing in the derived category. -/
@[blueprint "derived_q_exact_pairing_of_bounded_finite_locally_free"]
theorem derivedQ_exactPairing_of_bounded_finite_locally_free
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (_hK : ∀ i, (i < a ∨ b < i) → IsZero (K.X i))
    (_hKfree : ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (K.X i)) :
    letI := derived_monoidal_structure R
    Nonempty (ExactPairing (DerivedCategory.Q.obj ((sheafCochainDual R).obj (op K)))
      (DerivedCategory.Q.obj K)) :=
  ⟨derivedQExactPairingOfBoundedFiniteLocallyFree R K a b _hK _hKfree⟩

/-- A bounded finite locally free cochain complex computes its derived internal-Hom dual
by the signed ordinary sheaf-Hom differential. -/
@[blueprint "derived_sheaf_dual_of_bounded_finite_locally_free"]
def derivedSheafDual_of_bounded_finite_locally_free
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (_hK : ∀ i, (i < a ∨ b < i) → IsZero (K.X i))
    (_hKfree : ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (K.X i)) :
    letI := derived_monoidal_structure R
    letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derivedSheafMonoidalClosedData R
    ((CategoryTheory.MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (op (DerivedCategory.Q.obj K)) ≅
      DerivedCategory.Q.obj ((sheafCochainDual R).obj (op K)) := by
  let := derived_monoidal_structure R
  let : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
    derivedSheafMonoidalClosedData R
  let hp : ExactPairing (DerivedCategory.Q.obj ((sheafCochainDual R).obj (op K)))
      (DerivedCategory.Q.obj K) :=
    derivedQExactPairingOfBoundedFiniteLocallyFree R K a b _hK _hKfree
  let := hp
  exact TauCeti.ihomUnitIso _ (DerivedCategory.Q.obj K)

/-- The derived dual of a bounded finite locally free complex is computed by the termwise
evaluation: on the derived tensor product of `K` with its signed dual, the evaluation of the
derived internal Hom is the localization of the cochain map with components `(-1)^i` times the
evaluation of the internal Hom in degree `i`. This determines the isomorphism. -/
theorem derivedSheafDual_of_bounded_finite_locally_free_evaluation
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (_hK : ∀ i, (i < a ∨ b < i) → IsZero (K.X i))
    (_hKfree : ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (K.X i)) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let D := (sheafCochainDual R).obj (op K)
    let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
    let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
    let dual := (MonoidalClosed.internalHom.flip).obj (𝟙_ A)
    let dIso : ∀ i, D.X (-i) ≅ dual.obj (op (K.X i)) := fun i ↦
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
        (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI := derived_monoidal_structure R
    letI : MonoidalClosed (DerivedCategory A) := derivedSheafMonoidalClosedData R
    let unitIso : 𝟙_ (DerivedCategory A) ≅ DerivedCategory.Q.obj I :=
      (DerivedCategory.quotientCompQhIso A).app I
    ∀ (eval : HomologicalComplex.tensorObj K D ⟶ I), (∀ i,
      HomologicalComplex.ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ eval.f 0 ≫ unit₀.hom =
        ((-1 : ℤ) ^ i.natAbs) •
          ((𝟙 (K.X i) ⊗ₘ (dIso i).hom) ≫ (CategoryTheory.ihom.ev (K.X i)).app (𝟙_ A))) →
      ∀ (hKflat : K.IsKFlat ∧ ∀ i, Flat R (K.X i)) (hDflat : D.IsKFlat ∧ ∀ i, Flat R (D.X i)),
        DerivedCategory.Q.obj K ◁
            (derivedSheafDual_of_bounded_finite_locally_free R K a b _hK _hKfree).inv ≫
          (ihom.ev (DerivedCategory.Q.obj K)).app (𝟙_ (DerivedCategory A)) =
        (ringedSiteDerivedFlatTensorIso R K D hKflat hDflat).hom ≫
          DerivedCategory.Q.map eval ≫ unitIso.inv := by
  intro A D I unit₀ dual dIso unitIso eval heval hKflat hDflat
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  letI : MonoidalClosed (DerivedCategory A) := derivedSheafMonoidalClosedData R
  letI hp := derivedQExactPairingOfBoundedFiniteLocallyFree R K a b _hK _hKfree
  have h := TauCeti.whiskerLeft_ihomUnitIso_inv_comp_ev
    (DerivedCategory.Q.obj D) (DerivedCategory.Q.obj K)
  refine Eq.trans h ?_
  have hd := (boundedFiniteLocallyFree_dual_flat R K a b _hK _hKfree).1
  have h₁ := derivedQExactPairing_evaluation R D K hDflat.1 hDflat.2 hKflat.1 hKflat.2
    (boundedCochainDualExactPairing R K a b _hK (fun i _ _ => hd i))
  have h₂ := boundedCochainDualExactPairing_evaluation_eq R K a b _hK (fun i _ _ => hd i)
    eval heval
  exact h₁.trans (congrArg (fun e : HomologicalComplex.tensorObj K D ⟶ I =>
    (ringedSiteDerivedFlatTensorIso R K D hKflat hDflat).hom ≫
      DerivedCategory.Q.map e ≫ unitIso.inv) h₂)

end HodgeAtoms
