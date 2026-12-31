module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing.evaluation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing.coevaluation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing.pairing_of_maps

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- There is an exact pairing of a bounded complex with its signed termwise dual whose
evaluation is, on the summand of degrees `i` and `-i`, `(-1)^i` times the evaluation of the
internal Hom. -/
private theorem exists_boundedCochainDualExactPairing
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
    ∃ (P : ExactPairing D K) (eval : HomologicalComplex.tensorObj K D ⟶ I),
      P.evaluation' = eval ∧ ∀ i,
      ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ eval.f 0 ≫ unit₀.hom =
        ((-1 : ℤ) ^ i.natAbs) •
          ((𝟙 (K.X i) ⊗ₘ (dIso i).hom) ≫ (CategoryTheory.ihom.ev (K.X i)).app (𝟙_ A)) := by
  intro A D I unit₀ dual dIso
  obtain ⟨eval, heval⟩ := boundedCochainDual_evaluationMap R K
  obtain ⟨coeval, hcoeval⟩ := boundedCochainDual_coevaluationMap R K a b hK hdual
  obtain ⟨P, hP, _⟩ := boundedCochainDual_exactPairing_of_maps R K a b hK hdual eval coeval
    ⟨by
      intro i hi hib
      have h := heval i
      have : IsIso (TauCeti.dualTensorIhom (K.X i)) := hdual i hi hib
      rw [← TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation] at h
      exact h, hcoeval⟩
  exact ⟨P, eval, hP, heval⟩

/-- The exact pairing of a bounded cochain complex with its signed termwise dual. It is the
pairing whose evaluation has the signed termwise evaluations as components; see
`boundedCochainDualExactPairing_evaluation_eq`. -/
@[no_expose, instance_reducible]
def boundedCochainDualExactPairing
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hK : ∀ i, (i < a ∨ b < i) → IsZero (K.X i))
    (hdual : ∀ i, a ≤ i → i ≤ b → IsIso (TauCeti.dualTensorIhom (K.X i))) :
    ExactPairing ((sheafCochainDual R).obj (op K)) K :=
  (exists_boundedCochainDualExactPairing R K a b hK hdual).choose

/-- On the summand of degrees `i` and `-i`, the evaluation of the pairing of a bounded complex
with its signed termwise dual is `(-1)^i` times the evaluation of the internal Hom. -/
theorem boundedCochainDualExactPairing_evaluation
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
    let eval : HomologicalComplex.tensorObj K D ⟶ I :=
      (boundedCochainDualExactPairing R K a b hK hdual).evaluation'
    ∀ i,
      ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ eval.f 0 ≫ unit₀.hom =
        ((-1 : ℤ) ^ i.natAbs) •
          ((𝟙 (K.X i) ⊗ₘ (dIso i).hom) ≫ (CategoryTheory.ihom.ev (K.X i)).app (𝟙_ A)) := by
  intro A D I unit₀ dual dIso eval
  obtain ⟨e, he, h⟩ := (exists_boundedCochainDualExactPairing R K a b hK hdual).choose_spec
  have he' : eval = e := he
  rw [he']
  exact h

/-- A map from the tensor product of a complex with its signed dual to the unit complex is
determined by its components on the summands of degrees `i` and `-i`. -/
theorem sheafCochainDual_evaluation_ext
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let D := (sheafCochainDual R).obj (op K)
    let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
    ∀ (φ ψ : HomologicalComplex.tensorObj K D ⟶ I),
      (∀ i, ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ φ.f 0 =
        ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ ψ.f 0) → φ = ψ := by
  intro A D I φ ψ h
  apply HomologicalComplex.to_single_hom_ext
  apply mapBifunctor.hom_ext
  intro i j hij
  change i + j = 0 at hij
  obtain rfl : j = -i := by omega
  exact h i

/-- The pairing of a bounded complex with its signed termwise dual has the only evaluation with
the signed termwise evaluations as components. In particular it does not depend on the bounds. -/
theorem boundedCochainDualExactPairing_evaluation_eq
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
    ∀ (eval : HomologicalComplex.tensorObj K D ⟶ I), (∀ i,
      ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ eval.f 0 ≫ unit₀.hom =
        ((-1 : ℤ) ^ i.natAbs) •
          ((𝟙 (K.X i) ⊗ₘ (dIso i).hom) ≫ (CategoryTheory.ihom.ev (K.X i)).app (𝟙_ A))) →
      (boundedCochainDualExactPairing R K a b hK hdual).evaluation' = eval := by
  intro A D I unit₀ dual dIso eval heval
  apply sheafCochainDual_evaluation_ext R K
  intro i
  have h := (boundedCochainDualExactPairing_evaluation R K a b hK hdual i).trans (heval i).symm
  rw [← Category.assoc, ← Category.assoc] at h
  exact (cancel_mono unit₀.hom).1 h

/-- A bounded cochain complex whose terms in the bounds have invertible dual-tensor comparison
is paired with its signed termwise dual, for the native total tensor of cochain complexes. -/
@[blueprint "bounded_cochain_dual_exact_pairing"]
theorem boundedCochainDual_exactPairing
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hK : ∀ i, (i < a ∨ b < i) → IsZero (K.X i))
    (hdual : ∀ i, a ≤ i → i ≤ b → IsIso (TauCeti.dualTensorIhom (K.X i))) :
    Nonempty (ExactPairing ((sheafCochainDual R).obj (op K)) K) :=
  ⟨boundedCochainDualExactPairing R K a b hK hdual⟩

end HodgeAtoms
