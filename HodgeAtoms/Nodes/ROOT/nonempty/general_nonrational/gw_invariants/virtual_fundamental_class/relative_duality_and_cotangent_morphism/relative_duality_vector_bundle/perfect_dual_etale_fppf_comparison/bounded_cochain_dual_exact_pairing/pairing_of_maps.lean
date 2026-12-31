module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing.triangle_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing.triangle_two

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms

universe u

/-- The chain maps with the signed termwise evaluation and coevaluation components satisfy the
two triangle identities, so they define an exact pairing. -/
@[blueprint "bounded_cochain_dual_pairing_of_maps"]
theorem boundedCochainDual_exactPairing_of_maps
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
    ∃ P : ExactPairing D K, P.evaluation' = eval ∧ P.coevaluation' = coeval := by
  intro A D I unit₀ dual dIso hterm eval coeval hcomponents
  have h1 : K ◁ coeval ≫ (α_ K D K).inv ≫ eval ▷ K = (ρ_ K).hom ≫ (λ_ K).inv :=
    boundedCochainDual_triangleOne (R := R) (K := K) (a := a) (b := b) hK hdual eval coeval hcomponents
  have h2 : coeval ▷ D ≫ (α_ D K D).hom ≫ D ◁ eval = (λ_ D).hom ≫ (ρ_ D).inv :=
    boundedCochainDual_triangleTwo (R := R) (K := K) (a := a) (b := b) hK hdual eval coeval hcomponents
  exact ⟨{ coevaluation' := coeval
           evaluation' := eval
           coevaluation_evaluation' := h1
           evaluation_coevaluation' := h2 }, rfl, rfl⟩

end HodgeAtoms
