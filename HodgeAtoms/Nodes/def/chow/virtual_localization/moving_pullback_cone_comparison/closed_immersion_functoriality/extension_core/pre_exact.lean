module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_quasi_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import StacksFrontier.CategoryTheory.Monoidal.RigidShortExact
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms

variable {C : Type w} [SmallCategory.{w} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
set_option backward.isDefEq.respectTransparency false in
private theorem coneSpecialization_dualMate {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] [MonoidalClosed D] {A B : D} (f : A ⟶ B)
    [IsIso ((TauCeti.dualTensorIhom A).app A)] [IsIso ((TauCeti.dualTensorIhom B).app B)] :
    let _ : ExactPairing ((ihom A).obj (𝟙_ D)) A := TauCeti.exactPairingOfIsIsoDualTensorIhom
    let _ : ExactPairing ((ihom B).obj (𝟙_ D)) B := TauCeti.exactPairingOfIsIsoDualTensorIhom
    let _ : HasRightDual A := { rightDual := _, exact := BraidedCategory.exactPairing_swap ((ihom A).obj (𝟙_ D)) A }
    let _ : HasRightDual B := { rightDual := _, exact := BraidedCategory.exactPairing_swap ((ihom B).obj (𝟙_ D)) B }
    rightAdjointMate f = (pre f).app (𝟙_ D) := by
  intro ea eb da db
  apply Stacks.CategoryTheory.whiskerRight_comp_evaluation_injective
  rw [rightAdjointMate_comp_evaluation]
  have hB : ε_ B Bᘁ = (β_ ((ihom B).obj (𝟙_ D)) B).hom ≫ (ihom.ev B).app (𝟙_ D) :=
    congrArg ((β_ ((ihom B).obj (𝟙_ D)) B).hom ≫ ·)
      (TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation (Y := B))
  have hA : ε_ A Aᘁ = (β_ ((ihom A).obj (𝟙_ D)) A).hom ≫ (ihom.ev A).app (𝟙_ D) :=
    congrArg ((β_ ((ihom A).obj (𝟙_ D)) A).hom ≫ ·)
      (TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation (Y := A))
  rw [hB, hA]
  change _ ◁ f ≫ (β_ _ _).hom ≫ (ihom.ev B).app (𝟙_ D) =
    (pre f).app (𝟙_ D) ▷ A ≫ (β_ _ _).hom ≫ (ihom.ev A).app (𝟙_ D)
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc, id_tensor_pre_app_comp_ev]

@[blueprint "HodgeAtoms.coneSpecialization_preExact"]
theorem coneSpecialization_preExact (R : Sheaf J CommRingCat.{w})
    (S : ShortComplex (SheafOfModules.{w} (ringCatSheaf R))) (hS : S.ShortExact)
    (h₁ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) S.X₁)
    (h₂ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) S.X₂)
    (h₃ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) S.X₃) :
    ∃ h : (pre S.g).app (𝟙_ _) ≫ (pre S.f).app (𝟙_ _) = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  have : IsIso (TauCeti.dualTensorIhom S.X₁) :=
    isIso_dualTensorIhom_of_isFiniteLocallyFree R _ h₁
  let : ExactPairing ((ihom S.X₁).obj (𝟙_ _)) S.X₁ := TauCeti.exactPairingOfIsIsoDualTensorIhom
  let : HasRightDual S.X₁ :=
    { rightDual := _, exact := BraidedCategory.exactPairing_swap ((ihom S.X₁).obj (𝟙_ _)) S.X₁ }
  have : IsIso (TauCeti.dualTensorIhom S.X₂) :=
    isIso_dualTensorIhom_of_isFiniteLocallyFree R _ h₂
  let : ExactPairing ((ihom S.X₂).obj (𝟙_ _)) S.X₂ := TauCeti.exactPairingOfIsIsoDualTensorIhom
  let : HasRightDual S.X₂ :=
    { rightDual := _, exact := BraidedCategory.exactPairing_swap ((ihom S.X₂).obj (𝟙_ _)) S.X₂ }
  have : IsIso (TauCeti.dualTensorIhom S.X₃) :=
    isIso_dualTensorIhom_of_isFiniteLocallyFree R _ h₃
  let : ExactPairing ((ihom S.X₃).obj (𝟙_ _)) S.X₃ := TauCeti.exactPairingOfIsIsoDualTensorIhom
  let : HasRightDual S.X₃ :=
    { rightDual := _, exact := BraidedCategory.exactPairing_swap ((ihom S.X₃).obj (𝟙_ _)) S.X₃ }
  have hT (T : SheafOfModules.{w} (ringCatSheaf R)) : PreservesFiniteColimits (tensorLeft T) :=
    (ihom.adjunction T).leftAdjoint_preservesColimits.preservesFiniteColimits.{0, 0}
  have hpure (T : SheafOfModules.{w} (ringCatSheaf R)) : Mono (S.f ▷ T) := by
    have hm : Mono (T ◁ S.f) := Sheaf.tensorLeft_mono_of_shortExact_flat R S T hS
      (Sheaf.isFiniteLocallyFree_flat R _ h₂) (Sheaf.isFiniteLocallyFree_flat R _ h₃)
    have e : S.f ▷ T = (β_ S.X₁ T).hom ≫ T ◁ S.f ≫ (β_ S.X₂ T).inv := by
      rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e]
    infer_instance
  have hs := Stacks.CategoryTheory.ShortComplex.ShortExact.rightDual hS hpure
  have ht : ∃ h : rightAdjointMate S.g ≫ rightAdjointMate S.f = 0,
      (ShortComplex.mk _ _ h).ShortExact := ⟨_, hs⟩
  rw [coneSpecialization_dualMate, coneSpecialization_dualMate] at ht
  exact ht
end HodgeAtoms
