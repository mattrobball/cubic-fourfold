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

namespace HodgeAtoms.Stack

variable {C : Type w} [SmallCategory.{w} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The internal-Hom duals of a short exact sequence of finite locally free sheaves of modules on
a ringed site form a short exact sequence in the opposite direction. -/
theorem exists_shortExact_dual_of_isFiniteLocallyFree (R : Sheaf J CommRingCat.{w})
    (S : ShortComplex (SheafOfModules.{w} (ringCatSheaf R))) (hS : S.ShortExact)
    (h₁ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) S.X₁)
    (h₂ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) S.X₂)
    (h₃ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) S.X₃) :
    ∃ (f : S.X₃.dual ⟶ S.X₂.dual) (g : S.X₂.dual ⟶ S.X₁.dual) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact := by
  have key (M : SheafOfModules.{w} (ringCatSheaf R))
      (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) :
      Nonempty (ExactPairing M ((ihom M).obj (𝟙_ _))) := by
    have : IsIso (TauCeti.dualTensorIhom M) :=
      HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree R M hM
    let : ExactPairing ((ihom M).obj (𝟙_ _)) M := TauCeti.exactPairingOfIsIsoDualTensorIhom
    exact ⟨BraidedCategory.exactPairing_swap _ _⟩
  let : HasRightDual S.X₁ :=
    { rightDual := (ihom S.X₁).obj (𝟙_ _), exact := (key _ h₁).some }
  let : HasRightDual S.X₂ :=
    { rightDual := (ihom S.X₂).obj (𝟙_ _), exact := (key _ h₂).some }
  let : HasRightDual S.X₃ :=
    { rightDual := (ihom S.X₃).obj (𝟙_ _), exact := (key _ h₃).some }
  have hT (T : SheafOfModules.{w} (ringCatSheaf R)) : PreservesFiniteColimits (tensorLeft T) :=
    (ihom.adjunction T).leftAdjoint_preservesColimits.preservesFiniteColimits.{0, 0}
  have hpure (T : SheafOfModules.{w} (ringCatSheaf R)) : Mono (S.f ▷ T) := by
    have hm : Mono (T ◁ S.f) := Sheaf.tensorLeft_mono_of_shortExact_flat R S T hS
      (Sheaf.isFiniteLocallyFree_flat R _ h₂) (Sheaf.isFiniteLocallyFree_flat R _ h₃)
    have e : S.f ▷ T = (β_ S.X₁ T).hom ≫ T ◁ S.f ≫ (β_ S.X₂ T).inv := by
      rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e]
    infer_instance
  exact ⟨_, _, _, Stacks.CategoryTheory.ShortComplex.ShortExact.rightDual hS hpure⟩

end HodgeAtoms.Stack
