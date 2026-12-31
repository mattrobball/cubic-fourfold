module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsEssentialImage
import StacksFrontier.CategoryTheory.Sites.Modules.QuotientRingSheafEpi

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)

/-- A sheaf of modules on which the kernel of a locally surjective map of sheaves of rings acts
by zero is, up to isomorphism, the restriction of scalars of a module over the target. -/
@[blueprint "pushforward_ess_image_of_kernel_kills"]
theorem sheafModulePushforward_essImage_of_kernel_smul_eq_zero
    (surj : Sheaf.IsLocallySurjective φ)
    (M : SheafOfModules.{w} (ringCatSheaf A))
    (hM : ∀ (V : C) (a : A.obj.obj (op V)), φ.hom.app (op V) a = 0 →
      ∀ x : M.val.obj (op V), (a : (ringCatSheaf A).obj.obj (op V)) • x = 0) :
    (SheafOfModules.pushforward.{w} (F := 𝟭 C)
      ((sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} τ).inv.app
          (ringCatSheaf B))).essImage M := by
  let α : ringCatSheaf A ⟶ ringCatSheaf B :=
    (sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ
  have : Sheaf.IsLocallySurjective α :=
    Stacks.Sites.isLocallySurjective_sheafCompose_forget₂_ringCat φ surj
  have hG : ∀ (X : Cᵒᵖ) (a : (ringCatSheaf A).obj.obj X),
      a ∈ RingHom.ker (α.hom.app X).hom → ∀ m : M.val.obj X, a • m = 0 :=
    fun X a ha m => hM X.unop a (RingHom.mem_ker.1 ha) m
  refine ⟨Stacks.SheafOfModules.ChangeOfRings.liftedSheaf α M hG, ⟨{
    hom := ⟨PresheafOfModules.homMk (𝟙 M.val.presheaf) fun X a m =>
      Stacks.SheafOfModules.ChangeOfRings.liftedSMul_app α M hG a m⟩
    inv := ⟨PresheafOfModules.homMk (𝟙 M.val.presheaf) fun X a m =>
      (Stacks.SheafOfModules.ChangeOfRings.liftedSMul_app α M hG a m).symm⟩
    hom_inv_id := by
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro X
      ext m
      rfl
    inv_hom_id := by
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro X
      ext m
      rfl
  }⟩⟩

end HodgeAtoms.Stack
