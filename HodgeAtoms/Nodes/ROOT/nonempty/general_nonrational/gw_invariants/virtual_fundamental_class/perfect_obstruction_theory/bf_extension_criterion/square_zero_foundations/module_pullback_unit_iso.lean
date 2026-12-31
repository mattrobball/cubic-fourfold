module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.module_pullback_unit_iso.pushforward_full_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.module_pullback_unit_iso.pushforward_ess_image

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)

/-- Let `φ : A → B` be a locally surjective map of sheaves of commutative rings and `M` an
`A`-module sheaf on which every section of the kernel of `φ` acts by zero. Then the unit
`M → φ_* φ^* M` of the extension/restriction of scalars adjunction is an isomorphism. -/
@[blueprint "module_pullback_unit_iso_of_kernel_kills"]
theorem modulePullbackUnit_isIso_of_kernel_smul_eq_zero
    [(PresheafOfModules.pushforward.{w} (F := 𝟭 C)
      ((sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} τ).inv.app
          (ringCatSheaf B)).hom).IsRightAdjoint]
    [(SheafOfModules.pushforward.{w} (F := 𝟭 C)
      ((sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} τ).inv.app
          (ringCatSheaf B))).IsRightAdjoint]
    (_surj : Sheaf.IsLocallySurjective φ)
    (M : SheafOfModules.{w} (ringCatSheaf A))
    (_hM : ∀ (V : C) (a : A.obj.obj (op V)), φ.hom.app (op V) a = 0 →
      ∀ x : M.val.obj (op V), (a : (ringCatSheaf A).obj.obj (op V)) • x = 0) :
    IsIso ((SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
      ((sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} τ).inv.app
          (ringCatSheaf B))).unit.app M) := by
  obtain ⟨hFull, hFaithful⟩ := sheafModulePushforward_full_faithful_of_isLocallySurjective φ _surj
  exact (Adjunction.isIso_unit_app_iff_mem_essImage _).2
    (sheafModulePushforward_essImage_of_kernel_smul_eq_zero φ _surj M _hM)

end HodgeAtoms.Stack
