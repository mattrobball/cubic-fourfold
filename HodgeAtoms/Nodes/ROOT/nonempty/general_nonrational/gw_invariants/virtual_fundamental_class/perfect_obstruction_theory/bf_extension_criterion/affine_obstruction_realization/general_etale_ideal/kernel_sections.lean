module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentKernelInQuotientRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.instIsRightAdjointSheafOfModulesObjSheafCommRingCatRingCatSh

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Sections over one object of the two cotangent kernels of a locally surjective morphism
`φ : A ⟶ B` of sheaves of rings with square-zero kernel: the kernel `G` in `B`-modules embeds in
`A` onto the kernel of `φ`, and each of its sections is the image under the unit of extension of
scalars of the section of the kernel in `A`-modules with the same value in `A`. -/
theorem cotangentKernelInQuotientRing_sections
    {C : Type (u + 1)} [SmallCategory C] {τ : GrothendieckTopology C}
    [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify τ AddCommGrpCat.{u + 1}] [τ.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {A B : Sheaf τ CommRingCat.{u + 1}} (φ : A ⟶ B)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    (surj : Sheaf.IsLocallySurjective φ)
    (sq : cotangentStructureKernelSquareZero φ) (V : C) :
    let ψ := (sheafCompose τ (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1} τ).inv.app (ringCatSheaf B)
    letI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 C) ψ).IsRightAdjoint := by
      letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 C) ψ.hom).IsRightAdjoint :=
        PresheafOfModules.instIsRightAdjointPushforward _
      exact SheafOfModules.instIsRightAdjointPushforward _
    ∃ m : (cotangentKernelInQuotientRing φ).val.obj (op V) →+ A.obj.obj (op V),
      Function.Injective m ∧
      (∀ a : A.obj.obj (op V), φ.hom.app (op V) a = 0 ↔ a ∈ Set.range m) ∧
      (∀ (a : A.obj.obj (op V)) (n : (cotangentKernelInQuotientRing φ).val.obj (op V)),
        m ((show B.obj.obj (op V) from φ.hom.app (op V) a) • n) = a * m n) ∧
      ∀ n : (cotangentKernelInQuotientRing φ).val.obj (op V),
        ∃ s : (cotangentKernelInSourceRing φ).val.obj (op V),
          (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ)).val.app (op V) s =
            m n ∧
          ((SheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) ψ).unit.app
            (cotangentKernelInSourceRing φ :)).val.app (op V) s = n := by
  intro ψ
  obtain ⟨m, hmη, hminj, hmrange, -⟩ :=
    (cotangentSquareZeroKernel_existsUnique φ surj sq).exists
  let mm : (cotangentKernelInQuotientRing φ).val.obj (op V) →+ A.obj.obj (op V) :=
    { toFun := fun n => m.val.app (op V) n
      map_zero' := map_zero (m.val.app (op V)).hom
      map_add' := fun a b => map_add (m.val.app (op V)).hom a b }
  refine ⟨mm, hminj V, fun a => hmrange V a,
    fun a n => (m.val.app (op V)).hom.map_smul a n, fun n => ?_⟩
  let v := SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ
  have hmv : m ≫ v = 0 := by
    ext W s
    have h1 : v.val.app W (m.val.app W s) = 0 := by
      rw [show v.val.app W (m.val.app W s) = φ.hom.app W (m.val.app W s) from rfl]
      exact (hmrange W.unop _).mpr ⟨s, rfl⟩
    exact h1
  let s := (kernel.lift v m hmv).val.app (op V) n
  have hs : (kernel.ι v).val.app (op V) s = mm n :=
    congrArg (fun f => f.val.app (op V) n) (kernel.lift_ι v m hmv)
  refine ⟨s, hs, ?_⟩
  apply hminj V
  exact (hmη V s).trans hs

end HodgeAtoms.Stack
