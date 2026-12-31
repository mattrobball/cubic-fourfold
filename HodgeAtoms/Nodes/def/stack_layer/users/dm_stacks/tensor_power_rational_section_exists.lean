module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child2
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

/-!
# A tensor power of an invertible module has a nonzero rational section

New-layer restatement (stacks over any base scheme `B`, any universe `u`) of the old
`exists_tensorPower_nonzero_rationalSection` (stated there over `Spec ℂ` at universe 0; nothing
in it uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `X` be a stack over a scheme `B` which is separated, of finite type and Deligne–Mumford
and integral (an `IntegralClosedSubstack X` whose closed substack is all of `X`). For every
invertible module `L` over the sheafification `𝒪_X` of `structurePresheaf X`, some tensor power
`L^{⊗N}` with `N ≥ 1`, viewed as a `structureSheaf X`-module through the canonical comparison
`structureSheaf X ⟶ 𝒪_X`, has a rational section different from the germ of the zero section on
the whole point space. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists"]
theorem exists_tensorPower_nonzero_rationalSection {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (_hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    (L : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
        (structurePresheaf X.X.toSchPseudofunctor))))
    [TauCeti.SheafOfModules.IsInvertible (C := AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)
      (J := etaleTopology X.X.toSchPseudofunctor) L] :
    ∃ (N : ℕ) (_ : 1 ≤ N),
      let α : structureSheaf X.X.toSchPseudofunctor ⟶ TauCeti.SheafOfModules.ringCatSheaf
          ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
            (structurePresheaf X.X.toSchPseudofunctor)) :=
        ((sheafificationAdjunction (etaleTopology X.X.toSchPseudofunctor)
            RingCat.{u + 1}).homEquiv _ _).symm
          (Functor.whiskerRight
            (toSheafify (etaleTopology X.X.toSchPseudofunctor)
              (structurePresheaf X.X.toSchPseudofunctor))
            (forget₂ CommRingCat RingCat))
      let LN : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
        (SheafOfModules.restrictScalars α).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
              (structurePresheaf X.X.toSchPseudofunctor))
            L N).1
      ∃ s : rationalSection X.X LN,
        s ≠ zeroRationalSection X.X LN := by
  obtain ⟨N, hN, A, ⟨hiso⟩⟩ := exists_tensorPower_iso_structureSheaf_on_denseOpen X hX _hall L
  refine ⟨N, hN, ?_⟩
  exact tensorPower_nonzero_rationalSection_of_iso X hX _hall L N hN A ⟨hiso⟩

end HodgeAtoms.Stack
