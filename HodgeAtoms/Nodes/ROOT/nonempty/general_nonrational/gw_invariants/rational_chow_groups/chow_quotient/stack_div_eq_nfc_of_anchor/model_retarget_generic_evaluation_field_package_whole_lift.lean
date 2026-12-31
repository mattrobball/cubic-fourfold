module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.equiv_integral_substacks_and_fiber_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

universe u v w

/-- Lifting an equivalence of ambient stacks to whole closed substacks: if `D₁ ⊆ S₁` and
`D₂ ⊆ S₂` are closed substacks that are the whole of `S₁` and `S₂`, and `Φ, Ψ` are
quasi-inverse morphisms of stacks in groupoids between `S₁` and `S₂`, then `Φ, Ψ` restrict
to quasi-inverse morphisms `Φw, Ψw` between `D₁` and `D₂`, and `Φw` is compatible with the
closed substack inclusions and with `Φ` up to invertible modification. -/
@[blueprint "stack_div_anchor_model_retarget_generic_evaluation_field_package_whole_lift"]
theorem stackDivAnchorModelRetargetGenericEvaluationFieldPackageWholeLift
    {B₁ B₂ : Scheme.{u}} (S₁ : StackOver B₁) (S₂ : StackOver B₂)
    (D₁ : ClosedSubstack S₁.X) (D₂ : ClosedSubstack S₂.X)
    (hD₁ : D₁.objects.prop = ⊤) (hD₂ : D₂.objects.prop = ⊤)
    (Φ : StackInGroupoids.Hom S₁.X S₂.X) (Ψ : StackInGroupoids.Hom S₂.X S₁.X)
    (hΦΨ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.vcomp Ψ) (Pseudofunctor.StrongTrans.id _)))
    (hΨΦ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ.vcomp Φ) (Pseudofunctor.StrongTrans.id _))) :
    ∃ (Φw : StackInGroupoids.Hom D₁.toStack D₂.toStack)
      (Ψw : StackInGroupoids.Hom D₂.toStack D₁.toStack),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (Φw.vcomp (ClosedSubstack.inclusionOver S₂ D₂).left)
        ((ClosedSubstack.inclusionOver S₁ D₁).left.vcomp Φ)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (Φw.vcomp Ψw) (Pseudofunctor.StrongTrans.id _)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (Ψw.vcomp Φw) (Pseudofunctor.StrongTrans.id _)) := by
  letI : (D₁.objects : S₁.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    D₁.isClosedUnderMapObj
  letI : (D₂.objects : S₂.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    D₂.isClosedUnderMapObj
  have hMapΦ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : D₁.toStack.toSchPseudofunctor.obj T),
      D₂.objects.prop T ((Φ.app T).toFunctor.obj x.obj) :=
    fun T x => by rw [hD₂]; trivial
  have hMapΨ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : D₂.toStack.toSchPseudofunctor.obj T),
      D₁.objects.prop T ((Ψ.app T).toFunctor.obj x.obj) :=
    fun T x => by rw [hD₁]; trivial
  let φF : StackInGroupoids.Hom D₁.toStack S₂.X := D₁.objects.ι.vcomp Φ
  let Φw : StackInGroupoids.Hom D₁.toStack D₂.toStack :=
    restrictClosedSubstackHom Φ D₁ D₂ hMapΦ
  let Ψw : StackInGroupoids.Hom D₂.toStack D₁.toStack :=
    restrictClosedSubstackHom Ψ D₂ D₁ hMapΨ
  refine ⟨Φw, Ψw, ?_,
    ⟨restrictClosedSubstackModId Φ Ψ hΦΨ.some D₁ D₂ hMapΦ hMapΨ⟩,
    ⟨restrictClosedSubstackModId Ψ Φ hΨΦ.some D₂ D₁ hMapΨ hMapΦ⟩⟩
  have hFIncl : Φw.vcomp D₂.objects.ι = φF := by
    change (D₂.lift φF hMapΦ).vcomp D₂.objects.ι = φF
    exact ClosedSubstack.lift_comp_inclusion D₂ φF hMapΦ
  have hι₁ : (ClosedSubstack.inclusionOver S₁ D₁).left = D₁.objects.ι := rfl
  have hι₂ : (ClosedSubstack.inclusionOver S₂ D₂).left = D₂.objects.ι := rfl
  rw [hι₁, hι₂]
  exact nonempty_modification_of_eq hFIncl

end HodgeAtoms.Stack
