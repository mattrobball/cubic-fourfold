module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_lift_after_terminalized_data_local_map
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_lift_after_terminalized_data_local_iso_compat
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.terminalized_quotient_descent_data

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack

open QuotientStack

variable {S : Scheme.{u}}

/-- Once the terminal-target descent datum is effective, the compatible local maps to P glue to
make the descended torsor an object of the quotient by G acting on P. -/
@[blueprint "slice_descent_lift_after_terminalized_data"]
theorem quotientSlice_liftAfterTerminalizedData
    (G P Q : Over S) [GrpObj G] [ModObj G P] [ModObj G Q]
    (hQ : IsTerminal Q) {T : Over S} {I : Type*} (U : I → Over S) (f : ∀ i, U i ⟶ T)
    (hf : ∀ i, IsOpenImmersion (f i).left)
    (hcov : ∀ x : T.left, ∃ i, x ∈ Set.range (f i).left)
    (D : (quotientSlice G P).DescentData f)
    (hTerm : TerminalizedQuotientDescentData G P Q hQ U f D)
    (y : QuotientStackObj G Q T)
    (hIso : ((quotientSlice G Q).toDescentData f).obj y ≅ Classical.choose hTerm) :
    ∃ x : QuotientStackObj G P T,
      Nonempty (((quotientSlice G P).toDescentData f).obj x ≅ D) := by
  classical
  obtain ⟨eps, hEquiv, hLocal⟩ :=
    quotientSlice_liftAfterTerminalizedData_localMap G P Q hQ U f hf hcov D hTerm y hIso
  let x : QuotientStackObj G P T :=
    { E := y.E
      π := y.π
      act := y.act
      isTorsor := y.isTorsor
      eps := eps
      isEquivariant := hEquiv }
  let e : ∀ i, pullbackObj (f i) x ≅ D.obj i := fun i => Classical.choose (hLocal i)
  have hCompat :=
    quotientSlice_liftAfterTerminalizedData_localIsoCompat
      G P Q hQ U f D hTerm y hIso eps hEquiv hLocal
  have hDescentIso : ((quotientSlice G P).toDescentData f).obj x ≅ D := by
    refine Pseudofunctor.DescentData.isoMk e ?_
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    exact hCompat Y q i₁ i₂ f₁ f₂ hf₁ hf₂
  exact ⟨x, ⟨hDescentIso⟩⟩

end HodgeAtoms.Stack
