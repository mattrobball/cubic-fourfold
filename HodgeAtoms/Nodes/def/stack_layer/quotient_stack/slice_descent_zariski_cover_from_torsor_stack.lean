module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_lift_after_terminalized_data
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_terminalized_data
public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Effective descent of a quotient object once the torsor stack is known to satisfy Zariski descent. -/
@[blueprint "slice_descent_zariski_cover_from_torsor_stack"]
theorem quotientSlice_essSurj_zariski_of_torsorStack
    (G P Q : Over S) [GrpObj G] [ModObj G P] [ModObj G Q]
    (hQ : IsTerminal Q)
    (hTors : (quotientSlice G Q).IsStack (Scheme.zariskiTopology.over S))
    {T : Over S} {I : Type*} (U : I → Over S) (f : ∀ i, U i ⟶ T)
    (hf : ∀ i, IsOpenImmersion (f i).left) (hcov : ∀ x : T.left, ∃ i, x ∈ Set.range (f i).left) :
    ((quotientSlice G P).toDescentData f).EssSurj := by
  refine ⟨fun D => ?_⟩
  let hTerm : TerminalizedQuotientDescentData G P Q hQ U f D :=
    quotientSlice_terminalizedDescentData G P Q hQ U f D
  let DQ : (quotientSlice G Q).DescentData f := Classical.choose hTerm
  let hJ : Scheme.zariskiTopology.over S =
      (Scheme.zariskiPrecoverage.comap (Over.forget S)).toGrothendieck :=
    over_toGrothendieck_eq_toGrothendieck_comap_forget _ S
  have hR : Presieve.ofArrows U f ∈
      Scheme.zariskiPrecoverage.comap (Over.forget S) T := by
    simp only [Precoverage.mem_comap_iff, Presieve.map_ofArrows,
      Scheme.ofArrows_mem_precoverage_iff, Over.forget_map]
    exact ⟨hcov, hf⟩
  have hcover : Sieve.ofArrows U f ∈ Scheme.zariskiTopology.over S T := by
    rw [hJ]
    exact Precoverage.generate_mem_toGrothendieck hR
  letI : (quotientSlice G Q).IsStack (Scheme.zariskiTopology.over S) := hTors
  let FQ := (quotientSlice G Q).toDescentData f
  have hEquiv : FQ.IsEquivalence :=
    Pseudofunctor.isEquivalence_toDescentData
      (F := quotientSlice G Q) f hcover
  letI : FQ.EssSurj := hEquiv.essSurj
  let y := FQ.objPreimage DQ
  have hIso : FQ.obj y ≅ DQ := FQ.objObjPreimageIso DQ
  exact quotientSlice_liftAfterTerminalizedData G P Q hQ U f hf hcov D hTerm y hIso

end HodgeAtoms.Stack
