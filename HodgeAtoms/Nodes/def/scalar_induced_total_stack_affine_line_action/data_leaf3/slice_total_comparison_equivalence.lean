module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

universe v u w w'

variable {B : Type u} [Category.{v} B]
variable (F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{w, w'}) (q : B)

set_option quotPrecheck false

local notation "res" q => (Over.forget q).op.toPseudofunctor

@[blueprint "scalar_slice_total_comparison_equivalence"]
theorem sliceTotalComparison_isEquivalence : (sliceTotalComparison F q).IsEquivalence := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro A B f g h
    have hleft := congrArg (fun k => k.left) h
    obtain ⟨hbase, hfiber⟩ :=
      (Pseudofunctor.CoGrothendieck.Hom.ext_iff
        _ _).mp hleft
    have hbase' : f.base = g.base := Over.OverMorphism.ext hbase
    exact Pseudofunctor.CoGrothendieck.Hom.ext f g hbase' (by
      convert hfiber using 1 <;> rfl)
  · intro A B f
    obtain ⟨ψ, hψ, rfl⟩ := CostructuredArrow.homMk_surjective f
    have hw : ψ.base ≫ B.base.hom = A.base.hom := by
      simpa [sliceTotalComparison, sliceTotalObj, CostructuredArrow.mk,
        Pseudofunctor.CoGrothendieck.forget] using hψ
    let g : A ⟶ B := { base := Over.homMk ψ.base hw, fiber := ψ.fiber }
    refine ⟨g, ?_⟩
    apply CostructuredArrow.hom_ext
    change ({ base := g.base.left, fiber := g.fiber } :
      Pseudofunctor.CoGrothendieck.Hom _ _) = ψ
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (by
      simp [g, Over.homMk])
  · intro A
    let B : ((res q).comp F).CoGrothendieck := ⟨Over.mk A.hom, A.left.fiber⟩
    exact ⟨B, ⟨Iso.refl _⟩⟩

end HodgeAtoms.Stack
