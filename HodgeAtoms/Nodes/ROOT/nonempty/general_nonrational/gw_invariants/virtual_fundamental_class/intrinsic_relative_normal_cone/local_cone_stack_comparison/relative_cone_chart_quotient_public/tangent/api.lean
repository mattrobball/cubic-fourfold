module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.tangent
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.tangent
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Yoneda

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

namespace RelativeConeChartQuotientPresentation

set_option linter.style.haveILetI false in
/-- The normal-cone quotient is the substack of maps that factor through the Yoneda cone point. -/
theorem quotient_conePoint
    {S X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {c : RelativeConeEmbeddingChart p} (P : RelativeConeChartQuotientPresentation c) :
    ∃ (H : Sheaf (Scheme.fppfTopology.over c.U) (Type 0))
      (j : H.obj ⟶ P.degreeOne.obj ⋙ forget AddCommGrpCat),
      Mono j ∧
        P.quotient =
          normalConeQuotientSubstack (Scheme.fppfTopology.over c.U)
            P.tangent P.degreeOne P.translation H.obj (fun T => j.app (op T)) := by
  letI := c.isClosedImmersion
  let J := Scheme.fppfTopology.over c.U
  let C : Over c.U := Over.mk c.i.normalConeToBase
  let H : Sheaf J (Type 0) := J.yoneda.obj C
  let j : H.obj ⟶ P.degreeOne.obj ⋙ forget AddCommGrpCat :=
    yonedaEquiv.symm (P.conePoint C (𝟙 C))
  let m :=
    (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map c.i.normalConeToNormalSheafOver
  let e (T : Over c.U) := relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T
  have hmleft : m.left = c.i.normalConeToNormalSheaf :=
    Scheme.Hom.normalConeToNormalSheafOver_left c.i
  have hMonoScheme : Mono c.i.normalConeToNormalSheaf :=
    (Iff.mp (IsClosedImmersion.iff_isFinite_and_mono (f := c.i.normalConeToNormalSheaf))
      (Scheme.Hom.isClosedImmersion_normalConeToNormalSheaf c.i)).2
  haveI : Mono m := Over.mono_of_mono_left m (hk := hmleft.symm ▸ hMonoScheme)
  have hPt {T : Over c.U} (z : T ⟶ C) : P.conePoint T z = e T (z ≫ m) := by
    unfold conePoint
    rfl
  have hId : P.conePoint C (𝟙 C) = e C m := by
    have hid : (𝟙 C) ≫ m = m := Category.id_comp m
    rw [hPt (𝟙 C)]
    exact congrArg (e C) hid
  have happ {T : Over c.U} (z : T ⟶ C) : j.app (op T) z = P.conePoint T z := by
    unfold j
    change ((P.degreeOne.obj ⋙ forget AddCommGrpCat).map z.op) (P.conePoint C (𝟙 C)) =
      P.conePoint T z
    rw [hId, hPt z]
    exact (relativeSpecSymmetricAlgebraHomAddEquiv_comp c.i.conormal z m).symm
  refine ⟨H, j, ?_, ?_⟩
  · haveI : ∀ Y : (Over c.U)ᵒᵖ, Mono (j.app Y) := by
      intro Y
      rw [mono_iff_injective]
      intro z₁ z₂ hz
      have hz' : e Y.unop (z₁ ≫ m) = e Y.unop (z₂ ≫ m) := by
        rw [← hPt z₁, ← hPt z₂, ← happ z₁, ← happ z₂]
        exact hz
      have hcomp : z₁ ≫ m = z₂ ≫ m := by
        have h₁ :=
          relativeSpecSymmetricAlgebraHomAddEquiv_apply c.i.conormal Y.unop (z₁ ≫ m)
        have h₂ :=
          relativeSpecSymmetricAlgebraHomAddEquiv_apply c.i.conormal Y.unop (z₂ ≫ m)
        exact Equiv.injective (relativeSpecSymmetricAlgebraHomEquiv c.i.conormal Y.unop)
          (h₁.symm.trans (hz'.trans h₂))
      exact (cancel_mono m).mp hcomp
    exact NatTrans.mono_of_mono_app j
  · have hq :
        P.quotient =
          normalConeQuotientSubstack J P.tangent P.degreeOne P.translation
            (yoneda.obj C) P.conePoint := by
      rfl
    rw [hq]
    refine congrArg
      (fun f =>
        normalConeQuotientSubstack J P.tangent P.degreeOne P.translation (yoneda.obj C) f) ?_
    funext T z
    exact (happ z).symm

set_option linter.style.haveILetI false in
/-- The quotient of a presentation as the normal-cone quotient substack of its cotangent
differential, with the cone points given by the degree-one embedding. -/
theorem quotient_eq_normalConeQuotientSubstack
    {S X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {c : RelativeConeEmbeddingChart p} [IsImmersion c.i]
    (P : RelativeConeChartQuotientPresentation c) :
    P.quotient =
      normalConeQuotientSubstack (Scheme.fppfTopology.over c.U)
        (⟨_, P.tangentSheaf⟩ : Sheaf (Scheme.fppfTopology.over c.U) AddCommGrpCat.{0})
        (⟨_, P.conormalSheafCondition⟩ : Sheaf (Scheme.fppfTopology.over c.U) AddCommGrpCat.{0})
        ⟨(linearFunctionalsPresheaf c.U).map (Quiver.Hom.op
          (⟨P.differential⟩ : (⟨_, P.conormalQuasicoherent⟩ : QuasicoherentSheaf c.U) ⟶
            P.tangentDual))⟩
        (yoneda.obj (Over.mk c.i.normalConeToBase))
        (fun T z => relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T
          (z ≫ (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map
            c.i.normalConeToNormalSheafOver)) := by
  unfold quotient tangent degreeOne translation conePoint
  rfl

end RelativeConeChartQuotientPresentation

end HodgeAtoms.Stack
