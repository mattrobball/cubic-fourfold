module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.scalarZero_fiber_naturality
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent

public noncomputable section

open CategoryTheory Opposite Bicategory MonoidalCategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Zero-scalar compatibility for the explicitly transported Picard scaled arrow: the scaled
arrow at zero follows the zero-scalar comparison at the target, and equals the zero-scalar
comparison at the source followed by the lax monoidal unit arrow of the restriction functor. -/
theorem normalPicardScaledArrowFrom_zero
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P) {x y : P.CoGrothendieck} (f : x ⟶ y) :
    letI := L.monoidal
    letI := (L.restrictionMonoidal : ∀ {a b : LocallyDiscrete Dᵒᵖ} (g : a ⟶ b),
      (P.map g).toFunctor.Monoidal)
    normalPicardScaledArrowFrom L f 0 0
        (map_zero (O.obj.map f.base.op).hom).symm ≫
      (Pseudofunctor.CoGrothendieck.ι P y.base).map
        ((L.scalarZero y.base).hom.app y.fiber) =
    (Pseudofunctor.CoGrothendieck.ι P x.base).map
        ((L.scalarZero x.base).hom.app x.fiber) ≫
      (⟨f.base, Functor.LaxMonoidal.ε (P.map f.base.op.toLoc).toFunctor⟩ :
        (Pseudofunctor.CoGrothendieck.ι P x.base).obj (𝟙_ (P.obj ⟨op x.base⟩)) ⟶
          (Pseudofunctor.CoGrothendieck.ι P y.base).obj (𝟙_ (P.obj ⟨op y.base⟩))) := by
  letI := L.monoidal
  letI := (L.restrictionMonoidal : ∀ {a b : LocallyDiscrete Dᵒᵖ} (g : a ⟶ b),
    (P.map g).toFunctor.Monoidal)
  let F := (P.map f.base.op.toLoc).toFunctor
  let Ix := Pseudofunctor.CoGrothendieck.ι P x.base
  let Iy := Pseudofunctor.CoGrothendieck.ι P y.base
  let zx := (L.scalarZero x.base).hom.app x.fiber
  let zy := (L.scalarZero y.base).hom.app y.fiber
  let B : Ix.obj (𝟙_ (P.obj ⟨op x.base⟩)) ⟶
      Iy.obj (𝟙_ (P.obj ⟨op y.base⟩)) :=
    ⟨f.base, Functor.LaxMonoidal.ε (P.map f.base.op.toLoc).toFunctor⟩
  have hA := normalPicardScaledArrowFrom_eq L f 0 0
    (map_zero (O.obj.map f.base.op).hom).symm
  have hL :
      normalPicardScaledArrowFrom L f 0 0
          (map_zero (O.obj.map f.base.op).hom).symm ≫ Iy.map zy =
        (⟨f.base, ((L.scalar x.base 0).map f.fiber ≫
            eqToHom (congrArg (fun a => (L.scalar x.base a).obj (F.obj y.fiber))
              (map_zero (O.obj.map f.base.op).hom).symm) ≫
            (L.scalarRestriction f.base 0).inv.app y.fiber) ≫ F.map zy⟩ :
            Ix.obj ((L.scalar x.base 0).obj x.fiber) ⟶
              Iy.obj (𝟙_ (P.obj ⟨op y.base⟩))) := by
    rw [hA]
    exact Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq zy _
  have hR :
      Ix.map zx ≫ B =
        (⟨f.base, zx ≫ Functor.LaxMonoidal.ε (P.map f.base.op.toLoc).toFunctor⟩ :
          Ix.obj ((L.scalar x.base 0).obj x.fiber) ⟶
            Iy.obj (𝟙_ (P.obj ⟨op y.base⟩))) := by
    exact Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq zx B
  have hM :
      (⟨f.base, ((L.scalar x.base 0).map f.fiber ≫
          eqToHom (congrArg (fun a => (L.scalar x.base a).obj (F.obj y.fiber))
            (map_zero (O.obj.map f.base.op).hom).symm) ≫
          (L.scalarRestriction f.base 0).inv.app y.fiber) ≫ F.map zy⟩ :
          Ix.obj ((L.scalar x.base 0).obj x.fiber) ⟶
            Iy.obj (𝟙_ (P.obj ⟨op y.base⟩))) =
        (⟨f.base, zx ≫ Functor.LaxMonoidal.ε (P.map f.base.op.toLoc).toFunctor⟩ :
          Ix.obj ((L.scalar x.base 0).obj x.fiber) ⟶
            Iy.obj (𝟙_ (P.obj ⟨op y.base⟩))) := by
    refine CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    dsimp only
    simp only [Ix, Iy, zx, zy, F, eqToHom_refl, Category.comp_id]
    let a := (L.scalar x.base 0).map f.fiber
    let b := eqToHom (congrArg (fun a => (L.scalar x.base a).obj (F.obj y.fiber))
      (map_zero (O.obj.map f.base.op).hom).symm)
    let c := (L.scalarRestriction f.base 0).inv.app y.fiber
    let d := F.map zy
    have hnat := L.scalarZero_fiber_naturality f.base f.fiber
    have h1 : (a ≫ (b ≫ c)) ≫ d = ((a ≫ b) ≫ c) ≫ d :=
      congrArg (fun m => m ≫ d) (Category.assoc a b c).symm
    exact h1.trans hnat
  exact hL.trans (hM.trans hR.symm)

end HodgeAtoms.Stack
