module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.total_units
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public section

open CategoryTheory Opposite MonoidalCategory
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe vc uc v u w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option backward.isDefEq.respectTransparency false in
/-- Flattening the scalar zero section sends any total arrow to the
monoidal unit comparison for restriction along that very arrow. -/
theorem scalarZeroSection_total_map {x y : X.CoGrothendieck} (f : x ⟶ y) :
    letI := L.monoidal
    letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ} (g : c ⟶ d),
      (P.map g).toFunctor.Monoidal)
    (map (scalarZeroSection L) ⋙ totalStackComparison P).map f =
      Pseudofunctor.CoGrothendieck.Hom.mk (F := P)
        (X := ⟨x, 𝟙_ (P.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (P.obj ⟨op y⟩)⟩) f
        (Functor.LaxMonoidal.ε (P.map f.op.toLoc).toFunctor) := by
  letI := L.monoidal
  letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ} (g : c ⟶ d),
    (P.map g).toFunctor.Monoidal)
  let obj : X.CoGrothendieck → P.CoGrothendieck := fun c => ⟨c, 𝟙_ (P.obj ⟨op c⟩)⟩
  let arrow : ∀ {c d : X.CoGrothendieck}, (c ⟶ d) → (obj c ⟶ obj d) :=
    fun g => ⟨g, Functor.LaxMonoidal.ε (P.map g.op.toLoc).toFunctor⟩
  let k := (ι X x.base).map f.fiber
  let c := cartesianLift (F := X) y.fiber f.base
  let K := (ι X x.base).op.toPseudofunctor.comp P
  let u := Functor.LaxMonoidal.ε (P.map c.op.toLoc).toFunctor
  let m := (map (scalarZeroSection L)).map f
  have hm : m.fiber = scalarZeroMap L x.base f.fiber ≫
      (ι K ((X.map f.base.op.toLoc).toFunctor.obj y.fiber)).map u := rfl
  have hv : (coGrothendieckPrecomp (ι X x.base) P).map (scalarZeroMap L x.base f.fiber) =
      arrow k := coGrothendieckPrecomp_map (ι X x.base) P _
  have hc : (ι P ((ι X x.base).obj ((X.map f.base.op.toLoc).toFunctor.obj y.fiber))).map u ≫ cartesianLift (F := P) (obj y).fiber c =
      arrow c := ι_map_comp_cartesianLift (G := P) c u
  change (totalStackComparison P).map m = arrow f
  refine (totalStackComparison_factor P m).trans ?_
  change (coGrothendieckPrecomp (ι X x.base) P).map m.fiber ≫
    cartesianLift (F := P) (obj y).fiber c = arrow f
  rw [hm, Functor.map_comp, hv, coGrothendieckPrecomp_ι, Category.assoc]
  exact (congrArg (arrow k ≫ ·) hc).trans
    ((totalUnitArrow_comp L k c).symm.trans
      (congrArg (fun g : x ⟶ y => arrow g)
        (Pseudofunctor.CoGrothendieck.eq_ι_map_comp_cartesianLift f).symm))

end HodgeAtoms.Stack
