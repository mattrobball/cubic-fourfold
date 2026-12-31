module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalData
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalData
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

/-- The module map between slices acts on sections by pulling back the given
map of coefficients, after identifying the bases of the two test objects. -/
theorem chartFlatSectionChange_of_sections {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) {W W' : AsSmall.{1} F.CoGrothendieck} (j : W' ⟶ W)
    {V V' : Scheme.{0}} {f : V' ⟶ V} (M : QuasicoherentSheaf V) (N : QuasicoherentSheaf V')
    (δ₀ : (Scheme.Modules.pullback f).obj M.obj ⟶ N.obj)
    {B : Type 1} (m : B) :
    (let O := site.structureSheafAsSmall.{0,1,1}
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let pr := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj W').base
    let r := flatSlice_vectorModuleRealization F site W
    let r' := flatSlice_vectorModuleRealization F site W'
    let e := r.choose_spec.choose_spec.2.choose
    let e' := r'.choose_spec.choose_spec.2.choose
    let resF := SheafOfModules.overMap (ringCatSheaf O) j
    ∃ (E : QuasicoherentSheaf (down.obj W).base.left)
        (E' : QuasicoherentSheaf (down.obj W').base.left)
        (δ : (Scheme.Modules.pullback (down.map j).base.left).obj E.obj ⟶ E'.obj)
        (μ₀ : resF.obj (r.choose_spec.choose.obj E) ⟶ r'.choose_spec.choose.obj E'),
      HEq E M ∧ HEq E' N ∧ HEq δ δ₀ ∧ HEq μ₀ m ∧
      ∀ (B : Over W') (x : (r.choose_spec.choose.obj E).val.obj (op ((Over.map j).obj B))),
        let h := (pr.obj B).hom
        ((e'.hom.app E').app (op B) (μ₀.val.app (op B) x)).down =
          ((Scheme.Modules.pullback h).map δ).app ⊤
            (((Scheme.Modules.pullbackComp h (down.map j).base.left).inv.app E.obj).app ⊤
              (((e.hom.app E).app (op ((Over.map j).obj B)) x).down))) →
      chartFlatSectionChange F site j (f := f) M N δ₀ m := fun h => h

end HodgeAtoms.Stack.CotangentLocal
