module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.section_model
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [hF : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F)
    {W : Scheme.{0}} (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)

/-- The section isomorphism used on the chart transports multiplication
by a function to multiplication by the corresponding slice scalar. -/
theorem chartSectionComparison_smul (G : QuasicoherentSheaf W) :
    let Y := chartPointUpObj F cW yW
    let θ := chartPointFunctor F cW yW
    let r := flatSlice_vectorModuleRealizationBundle F site Y
    let O := ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}.over Y)
    ∀ ν : θ ⋙ skelP F Y ≅ 𝟭 _,
    let b := CategoryTheory.Functor.isoWhiskerRight (NatIso.op ν)
      ((csaSec W G).obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ≪≫
      CategoryTheory.Functor.isoWhiskerLeft θ.op (r.comparison.app G).symm
    ∀ (t : Over W) (f : (Scheme.bigRingCatSheaf W).obj.obj (op t))
      (a : O.obj.obj (op (θ.obj t))) (s : (Scheme.Modules.bigPresheaf G.obj).obj (op t)),
      (r.ringIso.hom.app (op (θ.obj t)) a).down =
        (Scheme.bigRingCatSheaf W).obj.map (ν.hom.app t).op f →
      (show (r.functor.obj G).val.obj (op (θ.obj t)) from
        b.hom.app (op t) (ULift.up (f • s))) =
      a • (show (r.functor.obj G).val.obj (op (θ.obj t)) from
        b.hom.app (op t) (ULift.up s)) := by
  intro Y θ r O ν b t f a s ha
  let j := (r.comparison.app G).app (op (θ.obj t))
  let g := (ν.hom.app t).op
  let x := (Scheme.Modules.bigPresheaf G.obj).map g s
  change j.inv (ULift.up ((Scheme.Modules.bigPresheaf G.obj).map g (f • s))) =
    a • (show (r.functor.obj G).val.obj (op (θ.obj t)) from j.inv (ULift.up x))
  apply (ConcreteCategory.bijective_of_isIso j.hom).injective
  have h := r.comparison_smul G (op (θ.obj t)) a (j.inv (ULift.up x))
  have hj (v : (Scheme.Modules.bigPresheaf G.obj).obj (op ((θ ⋙ skelP F Y).obj t))) :
      j.hom (j.inv (ULift.up v)) = ULift.up v :=
    ConcreteCategory.congr_hom j.inv_hom_id (ULift.up v)
  refine Eq.trans (hj _) (Eq.trans ?_ h.symm)
  change ULift.up ((Scheme.Modules.bigPresheaf G.obj).map g (f • s)) =
    ULift.up ((show (Scheme.bigRingCatSheaf W).obj.obj (op ((θ ⋙ skelP F Y).obj t))
      from (r.ringIso.hom.app (op (θ.obj t)) a).down) •
      (show (Scheme.Modules.bigPresheaf G.obj).obj (op ((θ ⋙ skelP F Y).obj t)) from
        (j.hom (j.inv (ULift.up x))).down))
  rw [hj, ha, PresheafOfModules.map_smul]

end HodgeAtoms.Stack
