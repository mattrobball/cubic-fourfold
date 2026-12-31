module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_point_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas

public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

open scoped MonObj CartesianMonoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- The dual section of a point restricted along a test arrow is the restriction of its dual section. -/
@[blueprint "HodgeAtoms.Stack.chartFlatPointRestrict"]
theorem chartFlatPointRestrict {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (N : QuasicoherentSheaf (AsSmall.down.obj q).base.left) (V : Over q) :
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let _p := Over.post (X := q) down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    let test := normalSheafChartTests F q rfl
    let real := flatSlice_vectorModuleRealization F site q
    let M := real.choose_spec.choose.obj N
    let _R := site.structureSheafAsSmall.{0,1,1}.over q
    ∀ (V' : Over q) (i : V' ⟶ V)
      (x : test.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp _).obj (op N)).X)
      (ξ : (SheafOfModules.dual M).val.obj (op V)) (υ : (SheafOfModules.dual M).val.obj (op V')),
      isChartFlatDualPoint F site q rfl N V x ξ →
      isChartFlatDualPoint F site q rfl N V' (test.map i ≫ x) υ →
      (SheafOfModules.dual M).val.map i.op ξ = υ := by
  intro down p test real M R V' i x ξ υ hx hy
  apply evaluateSheafDualSection_ext (R := R) (M := M)
  intro W f s
  let k : p.obj W ⟶ test.obj V' := Over.homMk (p.map f).left (by
    change (p.map f).left ≫ ((p.obj V').hom ≫ 𝟙 _) = _
    rw [Category.comp_id, Over.w])
  have hk : (k ≫ test.map i).left = (p.map (f ≫ i)).left := by
    rw [p.map_comp]
    rfl
  have h₁ := chartFlatPointEvaluation F site q N V x ξ hx W (f ≫ i) s (k ≫ test.map i) hk
  have h₂ := chartFlatPointEvaluation F site q N V' _ υ hy W f s k rfl
  rw [Category.assoc] at h₁
  rw [← PresheafOfModules.map_comp_apply]
  let r := (real.choose.app (op W)).ringCatIsoToRingEquiv.trans ULift.ringEquiv.{0,1}
  apply r.injective
  exact h₁.trans h₂.symm


set_option backward.isDefEq.respectTransparency false in
/-- The dual section of the product of two points in the translation group is the sum of their dual sections. -/
@[blueprint "HodgeAtoms.Stack.chartFlatPointAdd"]
theorem chartFlatPointAdd {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (N : QuasicoherentSheaf (AsSmall.down.obj q).base.left) (V : Over q) :
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let _p := Over.post (X := q) down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    let test := normalSheafChartTests F q rfl
    let real := flatSlice_vectorModuleRealization F site q
    let M := real.choose_spec.choose.obj N
    let _R := site.structureSheafAsSmall.{0,1,1}.over q
    letI := conormalTranslationGrpObjAdapter N
    ∀ (x y : test.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp _).obj (op N)).X)
      (ξ υ ζ : (SheafOfModules.dual M).val.obj (op V)),
      isChartFlatDualPoint F site q rfl N V x ξ →
      isChartFlatDualPoint F site q rfl N V y υ →
      isChartFlatDualPoint F site q rfl N V (x * y) ζ → ζ = ξ + υ := by
  intro down p test real M R x y ξ υ ζ hx hy hz
  apply evaluateSheafDualSection_ext (R := R) (M := M)
  intro W f s
  let k : p.obj W ⟶ test.obj V := Over.homMk (p.map f).left (by
    change (p.map f).left ≫ ((p.obj V).hom ≫ 𝟙 _) = _
    rw [Category.comp_id, Over.w])
  have h₁ := chartFlatPointEvaluation F site q N V x ξ hx W f s k rfl
  have h₂ := chartFlatPointEvaluation F site q N V y υ hy W f s k rfl
  have h₃ := chartFlatPointEvaluation F site q N V _ ζ hz W f s k rfl
  erw [map_add, evaluateSheafDualSection_add (R := R) (M := M) s]
  let r := (real.choose.app (op W)).ringCatIsoToRingEquiv.trans ULift.ringEquiv.{0,1}
  apply r.injective
  rw [map_add]
  refine h₃.trans (Eq.trans ?_ (congrArg₂ (· + ·) h₁.symm h₂.symm))
  let _ := conormalTranslationGrpObjAdapter N
  have hm : ∀ (a b : p.obj W ⟶ ((relativeSpecSymmetricAlgebraAddGrp _).obj (op N)).X),
      relativeSpecSymmetricAlgebraPullbackHomEquiv N (p.obj W) (a * b) =
        relativeSpecSymmetricAlgebraPullbackHomEquiv N (p.obj W) a +
        relativeSpecSymmetricAlgebraPullbackHomEquiv N (p.obj W) b := by
    intro a b
    rw [← relativeSpecSymmetricAlgebraPullbackHomAddEquiv_apply,
      ← relativeSpecSymmetricAlgebraPullbackHomAddEquiv_apply,
      ← relativeSpecSymmetricAlgebraPullbackHomAddEquiv_apply]
    exact (relativeSpecSymmetricAlgebraPullbackHomAddEquiv N (p.obj W)).map_add' a b
  erw [MonObj.comp_mul k x y, hm]
  rfl


set_option backward.isDefEq.respectTransparency false in
/-- Given a module map E to H, the dual section induced by composing an H-point with the associated map of spectra is obtained by precomposition with the realized module map. -/
@[blueprint "HodgeAtoms.Stack.chartFlatPointPre"]
theorem chartFlatPointPre {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    {E N : QuasicoherentSheaf (AsSmall.down.obj q).base.left} (d : E ⟶ N) (V : Over q) :
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let _p := Over.post (X := q) down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    let test := normalSheafChartTests F q rfl
    let real := flatSlice_vectorModuleRealization F site q
    let M := real.choose_spec.choose.obj N
    let _R := site.structureSheafAsSmall.{0,1,1}.over q
    let L := real.choose_spec.choose.obj E
    ∀ (x : test.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp _).obj (op N)).X)
      (ξ : (SheafOfModules.dual M).val.obj (op V)) (υ : (SheafOfModules.dual L).val.obj (op V)),
      isChartFlatDualPoint F site q rfl N V x ξ →
      isChartFlatDualPoint F site q rfl E V (x ≫ ((relativeSpecSymmetricAlgebraAddGrp _).map d.op).hom.hom) υ →
      ((MonoidalClosed.pre (real.choose_spec.choose.map d)).app (𝟙_ _)).val.app (op V) ξ = υ := by
  intro down p test real M R L x ξ υ hx hy
  apply evaluateSheafDualSection_ext (R := R) (M := L)
  intro W f s
  let k : p.obj W ⟶ test.obj V := Over.homMk (p.map f).left (by
    change (p.map f).left ≫ ((p.obj V).hom ≫ 𝟙 _) = _
    rw [Category.comp_id, Over.w])
  let D := real.choose_spec.choose.map d
  let b := (MonoidalClosed.pre D).app (𝟙_ _)
  have h₁ := chartFlatPointEvaluation F site q N V x ξ hx W f (D.val.app (op W) s) k rfl
  have h₂ := chartFlatPointEvaluation F site q E V _ υ hy W f s k rfl
  erw [← PresheafOfModules.naturality_apply b.val f.op ξ,
    evaluateSheafDualSection_pre (R := R) (M := M) (M' := L) D s]
  let r := (real.choose.app (op W)).ringCatIsoToRingEquiv.trans ULift.ringEquiv.{0,1}
  apply r.injective
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  rw [← Category.assoc]
  erw [relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map]
  let a := real.choose_spec.choose_spec.2.choose
  have ha := congrArg ULift.down.{1,0} (ConcreteCategory.congr_hom
    (NatTrans.congr_app (a.hom.naturality d) (op W)) s)
  exact congrArg (fun z => (relativeSpecSymmetricAlgebraPullbackHomEquiv N (p.obj W)
    (k ≫ x)).val.app (op ⊤) z) ha

set_option backward.isDefEq.respectTransparency false in
/-- Bundle evaluation at every test and point into the chart identification. -/
@[blueprint "HodgeAtoms.Stack.isChartFlatDualPointIdentification.intro"]
theorem isChartFlatDualPointIdentification.intro {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U) (N : QuasicoherentSheaf U) :
    let O := site.structureSheafAsSmall.{0,1,1}
    let R := O.over q
    let realization := flatSlice_vectorModuleRealization F site q
    let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) :=
      sameScheme ▸ realization.choose_spec.choose
    let M := toFlat.obj N
    letI := TauCeti.SheafOfModules.monoidalClosed R
    ∀ identify : (∀ V : Over q, ((normalSheafChartTests F q sameScheme).obj V ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X) →
      (SheafOfModules.dual M).val.obj (op V)),
      (∀ V x, isChartFlatDualPoint F site q sameScheme N V x (identify V x)) →
        isChartFlatDualPointIdentification F site q sameScheme N identify := by
  intro O R realization toFlat M identify h
  exact h

end HodgeAtoms.Stack
