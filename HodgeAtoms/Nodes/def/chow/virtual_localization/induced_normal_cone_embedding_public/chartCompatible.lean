module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.fullyFaithfulOnFibres
public import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
public import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# The strengthened chart condition of the normal cone embedding definition

Ruling #101139 strengthens the chart condition of `IsInducedBy` by three compatible 2-cells
`σ`, `θ`, `τ` with one compatibility equation, and the requirement that the chart arrow `m` is
the canonical arrow built from the global 2-cell `χ`, `τ` and the chart morphism `j`.

This file gives the comparison 2-cell of a chart, the canonical arrow, and the chart condition
as a single sealed predicate `ChartClauseCompatible` for one chart.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The natural arrow `schemePointObject (schemeStackMap f >> j) ⟶ schemePointObject j` over
`f`: the component at the identity of the naturality isomorphism of the strong
transformation `j` at `f`. -/
noncomputable def evalArrow {X : StackInGroupoids.{u}} {U C : Scheme.{u}}
    (j : StackInGroupoids.Hom (schemeStack U) X) (f : C ⟶ U) :
    schemePointObject ((schemeStackMap f).vcomp j) ⟶ schemePointObject j where
  base := f
  fiber := (j.naturality (f.op.toLoc)).hom.toNatTrans.app ⟨⟨𝟙 U⟩⟩

/-- An isomorphism of strong transformations from a scheme gives an isomorphism of the
objects of the Grothendieck construction that they classify. -/
noncomputable def schemePointObjectIso {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    {η θ : StackInGroupoids.Hom (schemeStack T) X}
    (e : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor from η)
      (show (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor from θ)) :
    schemePointObject η ≅ schemePointObject θ := by
  let Γ : η.app ⟨op T⟩ ≅ θ.app ⟨op T⟩ :=
    { hom := e.hom.as.app ⟨op T⟩
      inv := e.inv.as.app ⟨op T⟩
      hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩) e.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩) e.inv_hom_id }
  let ψ : (η.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ ≅ (θ.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ :=
    (Cat.Hom.toNatIso Γ).app ⟨⟨𝟙 T⟩⟩
  exact (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor T).mapIso ψ

/-- The object classified by `j` is the object `u` whose fibre is the value of `j` at the
identity. -/
theorem schemePointObject_eq_of_fiber_eq {X : StackInGroupoids.{u}} {U : Scheme.{u}}
    {j : StackInGroupoids.Hom (schemeStack U) X}
    {u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (hbase : u.base = U)
    (hf : (j.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩ = hbase ▸ u.fiber) :
    schemePointObject j = u := by
  subst hbase
  apply Pseudofunctor.CoGrothendieck.ext
  · rfl
  · apply heq_of_eq
    exact hf

/-- The isomorphism `schemePointObject j ≅ B.u` for a closed base change chart `B` and an
arrow `j` from the chart to the source of `w` with the right fibre. -/
noncomputable def pointIso {W Z : StackInGroupoids.{u}} {w : StackInGroupoids.Hom W Z}
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
    (hj : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber) :
    schemePointObject j ≅ B.u :=
  eqToIso (schemePointObject_eq_of_fiber_eq rfl (by simpa using hj))

private theorem coGrothendieck_eqToHom_base {F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}}
    {a b : F.CoGrothendieck} (h : a = b) :
    (eqToHom h).base = eqToHom (congrArg (fun x : F.CoGrothendieck => x.base) h) := by
  cases h
  rfl

private theorem eqToHom_self {C : Type*} [Category C] {x : C} (h : x = x) :
    eqToHom h = 𝟙 x := by
  rw [Subsingleton.elim h rfl]
  simp

private theorem pointIso_hom_base_private {W Z : StackInGroupoids.{u}} {w : StackInGroupoids.Hom W Z}
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
    (hj : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber) :
    (pointIso B j hj).hom.base = 𝟙 B.u.base := by
  let h := schemePointObject_eq_of_fiber_eq (j := j) rfl (by simpa using hj)
  change (eqToHom h).base = 𝟙 B.u.base
  rw [coGrothendieck_eqToHom_base]
  exact eqToHom_self _

/-- The isomorphism `pointIso B j hj` lies over the identity of the chart base. -/
theorem pointIso_hom_base {W Z : StackInGroupoids.{u}} {w : StackInGroupoids.Hom W Z}
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
    (hj : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber) :
    (pointIso B j hj).hom.base = 𝟙 B.u.base :=
  pointIso_hom_base_private B j hj

/-- The comparison 2-cell of a chart: an isomorphism between the strong transformations
`schemeStackMap B.immersion >> B.t` and `j >> w` for a closed base change chart `B` of `w`
and an arrow `j` with the same fibre as `B.u`. -/
theorem nonempty_chartComparison {W Z : StackInGroupoids.{u}} {w : StackInGroupoids.Hom W Z}
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
    (hj : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber) :
    Nonempty (@Iso ((schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        (schemeStackMap B.immersion).vcomp B.t)
      (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        j.vcomp w)) := by
  have hfib : ((Pseudofunctor.CoGrothendieck.map w).obj B.u).fiber =
      (schemePointObject (j.vcomp w)).fiber := by
    change (w.app ⟨op B.u.base⟩).toFunctor.obj B.u.fiber =
      ((j.vcomp w).app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩
    rw [show ((j.vcomp w).app ⟨op B.u.base⟩) = (j.app ⟨op B.u.base⟩) ≫ (w.app ⟨op B.u.base⟩) from rfl]
    rw [show ((j.app ⟨op B.u.base⟩) ≫ (w.app ⟨op B.u.base⟩)).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ =
      (w.app ⟨op B.u.base⟩).toFunctor.obj ((j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩) from rfl]
    rw [hj]
  let f : schemePointObject (j.vcomp w) ⟶ schemePointObject B.t :=
    { base := B.immersion
      fiber := eqToHom hfib.symm ≫ B.arrow.fiber }
  have hf : f.base = B.immersion := rfl
  exact nonempty_iso_of_schemePointObject_arrow (j.vcomp w) B.t f B.immersion hf

/-- The canonical arrow: from the object of the total space classified by the bundle map of
the normal cone chart to the chart object of `W`, built from the global 2-cell `χ`, the
2-cell `τ` and the chart morphism `j`. -/
noncomputable def canonicalArrow
    {Z W D0 Vtot : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z}
    {zp : StackInGroupoids.Hom D0 W}
    {emb : StackInGroupoids.Hom D0 Vtot} {proj : StackInGroupoids.Hom Vtot W}
    (χ : @Iso (D0.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ W.toSchPseudofunctor from emb.vcomp proj)
      (show D0.toSchPseudofunctor ⟶ W.toSchPseudofunctor from zp))
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
    (hj : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber)
    (cB : StackInGroupoids.Hom (schemeStack (Over.mk B.immersion.normalConeToBase).left) D0)
    (τ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
        cB.vcomp zp)
      (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
        (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j)) :
    (Pseudofunctor.CoGrothendieck.map proj).obj
      (⟨(Over.mk B.immersion.normalConeToBase).left,
        ((cB.vcomp emb).app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩).toFunctor.obj
          ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩⟩ :
        Pseudofunctor.CoGrothendieck Vtot.toSchPseudofunctor) ⟶ B.u := by
  have hsrc : (Pseudofunctor.CoGrothendieck.map proj).obj
      (⟨(Over.mk B.immersion.normalConeToBase).left,
        ((cB.vcomp emb).app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩).toFunctor.obj
          ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩⟩ :
        Pseudofunctor.CoGrothendieck Vtot.toSchPseudofunctor) =
      schemePointObject ((cB.vcomp emb).vcomp proj) := by
    apply Pseudofunctor.CoGrothendieck.ext
    · rfl
    · apply heq_of_eq
      change (proj.app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩).toFunctor.obj
          (((cB.vcomp emb).app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩).toFunctor.obj
            ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩) =
        (((cB.vcomp emb).vcomp proj).app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩).toFunctor.obj
          ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩
      rw [show ((cB.vcomp emb).vcomp proj).app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩ =
          (cB.vcomp emb).app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩ ≫
            proj.app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩ from rfl]
      rw [show ((cB.vcomp emb).app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩ ≫
            proj.app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩).toFunctor.obj
              ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩ =
          (proj.app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩).toFunctor.obj
            (((cB.vcomp emb).app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩).toFunctor.obj
              ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩) from rfl]
  let e₁ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
        (cB.vcomp emb).vcomp proj)
      (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
        cB.vcomp zp) :=
    eqToIso (strongTrans_vcomp_assoc cB emb proj) ≪≫ Bicategory.whiskerLeftIso cB χ
  let e₂ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
        (cB.vcomp emb).vcomp proj)
      (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
        (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j) :=
    e₁ ≪≫ τ
  exact eqToHom hsrc ≫ (schemePointObjectIso e₂).hom ≫
    evalArrow j (Over.mk B.immersion.normalConeToBase).hom ≫ (pointIso B j hj).hom

/-- The base of the evaluation arrow of a morphism from a scheme stack is the base morphism. -/
private theorem evalArrow_base_private {X : StackInGroupoids.{u}} {U C : Scheme.{u}}
    (j : StackInGroupoids.Hom (schemeStack U) X) (f : C ⟶ U) :
    (evalArrow j f).base = f := rfl

theorem evalArrow_base {X : StackInGroupoids.{u}} {U C : Scheme.{u}}
    (j : StackInGroupoids.Hom (schemeStack U) X) (f : C ⟶ U) :
    (evalArrow j f).base = f := evalArrow_base_private j f

/-- The chart comparison 2-cell is the one given by the chart arrow: its inverse, evaluated
at the identity of the chart base and followed by the evaluation arrow of the chart of the
target, is the point arrow induced by `j` composed with `B.arrow`. -/
def ChartComparisonEq
    {Z W : StackInGroupoids.{u}} {w : StackInGroupoids.Hom W Z}
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
    (hj : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber)
    (chartComparison : @Iso ((schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        (schemeStackMap B.immersion).vcomp B.t)
      (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from j.vcomp w)) : Prop :=
  (coGrothendieckMapIso chartComparison.symm).hom.app
      (⟨B.u.base, show ULift.{u + 1} (Discrete (B.u.base ⟶ B.u.base)) from ⟨⟨𝟙 B.u.base⟩⟩⟩ :
        (schemeStack B.u.base).toSchPseudofunctor.CoGrothendieck) ≫
    evalArrow B.t B.immersion =
  (Pseudofunctor.CoGrothendieck.map w).map (pointIso B j hj).hom ≫ B.arrow

/-- The strengthened chart condition of ruling #101139 for one chart: the chart comparison
2-cell is the one given by the chart arrow, there exist compatible 2-cells `σ`, `θ`, `τ` with
the compatibility equation, and the chart arrow `m` is the canonical arrow built from `χ`,
`τ` and `j`. -/
def ChartClauseCompatible
    {Z W Dtot D0 Vtot : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {p : StackInGroupoids.Hom Dtot Z}
    {inc : StackInGroupoids.Hom D0 Dtot} {zp : StackInGroupoids.Hom D0 W}
    {emb : StackInGroupoids.Hom D0 Vtot} {proj : StackInGroupoids.Hom Vtot W}
    (χ : @Iso (D0.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ W.toSchPseudofunctor from emb.vcomp proj)
      (show D0.toSchPseudofunctor ⟶ W.toSchPseudofunctor from zp))
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp p))
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
    (hj : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber)
    (s : (Over.mk B.immersion.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
    (dB : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left) Dtot)
    (cB : StackInGroupoids.Hom (schemeStack (Over.mk B.immersion.normalConeToBase).left) D0)
    (hsg : s ≫ ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
        (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)) =
      (Over.mk B.immersion.normalConeToBase).hom ≫ B.immersion)
    (chartComparison : @Iso ((schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        (schemeStackMap B.immersion).vcomp B.t)
      (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from j.vcomp w))
    (m : (Pseudofunctor.CoGrothendieck.map proj).obj
      (⟨(Over.mk B.immersion.normalConeToBase).left,
        ((cB.vcomp emb).app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩).toFunctor.obj
          ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩⟩ :
        Pseudofunctor.CoGrothendieck Vtot.toSchPseudofunctor) ⟶ B.u)
    (_hm : m.base = (Over.mk B.immersion.normalConeToBase).hom) : Prop :=
  let C := (Over.mk B.immersion.normalConeToBase).left
  let Dd := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left
  let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
  let g0 : Dd ⟶ B.T := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
    (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
  let k : C ⟶ B.T := Chom ≫ B.immersion
  ChartComparisonEq B j hj chartComparison ∧
  ∃ (σ : @Iso ((schemeStack Dd).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack Dd).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack Dd).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap g0).vcomp B.t))
    (θ : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack C).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
    (τ : @Iso ((schemeStack C).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack C).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap Chom).vcomp j)),
    let a1 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from (cB.vcomp zp).vcomp w)
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from cB.vcomp (zp.vcomp w)) :=
      eqToIso (strongTrans_vcomp_assoc cB zp w)
    let a2 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from cB.vcomp (zp.vcomp w))
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from cB.vcomp (inc.vcomp p)) :=
      @Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
        D0.toSchPseudofunctor Z.toSchPseudofunctor cB
        (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
        (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp p) hcomm
    let a3 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from cB.vcomp (inc.vcomp p))
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from (cB.vcomp inc).vcomp p) :=
      eqToIso (strongTrans_vcomp_assoc cB inc p).symm
    let a4 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from (cB.vcomp inc).vcomp p)
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          ((schemeStackMap s).vcomp dB).vcomp p) :=
      @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
        Dtot.toSchPseudofunctor Z.toSchPseudofunctor
        (show (schemeStack C).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack C).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB) θ p
    let a5 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          ((schemeStackMap s).vcomp dB).vcomp p)
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap s).vcomp (dB.vcomp p)) :=
      eqToIso (strongTrans_vcomp_assoc (schemeStackMap s) dB p)
    let a6 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap s).vcomp (dB.vcomp p))
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap s).vcomp ((schemeStackMap g0).vcomp B.t)) :=
      @Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
        (schemeStack Dd).toSchPseudofunctor Z.toSchPseudofunctor (schemeStackMap s)
        (show (schemeStack Dd).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack Dd).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap g0).vcomp B.t) σ
    let a7 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap s).vcomp ((schemeStackMap g0).vcomp B.t))
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          ((schemeStackMap s).vcomp (schemeStackMap g0)).vcomp B.t) :=
      eqToIso (strongTrans_vcomp_assoc (schemeStackMap s) (schemeStackMap g0) B.t).symm
    let a8 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          ((schemeStackMap s).vcomp (schemeStackMap g0)).vcomp B.t)
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap k).vcomp B.t) :=
      @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
        (schemeStack B.T).toSchPseudofunctor Z.toSchPseudofunctor
        (show (schemeStack C).toSchPseudofunctor ⟶ (schemeStack B.T).toSchPseudofunctor from
          (schemeStackMap s).vcomp (schemeStackMap g0))
        (show (schemeStack C).toSchPseudofunctor ⟶ (schemeStack B.T).toSchPseudofunctor from
          schemeStackMap k) (schemeStackMapCompIso s g0 k hsg) B.t
    let a9 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap k).vcomp B.t)
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          ((schemeStackMap Chom).vcomp (schemeStackMap B.immersion)).vcomp B.t) :=
      @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
        (schemeStack B.T).toSchPseudofunctor Z.toSchPseudofunctor
        (show (schemeStack C).toSchPseudofunctor ⟶ (schemeStack B.T).toSchPseudofunctor from
          schemeStackMap k)
        (show (schemeStack C).toSchPseudofunctor ⟶ (schemeStack B.T).toSchPseudofunctor from
          (schemeStackMap Chom).vcomp (schemeStackMap B.immersion))
        (schemeStackMapCompIso Chom B.immersion k rfl).symm B.t
    let a10 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          ((schemeStackMap Chom).vcomp (schemeStackMap B.immersion)).vcomp B.t)
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap Chom).vcomp ((schemeStackMap B.immersion).vcomp B.t)) :=
      eqToIso (strongTrans_vcomp_assoc (schemeStackMap Chom) (schemeStackMap B.immersion) B.t)
    let a11 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap Chom).vcomp ((schemeStackMap B.immersion).vcomp B.t))
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap Chom).vcomp (j.vcomp w)) :=
      @Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
        (schemeStack B.u.base).toSchPseudofunctor Z.toSchPseudofunctor (schemeStackMap Chom)
        (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap B.immersion).vcomp B.t)
        (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from j.vcomp w)
        chartComparison
    let b1 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from (cB.vcomp zp).vcomp w)
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          ((schemeStackMap Chom).vcomp j).vcomp w) :=
      @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
        W.toSchPseudofunctor Z.toSchPseudofunctor
        (show (schemeStack C).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack C).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap Chom).vcomp j) τ w
    let b2 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          ((schemeStackMap Chom).vcomp j).vcomp w)
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap Chom).vcomp (j.vcomp w)) :=
      eqToIso (strongTrans_vcomp_assoc (schemeStackMap Chom) j w)
    (a1 ≪≫ a2 ≪≫ a3 ≪≫ a4 ≪≫ a5 ≪≫ a6 ≪≫ a7 ≪≫ a8 ≪≫ a9 ≪≫ a10 ≪≫ a11 = b1 ≪≫ b2)
      ∧ m = canonicalArrow χ B j hj cB τ

end HodgeAtoms.Stack
