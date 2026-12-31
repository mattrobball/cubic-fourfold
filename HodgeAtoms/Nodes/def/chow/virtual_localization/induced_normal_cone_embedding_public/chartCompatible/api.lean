module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.fullyFaithfulOnFibres
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

/-!
# API for the strengthened chart condition

The compatibility equation for fixed 2-cells `σ`, `θ`, `τ` (`ChartClauseEquation`), its
relation to `ChartClauseCompatible`, introduction and projection lemmas, and uniqueness of `τ`
for fixed `σ` and `θ` when `w` is fully faithful on every fibre.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The compatibility equation of the chart clause for fixed 2-cells `σ`, `θ` and `τ`. -/
def ChartClauseEquation
    {Z W Dtot D0 : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {p : StackInGroupoids.Hom Dtot Z}
    {inc : StackInGroupoids.Hom D0 Dtot} {zp : StackInGroupoids.Hom D0 W}
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp p))
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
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

    (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
    (τ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j)) : Prop :=
  let C := (Over.mk B.immersion.normalConeToBase).left
  let Dd := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left
  let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
  let g0 : Dd ⟶ B.T := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
    (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
  let k : C ⟶ B.T := Chom ≫ B.immersion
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

/-- The left side of the chart compatibility equation, as an isomorphism from the composite of
the chart comparison cell and the global pullback cell to the composite through the chart
morphism. -/
noncomputable def chartClauseLeftIso
    {Z W Dtot D0 : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {p : StackInGroupoids.Hom Dtot Z}
    {inc : StackInGroupoids.Hom D0 Dtot} {zp : StackInGroupoids.Hom D0 W}
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp p))
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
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
    (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB)) :
    let C := (Over.mk B.immersion.normalConeToBase).left
    @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from (cB.vcomp zp).vcomp w)
      (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp (j.vcomp w)) := by
  let C := (Over.mk B.immersion.normalConeToBase).left
  let Dd := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left
  let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
  let g0 : Dd ⟶ B.T := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
    (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
  let k : C ⟶ B.T := Chom ≫ B.immersion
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
  exact a1 ≪≫ a2 ≪≫ a3 ≪≫ a4 ≪≫ a5 ≪≫ a6 ≪≫ a7 ≪≫ a8 ≪≫ a9 ≪≫ a10 ≪≫ a11

/-- The associativity 2-cell on the right side of the chart compatibility equation. -/
noncomputable def chartClauseAssocIso
    {Z W : StackInGroupoids.{u}} {w : StackInGroupoids.Hom W Z}
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W) :
    let C := (Over.mk B.immersion.normalConeToBase).left
    @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        ((schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j).vcomp w)
      (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp (j.vcomp w)) :=
  eqToIso (strongTrans_vcomp_assoc
    (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom) j w)

private theorem chartClauseEquation_iff_leftIso_private
    {Z W Dtot D0 : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {p : StackInGroupoids.Hom Dtot Z}
    {inc : StackInGroupoids.Hom D0 Dtot} {zp : StackInGroupoids.Hom D0 W}
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp p))
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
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
    (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
    (τ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j)) :
    ChartClauseEquation hcomm B j s dB cB hsg chartComparison σ θ τ ↔
      chartClauseLeftIso hcomm B j s dB cB hsg chartComparison σ θ =
        @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor
          W.toSchPseudofunctor Z.toSchPseudofunctor
          (cB.vcomp zp)
          ((schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j) τ w ≪≫
          chartClauseAssocIso B j := by
  simp only [ChartClauseEquation, chartClauseLeftIso, chartClauseAssocIso]

theorem chartClauseEquation_iff_leftIso
    {Z W Dtot D0 : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {p : StackInGroupoids.Hom Dtot Z}
    {inc : StackInGroupoids.Hom D0 Dtot} {zp : StackInGroupoids.Hom D0 W}
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp p))
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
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
    (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
    (τ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j)) :
    ChartClauseEquation hcomm B j s dB cB hsg chartComparison σ θ τ ↔
      chartClauseLeftIso hcomm B j s dB cB hsg chartComparison σ θ =
        @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor
          W.toSchPseudofunctor Z.toSchPseudofunctor
          (cB.vcomp zp)
          ((schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j) τ w ≪≫
          chartClauseAssocIso B j :=
  chartClauseEquation_iff_leftIso_private hcomm B j s dB cB hsg chartComparison σ θ τ

/-- The chart-comparison equation: the inverse comparison 2-cell, evaluated at the identity of
the chart base and followed by the evaluation arrow of the chart of the target, is the point
arrow induced by `j` composed with `B.arrow`. -/
theorem chartComparisonEq_iff
    {Z W : StackInGroupoids.{u}} {w : StackInGroupoids.Hom W Z}
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
    (hj : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber)
    (chartComparison : @Iso ((schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        (schemeStackMap B.immersion).vcomp B.t)
      (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from j.vcomp w)) :
    ChartComparisonEq B j hj chartComparison ↔
      (coGrothendieckMapIso chartComparison.symm).hom.app
          (⟨B.u.base, show ULift.{u + 1} (Discrete (B.u.base ⟶ B.u.base)) from ⟨⟨𝟙 B.u.base⟩⟩⟩ :
            (schemeStack B.u.base).toSchPseudofunctor.CoGrothendieck) ≫
        evalArrow B.t B.immersion =
      (Pseudofunctor.CoGrothendieck.map w).map (pointIso B j hj).hom ≫ B.arrow :=
  Iff.rfl

/-- The chart condition is the existential form of the compatibility equation together with the
requirement that the chart arrow is the canonical arrow and the comparison 2-cell is the one
given by the chart arrow. -/
theorem chartClauseCompatible_iff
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
    (_hm : m.base = (Over.mk B.immersion.normalConeToBase).hom) :
    ChartClauseCompatible χ hcomm B j hj s dB cB hsg chartComparison m _hm ↔
      ChartComparisonEq B j hj chartComparison ∧
      ∃ (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
    (τ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j)),
        ChartClauseEquation hcomm B j s dB cB hsg chartComparison σ θ τ ∧
          m = canonicalArrow χ B j hj cB τ := by
  simp only [ChartClauseCompatible, ChartClauseEquation]

/-- Introduction of the chart condition from the chart-comparison equation and 2-cells `σ`,
`θ`, `τ` satisfying the compatibility equation. -/
theorem chartClauseCompatible_of_chartClauseEquation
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
    (_hm : m.base = (Over.mk B.immersion.normalConeToBase).hom)
    (hcomparison : ChartComparisonEq B j hj chartComparison)
    (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
    (τ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j))
    (heq : ChartClauseEquation hcomm B j s dB cB hsg chartComparison σ θ τ)
    (hcanon : m = canonicalArrow χ B j hj cB τ) :
    ChartClauseCompatible χ hcomm B j hj s dB cB hsg chartComparison m _hm := by
  rw [chartClauseCompatible_iff]
  exact ⟨hcomparison, σ, θ, τ, heq, hcanon⟩

/-- Projection of the chart condition to the 2-cells `σ`, `θ`, `τ` satisfying the compatibility
equation and the canonical arrow. -/
theorem chartClauseCompatible_exists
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
    (_hm : m.base = (Over.mk B.immersion.normalConeToBase).hom)
    (h : ChartClauseCompatible χ hcomm B j hj s dB cB hsg chartComparison m _hm) :
    ∃ (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
    (τ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j)),
      ChartClauseEquation hcomm B j s dB cB hsg chartComparison σ θ τ ∧
        m = canonicalArrow χ B j hj cB τ :=
  ((chartClauseCompatible_iff χ hcomm B j hj s dB cB hsg chartComparison m _hm).mp h).2

/-- The right whiskering of an isomorphism of strong transformations is injective on
isomorphisms up to a fixed isomorphism of the targets, when `h` is fully faithful on every
fibre. -/
theorem whiskerRightIso_eq_of_trans_eq {B : Type*} [Bicategory B] {a b c : B}
    {f g : a ⟶ b} {h : b ⟶ c} {z : a ⟶ c} (hw : IsFibrewiseFullyFaithful h) {τ τ' : f ≅ g}
    (e : g ≫ h ≅ z)
    (heq : Bicategory.whiskerRightIso τ h ≪≫ e = Bicategory.whiskerRightIso τ' h ≪≫ e) :
    τ = τ' := by
  have h1 : Bicategory.whiskerRightIso τ h = Bicategory.whiskerRightIso τ' h := by
    have h2 := congrArg (fun x => x ≪≫ e.symm) heq
    simpa using h2
  have h3 : τ.hom ▷ h = τ'.hom ▷ h := by
    have h4 := congrArg Iso.hom h1
    simpa using h4
  exact Iso.ext (ext_of_whiskerRight_eq hw h3)

/-- For fixed `σ` and `θ` the 2-cell `τ` satisfying the compatibility equation is unique when
`w` is fully faithful on every fibre. -/
theorem chartClauseEquation_tau_unique
    {Z W Dtot D0 Vtot : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {p : StackInGroupoids.Hom Dtot Z}
    {inc : StackInGroupoids.Hom D0 Dtot} {zp : StackInGroupoids.Hom D0 W}
    {_emb : StackInGroupoids.Hom D0 Vtot} {_proj : StackInGroupoids.Hom Vtot W}
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp p))
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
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

    (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
    (τ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j))
    (τ' : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j))
    (hw : IsFibrewiseFullyFaithful (show W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from w))
    (h : ChartClauseEquation hcomm B j s dB cB hsg chartComparison σ θ τ)
    (h' : ChartClauseEquation hcomm B j s dB cB hsg chartComparison σ θ τ') :
    τ = τ' := by
  simp only [ChartClauseEquation] at h h'
  have hh := h.symm.trans h'
  exact whiskerRightIso_eq_of_trans_eq hw _ hh


/-- Given 2-cells `σ` and `θ` and `w` fully faithful on every fibre, a 2-cell `τ` satisfying the
compatibility equation exists: it is the unique lift through `w` of the left side of the
equation. -/
theorem exists_chartClauseEquation_tau
    {Z W Dtot D0 Vtot : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {p : StackInGroupoids.Hom Dtot Z}
    {inc : StackInGroupoids.Hom D0 Dtot} {zp : StackInGroupoids.Hom D0 W}
    {_emb : StackInGroupoids.Hom D0 Vtot} {_proj : StackInGroupoids.Hom Vtot W}
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp p))
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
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

    (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
    (hw : IsFibrewiseFullyFaithful (show W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from w)) :
    ∃ τ, ChartClauseEquation hcomm B j s dB cB hsg chartComparison σ θ τ := by
  let C := (Over.mk B.immersion.normalConeToBase).left
  let Dd := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left
  let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
  let g0 : Dd ⟶ B.T := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
    (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
  let k : C ⟶ B.T := Chom ≫ B.immersion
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
  let b2 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        ((schemeStackMap Chom).vcomp j).vcomp w)
      (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        (schemeStackMap Chom).vcomp (j.vcomp w)) :=
    eqToIso (strongTrans_vcomp_assoc (schemeStackMap Chom) j w)
  let L := a1 ≪≫ a2 ≪≫ a3 ≪≫ a4 ≪≫ a5 ≪≫ a6 ≪≫ a7 ≪≫ a8 ≪≫ a9 ≪≫ a10 ≪≫ a11
  let η := L ≪≫ b2.symm
  obtain ⟨τ, hτ, -⟩ := iso_of_whiskerRight_iso hw η
  refine ⟨τ, ?_⟩
  simp only [ChartClauseEquation]
  change L = @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
    W.toSchPseudofunctor Z.toSchPseudofunctor
    (show (schemeStack C).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
    (show (schemeStack C).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
      (schemeStackMap Chom).vcomp j) τ w ≪≫ b2
  have hb1 : @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
    W.toSchPseudofunctor Z.toSchPseudofunctor
    (show (schemeStack C).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
    (show (schemeStack C).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
      (schemeStackMap Chom).vcomp j) τ w = L ≪≫ b2.symm := by
    apply Iso.ext
    exact hτ
  rw [hb1]
  simp

set_option backward.isDefEq.respectTransparency false

private abbrev canonPt (P : Scheme.{u}) : (schemeStack P).toSchPseudofunctor.CoGrothendieck :=
  ⟨P, show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩⟩

private lemma canonMapIso_trans_app {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    {a b c : StackInGroupoids.Hom (schemeStack T) X}
    (e1 : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory a b)
    (e2 : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory b c)
    (x : (schemeStack T).toSchPseudofunctor.CoGrothendieck) :
    (coGrothendieckMapIso (e1 ≪≫ e2)).hom.app x =
      (coGrothendieckMapIso e1).hom.app x ≫
        (coGrothendieckMapIso e2).hom.app x := by
  rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
    coGrothendieckMapIso_hom_app]
  rw [Iso.trans_hom]
  rw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
  rw [CategoryTheory.Cat.Hom.toNatTrans_comp]
  simp only [CategoryTheory.NatTrans.comp_app]
  rw [Functor.map_comp]

private lemma eqToHom_self' {C : Type*} [Category C] {x : C} (h : x = x) :
    eqToHom h = 𝟙 x := by
  rw [Subsingleton.elim h rfl, eqToHom_refl]

private lemma canonMapIso_inv_app {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    {a b : StackInGroupoids.Hom (schemeStack T) X}
    (e : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory a b)
    (x : (schemeStack T).toSchPseudofunctor.CoGrothendieck) :
    (coGrothendieckMapIso e.symm).hom.app x =
      (coGrothendieckMapIso e).inv.app x := by
  have hcomp : (coGrothendieckMapIso e).hom.app x ≫
      (coGrothendieckMapIso e.symm).hom.app x = 𝟙 _ := by
    rw [← canonMapIso_trans_app e e.symm x]
    have he : e ≪≫ e.symm = @Iso.refl ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory a := by
      apply @CategoryTheory.Iso.ext ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory _ _ _ _
      simp [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom]
    rw [he]
    rw [coGrothendieckMapIso_hom_app]
    simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
      CategoryTheory.Cat.Hom₂.id_app]
    exact (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor x.base).map_id _
  have := CategoryTheory.IsIso.eq_inv_of_hom_inv_id hcomp
  simpa using this


private noncomputable def canonPtHom {W U : Scheme.{u}} (h : W ⟶ U) :
    (⟨W, show ULift.{u + 1} (Discrete (W ⟶ U)) from ⟨⟨h⟩⟩⟩ :
      Pseudofunctor.CoGrothendieck (schemeStack U).toSchPseudofunctor) ⟶
    (⟨U, show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩⟩ :
      Pseudofunctor.CoGrothendieck (schemeStack U).toSchPseudofunctor) :=
  ⟨h, eqToHom (by
    change (⟨⟨h⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ U))) = ⟨⟨h ≫ 𝟙 U⟩⟩
    simp)⟩

private lemma canonMap_ptHom {X : StackInGroupoids.{u}} {U W : Scheme.{u}}
    (j : StackInGroupoids.Hom (schemeStack U) X) (f : W ⟶ U) :
    (Pseudofunctor.CoGrothendieck.map j).map (canonPtHom f) = evalArrow j f := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp [canonPtHom, evalArrow, Pseudofunctor.CoGrothendieck.map_map_fiber]

private lemma canonMap_evalArrow {X Y : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y X)
    {U C : Scheme.{u}} (j : StackInGroupoids.Hom (schemeStack U) Y) (s : C ⟶ U) :
    (Pseudofunctor.CoGrothendieck.map p).map (evalArrow j s) =
      evalArrow (j.vcomp p) s := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [Pseudofunctor.CoGrothendieck.map_map_fiber, evalArrow, eqToHom_self',
    Category.comp_id]
  simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax_naturality,
    Oplax.StrongTrans.vcomp_naturality_hom]
  erw [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.comp_app,
    CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.comp_app,
    CategoryTheory.Cat.associator_inv_app, CategoryTheory.Cat.associator_hom_app,
    CategoryTheory.Cat.associator_inv_app, CategoryTheory.Cat.whiskerLeft_app,
    CategoryTheory.Cat.whiskerRight_app, Category.id_comp, Category.comp_id,
    eqToHom_refl, Category.id_comp]
  rfl

private lemma canonSchemeStack_hom_ext {E : Scheme.{u}}
    {x y : (schemeStack E).toSchPseudofunctor.CoGrothendieck}
    (f g : x ⟶ y) (h : f.base = g.base) : f = g := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ h
  haveI : IsDiscrete ((schemeStack E).toSchPseudofunctor.obj ⟨op x.base⟩) := by
    dsimp only [schemeStack]
    infer_instance
  exact Subsingleton.elim _ _

private lemma canonEvalArrow_schemeStackMap_ptHom {C D E : Scheme.{u}}
    (g0 : D ⟶ E) (s : C ⟶ D) :
    evalArrow (schemeStackMap g0) s ≫ canonPtHom g0 = canonPtHom (s ≫ g0) := by
  apply canonSchemeStack_hom_ext
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, evalArrow, canonPtHom]

private lemma canonCompIso_eval_comp_ptHom
    {C D E : Scheme.{u}} (f : C ⟶ D) (g : D ⟶ E) (k : C ⟶ E) (h : f ≫ g = k) :
    (coGrothendieckMapIso (schemeStackMapCompIso f g k h)).hom.app (canonPt C) ≫ canonPtHom k =
      canonPtHom (f ≫ g) := by
  apply canonSchemeStack_hom_ext
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
    coGrothendieckMapIso_hom_app, Pseudofunctor.CoGrothendieck.ι_map_base,
    Category.id_comp, canonPtHom]
  exact h.symm

private lemma canonMapIso_eqToIso {F G : SchPseudofunctor.{u}}
    {a b : Pseudofunctor.StrongTrans F G} (h : a = b)
    (x : Pseudofunctor.CoGrothendieck F) :
    (coGrothendieckMapIso
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory a b h)).hom.app x =
      eqToHom (congrArg (fun k => (Pseudofunctor.CoGrothendieck.map k).obj x) h) := by
  subst h
  change (coGrothendieckMapIso
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory a a rfl)).hom.app x =
    eqToHom (rfl : (Pseudofunctor.CoGrothendieck.map a).obj x =
      (Pseudofunctor.CoGrothendieck.map a).obj x)
  rw [eqToIso_refl, eqToHom_refl, coGrothendieckMapIso_hom_app]
  simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
    CategoryTheory.Cat.Hom₂.id_app]
  change (Pseudofunctor.CoGrothendieck.ι G x.base).map
      (𝟙 ((a.app ⟨op x.base⟩).toFunctor.obj x.fiber)) =
    𝟙 ((Pseudofunctor.CoGrothendieck.ι G x.base).obj
      ((a.app ⟨op x.base⟩).toFunctor.obj x.fiber))
  exact (Pseudofunctor.CoGrothendieck.ι G x.base).map_id _

private lemma canonMapIso_whiskerRight {C : Scheme.{u}}
    {X Y : StackInGroupoids.{u}} (w : StackInGroupoids.Hom X Y)
    {f g : StackInGroupoids.Hom (schemeStack C) X}
    (e : @Iso ((schemeStack C).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory f g)
    (x : (schemeStack C).toSchPseudofunctor.CoGrothendieck) :
    (Pseudofunctor.CoGrothendieck.map w).map
        ((coGrothendieckMapIso e).hom.app x) =
      (coGrothendieckMapIso
        (@Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
          X.toSchPseudofunctor Y.toSchPseudofunctor f g e w)).hom.app x := by
  rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app]
  rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
  rw [Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.whiskerRight_as_app]
  rw [CategoryTheory.Cat.whiskerRight_app]

private lemma canonMapIso_whiskerLeft {C : Scheme.{u}} {D Z : StackInGroupoids.{u}}
    {a b : StackInGroupoids.Hom D Z}
    (f : StackInGroupoids.Hom (schemeStack C) D)
    (e : @Iso (D.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory a b)
    (x : (schemeStack C).toSchPseudofunctor.CoGrothendieck) :
    (coGrothendieckMapIso
      (@Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
        D.toSchPseudofunctor Z.toSchPseudofunctor f a b e)).hom.app x =
      (coGrothendieckMapIso e).hom.app
        ((Pseudofunctor.CoGrothendieck.map f).obj x) := by
  rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app]
  rw [Bicategory.whiskerLeftIso_hom]
  rw [Pseudofunctor.StrongTrans.whiskerLeft_as_app]
  rw [CategoryTheory.Cat.whiskerLeft_app]
  rfl

private lemma canonVcomp_assoc_eval_eq_id {X Y Z Q : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y Z)
    (h : StackInGroupoids.Hom Z Q)
    (x : X.toSchPseudofunctor.CoGrothendieck) :
    (coGrothendieckMapIso
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
        ((f.vcomp g).vcomp h) (f.vcomp (g.vcomp h))
        (strongTrans_vcomp_assoc f g h))).hom.app x =
      𝟙 ((Pseudofunctor.CoGrothendieck.map ((f.vcomp g).vcomp h)).obj x) := by
  rw [canonMapIso_eqToIso]
  exact eqToHom_refl _ _

private lemma canonVcomp_assoc_symm_eval_eq_id {X Y Z Q : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y Z)
    (h : StackInGroupoids.Hom Z Q)
    (x : X.toSchPseudofunctor.CoGrothendieck) :
    (coGrothendieckMapIso
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
        (f.vcomp (g.vcomp h)) ((f.vcomp g).vcomp h)
        (strongTrans_vcomp_assoc f g h).symm)).hom.app x =
      𝟙 ((Pseudofunctor.CoGrothendieck.map (f.vcomp (g.vcomp h))).obj x) := by
  rw [canonMapIso_eqToIso]
  exact eqToHom_refl _ _

private lemma canonEvalArrow_naturality
    {X : StackInGroupoids.{u}} {U W : Scheme.{u}}
    {a b : StackInGroupoids.Hom (schemeStack U) X}
    (e : @Iso ((schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory a b)
    (f : W ⟶ U) :
    evalArrow a f ≫ (coGrothendieckMapIso e).hom.app (canonPt U) =
      (coGrothendieckMapIso e).hom.app
          (⟨W, show ULift.{u + 1} (Discrete (W ⟶ U)) from ⟨⟨f⟩⟩⟩ :
            (schemeStack U).toSchPseudofunctor.CoGrothendieck) ≫
        evalArrow b f := by
  have hnat := (coGrothendieckMapIso e).hom.naturality (canonPtHom f)
  rw [← canonMap_ptHom a f, ← canonMap_ptHom b f]
  have hnat' : (Pseudofunctor.CoGrothendieck.map a).map (canonPtHom f) ≫
        (coGrothendieckMapIso e).hom.app (canonPt U) =
      (coGrothendieckMapIso e).hom.app
          (⟨W, show ULift.{u + 1} (Discrete (W ⟶ U)) from ⟨⟨f⟩⟩⟩ :
            (schemeStack U).toSchPseudofunctor.CoGrothendieck) ≫
        (Pseudofunctor.CoGrothendieck.map b).map (canonPtHom f) := hnat
  exact hnat'

private noncomputable def canonVcompComparisonIso {X : StackInGroupoids.{u}}
    {C D E : Scheme.{u}} (j : StackInGroupoids.Hom (schemeStack E) X)
    (s : C ⟶ D) (g0 : D ⟶ E) (k : C ⟶ E) (h : s ≫ g0 = k) :
    @CategoryTheory.Iso ((schemeStack C).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack C).toSchPseudofunctor ⟶ X.toSchPseudofunctor from
        (schemeStackMap s).vcomp ((schemeStackMap g0).vcomp j))
      (show (schemeStack C).toSchPseudofunctor ⟶ X.toSchPseudofunctor from
        (schemeStackMap k).vcomp j) :=
  (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap s).vcomp ((schemeStackMap g0).vcomp j))
      (((schemeStackMap s).vcomp (schemeStackMap g0)).vcomp j)
      (strongTrans_vcomp_assoc (schemeStackMap s) (schemeStackMap g0) j).symm) ≪≫
    (@Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
      (schemeStack E).toSchPseudofunctor X.toSchPseudofunctor
      ((schemeStackMap s).vcomp (schemeStackMap g0))
      (schemeStackMap k)
      (schemeStackMapCompIso s g0 k h) j)

private lemma canonEval_vcompComparisonIso {X : StackInGroupoids.{u}}
    {C D E : Scheme.{u}} (j : StackInGroupoids.Hom (schemeStack E) X)
    (s : C ⟶ D) (g0 : D ⟶ E) (k : C ⟶ E) (h : s ≫ g0 = k) :
    (coGrothendieckMapIso (canonVcompComparisonIso j s g0 k h)).hom.app (canonPt C) =
      (Pseudofunctor.CoGrothendieck.map j).map
        ((coGrothendieckMapIso (schemeStackMapCompIso s g0 k h)).hom.app (canonPt C)) := by
  dsimp only [canonVcompComparisonIso]
  rw [canonMapIso_trans_app,
    canonVcomp_assoc_symm_eval_eq_id, Category.id_comp]
  rw [canonMapIso_whiskerRight]

private lemma canonEvalArrow_comp_vcomp {X : StackInGroupoids.{u}}
    {C D E : Scheme.{u}} (j : StackInGroupoids.Hom (schemeStack E) X)
    (g0 : D ⟶ E) (s : C ⟶ D) (k : C ⟶ E) (hsg : s ≫ g0 = k) :
    (coGrothendieckMapIso (canonVcompComparisonIso j s g0 k hsg)).hom.app (canonPt C) ≫
        evalArrow j k =
      evalArrow ((schemeStackMap g0).vcomp j) s ≫ evalArrow j g0 := by
  rw [canonEval_vcompComparisonIso, ← canonMap_ptHom j k,
    ← Functor.map_comp, canonCompIso_eval_comp_ptHom s g0 k hsg,
    canonMap_ptHom j (s ≫ g0)]
  rw [← canonMap_evalArrow j (schemeStackMap g0) s,
    ← canonMap_ptHom j g0, ← Functor.map_comp,
    canonEvalArrow_schemeStackMap_ptHom, canonMap_ptHom j (s ≫ g0)]

private lemma canonEqToHom_trans {C : Type*} [Category C] {a b c : C}
    (h1 : a = b) (h2 : b = c) :
    eqToHom h1 ≫ eqToHom h2 = eqToHom (h1.trans h2) := by
  subst h1
  subst h2
  simp

private lemma canonSchemePointObjectIso {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    {a b : StackInGroupoids.Hom (schemeStack T) X}
    (e : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory a b) :
    (schemePointObjectIso e).hom = (coGrothendieckMapIso e).hom.app (canonPt T) := by
  simp only [schemePointObjectIso, coGrothendieckMapIso_hom_app]
  rfl

private theorem canonCanonicalArrow_eqToIso
    {Z W D0 Vtot : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {zp : StackInGroupoids.Hom D0 W}
    {emb : StackInGroupoids.Hom D0 Vtot} {proj : StackInGroupoids.Hom Vtot W}
    (he : emb.vcomp proj = zp)
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
    (hj : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber)
    (cB : StackInGroupoids.Hom (schemeStack (Over.mk B.immersion.normalConeToBase).left) D0)
    (τ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j))
    (hsrcEq : (Pseudofunctor.CoGrothendieck.map proj).obj
        ((Pseudofunctor.CoGrothendieck.map emb).obj (schemePointObject cB)) =
      (Pseudofunctor.CoGrothendieck.map zp).obj (schemePointObject cB)) :
    canonicalArrow (eqToIso he) B j hj cB τ =
      eqToHom hsrcEq ≫
        (coGrothendieckMapIso τ).hom.app (canonPt (Over.mk B.immersion.normalConeToBase).left) ≫
        evalArrow j (Over.mk B.immersion.normalConeToBase).hom ≫
        (pointIso B j hj).hom := by
  simp only [canonicalArrow]
  rw [canonSchemePointObjectIso]
  let C := (Over.mk B.immersion.normalConeToBase).left
  let e1 : @Iso ((schemeStack C).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack C).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
        (cB.vcomp emb).vcomp proj)
      (show (schemeStack C).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp) :=
    (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
      ((cB.vcomp emb).vcomp proj) (cB.vcomp (emb.vcomp proj))
      (strongTrans_vcomp_assoc cB emb proj)) ≪≫
      (@Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
        D0.toSchPseudofunctor W.toSchPseudofunctor cB (emb.vcomp proj) zp
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory (emb.vcomp proj) zp he))
  change eqToHom (show (Pseudofunctor.CoGrothendieck.map proj).obj
        ((Pseudofunctor.CoGrothendieck.map emb).obj (schemePointObject cB)) =
      schemePointObject ((cB.vcomp emb).vcomp proj) from rfl) ≫
      (coGrothendieckMapIso (e1 ≪≫ τ)).hom.app (canonPt C) ≫
        evalArrow j (Over.mk B.immersion.normalConeToBase).hom ≫ (pointIso B j hj).hom =
    eqToHom hsrcEq ≫
      (coGrothendieckMapIso τ).hom.app (canonPt C) ≫
        evalArrow j (Over.mk B.immersion.normalConeToBase).hom ≫ (pointIso B j hj).hom
  rw [canonMapIso_trans_app e1 τ]
  have hpre : (coGrothendieckMapIso e1).hom.app (canonPt C) = eqToHom hsrcEq := by
    rw [show e1 = (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
        ((cB.vcomp emb).vcomp proj) (cB.vcomp (emb.vcomp proj))
        (strongTrans_vcomp_assoc cB emb proj)) ≪≫
      (@Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
        D0.toSchPseudofunctor W.toSchPseudofunctor cB (emb.vcomp proj) zp
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory (emb.vcomp proj) zp he)) from rfl]
    rw [canonMapIso_trans_app]
    rw [canonMapIso_eqToIso (strongTrans_vcomp_assoc cB emb proj) (canonPt C)]
    rw [canonMapIso_whiskerLeft cB
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory (emb.vcomp proj) zp he) (canonPt C)]
    rw [canonMapIso_eqToIso he ((Pseudofunctor.CoGrothendieck.map cB).obj (canonPt C))]
    rw [canonEqToHom_trans]
  rw [eqToHom_refl, Category.id_comp]
  rw [hpre]
  rw [Category.assoc]

private lemma canonEvalLeftIso
    {Z W Dtot D0 : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {p : StackInGroupoids.Hom Dtot Z}
    {inc : StackInGroupoids.Hom D0 Dtot} {zp : StackInGroupoids.Hom D0 W}
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp p))
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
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
    (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB)) :
    let C := (Over.mk B.immersion.normalConeToBase).left
    let Dd := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left
    let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
    let g0 : Dd ⟶ B.T := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
      (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
    let k : C ⟶ B.T := Chom ≫ B.immersion
    (coGrothendieckMapIso (chartClauseLeftIso hcomm B j s dB cB hsg chartComparison σ θ)).hom.app (canonPt C)
      = (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) ≫
        (Pseudofunctor.CoGrothendieck.map p).map ((coGrothendieckMapIso θ).hom.app (canonPt C)) ≫
        (coGrothendieckMapIso σ).hom.app
          ((Pseudofunctor.CoGrothendieck.map (schemeStackMap s)).obj (canonPt C)) ≫
        (coGrothendieckMapIso
          (@Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
            (schemeStack B.T).toSchPseudofunctor Z.toSchPseudofunctor
            ((schemeStackMap s).vcomp (schemeStackMap g0))
            (schemeStackMap k)
            (schemeStackMapCompIso s g0 k hsg) B.t)).hom.app (canonPt C) ≫
        (coGrothendieckMapIso
          (@Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
            (schemeStack B.T).toSchPseudofunctor Z.toSchPseudofunctor
            (schemeStackMap k)
            ((schemeStackMap Chom).vcomp (schemeStackMap B.immersion))
            (schemeStackMapCompIso Chom B.immersion k rfl).symm B.t)).hom.app (canonPt C) ≫
        (coGrothendieckMapIso chartComparison).hom.app
          ((Pseudofunctor.CoGrothendieck.map (schemeStackMap Chom)).obj (canonPt C)) := by
  let C := (Over.mk B.immersion.normalConeToBase).left
  let Dd := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left
  let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
  let g0 : Dd ⟶ B.T := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
    (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
  let k : C ⟶ B.T := Chom ≫ B.immersion
  simp only [chartClauseLeftIso]
  simp only [canonMapIso_trans_app]
  rw [canonVcomp_assoc_eval_eq_id cB zp w (canonPt C),
    canonVcomp_assoc_symm_eval_eq_id cB inc p (canonPt C),
    canonVcomp_assoc_eval_eq_id (schemeStackMap s) dB p (canonPt C),
    canonVcomp_assoc_symm_eval_eq_id (schemeStackMap s) (schemeStackMap g0) B.t (canonPt C),
    canonVcomp_assoc_eval_eq_id (schemeStackMap Chom) (schemeStackMap B.immersion) B.t (canonPt C)]
  rw [canonMapIso_whiskerLeft cB hcomm (canonPt C),
    canonMapIso_whiskerLeft (schemeStackMap s) σ (canonPt C),
    canonMapIso_whiskerLeft (schemeStackMap Chom) chartComparison (canonPt C)]
  rw [← canonMapIso_whiskerRight p θ (canonPt C),
    ← canonMapIso_whiskerRight B.t
      (schemeStackMapCompIso s g0 k hsg) (canonPt C),
    ← canonMapIso_whiskerRight B.t
      ((schemeStackMapCompIso Chom B.immersion k rfl).symm) (canonPt C)]
  repeat erw [Category.id_comp]
  try rfl

private lemma canonTauEval_eq
    {Z W Dtot D0 : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {p : StackInGroupoids.Hom Dtot Z}
    {inc : StackInGroupoids.Hom D0 Dtot} {zp : StackInGroupoids.Hom D0 W}
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp p))
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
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

    (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
    (τ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j))
    (hEqτ : ChartClauseEquation hcomm B j s dB cB hsg chartComparison σ θ τ) :
    let C := (Over.mk B.immersion.normalConeToBase).left
    let Dd := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left
    let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
    let g0 : Dd ⟶ B.T := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
      (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
    let k : C ⟶ B.T := Chom ≫ B.immersion
    (Pseudofunctor.CoGrothendieck.map w).map ((coGrothendieckMapIso τ).hom.app (canonPt C)) =
      (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) ≫
        (Pseudofunctor.CoGrothendieck.map p).map ((coGrothendieckMapIso θ).hom.app (canonPt C)) ≫
        (coGrothendieckMapIso σ).hom.app
          ((Pseudofunctor.CoGrothendieck.map (schemeStackMap s)).obj (canonPt C)) ≫
        (coGrothendieckMapIso
          (@Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
            (schemeStack B.T).toSchPseudofunctor Z.toSchPseudofunctor
            ((schemeStackMap s).vcomp (schemeStackMap g0))
            (schemeStackMap k)
            (schemeStackMapCompIso s g0 k hsg) B.t)).hom.app (canonPt C) ≫
        (coGrothendieckMapIso
          (@Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
            (schemeStack B.T).toSchPseudofunctor Z.toSchPseudofunctor
            (schemeStackMap k)
            ((schemeStackMap Chom).vcomp (schemeStackMap B.immersion))
            (schemeStackMapCompIso Chom B.immersion k rfl).symm B.t)).hom.app (canonPt C) ≫
        (coGrothendieckMapIso chartComparison).hom.app
          ((Pseudofunctor.CoGrothendieck.map (schemeStackMap Chom)).obj (canonPt C)) := by
  let C := (Over.mk B.immersion.normalConeToBase).left
  let Dd := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left
  let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
  let g0 : Dd ⟶ B.T := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
    (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
  let k : C ⟶ B.T := Chom ≫ B.immersion
  have hleft := (chartClauseEquation_iff_leftIso hcomm B j s dB cB hsg chartComparison σ θ τ).1 hEqτ
  have hE : (coGrothendieckMapIso (chartClauseLeftIso hcomm B j s dB cB hsg chartComparison σ θ)).hom.app (canonPt C)
      = (Pseudofunctor.CoGrothendieck.map w).map ((coGrothendieckMapIso τ).hom.app (canonPt C)) := by
    have hcong := congrArg (fun e => (coGrothendieckMapIso e).hom.app (canonPt C)) hleft
    rw [canonMapIso_trans_app] at hcong
    rw [← canonMapIso_whiskerRight] at hcong
    have hasso : (coGrothendieckMapIso (chartClauseAssocIso B j)).hom.app (canonPt C) = 𝟙 _ := by
      simp only [chartClauseAssocIso]
      exact canonVcomp_assoc_eval_eq_id (schemeStackMap Chom) j w (canonPt C)
    rw [hasso] at hcong
    erw [Category.comp_id] at hcong
    exact hcong
  exact hE.symm.trans (canonEvalLeftIso hcomm B j s dB cB hsg chartComparison σ θ)

private lemma canonReducedLeft
    {Z W Dtow D0 : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {p : StackInGroupoids.Hom Dtow Z}
    {inc : StackInGroupoids.Hom D0 Dtow} {zp : StackInGroupoids.Hom D0 W}
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp p))
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
    (s : (Over.mk B.immersion.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
    (dB : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left) Dtow)
    (cB : StackInGroupoids.Hom (schemeStack (Over.mk B.immersion.normalConeToBase).left) D0)
    (hsg : s ≫ ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
        (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)) =
      (Over.mk B.immersion.normalConeToBase).hom ≫ B.immersion)
    (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtow.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtow.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtow.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
    (δ : (Pseudofunctor.CoGrothendieck.map inc).obj (schemePointObject cB) ⟶
        schemePointObject dB)
    (cTerm : (Pseudofunctor.CoGrothendieck.map p).obj (schemePointObject dB) ⟶
        schemePointObject B.t)
    (hθc : (coGrothendieckMapIso θ).hom.app
          (canonPt (Over.mk B.immersion.normalConeToBase).left) ≫ evalArrow dB s = δ)
    (hσ : (coGrothendieckMapIso σ).hom.app
          (canonPt (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left) ≫
          evalArrow B.t ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
            (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)) = cTerm) :
    (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) ≫
        (Pseudofunctor.CoGrothendieck.map p).map δ ≫ cTerm =
      (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) ≫
        (Pseudofunctor.CoGrothendieck.map p).map
          ((coGrothendieckMapIso θ).hom.app (canonPt (Over.mk B.immersion.normalConeToBase).left)) ≫
        (coGrothendieckMapIso σ).hom.app
          ((Pseudofunctor.CoGrothendieck.map (schemeStackMap s)).obj
            (canonPt (Over.mk B.immersion.normalConeToBase).left)) ≫
        evalArrow ((schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
            (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t) s ≫
        evalArrow B.t ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
          (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)) := by
  let C := (Over.mk B.immersion.normalConeToBase).left
  let Dd := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left
  let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
  let g0 : Dd ⟶ B.T := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
    (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
  let k : C ⟶ B.T := Chom ≫ B.immersion
  rw [← hθc, ← hσ]
  simp only [Functor.map_comp]
  simp only [Category.assoc]
  rw [canonMap_evalArrow p dB s]
  rw [← Category.assoc (evalArrow (Pseudofunctor.StrongTrans.vcomp dB p) s)
      ((coGrothendieckMapIso σ).hom.app (canonPt Dd))
      (evalArrow B.t g0)]
  rw [canonEvalArrow_naturality σ s]
  simp only [Category.assoc]
  have hσapp : (coGrothendieckMapIso σ).hom.app
        (⟨C, show ULift.{u + 1} (Discrete (C ⟶ Dd)) from ⟨⟨s⟩⟩⟩ :
          (schemeStack Dd).toSchPseudofunctor.CoGrothendieck) =
      (coGrothendieckMapIso σ).hom.app
        ((Pseudofunctor.CoGrothendieck.map (schemeStackMap s)).obj (canonPt C)) := rfl
  rw [hσapp]

private lemma canonChartComparison_evalArrow
    {Z W : StackInGroupoids.{u}} {w : StackInGroupoids.Hom W Z}
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
    (chartComparison : @Iso ((schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        (schemeStackMap B.immersion).vcomp B.t)
      (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from j.vcomp w)) :
    (coGrothendieckMapIso chartComparison).hom.app
          ((Pseudofunctor.CoGrothendieck.map (schemeStackMap
            (Over.mk B.immersion.normalConeToBase).hom)).obj
            (canonPt (Over.mk B.immersion.normalConeToBase).left)) ≫
        evalArrow (j.vcomp w) (Over.mk B.immersion.normalConeToBase).hom ≫
        (coGrothendieckMapIso chartComparison.symm).hom.app (canonPt B.u.base) ≫
        evalArrow B.t B.immersion =
      evalArrow ((schemeStackMap B.immersion).vcomp B.t)
          (Over.mk B.immersion.normalConeToBase).hom ≫
        evalArrow B.t B.immersion := by
  let C := (Over.mk B.immersion.normalConeToBase).left
  let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
  rw [canonMapIso_inv_app chartComparison (canonPt B.u.base)]
  rw [← Category.assoc
    ((coGrothendieckMapIso chartComparison).hom.app
      ((Pseudofunctor.CoGrothendieck.map (schemeStackMap Chom)).obj (canonPt C)))
    (evalArrow (Pseudofunctor.StrongTrans.vcomp j w) Chom)
    ((coGrothendieckMapIso chartComparison).inv.app (canonPt B.u.base) ≫
      evalArrow B.t B.immersion)]
  have hchartapp : (coGrothendieckMapIso chartComparison).hom.app
        ((Pseudofunctor.CoGrothendieck.map (schemeStackMap Chom)).obj (canonPt C)) =
      (coGrothendieckMapIso chartComparison).hom.app
        (⟨C, show ULift.{u + 1} (Discrete (C ⟶ B.u.base)) from ⟨⟨Chom⟩⟩⟩ :
          (schemeStack B.u.base).toSchPseudofunctor.CoGrothendieck) := rfl
  rw [hchartapp]
  rw [← canonEvalArrow_naturality chartComparison Chom]
  simp only [Category.assoc]
  rw [← Category.assoc
    ((coGrothendieckMapIso chartComparison).hom.app (canonPt B.u.base))
    ((coGrothendieckMapIso chartComparison).inv.app (canonPt B.u.base))
    (evalArrow B.t B.immersion)]
  rw [CategoryTheory.Iso.hom_inv_id_app
    (coGrothendieckMapIso chartComparison) (canonPt B.u.base)]
  simp only [Category.id_comp]
  rfl
private lemma canonReducedEq
    {Z W Dtot D0 : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {p : StackInGroupoids.Hom Dtot Z}
    {inc : StackInGroupoids.Hom D0 Dtot} {zp : StackInGroupoids.Hom D0 W}
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp p))
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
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

    (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
    (τ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j))
    (hEqτ : ChartClauseEquation hcomm B j s dB cB hsg chartComparison σ θ τ)
    (δ : (Pseudofunctor.CoGrothendieck.map inc).obj (schemePointObject cB) ⟶
        schemePointObject dB)
    (cTerm : (Pseudofunctor.CoGrothendieck.map p).obj (schemePointObject dB) ⟶
        schemePointObject B.t)
    (hθc : (coGrothendieckMapIso θ).hom.app
          (canonPt (Over.mk B.immersion.normalConeToBase).left) ≫ evalArrow dB s = δ)
    (hσ : (coGrothendieckMapIso σ).hom.app
          (canonPt (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left) ≫
          evalArrow B.t ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
            (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)) = cTerm) :
    let C := (Over.mk B.immersion.normalConeToBase).left
    let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
    (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) ≫
        (Pseudofunctor.CoGrothendieck.map p).map δ ≫ cTerm =
      (Pseudofunctor.CoGrothendieck.map w).map
        ((coGrothendieckMapIso τ).hom.app (canonPt C)) ≫
      evalArrow (Pseudofunctor.StrongTrans.vcomp j w) Chom ≫
      (coGrothendieckMapIso chartComparison.symm).hom.app (canonPt B.u.base) ≫
      evalArrow B.t B.immersion := by
  let C := (Over.mk B.immersion.normalConeToBase).left
  let Dd := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left
  let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
  let g0 : Dd ⟶ B.T := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
    (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
  let k : C ⟶ B.T := Chom ≫ B.immersion
  rw [canonReducedLeft hcomm B j s dB cB hsg σ θ δ cTerm hθc hσ]
  have hτE := canonTauEval_eq hcomm B j s dB cB hsg chartComparison σ θ τ hEqτ
  dsimp only
  dsimp only at hτE
  rw [hτE]
  simp only [Category.assoc]
  haveI hcommIso : IsIso ((coGrothendieckMapIso hcomm).hom.app (schemePointObject cB)) := by
    infer_instance
  rw [cancel_epi ((coGrothendieckMapIso hcomm).hom.app (schemePointObject cB))]
  haveI hθIso : IsIso ((Pseudofunctor.CoGrothendieck.map p).map
      ((coGrothendieckMapIso θ).hom.app (canonPt C))) := by
    haveI : IsIso ((coGrothendieckMapIso θ).hom.app (canonPt C)) := by infer_instance
    infer_instance
  rw [cancel_epi ((Pseudofunctor.CoGrothendieck.map p).map
      ((coGrothendieckMapIso θ).hom.app (canonPt C)))]
  haveI hσIso : IsIso ((coGrothendieckMapIso σ).hom.app
      ((Pseudofunctor.CoGrothendieck.map (schemeStackMap s)).obj (canonPt C))) := by
    infer_instance
  rw [cancel_epi ((coGrothendieckMapIso σ).hom.app
      ((Pseudofunctor.CoGrothendieck.map (schemeStackMap s)).obj (canonPt C)))]
  rw [← canonEvalArrow_comp_vcomp B.t g0 s k hsg]
  rw [canonEval_vcompComparisonIso B.t s g0 k hsg]
  rw [canonMapIso_whiskerRight B.t (schemeStackMapCompIso s g0 k hsg) (canonPt C)]
  haveI hE8Iso : IsIso ((coGrothendieckMapIso
      (schemeStackMapCompIso s g0 k hsg ▷ᵢ B.t)).hom.app (canonPt C)) := by
    infer_instance
  rw [cancel_epi ((coGrothendieckMapIso
    (schemeStackMapCompIso s g0 k hsg ▷ᵢ B.t)).hom.app (canonPt C))]
  rw [canonChartComparison_evalArrow B j chartComparison]
  rw [← canonEvalArrow_comp_vcomp B.t B.immersion Chom k rfl]
  rw [← Category.assoc]
  rw [← canonMapIso_whiskerRight B.t
    ((schemeStackMapCompIso Chom B.immersion k rfl).symm) (canonPt C)]
  rw [canonEval_vcompComparisonIso B.t Chom B.immersion k rfl]
  rw [← Functor.map_comp]
  rw [canonMapIso_inv_app
    (schemeStackMapCompIso Chom B.immersion k rfl) (canonPt C)]
  rw [CategoryTheory.Iso.inv_hom_id_app
    (coGrothendieckMapIso (schemeStackMapCompIso Chom B.immersion k rfl)) (canonPt C)]
  rw [CategoryTheory.Functor.map_id]
  erw [Category.id_comp]
/-- The comparison of the chart arrow and the canonical arrow on the image under the closed immersion: if the chart data satisfies the compatibility equation and the map of the total space agrees with the chart maps and the global 2-cell, then the image of the canonical arrow followed by the chart arrow equals the given image. -/
theorem chartClause_canonicalArrow_eq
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
    (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
    (τ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j))
    (hEqτ : ChartClauseEquation hcomm B j s dB cB hsg chartComparison σ θ τ)
    (hsrcEq : (Pseudofunctor.CoGrothendieck.map proj).obj
        ((Pseudofunctor.CoGrothendieck.map emb).obj (schemePointObject cB)) =
      (Pseudofunctor.CoGrothendieck.map zp).obj (schemePointObject cB))
    (δ : (Pseudofunctor.CoGrothendieck.map inc).obj (schemePointObject cB) ⟶
        schemePointObject dB)
    (cTerm : (Pseudofunctor.CoGrothendieck.map p).obj (schemePointObject dB) ⟶
        schemePointObject B.t)
    (hθc : (coGrothendieckMapIso θ).hom.app
          (⟨(Over.mk B.immersion.normalConeToBase).left,
            show ULift.{u + 1} (Discrete ((Over.mk B.immersion.normalConeToBase).left ⟶
              (Over.mk B.immersion.normalConeToBase).left)) from
              ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩⟩ :
            (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor.CoGrothendieck) ≫
          evalArrow dB s = δ)
    (hσ : (coGrothendieckMapIso σ).hom.app
          (⟨(Scheme.IdealSheafData.deformationSpace B.immersion.ker).left,
            show ULift.{u + 1} (Discrete ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).left ⟶
              (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)) from
              ⟨⟨𝟙 (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left⟩⟩⟩ :
            (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor.CoGrothendieck) ≫
          evalArrow B.t ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
            (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)) = cTerm)
    (hchart : (coGrothendieckMapIso chartComparison.symm).hom.app
          (⟨B.u.base,
            show ULift.{u + 1} (Discrete (B.u.base ⟶ B.u.base)) from ⟨⟨𝟙 B.u.base⟩⟩⟩ :
            (schemeStack B.u.base).toSchPseudofunctor.CoGrothendieck) ≫
          evalArrow B.t B.immersion =
        (Pseudofunctor.CoGrothendieck.map w).map (pointIso B j hj).hom ≫ B.arrow)
    (he : emb.vcomp proj = zp)
    (hχ : χ = @eqToIso _ Pseudofunctor.StrongTrans.homCategory (emb.vcomp proj) zp he) :
    (Pseudofunctor.CoGrothendieck.map w).map (eqToHom hsrcEq) ≫
      (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) ≫
      (Pseudofunctor.CoGrothendieck.map p).map δ ≫ cTerm =
    (Pseudofunctor.CoGrothendieck.map w).map
      (canonicalArrow χ B j hj cB τ) ≫ B.arrow := by
  let C := (Over.mk B.immersion.normalConeToBase).left
  let Dd := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left
  let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
  let g0 : Dd ⟶ B.T := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
    (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
  let k : C ⟶ B.T := Chom ≫ B.immersion
  rw [hχ, canonCanonicalArrow_eqToIso he B j hj cB τ hsrcEq]
  simp only [Functor.map_comp]
  simp only [Category.assoc]
  rw [← hchart]
  rw [canonMap_evalArrow w j Chom]
  simp only [Category.assoc]
  let isoPrefix := (Pseudofunctor.CoGrothendieck.map w).mapIso (eqToIso hsrcEq)
  haveI : IsIso ((Pseudofunctor.CoGrothendieck.map w).map (eqToHom hsrcEq)) := by
    change IsIso isoPrefix.hom
    infer_instance
  rw [cancel_epi ((Pseudofunctor.CoGrothendieck.map w).map (eqToHom hsrcEq))]
  exact canonReducedEq hcomm B j s dB cB hsg chartComparison σ θ τ hEqτ δ cTerm hθc hσ


end HodgeAtoms.Stack
