module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamilies
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

private lemma markedCurveFamilies_map_hom_fst (n : ℕ)
    {U V : Scheme.{u}} (g : V ⟶ U)
    {X Y : (markedCurveFamilies.{u} n).obj (.mk (op U))} (α : X ⟶ Y) :
    (((markedCurveFamilies.{u} n).map g.op.toLoc).toFunctor.map α).hom.iso.hom.1.left.hom ≫
        pullback.fst Y.obj.of.space.hom.hom (yoneda.map g) =
      pullback.fst X.obj.of.space.hom.hom (yoneda.map g) ≫ α.hom.iso.hom.1.left.hom :=
  pullback.lift_fst _ _ _

/-- Global isomorphisms between fixed genus-zero `n`-marked prestable curve families over `S`
are determined by their pullbacks to `T` (a scheme over `S`) along an fppf-covering sieve `R`
on `T`: two amalgamations of the same family along `R` are equal. This is the separatedness
(uniqueness) part of fppf descent for their isomorphism presheaf; cf. Stacks Project,
Lemma 99.15.3 (Tag 0D52) and condition (2) of Definition 8.5.1 (Tag 02ZI). -/
@[blueprint "marked_curve_families_prestack_separated"]
theorem markedCurveFamilies_prestack_separated (n : ℕ)
    {S : Scheme.{u}}
    {M N : (markedCurveFamilies.{u} n).obj (.mk (op S))}
    {T : Over S} (R : Sieve T)
    (hR : R ∈ (Scheme.fppfTopology.over S) T)
    (x : Presieve.FamilyOfElements
      ((markedCurveFamilies.{u} n).presheafHom M N) R.arrows)
    {a b : ((markedCurveFamilies.{u} n).presheafHom M N).obj (op T)}
    (ha : x.IsAmalgamation a) (hb : x.IsAmalgamation b) :
    a = b := by
  let MT : MarkedCurveFamily T.left n :=
    (((markedCurveFamilies.{u} n).map T.hom.op.toLoc).toFunctor.obj M).obj.of
  let NT : MarkedCurveFamily T.left n :=
    (((markedCurveFamilies.{u} n).map T.hom.op.toLoc).toFunctor.obj N).obj.of
  suffices hleft_all : a.hom.iso.hom.1.left.hom = b.hom.iso.hom.1.left.hom by
    apply ObjectProperty.hom_ext
    cases ha_core : a.hom with | mk ia =>
    cases hb_core : b.hom with | mk ib =>
    congr 1
    apply Iso.ext
    apply Subtype.ext
    apply Over.OverMorphism.ext
    apply InducedCategory.hom_ext
    simpa [ha_core, hb_core] using hleft_all
  apply NatTrans.ext
  funext Uop
  ext s
  let U : Scheme.{u} := Uop.unop
  let πU : U ⟶ T.left := MT.space.hom.hom.app (op U) s
  let R₀ : Sieve T.left := Sieve.overEquiv T R
  have hR₀ : R₀ ∈ Scheme.fppfTopology T.left := hR
  let R' : Sieve U := R₀.pullback πU
  have hR' : R' ∈ Scheme.fppfTopology U := Scheme.fppfTopology.pullback_stable πU hR₀
  have hsheaf : Presieve.IsSheaf Scheme.fppfTopology NT.space.left.obj :=
    (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology NT.space.left.obj).mp NT.space.left.property.isSheaf
  refine (hsheaf.isSeparated R' hR').ext fun W g hg => ?_
  let fOver : Over.mk ((g ≫ πU) ≫ T.hom) ⟶ T := Over.homMk (g ≫ πU) rfl
  have hfR : R.arrows fOver := (Sieve.overEquiv_iff R (g ≫ πU)).mp hg
  have hpull :
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom a (g ≫ πU)
        ((g ≫ πU) ≫ T.hom) ((g ≫ πU) ≫ T.hom) rfl rfl =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom b (g ≫ πU)
        ((g ≫ πU) ≫ T.hom) ((g ≫ πU) ≫ T.hom) rfl rfl :=
    (ha fOver hfR).trans (hb fOver hfR).symm
  have hmap :
      ((markedCurveFamilies.{u} n).map (g ≫ πU).op.toLoc).toFunctor.map a =
      ((markedCurveFamilies.{u} n).map (g ≫ πU).op.toLoc).toFunctor.map b := by
    rw [Pseudofunctor.LocallyDiscreteOpToCat.map_eq_pullHom a (g ≫ πU) _ _ rfl rfl,
      Pseudofunctor.LocallyDiscreteOpToCat.map_eq_pullHom b (g ≫ πU) _ _ rfl rfl, hpull]
  have hleft :
      (((markedCurveFamilies.{u} n).map (g ≫ πU).op.toLoc).toFunctor.map a).hom.iso.hom.1.left.hom =
      (((markedCurveFamilies.{u} n).map (g ≫ πU).op.toLoc).toFunctor.map b).hom.iso.hom.1.left.hom :=
    congrArg (fun φ => φ.hom.iso.hom.1.left.hom) hmap
  let sg : yoneda.obj W ⟶ MT.space.left.obj :=
    yonedaEquiv.symm (MT.space.left.obj.map g.op s)
  have hsg_comm : sg ≫ MT.space.hom.hom = 𝟙 (yoneda.obj W) ≫ yoneda.map (g ≫ πU) := by
    rw [Category.id_comp]
    apply yonedaEquiv.injective
    have h1 : yonedaEquiv (sg ≫ MT.space.hom.hom) =
        MT.space.hom.hom.app (op W) (MT.space.left.obj.map g.op s) := by
      simp [sg, yonedaEquiv]
    have hnat : MT.space.hom.hom.app (op W) (MT.space.left.obj.map g.op s) =
        (yoneda.obj T.left).map g.op (MT.space.hom.hom.app (op U) s) :=
      congrArg (fun f => f s) (MT.space.hom.hom.naturality g.op)
    rw [h1, hnat]
    change g ≫ πU = 𝟙 W ≫ (g ≫ πU)
    rw [Category.id_comp]
  let pt : yoneda.obj W ⟶ pullback MT.space.hom.hom (yoneda.map (g ≫ πU)) :=
    pullback.lift sg (𝟙 (yoneda.obj W)) hsg_comm
  have hpt_eq : sg ≫ a.hom.iso.hom.1.left.hom = sg ≫ b.hom.iso.hom.1.left.hom := by
    have h1 :
        pt ≫ (pullback.fst MT.space.hom.hom (yoneda.map (g ≫ πU)) ≫ a.hom.iso.hom.1.left.hom) =
        pt ≫ (pullback.fst MT.space.hom.hom (yoneda.map (g ≫ πU)) ≫ b.hom.iso.hom.1.left.hom) := by
      rw [← markedCurveFamilies_map_hom_fst n (g ≫ πU) a,
        ← markedCurveFamilies_map_hom_fst n (g ≫ πU) b, hleft]
    have h2 : pt ≫ pullback.fst MT.space.hom.hom (yoneda.map (g ≫ πU)) = sg :=
      pullback.lift_fst _ _ _
    rw [← Category.assoc, ← Category.assoc, h2] at h1
    exact h1
  have hval := congrArg yonedaEquiv hpt_eq
  have hnatA := congrArg (fun f => f s) (a.hom.iso.hom.1.left.hom.naturality g.op)
  have hnatB := congrArg (fun f => f s) (b.hom.iso.hom.1.left.hom.naturality g.op)
  have hA : yonedaEquiv (sg ≫ a.hom.iso.hom.1.left.hom) =
      NT.space.left.obj.map g.op (a.hom.iso.hom.1.left.hom.app (op U) s) := by
    simp only [yonedaEquiv, Equiv.coe_fn_mk, NatTrans.comp_app, types_comp_apply, sg]
    have h1 : sg.app (op W) (𝟙 W) = MT.space.left.obj.map g.op s := by simp [sg, yonedaEquiv]
    change a.hom.iso.hom.1.left.hom.app (op W) (sg.app (op W) (𝟙 W)) = _
    rw [h1]
    exact hnatA
  have hB : yonedaEquiv (sg ≫ b.hom.iso.hom.1.left.hom) =
      NT.space.left.obj.map g.op (b.hom.iso.hom.1.left.hom.app (op U) s) := by
    have h1 : sg.app (op W) (𝟙 W) = MT.space.left.obj.map g.op s := by simp [sg, yonedaEquiv]
    change b.hom.iso.hom.1.left.hom.app (op W) (sg.app (op W) (𝟙 W)) = _
    rw [h1]
    exact hnatB
  exact hA.symm.trans (hval.trans hB)

end HodgeAtoms.Stack
