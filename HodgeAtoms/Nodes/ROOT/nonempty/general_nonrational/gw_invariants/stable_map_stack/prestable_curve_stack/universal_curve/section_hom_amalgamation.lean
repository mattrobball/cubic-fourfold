module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_hom_amalgamation_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

private lemma presheafHom_map_formula {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {M N : F.obj ⟨op S⟩} {U V : Over S} (f : V ⟶ U)
    (e : U.hom.op.toLoc ≫ f.left.op.toLoc = V.hom.op.toLoc)
    (u : (F.presheafHom M N).obj (op U)) :
    (F.presheafHom M N).map f.op u =
      (F.mapComp' U.hom.op.toLoc f.left.op.toLoc V.hom.op.toLoc e).hom.toNatTrans.app M ≫
      (F.map f.left.op.toLoc).toFunctor.map u ≫
      (F.mapComp' U.hom.op.toLoc f.left.op.toLoc V.hom.op.toLoc e).inv.toNatTrans.app N := rfl

private lemma curvePseudofunctor_comp_hom (n : ℕ) {V : Scheme.{u}}
    {X Y Z : (MarkedCurveSections.curvePseudofunctor.{u} n).obj ⟨op V⟩}
    (α : X ⟶ Y) (β : Y ⟶ Z) :
    (α ≫ β).hom = α.hom ≫ β.hom := rfl

private lemma curvePseudofunctor_map_hom (n : ℕ) {U V : Scheme.{u}} (f : V ⟶ U)
    {X Y : (MarkedCurveSections.curvePseudofunctor.{u} n).obj ⟨op U⟩} (u : X ⟶ Y) :
    (((MarkedCurveSections.curvePseudofunctor.{u} n).map f.op.toLoc).toFunctor.map u).hom =
      ((markedCurveStack.{u} n).map f.op.toLoc).toFunctor.map u.hom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Compatible local morphisms of marked families with a section amalgamate when their bases do. -/
@[blueprint "section_hom_amalgamation"]
theorem markedCurveSectionData_hom_amalgamation (n : ℕ)
    (hBase : (markedCurveStack.{u} n).IsPrestack Scheme.fppfTopology)
    {S : Scheme.{u}}
    (M N : (MarkedCurveSections.curvePseudofunctor.{u} n).obj ⟨op S⟩)
    (U : Over S) (R : Sieve U)
    (hR : R ∈ (Scheme.fppfTopology.over S) U)
    (x : Presieve.FamilyOfElements
      ((MarkedCurveSections.curvePseudofunctor.{u} n).presheafHom M N) R.arrows)
    (hx : x.Compatible) : ∃ t, x.IsAmalgamation t := by
  have hmap_hom : ∀ {V W : Over S} (f : V ⟶ W)
      (u : ((MarkedCurveSections.curvePseudofunctor.{u} n).presheafHom M N).obj (op W)),
      (((MarkedCurveSections.curvePseudofunctor.{u} n).presheafHom M N).map f.op u).hom =
        ((markedCurveStack.{u} n).presheafHom M.obj N.obj).map f.op u.hom := by
    intro V W f u
    have e : W.hom.op.toLoc ≫ f.left.op.toLoc = V.hom.op.toLoc :=
      congrArg (fun m => m.op.toLoc) (Over.w f)
    rw [presheafHom_map_formula (MarkedCurveSections.curvePseudofunctor.{u} n) f e u,
      presheafHom_map_formula (markedCurveStack.{u} n) f e u.hom,
      curvePseudofunctor_comp_hom, curvePseudofunctor_comp_hom,
      curvePseudofunctor_mapComp'_hom_hom n W.hom f.left V.hom (Over.w f) e M,
      curvePseudofunctor_map_hom n f.left u,
      curvePseudofunctor_mapComp'_inv_hom n W.hom f.left V.hom (Over.w f) e N]
  have hsheafBase : Presieve.IsSheaf (Scheme.fppfTopology.over S)
      ((markedCurveStack.{u} n).presheafHom M.obj N.obj) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp (hBase.isSheaf M.obj N.obj)
  let xBase : Presieve.FamilyOfElements ((markedCurveStack.{u} n).presheafHom M.obj N.obj) R.arrows :=
    fun _ f hf => (x f hf).hom
  have hxBase : xBase.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    dsimp only [xBase]
    rw [← hmap_hom g₁, ← hmap_hom g₂]
    exact congrArg Functor.Elements.Hom.hom (hx g₁ g₂ hf₁ hf₂ hcomm)
  obtain ⟨tBase, htBase, -⟩ := hsheafBase R hR xBase hxBase
  let MU := ((MarkedCurveSections.curvePseudofunctor.{u} n).map U.hom.op.toLoc).toFunctor.obj M
  let NU := ((MarkedCurveSections.curvePseudofunctor.{u} n).map U.hom.op.toLoc).toFunctor.obj N
  have hmap_val : (MarkedCurveSections.sections n U.left).map tBase MU.val = NU.val := by
    apply SplitEpi.ext
    apply InducedCategory.hom_ext
    apply yonedaEquiv.injective
    let R₀ : Sieve U.left := Sieve.overEquiv U R
    have hR₀ : R₀ ∈ Scheme.fppfTopology U.left := hR
    have hsheafN : Presieve.IsSheaf Scheme.fppfTopology (MarkedCurveSections.familyOf NU.obj).space.left.obj :=
      (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology _).mp
        (MarkedCurveSections.familyOf NU.obj).space.left.property.isSheaf
    refine (hsheafN.isSeparated R₀ hR₀).ext fun V g hg => ?_
    let fOver : Over.mk (g ≫ U.hom) ⟶ U := Over.homMk g rfl
    have hfR : R.arrows fOver := (Sieve.overEquiv_iff R g).mp hg
    have hpullBase : ((markedCurveStack.{u} n).presheafHom M.obj N.obj).map fOver.op tBase =
        (x fOver hfR).hom := htBase fOver hfR
    have eg : U.hom.op.toLoc ≫ g.op.toLoc = (g ≫ U.hom).op.toLoc := rfl
    have hmap_eq :
        ((markedCurveStack.{u} n).map g.op.toLoc).toFunctor.map tBase =
          (((MarkedCurveSections.curvePseudofunctor.{u} n).mapComp'
              U.hom.op.toLoc g.op.toLoc (g ≫ U.hom).op.toLoc eg).inv.toNatTrans.app M).hom ≫
            (x fOver hfR).hom ≫
            (((MarkedCurveSections.curvePseudofunctor.{u} n).mapComp'
              U.hom.op.toLoc g.op.toLoc (g ≫ U.hom).op.toLoc eg).hom.toNatTrans.app N).hom := by
      have h1 := Pseudofunctor.LocallyDiscreteOpToCat.map_eq_pullHom tBase g (g ≫ U.hom) (g ≫ U.hom) rfl rfl
      have h2 : Pseudofunctor.LocallyDiscreteOpToCat.pullHom tBase g (g ≫ U.hom) (g ≫ U.hom) rfl rfl =
          (x fOver hfR).hom := hpullBase
      rw [h2] at h1
      refine h1.trans ?_
      rw [curvePseudofunctor_mapComp'_inv_hom n U.hom g (g ≫ U.hom) rfl eg M,
        curvePseudofunctor_mapComp'_hom_hom n U.hom g (g ≫ U.hom) rfl eg N]
    let φV : ((MarkedCurveSections.curvePseudofunctor.{u} n).map g.op.toLoc).toFunctor.obj MU ⟶
        ((MarkedCurveSections.curvePseudofunctor.{u} n).map g.op.toLoc).toFunctor.obj NU :=
      ((MarkedCurveSections.curvePseudofunctor.{u} n).mapComp'
          U.hom.op.toLoc g.op.toLoc (g ≫ U.hom).op.toLoc eg).inv.toNatTrans.app M ≫
        x fOver hfR ≫
        ((MarkedCurveSections.curvePseudofunctor.{u} n).mapComp'
          U.hom.op.toLoc g.op.toLoc (g ≫ U.hom).op.toLoc eg).hom.toNatTrans.app N
    have hφV_hom : ((markedCurveStack.{u} n).map g.op.toLoc).toFunctor.map tBase = φV.hom := hmap_eq
    have hφV_sec :
        (MarkedCurveSections.sections n V).map (((markedCurveStack.{u} n).map g.op.toLoc).toFunctor.map tBase)
            (((MarkedCurveSections.curvePseudofunctor.{u} n).map g.op.toLoc).toFunctor.obj MU).val =
          (((MarkedCurveSections.curvePseudofunctor.{u} n).map g.op.toLoc).toFunctor.obj NU).val := by
      rw [hφV_hom]
      exact φV.map_val
    have hsec_hom := congrArg (fun s => s.section_.hom ≫
      Limits.pullback.fst (MarkedCurveSections.familyOf NU.obj).space.hom.hom
        (yoneda.map g)) hφV_sec
    have hL :
        (((MarkedCurveSections.sections n V).map (((markedCurveStack.{u} n).map g.op.toLoc).toFunctor.map tBase)
            (((MarkedCurveSections.curvePseudofunctor.{u} n).map g.op.toLoc).toFunctor.obj MU).val).section_.hom ≫
          Limits.pullback.fst (MarkedCurveSections.familyOf NU.obj).space.hom.hom (yoneda.map g)) =
        yoneda.map g ≫ ((MarkedCurveSections.sections n U.left).map tBase MU.val).section_.hom := by
      have hres :
          (MarkedCurveSections.familyHom
              (((markedCurveStack.{u} n).map g.op.toLoc).toFunctor.map tBase)).left.hom ≫
            Limits.pullback.fst (MarkedCurveSections.familyOf NU.obj).space.hom.hom (yoneda.map g) =
          Limits.pullback.fst (MarkedCurveSections.familyOf MU.obj).space.hom.hom (yoneda.map g) ≫
            (MarkedCurveSections.familyHom tBase).left.hom :=
        familyHom_restrict_fst n g tBase
      have hsecM :
          (((MarkedCurveSections.restrictCurve g.op n).obj MU).val.section_.hom) ≫
            Limits.pullback.fst (MarkedCurveSections.familyOf MU.obj).space.hom.hom (yoneda.map g) =
          yoneda.map g ≫ MU.val.section_.hom :=
        SplitEpi.pullback_section_fst _ _
      exact (Category.assoc _ _ _).trans
        ((congrArg _ hres).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hsecM).trans (Category.assoc _ _ _))))
    have hR :
        (((MarkedCurveSections.curvePseudofunctor.{u} n).map g.op.toLoc).toFunctor.obj NU).val.section_.hom ≫
          Limits.pullback.fst (MarkedCurveSections.familyOf NU.obj).space.hom.hom (yoneda.map g) =
        yoneda.map g ≫ NU.val.section_.hom :=
      SplitEpi.pullback_section_fst _ _
    rw [hL, hR] at hsec_hom
    have hnat (s : yoneda.obj U.left ⟶ (MarkedCurveSections.familyOf NU.obj).space.left.obj) :
        (MarkedCurveSections.familyOf NU.obj).space.left.obj.map g.op (yonedaEquiv s) =
          yonedaEquiv (yoneda.map g ≫ s) := by
      have h := (congrArg (fun f => f (𝟙 U.left)) (s.naturality g.op)).symm
      simpa [yonedaEquiv] using h
    exact (hnat _).trans ((congrArg yonedaEquiv hsec_hom).trans (hnat _).symm)
  refine ⟨⟨tBase, hmap_val⟩, fun V f hf => ?_⟩
  apply Functor.Elements.hom_ext
  rw [hmap_hom f ⟨tBase, hmap_val⟩]
  exact htBase f hf

end HodgeAtoms.Stack
