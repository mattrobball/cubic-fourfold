module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.lift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

/-- Two points of a presheaf pullback over a scheme are equal when their projections agree. -/
private theorem presheaf_pullback_ext {X Y Z : SchemePresheaf.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {W : Scheme.{0}} {p q : (Limits.pullback f g).obj (op W)}
    (hf : (Limits.pullback.fst f g).app (op W) p = (Limits.pullback.fst f g).app (op W) q)
    (hg : (Limits.pullback.snd f g).app (op W) p = (Limits.pullback.snd f g).app (op W) q) :
    p = q := by
  apply yonedaEquiv.symm.injective
  apply Limits.pullback.hom_ext
  · apply yonedaEquiv.injective
    simpa [yonedaEquiv_comp] using hf
  · apply yonedaEquiv.injective
    simpa [yonedaEquiv_comp] using hg

/-- The total-space map of the identity morphism on a marked curve family is the identity. -/
private theorem familyHom_id_left_hom {n : ℕ} {W : Scheme.{0}}
    (X : MarkedCurveSections.Family n W) :
    (MarkedCurveSections.familyHom (𝟙 X)).left.hom =
      𝟙 (MarkedCurveSections.familyOf X).space.left.obj := by
  have h := ((ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op W⟩)).map_id X)
  exact congrArg (fun φ => φ.hom.iso.hom.1.left.hom) h

/-- Transport a slice lift isomorphism `ec : iC(c₀) ≅ wz.fst` along a morphism `f : s ⟶ s'`
and a 2-fibre-product restriction isomorphism `l : wz' ≅ map(wz)`. -/
private def restrictedLiftIso {S : Scheme.{0}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {Mabs Babs : SchPseudofunctor.{0}}
    (iC : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp Mabs)
    (q : Mabs ⟶ Babs)
    {T' : Scheme.{0}} (h' : (schemeStack T').toSchPseudofunctor ⟶ Babs)
    {s s' : LocallyDiscrete (Over S)ᵒᵖ} (f : s ⟶ s')
    {wz : CategoricalPullback (q.app ⟨op s.as.unop.left⟩).toFunctor (h'.app ⟨op s.as.unop.left⟩).toFunctor}
    {wz' : CategoricalPullback (q.app ⟨op s'.as.unop.left⟩).toFunctor (h'.app ⟨op s'.as.unop.left⟩).toFunctor}
    (l : wz' ≅ (TauCeti.Stack.twoFiberProduct.map q h' f.as.unop.left.op).obj wz)
    (c₀ : M₀.obj s)
    (ec : (iC.app s).toFunctor.obj c₀ ≅ wz.fst) :
    (iC.app s').toFunctor.obj ((M₀.map f).toFunctor.obj c₀) ≅ wz'.fst :=
  (Cat.Hom.toNatIso (iC.naturality f)).app c₀ ≪≫
    (Mabs.map f.as.unop.left.op.toLoc).toFunctor.mapIso ec ≪≫
    ((CategoricalPullback.π₁ _ _).mapIso l).symm

/-- Compatibility of `restrictedLiftIso` with the naturality of `iC` and `l.hom.fst`. -/
private theorem restrictedLiftIso_compat {S : Scheme.{0}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {Mabs Babs : SchPseudofunctor.{0}}
    (iC : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp Mabs)
    (q : Mabs ⟶ Babs)
    {T' : Scheme.{0}} (h' : (schemeStack T').toSchPseudofunctor ⟶ Babs)
    {s s' : LocallyDiscrete (Over S)ᵒᵖ} (f : s ⟶ s')
    {wz : CategoricalPullback (q.app ⟨op s.as.unop.left⟩).toFunctor (h'.app ⟨op s.as.unop.left⟩).toFunctor}
    {wz' : CategoricalPullback (q.app ⟨op s'.as.unop.left⟩).toFunctor (h'.app ⟨op s'.as.unop.left⟩).toFunctor}
    (l : wz' ≅ (TauCeti.Stack.twoFiberProduct.map q h' f.as.unop.left.op).obj wz)
    (c₀ : M₀.obj s)
    (ec : (iC.app s).toFunctor.obj c₀ ≅ wz.fst) :
    (restrictedLiftIso iC q h' f l c₀ ec).hom ≫ l.hom.fst =
      (iC.naturality f).hom.toNatTrans.app c₀ ≫
        (Mabs.map f.as.unop.left.op.toLoc).toFunctor.map ec.hom := by
  let μ : wz'.fst ≅ (Mabs.map f.as.unop.left.op.toLoc).toFunctor.obj wz.fst :=
    (CategoricalPullback.π₁ _ _).mapIso l
  exact (Category.assoc _ _ _).trans
    (congrArg (((iC.naturality f).hom.toNatTrans.app c₀) ≫ ·)
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) μ.inv_hom_id).trans (Category.comp_id _))))

/-- Pure presheaf naturality of a curve point from `familyHom_restrict_square` and
`familyHom_mapCompHom_fst`. -/
private theorem curveLiftPt_nat_of_presheaf {T' W W' : Scheme.{0}}
    {C : SchemePresheaf.{0}} (d : C ⟶ yoneda.obj T')
    (ψ : W' ⟶ W) (vW : W ⟶ T') (vW' : W' ⟶ T')
    {Y Y' : SchemePresheaf.{0}}
    (dY : Y ⟶ yoneda.obj W)
    (sec : yoneda.obj W ⟶ Y) (sec' : yoneda.obj W' ⟶ Y')
    (aHom : Limits.pullback d (yoneda.map vW) ⟶ Y)
    (aInv : Y ⟶ Limits.pullback d (yoneda.map vW))
    (ha_hom_inv : aHom ≫ aInv = 𝟙 (Limits.pullback d (yoneda.map vW)))
    (a'Hom : Limits.pullback d (yoneda.map vW') ⟶ Y')
    (a'Inv : Y' ⟶ Limits.pullback d (yoneda.map vW'))
    (ha'_inv_hom : a'Inv ≫ a'Hom = 𝟙 Y')
    (f_qnat : Y' ⟶ Limits.pullback dY (yoneda.map ψ))
    (f_mcHom : Limits.pullback d (yoneda.map vW') ⟶
      Limits.pullback (Limits.pullback.snd d (yoneda.map vW)) (yoneda.map ψ))
    (hq₀_sec : sec' ≫ f_qnat ≫ Limits.pullback.fst dY (yoneda.map ψ) = yoneda.map ψ ≫ sec)
    (hmc : f_mcHom ≫ Limits.pullback.fst (Limits.pullback.snd d (yoneda.map vW)) (yoneda.map ψ) ≫
        Limits.pullback.fst d (yoneda.map vW) =
      Limits.pullback.fst d (yoneda.map vW'))
    (hsq : a'Hom ≫ f_qnat ≫ Limits.pullback.fst dY (yoneda.map ψ) =
      f_mcHom ≫ Limits.pullback.fst (Limits.pullback.snd d (yoneda.map vW)) (yoneda.map ψ) ≫
        aHom) :
    C.map ψ.op ((Limits.pullback.fst d (yoneda.map vW)).app (op W)
        (aInv.app (op W) (sec.app (op W) (𝟙 W)))) =
    (Limits.pullback.fst d (yoneda.map vW')).app (op W')
      (a'Inv.app (op W') (sec'.app (op W') (𝟙 W'))) := by
  have hsec_eq : sec' ≫ a'Inv ≫ Limits.pullback.fst d (yoneda.map vW') =
      yoneda.map ψ ≫ sec ≫ aInv ≫ Limits.pullback.fst d (yoneda.map vW) := by
    calc sec' ≫ a'Inv ≫ Limits.pullback.fst d (yoneda.map vW')
        = sec' ≫ a'Inv ≫ f_mcHom ≫
            Limits.pullback.fst (Limits.pullback.snd d (yoneda.map vW)) (yoneda.map ψ) ≫
            Limits.pullback.fst d (yoneda.map vW) := by rw [← hmc]
      _ = sec' ≫ a'Inv ≫ f_mcHom ≫
            Limits.pullback.fst (Limits.pullback.snd d (yoneda.map vW)) (yoneda.map ψ) ≫
            (aHom ≫ aInv) ≫ Limits.pullback.fst d (yoneda.map vW) := by
          rw [ha_hom_inv, Category.id_comp]
      _ = sec' ≫ a'Inv ≫
            (f_mcHom ≫
              Limits.pullback.fst (Limits.pullback.snd d (yoneda.map vW)) (yoneda.map ψ) ≫ aHom) ≫
            aInv ≫ Limits.pullback.fst d (yoneda.map vW) := by
          simp only [Category.assoc]
      _ = sec' ≫ a'Inv ≫
            (a'Hom ≫ f_qnat ≫ Limits.pullback.fst dY (yoneda.map ψ)) ≫
            aInv ≫ Limits.pullback.fst d (yoneda.map vW) := by
          rw [← hsq]
      _ = (sec' ≫ (a'Inv ≫ a'Hom) ≫ f_qnat ≫ Limits.pullback.fst dY (yoneda.map ψ)) ≫
            aInv ≫ Limits.pullback.fst d (yoneda.map vW) := by
          simp only [Category.assoc]
      _ = (sec' ≫ f_qnat ≫ Limits.pullback.fst dY (yoneda.map ψ)) ≫
            aInv ≫ Limits.pullback.fst d (yoneda.map vW) := by
          rw [ha'_inv_hom, Category.id_comp]
      _ = (yoneda.map ψ ≫ sec) ≫ aInv ≫ Limits.pullback.fst d (yoneda.map vW) := by
          rw [hq₀_sec]
      _ = yoneda.map ψ ≫ sec ≫ aInv ≫ Limits.pullback.fst d (yoneda.map vW) := by
          simp only [Category.assoc]
  have happ := congrArg (fun η => η.app (op W') (𝟙 W')) hsec_eq
  let η : yoneda.obj W ⟶ C := sec ≫ aInv ≫ Limits.pullback.fst d (yoneda.map vW)
  have hnat := congrArg (fun f => f (𝟙 W)) (η.naturality ψ.op)
  have hlhs : (yoneda.map ψ ≫ η).app (op W') (𝟙 W') = C.map ψ.op (η.app (op W) (𝟙 W)) := by
    change η.app (op W') (𝟙 W' ≫ ψ) = _
    rw [Category.id_comp]
    refine Eq.trans ?_ hnat
    change η.app (op W') ψ = η.app (op W') (ψ ≫ 𝟙 W)
    rw [Category.comp_id]
  exact hlhs.symm.trans happ.symm

/-- Naturality of curve-point extraction from a forward restriction square `hm` over a free
marked curve family `X₀`, matching `testCurveMap_restrict`. -/
private theorem curveLiftPt_nat_of_sq {n : ℕ} {S : Scheme.{0}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (q₀ : M₀ ⟶ prestableCurveStack n S)
    {T' : Scheme.{0}} (X₀ : MarkedCurveSections.Family n T')
    {s s' : LocallyDiscrete (Over S)ᵒᵖ} (f : s ⟶ s')
    (vW : s.as.unop.left ⟶ T') (vW' : s'.as.unop.left ⟶ T')
    (hvW' : f.as.unop.left ≫ vW = vW')
    (he : vW.op.toLoc ≫ f.as.unop.left.op.toLoc = vW'.op.toLoc)
    (c₀ : M₀.obj s)
    (cmp : ((markedCurveStack.{0} n).map vW.op.toLoc).toFunctor.obj X₀ ≅
      (q₀.app s).toFunctor.obj c₀)
    (cmp' : ((markedCurveStack.{0} n).map vW'.op.toLoc).toFunctor.obj X₀ ≅
      (q₀.app s').toFunctor.obj ((M₀.map f).toFunctor.obj c₀))
    (hm : cmp'.hom ≫ (q₀.naturality f).hom.toNatTrans.app c₀ =
      ((markedCurveStack.{0} n).mapComp' vW.op.toLoc f.as.unop.left.op.toLoc vW'.op.toLoc
        he).hom.toNatTrans.app X₀ ≫
        ((markedCurveStack.{0} n).map f.as.unop.left.op.toLoc).toFunctor.map cmp.hom)
    (sec : yoneda.obj s.as.unop.left ⟶
      (MarkedCurveSections.familyOf ((q₀.app s).toFunctor.obj c₀)).space.left.obj)
    (sec' : yoneda.obj s'.as.unop.left ⟶
      (MarkedCurveSections.familyOf
        ((q₀.app s').toFunctor.obj ((M₀.map f).toFunctor.obj c₀))).space.left.obj)
    (hq₀_sec : sec' ≫
      (MarkedCurveSections.familyHom ((q₀.naturality f).hom.toNatTrans.app c₀)).left.hom ≫
      Limits.pullback.fst (MarkedCurveSections.familyOf ((q₀.app s).toFunctor.obj c₀)).space.hom.hom
        (yoneda.map f.as.unop.left) =
      yoneda.map f.as.unop.left ≫ sec) :
    let d := (MarkedCurveSections.familyOf X₀).space.hom.hom
    (Limits.pullback.fst d (yoneda.map vW')).app (op s'.as.unop.left)
      ((MarkedCurveSections.familyHom cmp'.inv).left.hom.app (op s'.as.unop.left)
        (sec'.app (op s'.as.unop.left) (𝟙 s'.as.unop.left))) =
    (MarkedCurveSections.familyOf X₀).space.left.obj.map f.as.unop.left.op
      ((Limits.pullback.fst d (yoneda.map vW)).app (op s.as.unop.left)
        ((MarkedCurveSections.familyHom cmp.inv).left.hom.app (op s.as.unop.left)
          (sec.app (op s.as.unop.left) (𝟙 s.as.unop.left)))) := by
  intro d
  have hsq := familyHom_restrict_square (W := s.as.unop.left) (W' := s'.as.unop.left)
    f.as.unop.left cmp.hom cmp'.hom _ ((q₀.naturality f).hom.toNatTrans.app c₀) hm
  have ha_hom_inv :
      (MarkedCurveSections.familyHom cmp.hom).left.hom ≫
        (MarkedCurveSections.familyHom cmp.inv).left.hom =
      𝟙 (Limits.pullback d (yoneda.map vW)) :=
    (familyHom_comp_left_hom (T := s.as.unop.left) cmp.hom cmp.inv).symm.trans
      ((congrArg (fun m => (MarkedCurveSections.familyHom m).left.hom) cmp.hom_inv_id).trans
        (familyHom_id_left_hom (n := n) (W := s.as.unop.left)
          (((markedCurveStack.{0} n).map vW.op.toLoc).toFunctor.obj X₀)))
  have ha'_inv_hom :
      (MarkedCurveSections.familyHom cmp'.inv).left.hom ≫
        (MarkedCurveSections.familyHom cmp'.hom).left.hom =
      𝟙 (MarkedCurveSections.familyOf
        ((q₀.app s').toFunctor.obj ((M₀.map f).toFunctor.obj c₀))).space.left.obj :=
    (familyHom_comp_left_hom (T := s'.as.unop.left) cmp'.inv cmp'.hom).symm.trans
      ((congrArg (fun m => (MarkedCurveSections.familyHom m).left.hom) cmp'.inv_hom_id).trans
        (familyHom_id_left_hom (n := n) (W := s'.as.unop.left)
          ((q₀.app s').toFunctor.obj ((M₀.map f).toFunctor.obj c₀))))
  have hmc := familyHom_mapCompHom_fst n vW f.as.unop.left vW' hvW' he X₀
  exact (curveLiftPt_nat_of_presheaf d f.as.unop.left vW vW'
    (MarkedCurveSections.familyOf ((q₀.app s).toFunctor.obj c₀)).space.hom.hom
    sec sec'
    (MarkedCurveSections.familyHom cmp.hom).left.hom
    (MarkedCurveSections.familyHom cmp.inv).left.hom ha_hom_inv
    (MarkedCurveSections.familyHom cmp'.hom).left.hom
    (MarkedCurveSections.familyHom cmp'.inv).left.hom ha'_inv_hom
    (MarkedCurveSections.familyHom ((q₀.naturality f).hom.toNatTrans.app c₀)).left.hom
    (MarkedCurveSections.familyHom
      (((markedCurveStack.{0} n).mapComp' vW.op.toLoc f.as.unop.left.op.toLoc vW'.op.toLoc
        he).hom.toNatTrans.app X₀)).left.hom
    hq₀_sec hmc hsq).symm

/-- Naturality of the curve-point extraction over free pseudofunctors `M₀`, `Mabs`, `Babs`,
connecting `liftFibreComparison_restrict` to `curveLiftPt_nat_of_sq`. -/
private theorem curveLiftPt_nat_of_cmp {n : ℕ} {S : Scheme.{0}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {Mabs Babs : SchPseudofunctor.{0}}
    (q₀ : M₀ ⟶ prestableCurveStack n S)
    (iC : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp Mabs)
    (iB : prestableCurveStack n S ⟶ (Over.forget S).op.toPseudofunctor.comp Babs)
    (q : Mabs ⟶ Babs) (bCurve : Babs ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n S))
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅ q₀ ≫ iB)
    {T' : Scheme.{0}} (h' : (schemeStack T').toSchPseudofunctor ⟶ Babs)
    {s s' : LocallyDiscrete (Over S)ᵒᵖ} (f : s ⟶ s')
    (vW : s.as.unop.left ⟶ T') (vW' : s'.as.unop.left ⟶ T')
    (hvW' : f.as.unop.left ≫ vW = vW')
    (x₀ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
    (wz : CategoricalPullback (q.app ⟨op s.as.unop.left⟩).toFunctor (h'.app ⟨op s.as.unop.left⟩).toFunctor)
    (h_snd : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj x₀ = wz.snd)
    (wz' : CategoricalPullback (q.app ⟨op s'.as.unop.left⟩).toFunctor (h'.app ⟨op s'.as.unop.left⟩).toFunctor)
    (h_snd' : ((schemeStack T').toSchPseudofunctor.map vW'.op.toLoc).toFunctor.obj x₀ = wz'.snd)
    (l : wz' ≅ (TauCeti.Stack.twoFiberProduct.map q h' f.as.unop.left.op).obj wz)
    (c₀ : M₀.obj s)
    (ec : (iC.app s).toFunctor.obj c₀ ≅ wz.fst)
    (cmp : ((markedCurveStack.{0} n).map vW.op.toLoc).toFunctor.obj
      (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj x₀) ≅ (q₀.app s).toFunctor.obj c₀)
    (cmp' : ((markedCurveStack.{0} n).map vW'.op.toLoc).toFunctor.obj
      (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj x₀) ≅
      (q₀.app s').toFunctor.obj ((M₀.map f).toFunctor.obj c₀))
    (hcmp : cmp.hom = fibreCurveComparison q bCurve h' vW x₀ wz h_snd ≫
      (bCurve.app ⟨op s.as.unop.left⟩).toFunctor.map ((q.app ⟨op s.as.unop.left⟩).toFunctor.map ec.inv) ≫
      liftCurveComparison q₀ iC iB q bCurve ib iq c₀)
    (hcmp' : cmp'.hom = fibreCurveComparison q bCurve h' vW' x₀ wz' h_snd' ≫
      (bCurve.app ⟨op s'.as.unop.left⟩).toFunctor.map
        ((q.app ⟨op s'.as.unop.left⟩).toFunctor.map (restrictedLiftIso iC q h' f l c₀ ec).inv) ≫
      liftCurveComparison q₀ iC iB q bCurve ib iq ((M₀.map f).toFunctor.obj c₀))
    (sec : yoneda.obj s.as.unop.left ⟶
      (MarkedCurveSections.familyOf ((q₀.app s).toFunctor.obj c₀)).space.left.obj)
    (sec' : yoneda.obj s'.as.unop.left ⟶
      (MarkedCurveSections.familyOf
        ((q₀.app s').toFunctor.obj ((M₀.map f).toFunctor.obj c₀))).space.left.obj)
    (hq₀_sec : sec' ≫
      (MarkedCurveSections.familyHom ((q₀.naturality f).hom.toNatTrans.app c₀)).left.hom ≫
      Limits.pullback.fst (MarkedCurveSections.familyOf ((q₀.app s).toFunctor.obj c₀)).space.hom.hom
        (yoneda.map f.as.unop.left) =
      yoneda.map f.as.unop.left ≫ sec) :
    let X₀ := ((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj x₀
    let d := (MarkedCurveSections.familyOf X₀).space.hom.hom
    (Limits.pullback.fst d (yoneda.map vW')).app (op s'.as.unop.left)
      ((MarkedCurveSections.familyHom cmp'.inv).left.hom.app (op s'.as.unop.left)
        (sec'.app (op s'.as.unop.left) (𝟙 s'.as.unop.left))) =
    (MarkedCurveSections.familyOf X₀).space.left.obj.map f.as.unop.left.op
      ((Limits.pullback.fst d (yoneda.map vW)).app (op s.as.unop.left)
        ((MarkedCurveSections.familyHom cmp.inv).left.hom.app (op s.as.unop.left)
          (sec.app (op s.as.unop.left) (𝟙 s.as.unop.left)))) := by
  have he : vW.op.toLoc ≫ f.as.unop.left.op.toLoc = vW'.op.toLoc :=
    congrArg (fun m => m.op.toLoc) hvW'
  refine curveLiftPt_nat_of_sq q₀ (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj x₀) f vW vW' hvW' he
    c₀ cmp cmp' ?_ sec sec' hq₀_sec
  rw [hcmp, hcmp']
  exact liftFibreComparison_restrict q₀ iC iB q bCurve ib iq h'
    f vW vW' he x₀ wz h_snd wz' h_snd' l c₀ ec (restrictedLiftIso iC q h' f l c₀ ec)
    (restrictedLiftIso_compat iC q h' f l c₀ ec)

set_option backward.isDefEq.respectTransparency false

/-- The comparison isomorphism from the restricted base curve to the curve of a slice lift
of a point in `R'`. -/
private def curveLiftCmpIso {n : ℕ} {S : Scheme.{0}}
    (iC : (universalPrestableCurve.{0} n).over S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over S)))
    (iB : prestableCurveStack n S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n S)))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
      sliceExtension (prestableCurveStack n S))
    (bCurve : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n S))
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      (universalPrestableCurve.{0} n).projectionOver S ≫ iB)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n S))
    (R' : SpaceRep q h')
    {s : LocallyDiscrete (Over S)ᵒᵖ} (z : R'.space.obj (op s.as.unop.left))
    (vW : s.as.unop.left ⟶ T')
    (h_snd : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj ⟨⟨𝟙 T'⟩⟩ =
      ((R'.equiv (op s.as.unop.left)).obj ⟨⟨z⟩⟩).snd)
    (c₀ : ((universalPrestableCurve.{0} n).over S).obj s)
    (ec : (iC.app s).toFunctor.obj c₀ ≅ ((R'.equiv (op s.as.unop.left)).obj ⟨⟨z⟩⟩).fst) :
    ((markedCurveStack.{0} n).map vW.op.toLoc).toFunctor.obj
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj ⟨⟨𝟙 T'⟩⟩) ≅
      (((universalPrestableCurve.{0} n).projectionOver S).app s).toFunctor.obj c₀ :=
  let W := s.as.unop.left
  let wz := (R'.equiv (op W)).obj ⟨⟨z⟩⟩
  let q₀ := (universalPrestableCurve.{0} n).projectionOver S
  let b₀ := (q₀.app s).toFunctor.obj c₀
  let iqIso : (q.app ⟨op W⟩).toFunctor.obj ((iC.app s).toFunctor.obj c₀) ≅
      (iB.app s).toFunctor.obj b₀ :=
    ⟨(iq.hom.as.app s).toNatTrans.app c₀,
      (iq.inv.as.app s).toNatTrans.app c₀,
      congrArg (fun r => (r.as.app s).toNatTrans.app c₀) iq.hom_inv_id,
      congrArg (fun r => (r.as.app s).toNatTrans.app c₀) iq.inv_hom_id⟩
  let ibIso : (bCurve.app ⟨op W⟩).toFunctor.obj ((iB.app s).toFunctor.obj b₀) ≅ b₀ :=
    ⟨(ib.hom.as.app s).toNatTrans.app b₀,
      (ib.inv.as.app s).toNatTrans.app b₀,
      congrArg (fun r => (r.as.app s).toNatTrans.app b₀) ib.hom_inv_id,
      congrArg (fun r => (r.as.app s).toNatTrans.app b₀) ib.inv_hom_id⟩
  ((Cat.Hom.toNatIso ((h' ≫ bCurve).naturality vW.op.toLoc)).app ⟨⟨𝟙 T'⟩⟩).symm ≪≫
    ((h' ≫ bCurve).app ⟨op W⟩).toFunctor.mapIso (eqToIso h_snd) ≪≫
    (bCurve.app ⟨op W⟩).toFunctor.mapIso wz.iso.symm ≪≫
    (bCurve.app ⟨op W⟩).toFunctor.mapIso ((q.app ⟨op W⟩).toFunctor.mapIso ec.symm) ≪≫
    (bCurve.app ⟨op W⟩).toFunctor.mapIso iqIso ≪≫
    ibIso

/-- The forward morphism of `curveLiftCmpIso` is the composite of `fibreCurveComparison`,
`ec.inv`, and `liftCurveComparison`. -/
private theorem curveLiftCmpIso_hom {n : ℕ} {S : Scheme.{0}}
    (iC : (universalPrestableCurve.{0} n).over S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over S)))
    (iB : prestableCurveStack n S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n S)))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
      sliceExtension (prestableCurveStack n S))
    (bCurve : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n S))
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      (universalPrestableCurve.{0} n).projectionOver S ≫ iB)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n S))
    (R' : SpaceRep q h')
    {s : LocallyDiscrete (Over S)ᵒᵖ} (z : R'.space.obj (op s.as.unop.left))
    (vW : s.as.unop.left ⟶ T')
    (h_snd : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj ⟨⟨𝟙 T'⟩⟩ =
      ((R'.equiv (op s.as.unop.left)).obj ⟨⟨z⟩⟩).snd)
    (c₀ : ((universalPrestableCurve.{0} n).over S).obj s)
    (ec : (iC.app s).toFunctor.obj c₀ ≅ ((R'.equiv (op s.as.unop.left)).obj ⟨⟨z⟩⟩).fst) :
    (curveLiftCmpIso iC iB q bCurve ib iq h' R' z vW h_snd c₀ ec).hom =
      fibreCurveComparison q bCurve h' vW ⟨⟨𝟙 T'⟩⟩ ((R'.equiv (op s.as.unop.left)).obj ⟨⟨z⟩⟩) h_snd ≫
        (bCurve.app ⟨op s.as.unop.left⟩).toFunctor.map ((q.app ⟨op s.as.unop.left⟩).toFunctor.map ec.inv) ≫
        liftCurveComparison ((universalPrestableCurve.{0} n).projectionOver S)
          iC iB q bCurve ib iq (s := s) c₀ := by
  rw [fibreCurveComparison_def, liftCurveComparison_def]
  simp only [curveLiftCmpIso, Category.assoc]
  rfl

/-- The curve point extracted from a slice lift `(k, c₀, ec)` of a point `z` of `R'` is
independent of the chosen slice lift. -/
private theorem curveLiftPt_indep {n : ℕ} {S : Scheme.{0}}
    (iC : (universalPrestableCurve.{0} n).over S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over S)))
    (iB : prestableCurveStack n S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n S)))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
      sliceExtension (prestableCurveStack n S))
    (bCurve : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n S))
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      (universalPrestableCurve.{0} n).projectionOver S ≫ iB)
    (hC : IsSliceInclusion.{1, 0, 0, 1} ((universalPrestableCurve.{0} n).over S) iC)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n S))
    (R' : SpaceRep q h')
    {W : Scheme.{0}} (z : R'.space.obj (op W)) (vW : W ⟶ T')
    (h_snd : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj ⟨⟨𝟙 T'⟩⟩ =
      ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd)
    (k₁ : W ⟶ S) (c₁ : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk k₁)⟩)
    (ec₁ : (iC.app ⟨op (Over.mk k₁)⟩).toFunctor.obj c₁ ≅ ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).fst)
    (k₂ : W ⟶ S) (c₂ : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk k₂)⟩)
    (ec₂ : (iC.app ⟨op (Over.mk k₂)⟩).toFunctor.obj c₂ ≅ ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).fst) :
    (Limits.pullback.fst
        (MarkedCurveSections.familyOf (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj ⟨⟨𝟙 T'⟩⟩)).space.hom.hom
        (yoneda.map vW)).app (op W)
      ((MarkedCurveSections.familyHom
          (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k₁)⟩) z vW h_snd c₁ ec₁).inv).left.hom.app (op W)
        (c₁.val.section_.hom.app (op W) (𝟙 W))) =
    (Limits.pullback.fst
        (MarkedCurveSections.familyOf (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj ⟨⟨𝟙 T'⟩⟩)).space.hom.hom
        (yoneda.map vW)).app (op W)
      ((MarkedCurveSections.familyHom
          (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k₂)⟩) z vW h_snd c₂ ec₂).inv).left.hom.app (op W)
        (c₂.val.section_.hom.app (op W) (𝟙 W))) := by
  have hk : k₁ = k₂ :=
    (sliceLift_base iC hC k₁ c₁ ec₁).symm.trans (sliceLift_base iC hC k₂ c₂ ec₂)
  subst hk
  have hfull := sliceInclusion_full iC hC k₁
  obtain ⟨α, hα⟩ := ((iC.app ⟨op (Over.mk k₁)⟩).toFunctor).map_surjective (ec₁.hom ≫ ec₂.inv)
  have hα_sec : (MarkedCurveSections.familyHom α.hom).left.hom.app (op W)
      (c₁.val.section_.hom.app (op W) (𝟙 W)) = c₂.val.section_.hom.app (op W) (𝟙 W) := by
    have hsec : c₁.val.section_.hom ≫ (MarkedCurveSections.familyHom α.hom).left.hom =
        c₂.val.section_.hom := congrArg (fun s => s.section_.hom) α.map_val
    have hsec' := congrArg (fun η => η.app (op W) (𝟙 W)) hsec
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using hsec'
  have hcmp_α : (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k₁)⟩) z vW h_snd c₁ ec₁).hom ≫ α.hom =
      (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k₁)⟩) z vW h_snd c₂ ec₂).hom := by
    rw [curveLiftCmpIso_hom, curveLiftCmpIso_hom]
    simp only [Category.assoc]
    have hnat := liftCurveComparison_naturality
      ((universalPrestableCurve.{0} n).projectionOver S) iC iB q bCurve ib iq
      (s := ⟨op (Over.mk k₁)⟩) α
    change fibreCurveComparison q bCurve h' vW ⟨⟨𝟙 T'⟩⟩ _ h_snd ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec₁.inv) ≫
        liftCurveComparison ((universalPrestableCurve.{0} n).projectionOver S)
          iC iB q bCurve ib iq (s := ⟨op (Over.mk k₁)⟩) c₁ ≫
        (((universalPrestableCurve.{0} n).projectionOver S).app ⟨op (Over.mk k₁)⟩).toFunctor.map α = _
    rw [← hnat]
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    congr 1
    change (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec₁.inv) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map
          ((q.app ⟨op W⟩).toFunctor.map ((iC.app ⟨op (Over.mk k₁)⟩).toFunctor.map α)) =
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec₂.inv)
    rw [← Functor.map_comp, ← Functor.map_comp, hα, ← Category.assoc, ec₁.inv_hom_id,
      Category.id_comp]
  have hinv_α : α.hom ≫ (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k₁)⟩) z vW h_snd c₂ ec₂).inv =
      (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k₁)⟩) z vW h_snd c₁ ec₁).inv := by
    rw [Iso.comp_inv_eq, ← hcmp_α, Iso.inv_hom_id_assoc]
  congr 1
  rw [← hα_sec, ← hinv_α, familyHom_comp_left_hom]
  rfl

/-- The naturality morphism of `(universalPrestableCurve n).projectionOver S` preserves the
pullback section law. -/
private theorem projectionOver_naturality_section {n : ℕ} {S : Scheme.{0}}
    {s s' : LocallyDiscrete (Over S)ᵒᵖ} (f : s ⟶ s')
    (c₀ : ((universalPrestableCurve.{0} n).over S).obj s) :
    let ψ := f.as.unop.left
    let c₀' := (((universalPrestableCurve.{0} n).over S).map f).toFunctor.obj c₀
    let q₀nat := (((universalPrestableCurve.{0} n).projectionOver S).naturality f).hom.toNatTrans.app c₀
    c₀'.val.section_.hom ≫
      (MarkedCurveSections.familyHom q₀nat).left.hom ≫
      Limits.pullback.fst (MarkedCurveSections.familyOf c₀.obj).space.hom.hom (yoneda.map ψ) =
      yoneda.map ψ ≫ c₀.val.section_.hom := by
  intro ψ c₀' q₀nat
  have hq : q₀nat = 𝟙 c₀'.obj := rfl
  have hid : (MarkedCurveSections.familyHom q₀nat).left.hom =
      𝟙 (MarkedCurveSections.familyOf c₀'.obj).space.left.obj := by
    rw [hq]
    exact familyHom_id_left_hom (n := n) (W := s'.as.unop.left) c₀'.obj
  rw [hid, Category.id_comp]
  exact SplitEpi.pullback_section_fst
    ⟨c₀.val.section_.hom, congrArg (·.hom) c₀.val.id⟩ (yoneda.map ψ)

/-- Injectivity of the curve point map on `R'.space(W)`: two points of `R'.space(W)` yielding
the same point of `Ccurve` are equal. -/
private theorem curveLiftPt_inj {n : ℕ} {S : Scheme.{0}}
    (iC : (universalPrestableCurve.{0} n).over S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over S)))
    (iB : prestableCurveStack n S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n S)))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
      sliceExtension (prestableCurveStack n S))
    (bCurve : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n S))
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      (universalPrestableCurve.{0} n).projectionOver S ≫ iB)
    (hB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n S) iB)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n S))
    (R' : SpaceRep q h')
    {W : Scheme.{0}} {z₁ z₂ : R'.space.obj (op W)} (vW : W ⟶ T')
    (h_snd₁ : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj ⟨⟨𝟙 T'⟩⟩ =
      ((R'.equiv (op W)).obj ⟨⟨z₁⟩⟩).snd)
    (h_snd₂ : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj ⟨⟨𝟙 T'⟩⟩ =
      ((R'.equiv (op W)).obj ⟨⟨z₂⟩⟩).snd)
    (k : W ⟶ S)
    (c₁ : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk k)⟩)
    (ec₁ : (iC.app ⟨op (Over.mk k)⟩).toFunctor.obj c₁ ≅ ((R'.equiv (op W)).obj ⟨⟨z₁⟩⟩).fst)
    (c₂ : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk k)⟩)
    (ec₂ : (iC.app ⟨op (Over.mk k)⟩).toFunctor.obj c₂ ≅ ((R'.equiv (op W)).obj ⟨⟨z₂⟩⟩).fst)
    (hpt :
      (Limits.pullback.fst
          (MarkedCurveSections.familyOf (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj ⟨⟨𝟙 T'⟩⟩)).space.hom.hom
          (yoneda.map vW)).app (op W)
        ((MarkedCurveSections.familyHom
            (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩) z₁ vW h_snd₁ c₁ ec₁).inv).left.hom.app (op W)
          (c₁.val.section_.hom.app (op W) (𝟙 W))) =
      (Limits.pullback.fst
          (MarkedCurveSections.familyOf (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj ⟨⟨𝟙 T'⟩⟩)).space.hom.hom
          (yoneda.map vW)).app (op W)
        ((MarkedCurveSections.familyHom
            (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩) z₂ vW h_snd₂ c₂ ec₂).inv).left.hom.app (op W)
          (c₂.val.section_.hom.app (op W) (𝟙 W)))) :
    z₁ = z₂ := by
  let q₀ := (universalPrestableCurve.{0} n).projectionOver S
  let X₀ := ((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj ⟨⟨𝟙 T'⟩⟩
  let d := (MarkedCurveSections.familyOf X₀).space.hom.hom
  let cmp₁ := curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩) z₁ vW h_snd₁ c₁ ec₁
  let cmp₂ := curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩) z₂ vW h_snd₂ c₂ ec₂
  let α_obj : c₁.obj ≅ c₂.obj := cmp₁.symm ≪≫ cmp₂
  have hpb_eq : c₁.val.section_.hom ≫ (MarkedCurveSections.familyHom cmp₁.inv).left.hom =
      c₂.val.section_.hom ≫ (MarkedCurveSections.familyHom cmp₂.inv).left.hom := by
    apply Limits.pullback.hom_ext
    · apply yonedaEquiv.injective
      exact hpt
    · have hw₁ : (MarkedCurveSections.familyHom cmp₁.inv).left.hom ≫
          Limits.pullback.snd d (yoneda.map vW) =
          (MarkedCurveSections.familyOf c₁.obj).space.hom.hom :=
        congrArg (·.hom) (Over.w (MarkedCurveSections.familyHom cmp₁.inv))
      have hw₂ : (MarkedCurveSections.familyHom cmp₂.inv).left.hom ≫
          Limits.pullback.snd d (yoneda.map vW) =
          (MarkedCurveSections.familyOf c₂.obj).space.hom.hom :=
        congrArg (·.hom) (Over.w (MarkedCurveSections.familyHom cmp₂.inv))
      change (c₁.val.section_.hom ≫ (MarkedCurveSections.familyHom cmp₁.inv).left.hom) ≫
          Limits.pullback.snd d (yoneda.map vW) =
        (c₂.val.section_.hom ≫ (MarkedCurveSections.familyHom cmp₂.inv).left.hom) ≫
          Limits.pullback.snd d (yoneda.map vW)
      rw [Category.assoc, Category.assoc, hw₁, hw₂]
      exact (congrArg (·.hom) c₁.val.id).trans (congrArg (·.hom) c₂.val.id).symm
  have hsec_hom : (MarkedCurveSections.sections n W).map α_obj.hom c₁.val = c₂.val := by
    apply SplitEpi.ext
    apply InducedCategory.hom_ext
    change c₁.val.section_.hom ≫ (MarkedCurveSections.familyHom (cmp₁.inv ≫ cmp₂.hom)).left.hom =
      c₂.val.section_.hom
    rw [familyHom_comp_left_hom, ← Category.assoc, hpb_eq, Category.assoc,
      ← familyHom_comp_left_hom, Iso.inv_hom_id]
    have hid := familyHom_id_left_hom (n := n) (W := W) c₂.obj
    exact (congrArg (c₂.val.section_.hom ≫ ·) hid).trans (Category.comp_id _)
  have hsec_inv : (MarkedCurveSections.sections n W).map α_obj.inv c₂.val = c₁.val := by
    rw [← hsec_hom]
    have hcomp := congrArg (fun f => f c₁.val)
      ((MarkedCurveSections.sections n W).map_comp α_obj.hom α_obj.inv)
    have hid := congrArg (fun f => f c₁.val)
      ((MarkedCurveSections.sections n W).map_id c₁.obj)
    rw [Iso.hom_inv_id] at hcomp
    exact hcomp.symm.trans hid
  let α : c₁ ≅ c₂ :=
    { hom := ⟨α_obj.hom, hsec_hom⟩
      inv := ⟨α_obj.inv, hsec_inv⟩
      hom_inv_id := Functor.Elements.hom_ext α_obj.hom_inv_id
      inv_hom_id := Functor.Elements.hom_ext α_obj.inv_hom_id }
  have hiso : Nonempty (((R'.equiv (op W)).obj ⟨⟨z₁⟩⟩) ≅ ((R'.equiv (op W)).obj ⟨⟨z₂⟩⟩)) := by
    refine ⟨CategoricalPullback.mkIso
      (ec₁.symm ≪≫ (iC.app ⟨op (Over.mk k)⟩).toFunctor.mapIso α ≪≫ ec₂)
      (eqToIso (h_snd₁.symm.trans h_snd₂)) ?_⟩
    apply sliceCurve_map_injective iB hB bCurve ib
    have hcmp_eq : cmp₁.hom ≫ α_obj.hom = cmp₂.hom := by
      simp only [α_obj, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
    rw [curveLiftCmpIso_hom, curveLiftCmpIso_hom] at hcmp_eq
    have hnat := liftCurveComparison_naturality q₀ iC iB q bCurve ib iq
      (s := ⟨op (Over.mk k)⟩) α.hom
    have h1 : fibreCurveComparison q bCurve h' vW ⟨⟨𝟙 T'⟩⟩ ((R'.equiv (op W)).obj ⟨⟨z₁⟩⟩) h_snd₁ ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map
          (ec₁.inv ≫ (iC.app ⟨op (Over.mk k)⟩).toFunctor.map α.hom)) ≫
        liftCurveComparison q₀ iC iB q bCurve ib iq (s := ⟨op (Over.mk k)⟩) c₂ =
        fibreCurveComparison q bCurve h' vW ⟨⟨𝟙 T'⟩⟩ ((R'.equiv (op W)).obj ⟨⟨z₂⟩⟩) h_snd₂ ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec₂.inv) ≫
        liftCurveComparison q₀ iC iB q bCurve ib iq (s := ⟨op (Over.mk k)⟩) c₂ := by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc]
      change fibreCurveComparison q bCurve h' vW ⟨⟨𝟙 T'⟩⟩ ((R'.equiv (op W)).obj ⟨⟨z₁⟩⟩) h_snd₁ ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec₁.inv) ≫
          ((bCurve.app ⟨op (Over.mk k).left⟩).toFunctor.map
              ((q.app ⟨op (Over.mk k).left⟩).toFunctor.map ((iC.app ⟨op (Over.mk k)⟩).toFunctor.map α.hom)) ≫
            liftCurveComparison q₀ iC iB q bCurve ib iq (s := ⟨op (Over.mk k)⟩) c₂) = _
      rw [hnat]
      simp only [Category.assoc] at hcmp_eq
      exact hcmp_eq
    have hL_iso : IsIso (liftCurveComparison q₀ iC iB q bCurve ib iq (s := ⟨op (Over.mk k)⟩) c₂) := by
      rw [liftCurveComparison_def]
      have h1' : IsIso ((iq.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app c₂) :=
        ⟨(iq.inv.as.app ⟨op (Over.mk k)⟩).toNatTrans.app c₂,
          congrArg (fun r => (r.as.app ⟨op (Over.mk k)⟩).toNatTrans.app c₂) iq.hom_inv_id,
          congrArg (fun r => (r.as.app ⟨op (Over.mk k)⟩).toNatTrans.app c₂) iq.inv_hom_id⟩
      have h2' := isIso_sliceRetraction_app iB bCurve ib ((q₀.app ⟨op (Over.mk k)⟩).toFunctor.obj c₂)
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ h1') h2'
    have h2 : fibreCurveComparison q bCurve h' vW ⟨⟨𝟙 T'⟩⟩ ((R'.equiv (op W)).obj ⟨⟨z₁⟩⟩) h_snd₁ ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map
          (ec₁.inv ≫ (iC.app ⟨op (Over.mk k)⟩).toFunctor.map α.hom)) =
        fibreCurveComparison q bCurve h' vW ⟨⟨𝟙 T'⟩⟩ ((R'.equiv (op W)).obj ⟨⟨z₂⟩⟩) h_snd₂ ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec₂.inv) :=
      (cancel_mono (liftCurveComparison q₀ iC iB q bCurve ib iq (s := ⟨op (Over.mk k)⟩) c₂)).1
        (by simpa only [Category.assoc] using h1)
    rw [fibreCurveComparison_def, fibreCurveComparison_def] at h2
    have h3 : ((h' ≫ bCurve).app ⟨op W⟩).toFunctor.map (eqToHom h_snd₁) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((R'.equiv (op W)).obj ⟨⟨z₁⟩⟩).iso.inv ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map
          (ec₁.inv ≫ (iC.app ⟨op (Over.mk k)⟩).toFunctor.map α.hom)) =
        ((h' ≫ bCurve).app ⟨op W⟩).toFunctor.map (eqToHom h_snd₂) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((R'.equiv (op W)).obj ⟨⟨z₂⟩⟩).iso.inv ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec₂.inv) := by
      have hN : IsIso (((h' ≫ bCurve).naturality vW.op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 T'⟩⟩) :=
        ((Cat.Hom.toNatIso ((h' ≫ bCurve).naturality vW.op.toLoc)).symm.app ⟨⟨𝟙 T'⟩⟩).isIso_hom
      exact (cancel_epi (((h' ≫ bCurve).naturality vW.op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 T'⟩⟩)).1
        (by simpa only [Category.assoc] using h2)
    have h4 : ((h' ≫ bCurve).app ⟨op W⟩).toFunctor.map (eqToHom h_snd₁) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((h'.app ⟨op W⟩).toFunctor.map (eqToHom (h_snd₁.symm.trans h_snd₂))) =
        ((h' ≫ bCurve).app ⟨op W⟩).toFunctor.map (eqToHom h_snd₂) := by
      change ((h' ≫ bCurve).app ⟨op W⟩).toFunctor.map (eqToHom h_snd₁) ≫
        ((h' ≫ bCurve).app ⟨op W⟩).toFunctor.map (eqToHom (h_snd₁.symm.trans h_snd₂)) = _
      rw [← Functor.map_comp, eqToHom_trans]
    rw [← h4] at h3
    have h5 : (bCurve.app ⟨op W⟩).toFunctor.map ((R'.equiv (op W)).obj ⟨⟨z₁⟩⟩).iso.inv ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map
          (ec₁.inv ≫ (iC.app ⟨op (Over.mk k)⟩).toFunctor.map α.hom)) =
        (bCurve.app ⟨op W⟩).toFunctor.map ((h'.app ⟨op W⟩).toFunctor.map (eqToHom (h_snd₁.symm.trans h_snd₂))) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((R'.equiv (op W)).obj ⟨⟨z₂⟩⟩).iso.inv ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec₂.inv) :=
      (cancel_epi (((h' ≫ bCurve).app ⟨op W⟩).toFunctor.map (eqToHom h_snd₁))).1
        (by simpa only [Category.assoc] using h3)
    have h6 := congrArg (fun m =>
      (bCurve.app ⟨op W⟩).toFunctor.map ((R'.equiv (op W)).obj ⟨⟨z₁⟩⟩).iso.hom ≫ m ≫
      (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec₂.hom) ≫
      (bCurve.app ⟨op W⟩).toFunctor.map ((R'.equiv (op W)).obj ⟨⟨z₂⟩⟩).iso.hom) h5
    simp only [Category.assoc, ← (bCurve.app ⟨op W⟩).toFunctor.map_comp] at h6
    have hl : ((R'.equiv (op W)).obj ⟨⟨z₁⟩⟩).iso.hom ≫
        ((R'.equiv (op W)).obj ⟨⟨z₁⟩⟩).iso.inv ≫
        (q.app ⟨op W⟩).toFunctor.map (ec₁.inv ≫ (iC.app ⟨op (Over.mk k)⟩).toFunctor.map α.hom) ≫
        (q.app ⟨op W⟩).toFunctor.map ec₂.hom ≫ ((R'.equiv (op W)).obj ⟨⟨z₂⟩⟩).iso.hom =
        (q.app ⟨op W⟩).toFunctor.map
          (ec₁.inv ≫ (iC.app ⟨op (Over.mk k)⟩).toFunctor.map α.hom ≫ ec₂.hom) ≫
        ((R'.equiv (op W)).obj ⟨⟨z₂⟩⟩).iso.hom := by
      rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← (q.app ⟨op W⟩).toFunctor.map_comp,
        Category.assoc]
    have hr : ((R'.equiv (op W)).obj ⟨⟨z₁⟩⟩).iso.hom ≫
        (h'.app ⟨op W⟩).toFunctor.map (eqToHom (h_snd₁.symm.trans h_snd₂)) ≫
        ((R'.equiv (op W)).obj ⟨⟨z₂⟩⟩).iso.inv ≫
        (q.app ⟨op W⟩).toFunctor.map ec₂.inv ≫
        (q.app ⟨op W⟩).toFunctor.map ec₂.hom ≫
        ((R'.equiv (op W)).obj ⟨⟨z₂⟩⟩).iso.hom =
        ((R'.equiv (op W)).obj ⟨⟨z₁⟩⟩).iso.hom ≫
        (h'.app ⟨op W⟩).toFunctor.map (eqToHom (h_snd₁.symm.trans h_snd₂)) := by
      rw [← Category.assoc ((q.app ⟨op W⟩).toFunctor.map ec₂.inv),
        ← (q.app ⟨op W⟩).toFunctor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
    rw [hl, hr] at h6
    exact h6
  have hpt_eq := (R'.pointOf_eq_iff (c := R'.objOf z₁) (d := R'.objOf z₂)).2 hiso
  rwa [R'.pointOf_objOf, R'.pointOf_objOf] at hpt_eq

/-- Surjectivity of the curve point map on `R'.space(W)`: every point `pt_D` of `Ccurve` over `W`
arises from a point `z₀` of `R'.space(W)` with a matching slice lift. -/
private theorem curveLiftPt_surj {n : ℕ} {S : Scheme.{0}}
    (iC : (universalPrestableCurve.{0} n).over S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over S)))
    (iB : prestableCurveStack n S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n S)))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
      sliceExtension (prestableCurveStack n S))
    (bCurve : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n S))
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      (universalPrestableCurve.{0} n).projectionOver S ≫ iB)
    (hB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n S) iB)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n S))
    (R' : SpaceRep q h')
    {W : Scheme.{0}}
    (pt_D : (MarkedCurveSections.familyOf
      (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj ⟨⟨𝟙 T'⟩⟩)).space.left.obj.obj (op W)) :
    let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
    let X₀ := ((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj idT'
    let d := (MarkedCurveSections.familyOf X₀).space.hom.hom
    ∃ (z₀ : R'.space.obj (op W)) (_ : R'.toBase.app (op W) z₀ = d.app (op W) pt_D)
      (h_snd : ((schemeStack T').toSchPseudofunctor.map (d.app (op W) pt_D).op.toLoc).toFunctor.obj idT' =
        ((R'.equiv (op W)).obj ⟨⟨z₀⟩⟩).snd)
      (k : W ⟶ S) (c₀ : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk k)⟩)
      (ec : (iC.app ⟨op (Over.mk k)⟩).toFunctor.obj c₀ ≅ ((R'.equiv (op W)).obj ⟨⟨z₀⟩⟩).fst),
      (Limits.pullback.fst d (yoneda.map (d.app (op W) pt_D))).app (op W)
        ((MarkedCurveSections.familyHom
            (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
              z₀ (d.app (op W) pt_D) h_snd c₀ ec).inv).left.hom.app (op W)
          (c₀.val.section_.hom.app (op W) (𝟙 W))) = pt_D := by
  intro idT' X₀ d
  let tCurve : (schemeStack T').toSchPseudofunctor ⟶ markedCurveStack n := h' ≫ bCurve
  let vW := d.app (op W) pt_D
  have h_idT_map : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj idT' =
      schemePt vW := by
    have hidT : idT' = schemePt (𝟙 T') := (schemePt_eq_mk (𝟙 T')).symm
    rw [hidT]
    exact (schemePt_map vW.op (𝟙 T')).trans (congrArg schemePt (Category.comp_id vW))
  let s_pb : SplitEpi (MarkedCurveSections.familyOf
      (((markedCurveStack.{0} n).map vW.op.toLoc).toFunctor.obj X₀)).space.hom :=
    { section_ := InducedCategory.Hom.mk
        (Limits.pullback.lift (yonedaEquiv.symm pt_D) (𝟙 (yoneda.obj W)) (by
          change yonedaEquiv.symm pt_D ≫ d = 𝟙 (yoneda.obj W) ≫ yoneda.map vW
          rw [Category.id_comp]
          apply yonedaEquiv.injective
          rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact (Category.id_comp vW).symm))
      id := InducedCategory.hom_ext (Limits.pullback.lift_snd _ _ _) }
  let k : W ⟶ S := vW ≫ SliceExtension.g ((h'.app ⟨op T'⟩).toFunctor.obj idT')
  have h_vW_eq : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj idT' =
      ⟨⟨vW⟩⟩ := h_idT_map.trans (schemePt_eq_mk vW)
  have hk : SliceExtension.g ((h'.app ⟨op W⟩).toFunctor.obj ⟨⟨vW⟩⟩) = k := by
    have h1 : SliceExtension.g ((h'.app ⟨op W⟩).toFunctor.obj
          (((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj idT')) =
        SliceExtension.g
          (((sliceExtension (prestableCurveStack n S)).map vW.op.toLoc).toFunctor.obj
            ((h'.app ⟨op T'⟩).toFunctor.obj idT')) :=
      SliceExtension.g_eq_of_hom ((h'.naturality vW.op.toLoc).hom.toNatTrans.app idT')
    rw [h_vW_eq] at h1
    exact h1.trans (sliceExtension_g_map vW _)
  obtain ⟨b₀, ⟨eb⟩⟩ := exists_sliceLift_over iB hB ((h'.app ⟨op W⟩).toFunctor.obj ⟨⟨vW⟩⟩) k hk
  let ibIso : (bCurve.app ⟨op W⟩).toFunctor.obj ((iB.app ⟨op (Over.mk k)⟩).toFunctor.obj b₀) ≅ b₀ :=
    ⟨(ib.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app b₀,
      (ib.inv.as.app ⟨op (Over.mk k)⟩).toNatTrans.app b₀,
      congrArg (fun r => (r.as.app ⟨op (Over.mk k)⟩).toNatTrans.app b₀) ib.hom_inv_id,
      congrArg (fun r => (r.as.app ⟨op (Over.mk k)⟩).toNatTrans.app b₀) ib.inv_hom_id⟩
  let θ : ((markedCurveStack.{0} n).map vW.op.toLoc).toFunctor.obj X₀ ≅ b₀ :=
    ((Cat.Hom.toNatIso (tCurve.naturality vW.op.toLoc)).app idT').symm ≪≫
      (tCurve.app ⟨op W⟩).toFunctor.mapIso (eqToIso h_vW_eq) ≪≫
      (bCurve.app ⟨op W⟩).toFunctor.mapIso eb.symm ≪≫
      ibIso
  let c₀ : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk k)⟩ :=
    Functor.elementsMk (MarkedCurveSections.sections n W) b₀
      ((MarkedCurveSections.sections n W).map θ.hom s_pb)
  let iqIso : (q.app ⟨op W⟩).toFunctor.obj ((iC.app ⟨op (Over.mk k)⟩).toFunctor.obj c₀) ≅
      (iB.app ⟨op (Over.mk k)⟩).toFunctor.obj b₀ :=
    ⟨(iq.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app c₀,
      (iq.inv.as.app ⟨op (Over.mk k)⟩).toNatTrans.app c₀,
      congrArg (fun r => (r.as.app ⟨op (Over.mk k)⟩).toNatTrans.app c₀) iq.hom_inv_id,
      congrArg (fun r => (r.as.app ⟨op (Over.mk k)⟩).toNatTrans.app c₀) iq.inv_hom_id⟩
  let P_pt : CategoricalPullback (q.app ⟨op W⟩).toFunctor (h'.app ⟨op W⟩).toFunctor :=
    ⟨(iC.app ⟨op (Over.mk k)⟩).toFunctor.obj c₀, ⟨⟨vW⟩⟩, iqIso ≪≫ eb⟩
  let z₀ := R'.pointOf P_pt
  obtain ⟨eP⟩ := (R'.pointOf_eq_iff (c := R'.objOf z₀) (d := P_pt)).1 (R'.pointOf_objOf z₀)
  have hvz : R'.toBase.app (op W) z₀ = vW := by
    have h1 : (R'.objOf z₀).snd = ⟨⟨R'.toBase.app (op W) z₀⟩⟩ :=
      (R'.objOf_snd z₀).trans (schemePt_eq_mk _)
    exact Pseudofunctor.ofPresheaf.eq_of_hom (eqToHom h1.symm ≫ eP.hom.snd)
  have h_snd : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj idT' =
      ((R'.equiv (op W)).obj ⟨⟨z₀⟩⟩).snd := by
    have hsnd := R'.objOf_snd z₀
    rw [hvz] at hsnd
    exact h_idT_map.trans hsnd.symm
  let ec : (iC.app ⟨op (Over.mk k)⟩).toFunctor.obj c₀ ≅ ((R'.equiv (op W)).obj ⟨⟨z₀⟩⟩).fst :=
    ⟨eP.inv.fst, eP.hom.fst, congrArg (·.fst) eP.inv_hom_id, congrArg (·.fst) eP.hom_inv_id⟩
  refine ⟨z₀, hvz, h_snd, k, c₀, ec, ?_⟩
  have hcmp_eq_θ : (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
      z₀ vW h_snd c₀ ec).hom = θ.hom := by
    have hP_w : (q.app ⟨op W⟩).toFunctor.map eP.hom.fst ≫ iqIso.hom ≫ eb.hom =
        ((R'.equiv (op W)).obj ⟨⟨z₀⟩⟩).iso.hom ≫
          (h'.app ⟨op W⟩).toFunctor.map eP.hom.snd := eP.hom.w
    have h_snd_comm : eqToHom h_snd ≫ eP.hom.snd = eqToHom h_vW_eq :=
      Discrete.hom_eq
    have h1 := congrArg (bCurve.app ⟨op W⟩).toFunctor.map hP_w
    simp only [Functor.map_comp] at h1
    have h2 : (bCurve.app ⟨op W⟩).toFunctor.map ((R'.equiv (op W)).obj ⟨⟨z₀⟩⟩).iso.inv ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map eP.hom.fst) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map iqIso.hom =
        (bCurve.app ⟨op W⟩).toFunctor.map ((h'.app ⟨op W⟩).toFunctor.map eP.hom.snd) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map eb.inv := by
      have h3 := congrArg (fun m =>
        (bCurve.app ⟨op W⟩).toFunctor.map ((R'.equiv (op W)).obj ⟨⟨z₀⟩⟩).iso.inv ≫ m ≫
        (bCurve.app ⟨op W⟩).toFunctor.map eb.inv) h1
      simp only [Category.assoc, ← (bCurve.app ⟨op W⟩).toFunctor.map_comp, Iso.hom_inv_id,
        Iso.inv_hom_id_assoc, Category.comp_id] at h3
      simpa only [Functor.map_comp, Category.assoc] using h3
    have hmid : (tCurve.app ⟨op W⟩).toFunctor.map (eqToHom h_snd) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((R'.equiv (op W)).obj ⟨⟨z₀⟩⟩).iso.inv ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map eP.hom.fst) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map iqIso.hom =
        (tCurve.app ⟨op W⟩).toFunctor.map (eqToHom h_vW_eq) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map eb.inv := by
      rw [h2, ← Category.assoc]
      congr 1
      change ((h' ≫ bCurve).app ⟨op W⟩).toFunctor.map (eqToHom h_snd) ≫
        ((h' ≫ bCurve).app ⟨op W⟩).toFunctor.map eP.hom.snd = _
      rw [← Functor.map_comp, h_snd_comm]
    have hmid_ib : ((tCurve.app ⟨op W⟩).toFunctor.map (eqToHom h_snd) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((R'.equiv (op W)).obj ⟨⟨z₀⟩⟩).iso.inv ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map eP.hom.fst) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map iqIso.hom) ≫ ibIso.hom =
        ((tCurve.app ⟨op W⟩).toFunctor.map (eqToHom h_vW_eq) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map eb.inv) ≫ ibIso.hom :=
      congrArg (· ≫ ibIso.hom) hmid
    have hfull := congrArg (((Cat.Hom.toNatIso (tCurve.naturality vW.op.toLoc)).app idT').inv ≫ ·) hmid_ib
    simp only [Category.assoc] at hfull
    exact hfull
  have hinv_eq : (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
      z₀ vW h_snd c₀ ec).inv = θ.inv := by
    rw [Iso.inv_eq_inv, hcmp_eq_θ]
  rw [hinv_eq]
  have hcomp : s_pb.section_.hom ≫
      (MarkedCurveSections.familyHom θ.hom).left.hom ≫
      (MarkedCurveSections.familyHom θ.inv).left.hom ≫
      Limits.pullback.fst d (yoneda.map vW) =
      yonedaEquiv.symm pt_D := by
    rw [← Category.assoc ((MarkedCurveSections.familyHom θ.hom).left.hom),
      ← familyHom_comp_left_hom, Iso.hom_inv_id,
      familyHom_id_left_hom, Category.id_comp]
    exact Limits.pullback.lift_fst _ _ _
  have happ : (Limits.pullback.fst d (yoneda.map vW)).app (op W)
      ((MarkedCurveSections.familyHom θ.inv).left.hom.app (op W)
        (c₀.val.section_.hom.app (op W) (𝟙 W))) =
      yonedaEquiv (yonedaEquiv.symm pt_D) :=
    congrArg (fun η => η.app (op W) (𝟙 W)) hcomp
  exact happ.trans (Equiv.apply_symm_apply yonedaEquiv pt_D)

/-- Naturality of the curve-point extraction along `φ : W' ⟶ W` for a chosen lift `(k, c₀, ec)`. -/
private theorem curveLiftPt_nat_step {n : ℕ} {S : Scheme.{0}}
    (iC : (universalPrestableCurve.{0} n).over S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over S)))
    (iB : prestableCurveStack n S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n S)))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
      sliceExtension (prestableCurveStack n S))
    (bCurve : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n S))
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      (universalPrestableCurve.{0} n).projectionOver S ≫ iB)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n S))
    (R' : SpaceRep q h')
    {W W' : Scheme.{0}} (φ : W' ⟶ W)
    (z : R'.space.obj (op W))
    (vW : W ⟶ T') (vW' : W' ⟶ T') (hvW' : φ ≫ vW = vW')
    (h_snd : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj ⟨⟨𝟙 T'⟩⟩ =
      ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd)
    (h_snd' : ((schemeStack T').toSchPseudofunctor.map vW'.op.toLoc).toFunctor.obj ⟨⟨𝟙 T'⟩⟩ =
      ((R'.equiv (op W')).obj ⟨⟨R'.space.map φ.op z⟩⟩).snd)
    (k : W ⟶ S) (c₀ : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk k)⟩)
    (ec : (iC.app ⟨op (Over.mk k)⟩).toFunctor.obj c₀ ≅ ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).fst) :
    let X₀ := ((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj ⟨⟨𝟙 T'⟩⟩
    let d := (MarkedCurveSections.familyOf X₀).space.hom.hom
    let fLoc : (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over S)ᵒᵖ) ⟶ ⟨op (Over.mk (φ ≫ k))⟩ :=
      (Over.homMk φ rfl : Over.mk (φ ≫ k) ⟶ Over.mk k).op.toLoc
    let c₀' := (((universalPrestableCurve.{0} n).over S).map fLoc).toFunctor.obj c₀
    let ec' := restrictedLiftIso iC q h' fLoc ((R'.naturality φ.op).app ⟨⟨z⟩⟩) c₀ ec
    (Limits.pullback.fst d (yoneda.map vW')).app (op W')
      ((MarkedCurveSections.familyHom
          (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk (φ ≫ k))⟩)
            (R'.space.map φ.op z) vW' h_snd' c₀' ec').inv).left.hom.app (op W')
        (c₀'.val.section_.hom.app (op W') (𝟙 W'))) =
    (MarkedCurveSections.familyOf X₀).space.left.obj.map φ.op
      ((Limits.pullback.fst d (yoneda.map vW)).app (op W)
        ((MarkedCurveSections.familyHom
            (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
              z vW h_snd c₀ ec).inv).left.hom.app (op W)
          (c₀.val.section_.hom.app (op W) (𝟙 W)))) :=
  let fLoc : (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over S)ᵒᵖ) ⟶ ⟨op (Over.mk (φ ≫ k))⟩ :=
    (Over.homMk φ rfl : Over.mk (φ ≫ k) ⟶ Over.mk k).op.toLoc
  let c₀' := (((universalPrestableCurve.{0} n).over S).map fLoc).toFunctor.obj c₀
  let ec' := restrictedLiftIso iC q h' fLoc ((R'.naturality φ.op).app ⟨⟨z⟩⟩) c₀ ec
  curveLiftPt_nat_of_cmp ((universalPrestableCurve.{0} n).projectionOver S)
    iC iB q bCurve ib iq h' fLoc vW vW' hvW' ⟨⟨𝟙 T'⟩⟩
    ((R'.equiv (op W)).obj ⟨⟨z⟩⟩) h_snd
    ((R'.equiv (op W')).obj ⟨⟨R'.space.map φ.op z⟩⟩) h_snd'
    ((R'.naturality φ.op).app ⟨⟨z⟩⟩) c₀ ec
    (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩) z vW h_snd c₀ ec)
    (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk (φ ≫ k))⟩)
      (R'.space.map φ.op z) vW' h_snd' c₀' ec')
    (curveLiftCmpIso_hom iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩) z vW h_snd c₀ ec)
    (curveLiftCmpIso_hom iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk (φ ≫ k))⟩)
      (R'.space.map φ.op z) vW' h_snd' c₀' ec')
    c₀.val.section_.hom c₀'.val.section_.hom
    (projectionOver_naturality_section fLoc c₀)

/-- The curve space of the universal projection represents the pullback of the extended
universal projection along a test family `h'`, compatibly with the projection to the base
and with evaluating curve sections via any slice lift of a point of `R'`. -/
theorem stableMapCurveSpaceSectionIso {n : ℕ} {S : Scheme.{0}}
    (iC : (universalPrestableCurve.{0} n).over S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over S)))
    (iB : prestableCurveStack n S ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n S)))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
      sliceExtension (prestableCurveStack n S))
    (bCurve : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n S))
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅
      (universalPrestableCurve.{0} n).projectionOver S ≫ iB)
    (hC : IsSliceInclusion.{1, 0, 0, 1} ((universalPrestableCurve.{0} n).over S) iC)
    (hB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n S) iB)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n S))
    (R' : SpaceRep q h') :
    let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
    let tCurve : (schemeStack T').toSchPseudofunctor ⟶ markedCurveStack n := h' ≫ bCurve
    let X₀ : MarkedCurveSections.Family n T' := (tCurve.app ⟨op T'⟩).toFunctor.obj idT'
    let Ccurve : MarkedCurveFamily T' n := MarkedCurveSections.familyOf X₀
    ∃ eR : R'.space ≅ Ccurve.space.left.obj,
      eR.hom ≫ Ccurve.space.hom.hom = R'.toBase ∧
      ∀ (W : Scheme.{0}) (z : R'.space.obj (op W))
        (vW : W ⟶ T'), R'.toBase.app (op W) z = vW →
        ∀ (h_snd : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj idT' =
          ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd)
        (k : W ⟶ S) (c₀ : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk k)⟩)
        (ec : (iC.app ⟨op (Over.mk k)⟩).toFunctor.obj c₀ ≅ ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).fst)
        (pt : (Limits.pullback Ccurve.space.hom.hom (yoneda.map vW)).obj (op W)),
        (Limits.pullback.fst Ccurve.space.hom.hom (yoneda.map vW)).app (op W) pt =
          eR.hom.app (op W) z →
        (Limits.pullback.snd Ccurve.space.hom.hom (yoneda.map vW)).app (op W) pt = 𝟙 W →
        (MarkedCurveSections.familyHom
          (fibreCurveComparison q bCurve h' vW idT' ((R'.equiv (op W)).obj ⟨⟨z⟩⟩) h_snd ≫
            (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec.inv) ≫
            liftCurveComparison ((universalPrestableCurve.{0} n).projectionOver S)
              iC iB q bCurve ib iq (s := ⟨op (Over.mk k)⟩) c₀)).left.hom.app (op W) pt =
          c₀.val.section_.hom.app (op W) (𝟙 W) := by
  intro idT' tCurve X₀ Ccurve
  let d : Ccurve.space.left.obj ⟶ yoneda.obj T' := Ccurve.space.hom.hom
  let q₀ := (universalPrestableCurve.{0} n).projectionOver S
  have h_idT_map : ∀ {W : Scheme.{0}} (vW : W ⟶ T'),
      ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj idT' =
        schemePt vW := by
    intro W vW
    have hidT : idT' = schemePt (𝟙 T') := (schemePt_eq_mk (𝟙 T')).symm
    rw [hidT]
    exact (schemePt_map vW.op (𝟙 T')).trans (congrArg schemePt (Category.comp_id vW))
  have h_snd_of : ∀ {W : Scheme.{0}} (z : R'.space.obj (op W))
      (vW : W ⟶ T') (hvW : R'.toBase.app (op W) z = vW),
      ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj idT' =
        ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd := by
    intro W z vW hvW
    have hsnd := R'.objOf_snd z
    rw [hvW] at hsnd
    exact (h_idT_map vW).trans hsnd.symm
  let toCurveFun : ∀ (W : Scheme.{0}), R'.space.obj (op W) → Ccurve.space.left.obj.obj (op W) :=
    fun W z =>
      let hlift := exists_sliceLift iC hC ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).fst
      (Limits.pullback.fst d (yoneda.map (R'.toBase.app (op W) z))).app (op W)
        ((MarkedCurveSections.familyHom
            (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk hlift.choose)⟩)
              z (R'.toBase.app (op W) z) (h_snd_of z _ rfl) hlift.choose_spec.choose
              hlift.choose_spec.choose_spec.some).inv).left.hom.app (op W)
          (hlift.choose_spec.choose.val.section_.hom.app (op W) (𝟙 W)))
  have htoCurveFun_eq : ∀ {W : Scheme.{0}} (z : R'.space.obj (op W))
      (vW : W ⟶ T') (hvW : R'.toBase.app (op W) z = vW)
      (h_snd : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj idT' =
        ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd)
      (k : W ⟶ S) (c₀ : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk k)⟩)
      (ec : (iC.app ⟨op (Over.mk k)⟩).toFunctor.obj c₀ ≅ ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).fst),
      toCurveFun W z =
        (Limits.pullback.fst d (yoneda.map vW)).app (op W)
          ((MarkedCurveSections.familyHom
              (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
                z vW h_snd c₀ ec).inv).left.hom.app (op W)
            (c₀.val.section_.hom.app (op W) (𝟙 W))) := by
    intro W z vW hvW h_snd k c₀ ec
    subst hvW
    exact curveLiftPt_indep iC iB q bCurve ib iq hC h' R' z _ _ _ _ _ k c₀ ec
  have htoCurveFun_base : ∀ {W : Scheme.{0}} (z : R'.space.obj (op W)),
      d.app (op W) (toCurveFun W z) = R'.toBase.app (op W) z := by
    intro W z
    obtain ⟨k, c₀, ⟨ec⟩⟩ := exists_sliceLift iC hC ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).fst
    rw [htoCurveFun_eq z (R'.toBase.app (op W) z) rfl (h_snd_of z _ rfl) k c₀ ec]
    have h1 : (MarkedCurveSections.familyHom
        (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
          z (R'.toBase.app (op W) z) (h_snd_of z _ rfl) c₀ ec).inv).left.hom ≫
        Limits.pullback.fst d (yoneda.map (R'.toBase.app (op W) z)) ≫ d =
        (MarkedCurveSections.familyOf c₀.obj).space.hom.hom ≫
          yoneda.map (R'.toBase.app (op W) z) := by
      rw [Limits.pullback.condition, ← Category.assoc]
      congr 1
      exact congrArg (·.hom) (Over.w (MarkedCurveSections.familyHom
        (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
          z (R'.toBase.app (op W) z) (h_snd_of z _ rfl) c₀ ec).inv))
    have h2 : c₀.val.section_.hom ≫
        (MarkedCurveSections.familyHom
          (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
            z (R'.toBase.app (op W) z) (h_snd_of z _ rfl) c₀ ec).inv).left.hom ≫
        Limits.pullback.fst d (yoneda.map (R'.toBase.app (op W) z)) ≫ d =
        yoneda.map (R'.toBase.app (op W) z) := by
      rw [h1, ← Category.assoc]
      have hid : c₀.val.section_.hom ≫ (MarkedCurveSections.familyOf c₀.obj).space.hom.hom =
          𝟙 (yoneda.obj W) := congrArg (·.hom) c₀.val.id
      rw [hid]
      exact Category.id_comp _
    have h3 : d.app (op W)
        ((Limits.pullback.fst d (yoneda.map (R'.toBase.app (op W) z))).app (op W)
          ((MarkedCurveSections.familyHom
              (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
                z (R'.toBase.app (op W) z) (h_snd_of z _ rfl) c₀ ec).inv).left.hom.app (op W)
            (c₀.val.section_.hom.app (op W) (𝟙 W)))) =
        𝟙 W ≫ R'.toBase.app (op W) z :=
      congrArg (fun η => η.app (op W) (𝟙 W)) h2
    exact h3.trans (Category.id_comp _)
  have heHom_nat : ∀ {a b : Scheme.{0}ᵒᵖ} (ψ : a ⟶ b),
      R'.space.map ψ ≫ TypeCat.ofHom (toCurveFun b.unop) =
        TypeCat.ofHom (toCurveFun a.unop) ≫ Ccurve.space.left.obj.map ψ := by
    rintro ⟨W⟩ ⟨W'⟩ ⟨φ⟩
    ext z
    let z' := R'.space.map φ.op z
    let vW := R'.toBase.app (op W) z
    let vW' := R'.toBase.app (op W') z'
    have hvW' : φ ≫ vW = vW' := by
      have hn := congrArg (fun f => f z) (R'.toBase.naturality φ.op)
      exact hn.symm
    obtain ⟨k, c₀, ⟨ec⟩⟩ := exists_sliceLift iC hC ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).fst
    let k' : W' ⟶ S := φ ≫ k
    let fLoc : (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over S)ᵒᵖ) ⟶ ⟨op (Over.mk k')⟩ :=
      (Over.homMk φ rfl : Over.mk k' ⟶ Over.mk k).op.toLoc
    let c₀' := (((universalPrestableCurve.{0} n).over S).map fLoc).toFunctor.obj c₀
    let ec' := restrictedLiftIso iC q h' fLoc ((R'.naturality φ.op).app ⟨⟨z⟩⟩) c₀ ec
    change toCurveFun W' z' = Ccurve.space.left.obj.map φ.op (toCurveFun W z)
    rw [htoCurveFun_eq z vW rfl (h_snd_of z vW rfl) k c₀ ec,
      htoCurveFun_eq z' vW' rfl (h_snd_of z' vW' rfl) k' c₀' ec']
    exact curveLiftPt_nat_step iC iB q bCurve ib iq h' R' φ z vW vW' hvW'
      (h_snd_of z vW rfl) (h_snd_of z' vW' rfl) k c₀ ec
  let eHom : R'.space ⟶ Ccurve.space.left.obj :=
    { app := fun b => TypeCat.ofHom (toCurveFun b.unop)
      naturality := fun {a b} ψ => heHom_nat ψ }
  have heHom_base : eHom ≫ d = R'.toBase := by
    ext b z
    exact htoCurveFun_base z
  have hbij : ∀ W : Scheme.{0}, Function.Bijective (toCurveFun W) := by
    intro W
    refine ⟨?_, ?_⟩
    · intro z₁ z₂ hz
      have hv : R'.toBase.app (op W) z₁ = R'.toBase.app (op W) z₂ := by
        rw [← htoCurveFun_base z₁, ← htoCurveFun_base z₂, hz]
      let vW := R'.toBase.app (op W) z₁
      have h_snd₁ := h_snd_of z₁ vW rfl
      have h_snd₂ := h_snd_of z₂ vW hv.symm
      obtain ⟨k₁, c₁, ⟨ec₁⟩⟩ := exists_sliceLift iC hC ((R'.equiv (op W)).obj ⟨⟨z₁⟩⟩).fst
      obtain ⟨k₂, c₂, ⟨ec₂⟩⟩ := exists_sliceLift iC hC ((R'.equiv (op W)).obj ⟨⟨z₂⟩⟩).fst
      have hk : k₁ = k₂ :=
        (sliceLift_base_of_fibre iC iB hB q₀ q iq h' idT' vW _ h_snd₁ k₁ c₁ ec₁).symm.trans
          (sliceLift_base_of_fibre iC iB hB q₀ q iq h' idT' vW _ h_snd₂ k₂ c₂ ec₂)
      subst hk
      rw [htoCurveFun_eq z₁ vW rfl h_snd₁ k₁ c₁ ec₁,
        htoCurveFun_eq z₂ vW hv.symm h_snd₂ k₁ c₂ ec₂] at hz
      exact curveLiftPt_inj iC iB q bCurve ib iq hB h' R' vW h_snd₁ h_snd₂ k₁ c₁ ec₁ c₂ ec₂ hz
    · intro pt_D
      obtain ⟨z₀, hvz, h_snd, k, c₀, ec, hpt_eq⟩ := curveLiftPt_surj iC iB q bCurve ib iq hB h' R' pt_D
      refine ⟨z₀, ?_⟩
      rw [htoCurveFun_eq z₀ (d.app (op W) pt_D) hvz h_snd k c₀ ec]
      exact hpt_eq
  have : ∀ b : Scheme.{0}ᵒᵖ, IsIso (eHom.app b) := fun b =>
    (isIso_iff_bijective (eHom.app b)).2 (hbij b.unop)
  have : IsIso eHom := NatIso.isIso_of_isIso_app eHom
  refine ⟨asIso eHom, heHom_base, ?_⟩
  intro W z vW hvW h_snd k c₀ ec pt hfst hsnd
  let pt' : (Limits.pullback d (yoneda.map vW)).obj (op W) :=
    (MarkedCurveSections.familyHom
      (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
        z vW h_snd c₀ ec).inv).left.hom.app (op W)
      (c₀.val.section_.hom.app (op W) (𝟙 W))
  have hpt_eq : pt = pt' := by
    apply presheaf_pullback_ext
    · exact hfst.trans (htoCurveFun_eq z vW hvW h_snd k c₀ ec)
    · refine hsnd.trans ?_
      have h1 : c₀.val.section_.hom ≫
          (MarkedCurveSections.familyHom
            (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
              z vW h_snd c₀ ec).inv).left.hom ≫
          Limits.pullback.snd d (yoneda.map vW) = 𝟙 (yoneda.obj W) := by
        have hw : (MarkedCurveSections.familyHom
            (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
              z vW h_snd c₀ ec).inv).left.hom ≫
            Limits.pullback.snd d (yoneda.map vW) =
            (MarkedCurveSections.familyOf c₀.obj).space.hom.hom :=
          congrArg (·.hom) (Over.w (MarkedCurveSections.familyHom
            (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
              z vW h_snd c₀ ec).inv))
        rw [hw]
        exact congrArg (·.hom) c₀.val.id
      have h2 : (Limits.pullback.snd d (yoneda.map vW)).app (op W) pt' = 𝟙 W :=
        congrArg (fun η => η.app (op W) (𝟙 W)) h1
      exact h2.symm
  have hhom : (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
        z vW h_snd c₀ ec).hom =
      fibreCurveComparison q bCurve h' vW idT' ((R'.equiv (op W)).obj ⟨⟨z⟩⟩) h_snd ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec.inv) ≫
        liftCurveComparison ((universalPrestableCurve.{0} n).projectionOver S)
          iC iB q bCurve ib iq (s := ⟨op (Over.mk k)⟩) c₀ :=
    curveLiftCmpIso_hom iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩) z vW h_snd c₀ ec
  rw [hpt_eq, ← hhom]
  have hcomp :
      ((MarkedCurveSections.familyHom
          (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
            z vW h_snd c₀ ec).inv).left.hom ≫
        (MarkedCurveSections.familyHom
          (curveLiftCmpIso iC iB q bCurve ib iq h' R' (s := ⟨op (Over.mk k)⟩)
            z vW h_snd c₀ ec).hom).left.hom).app (op W)
        (c₀.val.section_.hom.app (op W) (𝟙 W)) =
      c₀.val.section_.hom.app (op W) (𝟙 W) := by
    rw [← familyHom_comp_left_hom, Iso.inv_hom_id]
    have hid := familyHom_id_left_hom (n := n) (W := W) c₀.obj
    exact congrArg (fun η => η.app (op W) (c₀.val.section_.hom.app (op W) (𝟙 W))) hid
  exact hcomp

end HodgeAtoms.Stack

end
