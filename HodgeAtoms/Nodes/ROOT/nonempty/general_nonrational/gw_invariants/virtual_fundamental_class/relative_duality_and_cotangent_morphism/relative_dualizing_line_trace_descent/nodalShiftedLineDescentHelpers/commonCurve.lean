module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalChartRefinement
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.compose_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.refinementOfBaseMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.baseCell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.chartFactor

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pt[" k "]" => ULift.up (Discrete.mk k)

variable {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
  (U V : NodalSchemeChart f) {T : Scheme.{u}} {b : T ⟶ U.base} {c : T ⟶ V.base}
  (α : Cell(schemeStack T, S; (schemeStackMap b).vcomp U.toBase,
      (schemeStackMap c).vcomp V.toBase))

/-- Two points above a test of the bases agree in X compatibly with the base cell. -/
def nodalChartRelated {R : Scheme.{u}} (q : R ⟶ T) (x : R ⟶ U.curve) (y : R ⟶ V.curve) : Prop :=
  ∃ (hx : x ≫ U.family = q ≫ b) (hy : y ≫ V.family = q ≫ c)
    (i : (U.toCurve.app ⟨op R⟩).toFunctor.obj pt[x] ≅ (V.toCurve.app ⟨op R⟩).toFunctor.obj pt[y]),
    (f.app ⟨op R⟩).toFunctor.map i.hom ≫ ((V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[y]) ≫
        (V.toBase.app ⟨op R⟩).toFunctor.map (eqToHom (congrArg (fun z : R ⟶ V.base => pt[z]) hy)) =
      ((U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[x]) ≫
        (U.toBase.app ⟨op R⟩).toFunctor.map (eqToHom (congrArg (fun z : R ⟶ U.base => pt[z]) hx)) ≫
        ((α.hom.as.app ⟨op R⟩).toNatTrans.app pt[q])

/-- The second point is determined by the first and the specified base test. -/
theorem nodalChartRelated_unique {R : Scheme.{u}} {q : R ⟶ T}
    {x : R ⟶ U.curve} {y z : R ⟶ V.curve}
    (h : nodalChartRelated U V α q x y) (h' : nodalChartRelated U V α q x z) : y = z := by
  obtain ⟨hx, hy, i, hi⟩ := h
  obtain ⟨_, hz, j, hj⟩ := h'
  apply nodalChart_curveMap_eq V y z (hy.trans hz.symm) (i.symm ≪≫ j)
  let a := eqToHom (congrArg (fun w : R ⟶ V.base => pt[w]) hz)
  apply (cancel_mono ((V.toBase.app ⟨op R⟩).toFunctor.map a)).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
  dsimp only [a]
  rw [hj, ← hi, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, ← Functor.map_comp]
  refine congrArg₂ (· ≫ ·) rfl ?_
  apply congrArg (V.toBase.app ⟨op R⟩).toFunctor.map
  exact Discrete.hom_eq

/-- Every test of the defining curve cell gives related points. -/
theorem nodalChartRelated_test (k : T ⟶ U.curve) (l : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k).vcomp U.toCurve,
      (schemeStackMap l).vcomp V.toCurve)) (R : Scheme.{u}) (q : R ⟶ T) :
    nodalChartRelated U V (baseCellOfCurveCell U V k l e) q (q ≫ k) (q ≫ l) := by
  refine ⟨Category.assoc q k U.family, Category.assoc q l V.family,
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op R⟩)).app pt[q], ?_⟩
  simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have h := (baseCellOfCurveCell_app U V k l e R q).symm
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg₂ (· ≫ ·) rfl ?_
    refine congrArg₂ (· ≫ ·) rfl ?_
    apply congrArg (V.toBase.app ⟨op R⟩).toFunctor.map
    exact Discrete.hom_eq
  · refine congrArg₂ (· ≫ ·) rfl ?_
    refine congrArg₂ (· ≫ ·) ?_ rfl
    apply congrArg (U.toBase.app ⟨op R⟩).toFunctor.map
    exact Discrete.hom_eq

/-- Reverse the comparison on a common test. -/
theorem nodalChartRelated_symm {R : Scheme.{u}} {q : R ⟶ T}
    {x : R ⟶ U.curve} {y : R ⟶ V.curve}
    (h : nodalChartRelated U V α q x y) : nodalChartRelated V U α.symm q y x := by
  obtain ⟨hx, hy, i, hi⟩ := h
  refine ⟨hy, hx, i.symm, ?_⟩
  let j := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨op R⟩)).app pt[q]
  apply (cancel_mono j.hom).mp
  simp only [Category.assoc, Iso.symm_hom]
  have hc : (α.inv.as.app ⟨op R⟩).toNatTrans.app pt[q] ≫ j.hom = 𝟙 _ := by
    simpa only [j, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
      using j.inv_hom_id
  erw [hc, Category.comp_id]
  simp only [j, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  erw [← hi, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- A cartesian family above the second base lifts to the first chart with matching points. -/
theorem nodalChartRelated_of_square {C : Scheme.{u}} {p : C ⟶ T} {v : C ⟶ V.curve}
    (s : IsPullback v p V.family c) :
    ∃ u : C ⟶ U.curve, IsPullback u p U.family b ∧
      ∀ (R : Scheme.{u}) (q : R ⟶ C), nodalChartRelated U V α (q ≫ p) (q ≫ u) (q ≫ v) := by
  obtain ⟨Q, ha, hf, hs⟩ := Stack.schemePullbackIsTwoCartesian s
  let t : TwoCartesianSquareAt (schemeStackMap V.family) (schemeStackMap c)
      (schemeStackMap v) (schemeStackMap p) := TwoCartesianSquareAt.mk Q ha hf hs
  obtain ⟨sq, hsq⟩ := HodgeAtoms.Stack.exists_cartesianSquareCell_hcomp V.cartesian t
  obtain ⟨u, su, e, he⟩ := exists_nodalChartLift_of_square U sq b α
  refine ⟨u, su, ?_⟩
  intro R q
  have h := refinement_coheres_pt_of_square U sq b u su.w α e (schemeNodalSquareCell su)
    (by simpa only [Iso.trans_hom, asIso_hom] using congrArg Iso.hom he) R q
  have hv := refinement_coheres_pt_of_square V sq c v s.w (Iso.refl _) (Iso.refl _)
    (cartesianSquareCell t) (by
      simp only [Iso.refl_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id]
      erw [Category.comp_id]
      exact hsq) R q
  simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
    Iso.refl_hom, cartesianSquareCell_eq_comm] at hv h
  have hv' : ((sq.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[q]) =
      ((V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[q ≫ v]) ≫
        (V.toBase.app ⟨op R⟩).toFunctor.map (eqToHom (congrArg (fun z : R ⟶ V.base => pt[z])
          (show (q ≫ v) ≫ V.family = (q ≫ p) ≫ c by rw [Category.assoc, s.w, Category.assoc]))) := by
    change (f.app ⟨op R⟩).toFunctor.map (𝟙 _) ≫ ((sq.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[q]) = _ ≫ _ ≫ 𝟙 _ at hv
    simpa only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] using hv
  rw [hv'] at h
  refine ⟨by rw [Category.assoc, su.w, Category.assoc], by rw [Category.assoc, s.w, Category.assoc],
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op R⟩)).app pt[q], ?_⟩
  simpa only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] using h

/-- The common curve of two chart tests carries a section through both specified points. -/
theorem exists_nodalCommonCurve (k : T ⟶ U.curve) (l : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k).vcomp U.toCurve,
      (schemeStackMap l).vcomp V.toCurve)) :
    ∃ (C : Scheme.{u}) (p : C ⟶ T) (u : C ⟶ U.curve) (v : C ⟶ V.curve) (σ : T ⟶ C),
      IsPullback u p U.family (k ≫ U.family) ∧ IsPullback v p V.family (l ≫ V.family) ∧
      σ ≫ u = k ∧ σ ≫ v = l ∧ σ ≫ p = 𝟙 T ∧
      ∀ (R : Scheme.{u}) (q : R ⟶ C),
        nodalChartRelated U V (baseCellOfCurveCell U V k l e) (q ≫ p) (q ≫ u) (q ≫ v) := by
  let d := l ≫ V.family
  let v := pullback.fst V.family d
  let p := pullback.snd V.family d
  have s : IsPullback v p V.family d := IsPullback.of_hasPullback _ _
  let a := baseCellOfCurveCell U V k l e
  obtain ⟨u, su, h⟩ := nodalChartRelated_of_square U V a s
  let σ : T ⟶ pullback V.family d := pullback.lift l (𝟙 T) (by simp [d])
  have hv : σ ≫ v = l := pullback.lift_fst _ _ _
  have hp : σ ≫ p = 𝟙 T := pullback.lift_snd _ _ _
  refine ⟨_, p, u, v, σ, su, s, ?_, hv, hp, h⟩
  have h₁ := h T σ
  rw [hp, hv] at h₁
  have h₂ := nodalChartRelated_test U V k l e T (𝟙 T)
  rw [Category.id_comp, Category.id_comp] at h₂
  exact nodalChartRelated_unique V U a.symm (nodalChartRelated_symm U V a h₁)
    (nodalChartRelated_symm U V a h₂)

end HodgeAtoms
