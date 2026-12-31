module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_next
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_chart
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.curve_index_chart_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.fibre_negative_twist
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

/-- Scheme models of equivalent curve stacks over the same test have the same prestability. -/
theorem qrrCover_prestable {U V M : StackInGroupoids.{0}} {D C T : Scheme.{0}}
    {f : StackInGroupoids.Hom U M} {π : StackInGroupoids.Hom V M}
    {t : StackInGroupoids.Hom (schemeStack T) M} {p : D ⟶ T} {r : C ⟶ T}
    {a : StackInGroupoids.Hom (schemeStack D) U} {b : StackInGroupoids.Hom (schemeStack C) V}
    (sq : IsTwoCartesian a (schemeStackMap p) f t)
    (sq' : IsTwoCartesian b (schemeStackMap r) π t)
    (e : StackInGroupoids.Hom U V) (he : e.IsFiberwiseEquiv)
    (i : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor)
      (G := M.toSchPseudofunctor)) (e.vcomp π) f)
    (hr : PrestableFamily r) : PrestableFamily p := by
  let idM := 𝟙 M.toSchPseudofunctor
  let w : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor)
      (G := M.toSchPseudofunctor)) (e.vcomp π) (f.vcomp idM) := i ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).symm
  have h : IsTwoCartesian e f π idM := by
    refine isTwoCartesian_of_isFiberwiseEquiv he (StackInGroupoids.Hom.isFiberwiseEquiv_id M)
      w.hom.as ?_
    intro S
    rw [← Pseudofunctor.StrongTrans.isoApp_hom]
    infer_instance
  have hh : IsTwoCartesian (a.vcomp e) (schemeStackMap p) π (t.vcomp idM) :=
    isTwoCartesian_paste_left h sq rfl rfl
  have hq : IsTwoCartesian (a.vcomp e) (schemeStackMap p) π t :=
    isTwoCartesian_of_iso_bottom (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) t) hh
  obtain ⟨Q, ha, hb, hc⟩ := hq
  obtain ⟨R, hd, hf, hg⟩ := sq'
  let A := TwoCartesianSquareAt.mk Q ha hb hc
  let B := TwoCartesianSquareAt.mk R hd hf hg
  exact presents_prestableFamily_of_prestable π t p (a.vcomp e) A.comm
    ((curveChartPresents_iff ..).mpr ⟨A.square, A.apex_eq, A.fst_heq, A.snd_heq, A.comm_heq.symm⟩)
    r b B.comm
    ((curveChartPresents_iff ..).mpr ⟨B.square, B.apex_eq, B.fst_heq, B.snd_heq, B.comm_heq.symm⟩) hr

/-- The projection on a scheme test of the stable forgetful map is prestable. -/
theorem qrrFlowGRRForget_prestable (Y : SmoothProjectiveComplexVariety) (k : ℕ) (d : H₂(Y))
    (hs : d ≠ 0 ∨ 3 ≤ k) {D T : Scheme.{0}} (p : D ⟶ T)
    (t : StackInGroupoids.Hom (schemeStack T) M(Y,k,d).X)
    (a : StackInGroupoids.Hom (schemeStack D) M(Y,k+1,d).X)
    (sq : IsTwoCartesian a (schemeStackMap p)
      (actualStabilizationStableRange Y k d hs).2.val.2.1.left t) : PrestableFamily p := by
  let W := chosenStableMapMarkedCotangentPresentation Y k d (stableMapDMRealization_dm Y k d).1
  obtain ⟨e, he, ⟨i⟩⟩ := exists_equiv_markedCurve Y k d hs W
  obtain ⟨C, r, b, hr, h⟩ := qrrMarkedSchemeModel W T t
  exact qrrCover_prestable sq h e.left he i hr

/-- The ambient curve is prestable when the ambient degree and markings are stable. -/
theorem qrrFlowGRRCover_ambientPrestable {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable δ) (hs : δ ≠ 0 ∨ 3 ≤ n + 1) :
    PrestableFamily c.ambientProj.left :=
  qrrFlowGRRForget_prestable A (n+1) δ hs c.ambientProj.left c.ambientChart.left
    c.ambientMap.left (c.ambientSquare hs)

/-- The curve over the test scheme of the cover is prestable. -/
theorem qrrFlowGRRCover_prestable {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable δ) :
    PrestableFamily c.proj.left := by
  have sq := c.square
  rw [c.stackProj_left] at sq
  exact qrrFlowGRRForget_prestable F (n+1) β stable c.proj.left c.chart.left c.map.left sq

end HodgeAtoms
