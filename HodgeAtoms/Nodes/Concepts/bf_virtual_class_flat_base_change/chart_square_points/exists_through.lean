module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.point_span
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.pair_atlas
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.pair_projection
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.extension_square
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.ambient_point
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.extension_cover
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.base_lift
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_base_data
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

open Bicategory
open TauCeti.Stack (twoFiberProduct)

set_option backward.isDefEq.respectTransparency false in
/-- A map to a chart point factors locally through a chart square when the base map
has a property preserved by étale precomposition and the comparison with the two-fibre product is étale. -/
theorem exists_chartSquare_point_of_property
    (lift : IsRepresentableWith (HoldsViaSome @Etale)
      (twoFiberProduct.lift.{1, 0} p i g p' e))
    {prop : MorphismProperty Scheme.{0}}
    (baseFlat : IsRepresentableWith (HoldsViaSome prop) i)
    (stable : ∀ {Y Z T : Scheme.{0}} (a : Y ⟶ Z) (b : Z ⟶ T), Etale a → prop b → prop (a ≫ b))
    (W : RelativeConeEmbeddingChart p) (x : X'.toSchPseudofunctor.CoGrothendieck)
    (φ : (Pseudofunctor.CoGrothendieck.map g).obj x ⟶ W.point) :
    ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
      ∃ (W' : RelativeConeEmbeddingChart p') (sq : RelativeChartSquare (g := g) (i := i) e W W' (fun r => prop r))
        (φ' : restrictPoint x f ⟶ W'.point),
        (Pseudofunctor.CoGrothendieck.map g).map φ' ≫ sq.pointMap =
          (Pseudofunctor.CoGrothendieck.map g).map (restrictPointMap x f) ≫ φ := by
  obtain ⟨k, η, β, hφ⟩ := exists_chartPoint_pair W x φ
  let z : (twoFiberProduct.{1, 0} g W.toSource).CoGrothendieck :=
    ⟨x.base, ⟨x.fiber, schemePt k, η⟩⟩
  obtain ⟨RP, π, r, hr, aP, haP, ef, t', ht', ht, -, ha⟩ :=
    exists_flatAmbientChart_atlas W.toTarget W.smooth i baseFlat
  subst t'
  let D := Limits.pullback r W.i
  let uP : D ⟶ π.U := Limits.pullback.fst r W.i
  let uU : D ⟶ W.U := Limits.pullback.snd r W.i
  have hpb : IsPullback uP uU r W.i := IsPullback.of_hasPullback r W.i
  have hcl : AlgebraicGeometry.IsClosedImmersion uP := MorphismProperty.of_isPullback hpb.flip W.isClosedImmersion
  let U : (schemeStack D).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap uU
  let R : (schemeStack π.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor := HodgeAtoms.schemeStackMap r
  let I : (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor := HodgeAtoms.schemeStackMap W.i
  let P : (schemeStack D).toSchPseudofunctor ⟶ (schemeStack π.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap uP
  let s : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
  let t : (schemeStack W.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor := W.toTarget
  let t₁ : (schemeStack π.U).toSchPseudofunctor ⟶ S'.toSchPseudofunctor := aP ≫ twoFiberProduct.snd.{1, 0} t i
  let O : I ≫ t ≅ s ≫ p :=
    Bicategory.whiskerRightIso (eqToIso (HodgeAtoms.schemeStackMap_def W.i)) t ≪≫ W.overTarget
  let C₂ : t₁ ≫ i ≅ R ≫ t :=
    (chartSquareIso t i aP).symm ≪≫ Bicategory.whiskerRightIso ef t
  let H : P ≫ R ≅ U ≫ I :=
    eqToIso (schemeStackMap_comp_eq uP r).symm ≪≫
      eqToIso (congrArg HodgeAtoms.schemeStackMap hpb.w) ≪≫
      eqToIso (schemeStackMap_comp_eq uU W.i)
  let ψ : (U ≫ s) ≫ p ≅ (P ≫ t₁) ≫ i :=
    α_ U s p ≪≫ Bicategory.whiskerLeftIso U O.symm ≪≫ (α_ U I t).symm ≪≫
      Bicategory.whiskerRightIso H.symm t ≪≫ α_ P R t ≪≫ Bicategory.whiskerLeftIso P C₂.symm ≪≫
      (α_ P t₁ i).symm
  let L := twoFiberProduct.lift.{1, 0} p i g p' e
  let A := twoFiberProduct.lift.{1, 0} p i (U ≫ s) (P ≫ t₁) ψ
  have hA : IsRepresentableWith (HoldsViaSome @Etale) A :=
    isRepresentableEtale_flatBaseChangeLift p i W r uP uU hpb aP haP ef
  obtain ⟨y, l, hl, hl'⟩ := exists_ambient_chartPair_point e W RP π r uP uU hpb aP ef ha z k rfl
  obtain ⟨V, h, hh, v, hv, cV, cover⟩ := exists_etale_pair_chart L A lift hA
  let N := twoFiberProduct.lift.{1, 0} L A v (HodgeAtoms.schemeStackMap h) cV
  obtain ⟨Y, q, w, hq, hq', ⟨d⟩⟩ := cover y.fiber
  let n : (⟨Y, (N.app ⟨op Y⟩).toFunctor.obj (schemePt w)⟩ :
      (twoFiberProduct.{1, 0} L A).CoGrothendieck) ⟶ y := ⟨q, d.inv⟩
  obtain ⟨S₀, hS, extend⟩ := exists_etale_extension_over_cover uP h (q ≫ l.base) w
  refine ⟨S₀, Scheme.etaleTopology_le_fppfTopology _ hS, ?_⟩
  intro T f hf
  obtain ⟨b, V₀, Q, a, j, r', c, hb, hc, ha', hj, hr', hp⟩ := extend f hf
  let m : (⟨T, schemePt (c ≫ a)⟩ : (schemeStack V).toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨Y, schemePt w⟩ :=
    ⟨b, eqToHom ((schemePt_ext (d := op T) hc).trans (schemePt_map b.op w).symm)⟩
  obtain ⟨l', hl'⟩ := exists_project_chartPair_arrow p i g p' e U s (P ≫ t₁) ψ
    ((Pseudofunctor.CoGrothendieck.map N).map m ≫ n)
  obtain ⟨W', sq, ⟨r₀⟩⟩ := exists_chartSquare_of_extension e W r uP uU hpb aP ef ht
    h v hv a j r' prop (stable r' r hr' hr) hp c cV
  have he : (l' ≫ l).base = f := by
    change l'.base ≫ l.base = f
    rw [hl']
    exact (Category.assoc b q l.base).trans hb
  refine ⟨W', sq, ?_⟩
  rw [← he, hφ]
  exact exists_pointMap_of_span sq x k η β _ (l' ≫ l) r₀

set_option backward.isDefEq.respectTransparency false in
/-- A map to a chart point factors locally through a chart square when the base map
is flat and the comparison with the two-fibre product is étale. -/
theorem exists_chartSquare_point_of_flat
    (lift : IsRepresentableWith (HoldsViaSome @Etale)
      (twoFiberProduct.lift.{1, 0} p i g p' e))
    (baseFlat : IsRepresentableWith (HoldsViaSome @Flat) i)
    (W : RelativeConeEmbeddingChart p) (x : X'.toSchPseudofunctor.CoGrothendieck)
    (φ : (Pseudofunctor.CoGrothendieck.map g).obj x ⟶ W.point) :
    ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
      ∃ (W' : RelativeConeEmbeddingChart p') (sq : RelativeChartSquare (g := g) (i := i) e W W')
        (φ' : restrictPoint x f ⟶ W'.point),
        (Pseudofunctor.CoGrothendieck.map g).map φ' ≫ sq.pointMap =
          (Pseudofunctor.CoGrothendieck.map g).map (restrictPointMap x f) ≫ φ := by
  refine exists_chartSquare_point_of_property lift baseFlat ?_ W x φ
  intro Y Z T a b ha hb
  infer_instance

end HodgeAtoms.Stack

