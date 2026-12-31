module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
public import HodgeAtoms.Nodes.Concepts.etale_chart_cube_cells
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.chart_pullback_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.ambient_iso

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
/-- Lift the given pair to the pullback over the base-changed ambient chart. -/
theorem exists_ambient_chartPair_point (e : g ≫ p ≅ p' ≫ i)
    (W : RelativeConeEmbeddingChart p)
    (RP : SpaceRep i W.toTarget) (π : EtalePresentation RP.space)
    {D : Scheme.{0}} (r : π.U ⟶ W.P) (uP : D ⟶ π.U) (uU : D ⟶ W.U)
    (hpb : IsPullback uP uU r W.i)
    (aP : (schemeStack π.U).toSchPseudofunctor ⟶ twoFiberProduct.{1, 0} W.toTarget i)
    (ef : aP ≫ twoFiberProduct.fst.{1, 0} W.toTarget i ≅ HodgeAtoms.schemeStackMap r)
    (ha : aP = ((ofPresheafHom π.a).vcomp RP.bicategoricalEquivalence.hom).vcomp
      (twoFiberProduct.swap.{1, 0} i W.toTarget)) :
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
    let project := fun (z : (twoFiberProduct.{1, 0} L A).CoGrothendieck) =>
      (⟨z.base, ⟨z.fiber.fst, (U.app ⟨op z.base⟩).toFunctor.obj z.fiber.snd,
        ((twoFiberProduct.fst.{1, 0} p i).app ⟨op z.base⟩).toFunctor.mapIso z.fiber.iso⟩⟩ :
          (twoFiberProduct.{1, 0} g s).CoGrothendieck)
    ∀ (z : (twoFiberProduct.{1, 0} g s).CoGrothendieck) (k : z.base ⟶ W.U),
      z.fiber.snd = schemePt k →
      ∃ (y : (twoFiberProduct.{1, 0} L A).CoGrothendieck) (l : project y ⟶ z),
        Etale l.base ∧ Surjective l.base := by
  intro U R I P s t t₁ O C₂ H ψ L A project z k hk
  let F := twoFiberProduct.fst.{1, 0} g s
  let G := twoFiberProduct.snd.{1, 0} g s
  let E := twoFiberProduct.iso.{1, 0} g s
  let δ : (G ≫ I) ≫ t ≅ (F ≫ p') ≫ i :=
    α_ G I t ≪≫ Bicategory.whiskerLeftIso G O ≪≫ (α_ G s p).symm ≪≫
      Bicategory.whiskerRightIso E.symm p ≪≫ α_ F g p ≪≫ Bicategory.whiskerLeftIso F e ≪≫ (α_ F p' i).symm
  let M := twoFiberProduct.lift.{1, 0} t i (G ≫ I) (F ≫ p') δ
  have hc : ((M.app ⟨op z.base⟩).toFunctor.obj z.fiber).fst = schemePt (k ≫ W.i) := by
    change (I.app ⟨op z.base⟩).toFunctor.obj z.fiber.snd = _
    rw [hk]
    exact schemeStackMap_obj_schemePt W.i (op z.base) k
  obtain ⟨Y, q, w, hq, hs, hw, ⟨b⟩⟩ :=
    exists_cover_lift_chartPullback RP π aP ha hpb ef _ k hc
  let v := (twoFiberProduct.map.{1, 0} g s q.op).obj z.fiber
  have hv : v.snd = (U.app ⟨op Y⟩).toFunctor.obj (schemePt w) := by
    change ((schemeStack W.U).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj z.fiber.snd = _
    rw [hk, schemePt_map]
    exact (schemePt_ext (d := op Y) hw.symm).trans (schemeStackMap_obj_schemePt uU (op Y) w).symm
  let b' : (M.app ⟨op Y⟩).toFunctor.obj v ≅
      (aP.app ⟨op Y⟩).toFunctor.obj ((P.app ⟨op Y⟩).toFunctor.obj (schemePt w)) :=
    (Cat.Hom.toNatIso (M.naturality q.op.toLoc)).app z.fiber ≪≫ b ≪≫
      (aP.app ⟨op Y⟩).toFunctor.mapIso (eqToIso (schemeStackMap_obj_schemePt uP (op Y) w).symm)
  obtain ⟨y, hy⟩ := exists_chartPair_iso e W r uP uU hpb aP ef Y v (schemePt w) hv b'
  exact ⟨⟨Y, y⟩, ⟨q, eqToHom hy⟩, hq, hs⟩

end HodgeAtoms.Stack

