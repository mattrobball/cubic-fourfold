module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_eval_divisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.pullback_tensor_flat_pullback
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_etale_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_arrow_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_scheme_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_family_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_family_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.curve_and_fibers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
public section
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack


set_option quotPrecheck false
local notation "Mod(" A ")" => SheafOfModules.{1} (ringCatSheaf
  (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor A)))

private theorem forgettingCartier_transport_tests {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (j : StackInGroupoids.Hom Y X)
    {S W : Scheme.{0}} (q : StackInGroupoids.Hom (schemeStack S) X)
    {M N : Mod(X)} (f : M ⟶ N) {P Q : Mod(schemeStack S)} (g : P ⟶ Q)
    (e : Nonempty (Arrow.mk ((dmModulePullback q hX (schemeStack_isDeligneMumford S)).map f)
      ≅ Arrow.mk g)) (b : W ⟶ S)
    (hmono : Mono ((dmModulePullback (schemeStackMap b) (schemeStack_isDeligneMumford S)
      (schemeStack_isDeligneMumford W)).map g))
    (hz : ∀ (T : Scheme.{0}) (z : T ⟶ W),
      (dmModulePullback (schemeStackMap z) (schemeStack_isDeligneMumford W)
        (schemeStack_isDeligneMumford T)).map
        ((dmModulePullback (schemeStackMap b) (schemeStack_isDeligneMumford S)
          (schemeStack_isDeligneMumford W)).map g) = 0 ↔
      (j.app ⟨op T⟩).toFunctor.essImage ((q.app ⟨op T⟩).toFunctor.obj ⟨⟨z ≫ b⟩⟩)) :
    let v := (schemeStackMap b).vcomp q
    Mono ((dmModulePullback v hX (schemeStack_isDeligneMumford W)).map f) ∧
    ∀ (T : Scheme.{0}) (z : T ⟶ W),
      let w := (schemeStackMap z).vcomp v
      (dmModulePullback w hX (schemeStack_isDeligneMumford T)).map f = 0 ↔
        (j.app ⟨op T⟩).toFunctor.essImage ((w.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := by
  intro v
  let hW := schemeStack_isDeligneMumford W
  obtain ⟨e', hm', _⟩ := forgettingCartier_arrow_tests
    (dmModulePullbackComp (schemeStackMap b) q hW (schemeStack_isDeligneMumford S) hX) f _ e
  refine ⟨hm' hmono, ?_⟩
  intro T z w
  have test := (forgettingCartier_arrow_tests
    (dmModulePullbackComp (schemeStackMap z) v (schemeStack_isDeligneMumford T) hW hX) f _ e').2.2
  have hw : (w.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ =
      (q.app ⟨op T⟩).toFunctor.obj ⟨⟨z ≫ b⟩⟩ := by
    unfold w v
    rw [schemeStackMap_def, schemeStackMap_def]
    exact congrArg (fun y : T ⟶ W => (q.app ⟨op T⟩).toFunctor.obj ⟨⟨y ≫ b⟩⟩)
      (Category.id_comp z)
  exact test.trans ((hz T z).trans (iff_of_eq (congrArg
    (fun y => (j.app ⟨op T⟩).toFunctor.essImage y) hw.symm)))

set_option backward.isDefEq.respectTransparency false in
/-- On an étale scheme chart of the stable map stack each point has an étale neighbourhood on which the contraction differential at the surviving mark is monic and vanishes on arbitrary tests precisely along the marked bubble section. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_marked_local"]
theorem forgettingCartier_marked_local
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n)
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (hN : IsSeparatedDMFiniteType (stableMapDMRealization Y (n+1) β)) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let B := Over (Spec (.of ℂ))
    let U := (universalCurveEvaluationsAndForgetting Y n β).1
    let U' := (universalCurveEvaluationsAndForgetting Y (n + 1) β).1
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    let p := chosenStableMapMarkedCotangentPresentation Y n β hM.1
    let r := chosenStableMapMarkedCotangentPresentation Y (n+1) β hN.1
    let A := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    ∀ (ρ : U'.1 ⟶ U.1) (θρ : ρ ≫ U.2 ≅ U'.2 ≫ liftStrongTrans.{1} d.1),
      (∀ (T : B) (x : U'.1.obj ⟨op T⟩),
        let y := (ρ.app ⟨op T⟩).toFunctor.obj x
        let secX : T.left ⟶ x.fst.obj.of.obj.curve.total :=
          yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
        let secY : T.left ⟶ y.fst.obj.of.obj.curve.total :=
          yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
        let θρCurve : y.fst.obj.of.obj.curve.total ⟶
            ((d.1.app ⟨op T⟩).toFunctor.obj x.fst).obj.of.obj.curve.total :=
          ((θρ.hom.as.app ⟨op T⟩).toNatTrans.app x).down.hom.iso.hom.hom.curve.hom
        secY ≫ θρCurve = secX ≫ d.2.2.2 T x.fst) →
      ∀ R : r.U.toSchPseudofunctor ⟶ p.U.toSchPseudofunctor,
      Nonempty ((r.iU ≫ A.whiskerLeft r.eU) ≫ A.whiskerLeft (liftStrongTrans.{1} R) ≅
        ρ ≫ (p.iU ≫ A.whiskerLeft p.eU)) →
      ∀ δ, DmRelativeDifferentialOnSections hM.1 p.hU hN.1 r.hU p.π r.π R δ →
      let f := (dmModulePullback (r.σ i.succ) r.hU hN.1).map δ
      ∀ (s : ForgettingMarkedSection Y n β hStable i),
      let X := (stableMapDMRealization Y (n+1) β).X
      let hX := hN.1
      let j := s.hom.left
      ∀ (U : Scheme.{0}) (q : StackInGroupoids.Hom (schemeStack U) X),
      IsRepresentableWith (HoldsViaSome @Etale) q → ∀ u : U,
      ∃ (V : Scheme.{0}) (b : V ⟶ U), Etale b ∧ u ∈ Set.range b.base ∧
        let v := (schemeStackMap b).vcomp q
        Mono ((dmModulePullback v hX (schemeStack_isDeligneMumford V)).map f) ∧
        ∀ (T : Scheme.{0}) (z : T ⟶ V),
          let w := (schemeStackMap z).vcomp v
          (dmModulePullback w hX (schemeStack_isDeligneMumford T)).map f = 0 ↔
            (j.app ⟨op T⟩).toFunctor.essImage
              ((w.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n+1) β
  intro B U U' d p r A ρ θρ hρ R hR δ hδ f s X hX j S q hq u
  let Mn1 := (degreeStableMapProperty Y (n+1) β).fullsubcategory
  let x : (sliceExtension Mn1).obj ⟨op S⟩ := (q.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩
  obtain ⟨g, η, hx⟩ : ∃ (g : S ⟶ Spec (.of ℂ)) (η : Mn1.obj ⟨op (Over.mk g)⟩),
      Nonempty (x ≅ SliceExtension.mk (F := Mn1) g η) :=
    ⟨_, _, ⟨eqToIso (SliceExtension.mk_eta x).symm⟩⟩
  obtain ⟨hreg, htest⟩ := forgettingCartier_family_ideal Y n β hStable i hM hN S q g η hx s hq
  obtain ⟨D, hD, e⟩ := forgettingCartier_family_derivative Y n β hStable i hM hN
    ρ θρ hρ R hR δ hδ S q g η hx
  let ξ := (d.1.app ⟨op (Over.mk g)⟩).toFunctor.obj η
  let F := η.obj.of.obj
  let G := ξ.obj.of.obj
  let a := d.2.2.2 (Over.mk g) η
  have sf : F.IsStableMap := stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable η.property)
  have sg : G.IsStableMap := stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable ξ.property)
  obtain ⟨hr, hm, hs, hd⟩ := (actualStabilizationStableRange_curve_and_fibers Y n β hStable).2.2.2
    (Over.mk g) η
  have hfib := isForgottenMarkFiberContraction_of_extraMarkFiberDescription F G η.obj.of.property
    ξ.obj.of.property sg a hr _ _ hd
  obtain ⟨W, b, hb, hu, hmono, hz⟩ := forgettingCartier_scheme_local F G η.obj.of.property
    ξ.obj.of.property sf sg a hr hfib hm hs i hreg D hD u
  have H := forgettingCartier_transport_tests (Y := (stableMapDMRealization Y n β).X)
    hN.1 s.hom.left q f _ e b hmono
  have H' := H (fun T z => (hz T z).trans (htest T (z ≫ b)).symm)
  exact ⟨W, b, hb, hu, H'⟩

end HodgeAtoms.Stack
