module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pull_embedding_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.pair_base.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data.api

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option quotPrecheck false
local notation "sm(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from HodgeAtoms.schemeStackMap f)

local notation "ev" W:arg F:arg => Cat.Hom.toFunctor ((F).app ⟨W⟩)
local notation "cell" W:arg e:arg => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)

/-- Pull a closed embedding chart back along a closed immersion, retaining the ambient
scheme, the terminal point arrow, the Cartesian cell and the outer paste. -/
theorem coneSpecialization_pullEmbeddingOuter {X F S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : F.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {w : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (hw : IsClosedImmersion w) (e : w ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor)
    (W : RelativeConeEmbeddingChart p) :
    ∃ (Z : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack Z) F)
      (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
      (i : Z ⟶ W.U) (_ : AlgebraicGeometry.IsClosedImmersion i)
      (hc : AlgebraicGeometry.IsClosedImmersion (i ≫ W.i))
      (ov : (Stack.ofPresheafHom (yoneda.map (i ≫ W.i))) ≫ W.toTarget ≅ t ≫ q),
      let V : RelativeConeEmbeddingChart q := ⟨Z,t,ht,W.P,W.toTarget,W.smooth,i ≫ W.i,hc,ov⟩
      ∃ sq : EmbeddingChartMorphism (g := w) (i := 𝟙 S.toSchPseudofunctor) e W V,
        sq.h = i ∧ sq.r = 𝟙 W.P ∧ IsTwoCartesian t (schemeStackMap i) w W.toSource ∧
        Nonempty (Limits.IsTerminal (CostructuredArrow.mk sq.pointMap)) ∧
        IsTwoCartesianWithCell w W.toSource V.toSource (schemeStackMap sq.h) sq.c₁ ∧
        ∀ (ej : sm(sq.h) ≫ sm(W.i) ≅ sm(V.i) ≫ 𝟙 (schemeStack W.P).toSchPseudofunctor)
          (T : Scheme.{0}ᵒᵖ) (z : (schemeStack V.U).toSchPseudofunctor.obj ⟨T⟩),
          (cell T e).hom.app ((ev T V.toSource).obj z) ≫ (cell T V.overTarget.symm).hom.app z =
            (ev T p).map ((cell T sq.c₁).hom.app z) ≫
            (cell T W.overTarget.symm).hom.app ((ev T sm(sq.h)).obj z) ≫
            (ev T W.toTarget).map ((cell T ej).hom.app z) := by
  obtain ⟨R,hR⟩ := hw.2.2 W.U W.toSource
  have hR' : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase := hR
  obtain ⟨Z,i,d,hi,hd⟩ := exists_scheme_of_presheaf_closedImmersion hR'
  have cart := spaceRep_isTwoCartesian w W.toSource R d
  have hh : yoneda.preimage (d.hom ≫ R.toBase) = i := by
    rw [hd]
    exact Functor.preimage_map i
  rw [hh] at cart
  let t : (schemeStack Z).toSchPseudofunctor ⟶ F.toSchPseudofunctor :=
    ofPresheafHom d.hom ≫ R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst w W.toSource
  change IsTwoCartesian t (schemeStackMap i) w W.toSource at cart
  have ht := isRepresentableWith_fst_of_isTwoCartesian cart W.etale
  have := W.isClosedImmersion
  have hc : AlgebraicGeometry.IsClosedImmersion (i ≫ W.i) := inferInstance
  obtain ⟨c,cb,ct⟩ := cart.exists_terminal_arrow
  obtain ⟨a,ha⟩ := cart.exists_lift_isEquivalence
  let f : (schemeStack W.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor := W.toTarget
  let u : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
  let r := 𝟙 W.P
  let b : f ≫ 𝟙 _ ≅ sm(r) ≫ f :=
    ρ_ f ≪≫ (λ_ f).symm ≪≫ whiskerRightIso (eqToIso (schemeStackMap_id_eq W.P).symm) f
  have comm : (i ≫ W.i) ≫ r = i ≫ W.i := Category.comp_id _
  let gap : sm(i ≫ W.i) ≫ sm(r) ≅ sm(i) ≫ sm(W.i) := eqToIso (schemeStackMap_comp_eq (i ≫ W.i) r).symm ≪≫
    eqToIso (congrArg schemeStackMap comm) ≪≫ eqToIso (schemeStackMap_comp_eq i W.i)
  let j := sm(i ≫ W.i)
  let rhs : (j ≫ f) ≫ 𝟙 _ ≅ (t ≫ w) ≫ p := α_ j f (𝟙 _) ≪≫ whiskerLeftIso j b ≪≫
    (α_ j sm(r) f).symm ≪≫ whiskerRightIso gap f ≪≫
    α_ sm(i) sm(W.i) f ≪≫ whiskerLeftIso sm(i)
      (whiskerRightIso (eqToIso (schemeStackMap_def W.i)) f ≪≫ W.overTarget) ≪≫
    (α_ sm(i) u p).symm ≪≫ whiskerRightIso a.symm p
  have solve {A B : SchPseudofunctor.{0}} {x y z l : A ⟶ B}
      (δ : x ≅ y) (v : z ≫ 𝟙 B ≅ l) (s : x ≫ 𝟙 B ≅ l) :
      ∃ o : y ≅ z, whiskerRightIso (δ ≪≫ o) (𝟙 B) ≪≫ v = s := by
    refine ⟨δ.symm ≪≫ (ρ_ x).symm ≪≫ s ≪≫ v.symm ≪≫ ρ_ z, ?_⟩
    apply Iso.ext
    simp only [Iso.trans_hom, whiskerRightIso_hom]
    rw [← cancel_mono v.inv, Category.assoc, v.hom_inv_id, Category.comp_id,
      ← cancel_mono (ρ_ z).hom, rightUnitor_naturality]
    simp
  obtain ⟨ov,hov⟩ := solve (whiskerRightIso (eqToIso (schemeStackMap_def (i ≫ W.i))) f)
    (α_ t q (𝟙 _) ≪≫ whiskerLeftIso t e.symm ≪≫ (α_ t w p).symm) rhs
  let V : RelativeConeEmbeddingChart q := ⟨Z,t,ht,W.P,f,W.smooth,i ≫ W.i,hc,ov⟩
  have paste : chartPastingIsoA (g := w) (i := 𝟙 S.toSchPseudofunctor) e W V =
      chartPastingIsoComm (g := w) (i := 𝟙 S.toSchPseudofunctor) W V i r comm a b := by
    rw [chartPastingIsoA_def, chartPastingIsoComm_def]
    exact hov
  let sq : EmbeddingChartMorphism (g := w) (i := 𝟙 S.toSchPseudofunctor) e W V :=
    ⟨i,r,comm,a,b,paste⟩
  refine ⟨Z,t,ht,i,hi,hc,ov,sq,rfl,rfl,cart,?_,?_,?_⟩
  case refine_3 =>
    intro ej T z
    refine coneSpecialization_pullEmbeddingPaste (P := W.P)
      (j := sm(i)) (y := sm(W.i)) (v := j) (k := f) (r := sm(r))
      e a W.overTarget ov (eqToIso (schemeStackMap_id_eq W.P).symm) gap ?_ ej T z
    exact hov
  case refine_2 =>
    let D : TwoCartesianSquare w W.toSource :=
      { isGroupoidValued_source := F.isGroupoid
        isGroupoidValued_target := X.isGroupoid
        isGroupoidValued_base := (schemeStack W.U).isGroupoid
        apex := (schemeStack Z).toSchPseudofunctor
        fst := t
        snd := schemeStackMap i
        comm := a
        isEquivalence := fun b => by
          have hi : Pseudofunctor.StrongTrans.isoApp a ⟨b⟩ =
              Iso.mk (a.hom.as.app ⟨b⟩) (a.inv.as.app ⟨b⟩)
                (congrArg (fun m => m.as.app ⟨b⟩) a.hom_inv_id)
                (congrArg (fun m => m.as.app ⟨b⟩) a.inv_hom_id) := by
            apply Iso.ext
            exact Pseudofunctor.StrongTrans.isoApp_hom _ _
          rw [hi]
          exact ha b }
    exact IsTwoCartesianWithCell.of_square D rfl HEq.rfl HEq.rfl HEq.rfl
  have hb : sq.pointMap.base = i := sq.pointMap_base
  have : Mono (show Z ⟶ W.U from sq.pointMap.base) := by rw [hb]; infer_instance
  exact @terminal_arrow_of_base_eq F X w _ V.point W.point c ct sq.pointMap (Iso.refl Z)
    (cb.trans (hb.symm.trans (Category.id_comp _).symm)) this

end HodgeAtoms.Stack
