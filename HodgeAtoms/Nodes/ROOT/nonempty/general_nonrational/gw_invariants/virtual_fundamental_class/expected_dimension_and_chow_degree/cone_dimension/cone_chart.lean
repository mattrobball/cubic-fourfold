module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.finiteness
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.standard_atlas_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.etale_composite_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.point_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.fibre_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.atlas_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.equivalence_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.cone_consequences
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Smooth charts of the cone stack and the dimensions of their fibres -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- A morphism of schemes over `U` lying over the identity of `T` forces the two structure maps to
agree. -/
@[blueprint "HodgeAtoms.Stack.over_hom_eq_of_isHomLift_id"]
theorem over_hom_eq_of_isHomLift_id {U : Scheme.{0}} (A T : Over U) (h : A ⟶ T)
    (g : T.left ⟶ U) (hA : A = Over.mk g)
    (hh : Functor.IsHomLift (Over.forget U) (𝟙 T.left) h) : g = T.hom := by
  subst hA
  have h1 : (𝟙 T.left) = (Over.forget U).map h :=
    IsHomLift.eq_of_isHomLift (Over.forget U) (a := Over.mk g) (b := T) (𝟙 T.left) h
  have h2 : h.left = 𝟙 T.left := h1.symm
  have h3 := Over.w h
  rw [h2] at h3
  exact ((Category.id_comp _).symm.trans h3).symm

/-- On a chart `c` where the cone is the quotient of the normal cone of `c.i`, the normal cone is a
smooth chart of the cone stack.  It reaches every geometric point of the cone lying over `c.U`, its
structure map to the ground is that of the normal cone, and its fibre over a geometric point has
dimension the rank of the cotangent module of the chart. -/
@[blueprint "HodgeAtoms.Stack.exists_smooth_chart_of_cone"]
theorem exists_smooth_chart_of_cone
    {X S C : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S} {Base : Scheme.{0}}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (loc : RelativeConeLocalInclusions model)
    {πC : StackInGroupoids.Hom C X}
    {actC : HodgeAtoms.Cones.PointedContractingA1Action X C πC pX}
    (incl : HodgeAtoms.Cones.EquivariantMorphism actC model.action)
    (c : RelativeConeEmbeddingChart p)
    (hw : EquivariantConeChartRestriction incl c.toSource (model.ground c) (model.baseOver c)
      (loc.j c)) :
    letI := c.isClosedImmersion
    ∃ q : (schemeStack c.i.normalCone).toSchPseudofunctor.StrongTrans C.toSchPseudofunctor,
      IsRepresentableWith (HoldsViaSome @Smooth) q ∧
      (∀ (K : Type) [Field K] [IsAlgClosed K]
        (z : C.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩)
        (u : Spec (CommRingCat.of K) ⟶ c.U),
        Nonempty ((πC.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj z ≅
          (c.toSource.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ c.U)) from ⟨⟨u⟩⟩)) →
        ∃ s : Spec (CommRingCat.of K) ⟶ c.i.normalCone,
          Nonempty ((q.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ c.i.normalCone)) from ⟨⟨s⟩⟩) ≅ z)) ∧
      Nonempty ((pX.app ⟨op c.i.normalCone⟩).toFunctor.obj
          ((πC.app ⟨op c.i.normalCone⟩).toFunctor.obj
            ((q.app ⟨op c.i.normalCone⟩).toFunctor.obj
              (show ULift.{1} (Discrete (c.i.normalCone ⟶ c.i.normalCone)) from ⟨⟨𝟙 _⟩⟩))) ≅
        (show ULift.{1} (Discrete (c.i.normalCone ⟶ Base)) from
          ⟨⟨c.i.normalConeToBase ≫ model.ground c⟩⟩)) ∧
      (∀ (K : Type) [Field K] [IsAlgClosed K]
        (x' : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.StrongTrans
          C.toSchPseudofunctor)
        (s : Spec (CommRingCat.of K) ⟶ c.i.normalCone)
        (_ : (q.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ c.i.normalCone)) from ⟨⟨s⟩⟩) ≅
          (x'.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))) from
              ⟨⟨𝟙 _⟩⟩))
        (R : SpaceRep q x'),
        ∃ (φ' : (q.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
              (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ c.i.normalCone)) from ⟨⟨s⟩⟩) ≅
            (x'.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
              (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))) from
                ⟨⟨𝟙 _⟩⟩))
          (ξ : R.space.obj (op (Spec (CommRingCat.of K)))),
          Nonempty (R.objOf ξ ≅
            ⟨(show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ c.i.normalCone)) from ⟨⟨s⟩⟩),
              (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))) from
                ⟨⟨𝟙 _⟩⟩), φ'⟩) ∧
          HasSpaceDimensionAt R.space (Points.mk ⟨Spec (CommRingCat.of K),
            IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ⟩)
            (FiniteLocallyFreeSheaf.rank (⟨(model.cotangent c).obj,
                isFiniteLocallyFree_cotangent_of_chartCotangentDifferential model c⟩ :
                  FiniteLocallyFreeSheaf c.U)
              ((s ≫ c.i.normalConeToBase).base (IsLocalRing.closedPoint K)))) := by
  classical
  letI := c.isClosedImmersion
  obtain ⟨hA, hB, hQ, eG, iCone, heQbase, -, -, -, -, -, -, -, aC, -, haC, -, cart, top, left, -⟩ :=
    (chartClosedImmersionData_iff model c (loc.chartQ c) (loc.Q c) (loc.eQ c) (loc.inclusion c)).1
      (loc.chartClosedImmersion c)
  obtain ⟨w, hweq, -⟩ := (equivariantConeChartRestriction_iff incl c.toSource (model.ground c)
    (model.baseOver c) (loc.j c)).1 hw
  have hV := isFiniteLocallyFree_cotangent_of_chartCotangentDifferential model c
  have haN := (isConormalQuotientAtlas_atlas_smooth_and_surjective hV (model.atlasModel c))
  let aN := model.atlas c
  let ι := loc.inclusion c
  -- the normal cone as an étale chart of the fibre product of `ι` and the atlas
  let pp := Pseudofunctor.StrongTrans.vcomp cart.hom (TauCeti.Stack.twoFiberProduct.swap.{1, 0} aN ι)
  have hppEq : ∀ b : Scheme.{0}ᵒᵖ, (pp.app ⟨b⟩).toFunctor.IsEquivalence := by
    intro b
    haveI := bicategoryEquivalence_app_isEquivalence cart ⟨b⟩
    change ((cart.hom.app ⟨b⟩).toFunctor ⋙
      ((TauCeti.Stack.twoFiberProduct.swap.{1, 0} aN ι).app ⟨b⟩).toFunctor).IsEquivalence
    infer_instance
  have hp : IsRepresentableWith (HoldsViaSome @Etale) pp :=
    isRepresentableWith_holdsViaSome_of_app_isEquivalence
      (fun T => (schemeStack c.i.normalCone).isGroupoid T)
      (fun T => (twoFibreProductStack (X := (loc.Q c).X) (Y := (model.quotient c).X)
        (Z := schemeStack _) ι aN).isGroupoid T)
      pp hppEq @Etale (fun T => inferInstance)
  let m := Pseudofunctor.StrongTrans.vcomp pp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} ι aN)
  have hfst : IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} ι aN) :=
    twoFibreProductFst_isRepresentableWith ι aN haN.1
  have hm : IsRepresentableWith (HoldsViaSome @Smooth) m :=
    compositionRepresentableEtaleSmooth pp _ hp hfst
  let ES : Bicategory.Equivalence (loc.Q c).X.toSchPseudofunctor
      (twoFibreProductStack πC c.toSource).toSchPseudofunctor :=
    Bicategory.Equivalence.mkOfAdjointifyCounit w.equivalence.counit.symm w.equivalence.unit.symm
  have hfstC : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} πC c.toSource) :=
    twoFibreProductFst_isRepresentableWith πC c.toSource c.etale
  let g := Pseudofunctor.StrongTrans.vcomp w.equivalence.inv
    (TauCeti.Stack.twoFiberProduct.fst.{1, 0} πC c.toSource)
  have hg : IsRepresentableWith (HoldsViaSome @Etale) g :=
    IsRepresentableWith.comp_equivalence ES hfstC
  let q := Pseudofunctor.StrongTrans.vcomp m g
  have hq : IsRepresentableWith (HoldsViaSome @Smooth) q :=
    compositionRepresentable_of_comp
      (fun k l hk hl => by
        have : Smooth k := hk
        have : Etale l := hl
        exact (inferInstance : Smooth (k ≫ l))) m g hm hg
  -- the cells of the witness, on objects
  have hunit : ∀ (b : Scheme.{0}ᵒᵖ)
      (o : (twoFibreProductStack πC c.toSource).toSchPseudofunctor.obj ⟨b⟩),
      Nonempty ((w.equivalence.inv.app ⟨b⟩).toFunctor.obj
        ((w.equivalence.hom.app ⟨b⟩).toFunctor.obj o) ≅ o) := by
    intro b o
    exact ⟨((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.equivalence.unit ⟨b⟩)).app o).symm⟩
  have hcounit : ∀ (b : Scheme.{0}ᵒᵖ) (y : (loc.Q c).X.toSchPseudofunctor.obj ⟨b⟩),
      Nonempty ((w.equivalence.hom.app ⟨b⟩).toFunctor.obj
        ((w.equivalence.inv.app ⟨b⟩).toFunctor.obj y) ≅ y) := by
    intro b y
    exact ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.equivalence.counit ⟨b⟩)).app y⟩
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · -- surjectivity on geometric points
    intro K _ _ z u hz
    obtain ⟨iso⟩ := hz
    let o : (twoFibreProductStack πC c.toSource).toSchPseudofunctor.obj
        ⟨op (Spec (CommRingCat.of K))⟩ :=
      (⟨z, (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ c.U)) from ⟨⟨u⟩⟩), iso⟩ :
        CategoricalPullback (πC.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor
          (c.toSource.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor)
    let y := (w.equivalence.hom.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj o
    obtain ⟨v, ⟨iv⟩⟩ := exists_point_lift_of_smooth_surjective aN haN.1 haN.2 K
      ((ι.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj y)
    let o' : CategoricalPullback (aN.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor
        (ι.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor :=
      ⟨_, y, iv⟩
    haveI := bicategoryEquivalence_app_isEquivalence cart ⟨op (Spec (CommRingCat.of K))⟩
    let s0 := (cart.hom.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.objPreimage o'
    have is0 : (cart.hom.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj s0 ≅ o' :=
      (cart.hom.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.objObjPreimageIso o'
    refine ⟨s0.down.as, ?_⟩
    have im : (m.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj s0 ≅ y :=
      (CategoricalPullback.π₂ _ _).mapIso is0
    obtain ⟨e1⟩ := hunit (op (Spec (CommRingCat.of K))) o
    exact ⟨(g.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.mapIso im ≪≫
      (CategoricalPullback.π₁ _ _).mapIso e1⟩
  · -- the structure map of the chart
    let T : Over c.U := Over.mk c.i.normalConeToBase
    let one : (schemeStack c.i.normalCone).toSchPseudofunctor.obj ⟨op c.i.normalCone⟩ :=
      (show ULift.{1} (Discrete (c.i.normalCone ⟶ c.i.normalCone)) from ⟨⟨𝟙 _⟩⟩)
    obtain ⟨qq, e, -, hlift⟩ := haC T (𝟙 T)
    have hQbase := over_hom_eq_of_isHomLift_id _ T e.hom.base _ (heQbase _) hlift
    let mo := (m.app ⟨op c.i.normalCone⟩).toFunctor.obj one
    have imo : mo ≅ (aC.app ⟨op c.i.normalCone⟩).toFunctor.obj one :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp left ⟨op c.i.normalCone⟩)).app one
    let o := (w.equivalence.inv.app ⟨op c.i.normalCone⟩).toFunctor.obj mo
    obtain ⟨e2⟩ := hcounit (op c.i.normalCone) mo
    have e3 : (w.eqLocal.φ.app ⟨op c.i.normalCone⟩).toFunctor.obj o ≅ mo :=
      eqToIso (by rw [← hweq]) ≪≫ e2
    have e4 : o.snd ≅ ((loc.Q c).toBase.app ⟨op c.i.normalCone⟩).toFunctor.obj
        ((w.eqLocal.φ.app ⟨op c.i.normalCone⟩).toFunctor.obj o) :=
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.eqLocal.overX
        ⟨op c.i.normalCone⟩)).app o).symm
    have e5 := e4 ≪≫ ((loc.Q c).toBase.app ⟨op c.i.normalCone⟩).toFunctor.mapIso (e3 ≪≫ imo)
    have hsnd : o.snd.down.as = c.i.normalConeToBase :=
      (Discrete.eq_of_hom e5.hom).trans hQbase
    have e6 := (pX.app ⟨op c.i.normalCone⟩).toFunctor.mapIso o.iso ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (model.baseOver c)
        ⟨op c.i.normalCone⟩)).app o.snd
    have e7 : ((schemeStackMap (model.ground c)).app ⟨op c.i.normalCone⟩).toFunctor.obj o.snd =
        (show ULift.{1} (Discrete (c.i.normalCone ⟶ Base)) from
          ⟨⟨c.i.normalConeToBase ≫ model.ground c⟩⟩) := by
      change (⟨⟨o.snd.down.as ≫ model.ground c⟩⟩ :
        ULift.{1} (Discrete (c.i.normalCone ⟶ Base))) = _
      rw [hsnd]
    exact ⟨e6 ≪≫ eqToIso e7⟩
  · -- the fibres of the chart
    intro K _ _ x' s φ R
    let κ : Scheme.{0}ᵒᵖ := op (Spec (CommRingCat.of K))
    let one : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.obj ⟨κ⟩ :=
      (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))) from
        ⟨⟨𝟙 _⟩⟩)
    let s0 : (schemeStack c.i.normalCone).toSchPseudofunctor.obj ⟨κ⟩ :=
      (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ c.i.normalCone)) from ⟨⟨s⟩⟩)
    let y := Pseudofunctor.StrongTrans.vcomp (schemeStackMap s) m
    have hy : (y.app ⟨κ⟩).toFunctor.obj one = (m.app ⟨κ⟩).toFunctor.obj s0 :=
      congrArg (m.app ⟨κ⟩).toFunctor.obj (schemeStackMap_app_id s)
    obtain ⟨Q0, -⟩ := hm.2.2 (Spec (CommRingCat.of K)) y
    obtain ⟨R0, -⟩ := haN.1.2.2 (Spec (CommRingCat.of K)) (Pseudofunctor.StrongTrans.vcomp y ι)
    obtain ⟨R1, -⟩ := hq.2.2 (Spec (CommRingCat.of K)) (Pseudofunctor.StrongTrans.vcomp y g)
    let o := (pp.app ⟨κ⟩).toFunctor.obj s0
    let d : CategoricalPullback (m.app ⟨κ⟩).toFunctor (y.app ⟨κ⟩).toFunctor :=
      ⟨s0, one, eqToIso hy.symm⟩
    let j : o.fst ≅ (y.app ⟨κ⟩).toFunctor.obj one := eqToIso hy.symm
    let jj : (ι.app ⟨κ⟩).toFunctor.obj o.fst ≅
        (ι.app ⟨κ⟩).toFunctor.obj ((y.app ⟨κ⟩).toFunctor.obj one) :=
      (ι.app ⟨κ⟩).toFunctor.mapIso j
    let c0 : CategoricalPullback (aN.app ⟨κ⟩).toFunctor
        ((Pseudofunctor.StrongTrans.vcomp y ι).app ⟨κ⟩).toFunctor :=
      ⟨o.snd, one, o.iso.symm ≪≫ jj⟩
    let ξ0 := R0.pointOf c0
    have hx0 : o.snd.down.as = s ≫ iCone.left := by
      have e := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp top ⟨κ⟩)).app s0
      exact Discrete.eq_of_hom e.hom
    have hF3 := hasSpaceDimensionAt_fibre_of_isConormalQuotientAtlas hV (model.atlasModel c)
      (Pseudofunctor.StrongTrans.vcomp y ι) R0 ξ0 o.snd.down.as ⟨o.iso.symm ≪≫ jj⟩
    have hbase : o.snd.down.as ≫
        ((relativeSpecSymmetricAlgebraAddGrp c.U).obj
          (op (⟨(Scheme.Hom.conormal c.i).obj, model.conormalQC c⟩ :
            QuasicoherentSheaf c.U))).X.hom = s ≫ c.i.normalConeToBase := by
      rw [hx0, Category.assoc]
      exact congrArg (s ≫ ·) (Over.w iCone)
    rw [hbase] at hF3
    have h1 := hasSpaceDimensionAt_fibre_of_etale (Y := (loc.Q c).X) (Z := (model.quotient c).X)
      ι aN haN.1 pp hp y Q0 R0 d o rfl j HEq.rfl ξ0 (R0.objOf_pointOf_iso c0) hF3
    have h2 := hasSpaceDimensionAt_comp_etale_representable (A := schemeStack c.i.normalCone)
      (Y := (loc.Q c).X) (Z := C) m g hm hg y Q0 R1 d h1
    let α : ((Pseudofunctor.StrongTrans.vcomp y g).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          ⟨⟨𝟙 _⟩⟩ ≅ (x'.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ :=
      (g.app ⟨κ⟩).toFunctor.mapIso (eqToIso hy) ≪≫ φ
    have ec := strongTrans_iso_of_schemeStack_id (Pseudofunctor.StrongTrans.vcomp y g) x' α
    obtain ⟨ξ, ⟨i1⟩, ⟨i2⟩, hdim⟩ := exists_fibre_point_of_point_iso q ec R1 R _ h2
    obtain ⟨k⟩ := R1.objOf_pointOf_iso (⟨d.fst, d.snd, (g.app ⟨κ⟩).toFunctor.mapIso d.iso⟩ :
      CategoricalPullback (q.app ⟨κ⟩).toFunctor
        ((Pseudofunctor.StrongTrans.vcomp y g).app ⟨κ⟩).toFunctor)
    have j1 : (R.objOf ξ).fst ≅ s0 := i1 ≪≫ (CategoricalPullback.π₁ _ _).mapIso k
    have j2 : (R.objOf ξ).snd ≅ one := i2 ≪≫ (CategoricalPullback.π₂ _ _).mapIso k
    let φ' : (q.app ⟨κ⟩).toFunctor.obj s0 ≅ (x'.app ⟨κ⟩).toFunctor.obj one :=
      (q.app ⟨κ⟩).toFunctor.mapIso j1.symm ≪≫ (R.objOf ξ).iso ≪≫
        (x'.app ⟨κ⟩).toFunctor.mapIso j2
    refine ⟨φ', ξ, ⟨CategoricalPullback.mkIso j1 j2 ?_⟩, hdim⟩
    change (q.app ⟨κ⟩).toFunctor.map j1.hom ≫
        ((q.app ⟨κ⟩).toFunctor.map j1.inv ≫ (R.objOf ξ).iso.hom ≫
          (x'.app ⟨κ⟩).toFunctor.map j2.hom) =
      (R.objOf ξ).iso.hom ≫ (x'.app ⟨κ⟩).toFunctor.map j2.hom
    rw [← Category.assoc, ← Functor.map_comp, j1.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]

end HodgeAtoms.Stack
