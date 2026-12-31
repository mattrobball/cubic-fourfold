module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_field_iso
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import TauCeti.RingTheory.OrderOfVanishing
import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr
import Mathlib.AlgebraicGeometry.FunctionField
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import Mathlib.AlgebraicGeometry.AffineSpace
import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineChart
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormula
import StacksFrontier.AlgebraicGeometry.Topologies.V.PhVFlatteningModification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_generic_point_represents
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.ChartMap
import StacksFrontier.AlgebraicGeometry.Curves.LinearSeriesGenericPoint

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

universe u

/-- For a dense representable open immersion chart `i` of the source of a normalization datum
and a codimension-one point `z` of the chart scheme, the generic-point pullback of rational
functions along `i` is given by a dominant map from the spectrum of the fraction field of the
stalk at `z` to the selected dense affine open of the coarse space of the source, compatible
through the coarse map, exactly as in `chartRationalPullback_genericMap` but without any
surjectivity assumption on `i`; the stalk at `z` is a discrete valuation ring, and the
resulting order of vanishing in that stalk is the scheme order homomorphism at `z` of the
chart-induced rational function. -/
@[blueprint "birational_alg_space.open_order.scheme_order.open_ordhom_compatibility.pullback_order.generic_map_open"]
theorem chartPullback_genericMap_of_denseOpenImmersion {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack X)
    (N : normalizationDatum X W)
    (U : Scheme.{u}) [AlgebraicGeometry.IsIntegral U] [IsLocallyNoetherian U]
    (i : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hi : representableOpenImmersion _ _ i)
    (hi_dense : DenseRange (StackPoints.ofScheme i))
    (z : U) (hcoh : Order.coheight z = 1) :
    let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
    letI : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    letI : Nonempty AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
    letI : Ring.KrullDimLE 1 (U.presheaf.stalk z) :=
      AlgebraicGeometry.krullDimLE_of_coheight_le hcoh.le
    let e := (Classical.choice
      (denseOpenFieldEquiv N.source N.sourceWhole N.source_is_whole U i hi hi_dense)).1
    ∃ (ρU : AS.2.2.1.functionField →+* FractionRing (U.presheaf.stalk z))
      (pWU : StackInGroupoids.Hom (schemeStack U) N.sourceWhole.W.toStack)
      (eU : Spec (.of (FractionRing (U.presheaf.stalk z))) ⟶ AS.2.2.1),
      IsDominant eU ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (pWU.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left) i) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (Spec.map
              (CommRingCat.ofHom (algebraMap (U.presheaf.stalk z)
                (FractionRing (U.presheaf.stalk z)))) ≫
            U.fromSpecStalk z))).vcomp (pWU.vcomp AS.2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map eU ≫ AS.2.2.2.1))) ∧
      (∀ r : Γ(AS.2.2.1, ⊤), ρU (AS.2.2.1.germToFunctionField ⊤ r) =
        (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk z)))).hom (eU.appTop r)) ∧
      (∀ g : AS.2.2.1.functionField,
        Ring.ordFrac (U.presheaf.stalk z) (ρU g) =
          AlgebraicGeometry.Scheme.ordHom z hcoh (e g)) ∧
      IsDiscreteValuationRing (U.presheaf.stalk z) ∧
      IsDomain (U.presheaf.stalk z) := by
  classical
  intro AS e
  set A := U.presheaf.stalk z with hA
  let : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  let : Nonempty AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
  let : Ring.KrullDimLE 1 A := AlgebraicGeometry.krullDimLE_of_coheight_le hcoh.le
  have hEt : IsRepresentableWith (HoldsViaSome @Etale) i := by
    obtain ⟨hY, hX, hrep⟩ := hi
    refine ⟨hY, hX, fun T t => ?_⟩
    obtain ⟨R, V, eR, hopen⟩ := hrep T t
    refine ⟨R, ⟨⟨V, eR.inv, EtaleAtlas.of_isIso eR.inv⟩, ?_⟩⟩
    have : IsOpenImmersion (yoneda.preimage (eR.inv ≫ R.toBase)) := hopen
    infer_instance
  have hNormal : IsNormalScheme U := N.normal_etale_chart U i hEt
  haveI : IsNormalScheme U := hNormal
  have hDomainA : IsDomain A := inferInstance
  have hDVR : IsDiscreteValuationRing A := by
    haveI : Stacks.AlgebraicGeometry.IsNormal U := by
      rw [Stacks.AlgebraicGeometry.isNormal_iff_stalk_normal]
      intro x
      exact ⟨inferInstance, inferInstance⟩
    exact Stacks.AlgebraicGeometry.isDiscreteValuationRing_stalk_of_coheight_eq_one hcoh
  have hFracU : IsFractionRing A U.functionField := inferInstance
  have hordDef : ∀ x : U.functionField,
      AlgebraicGeometry.Scheme.ordHom z hcoh x = Ring.ordFrac A x := fun x => rfl
  have hgen : ∃ (ρU : AS.2.2.1.functionField →+* FractionRing A)
      (pWU : StackInGroupoids.Hom (schemeStack U) N.sourceWhole.W.toStack)
      (eU : Spec (.of (FractionRing A)) ⟶ AS.2.2.1),
      IsDominant eU ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (pWU.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left) i) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (Spec.map
              (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
            U.fromSpecStalk z))).vcomp (pWU.vcomp AS.2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map eU ≫ AS.2.2.2.1))) ∧
      (∀ r : Γ(AS.2.2.1, ⊤), ρU (AS.2.2.1.germToFunctionField ⊤ r) =
        (Scheme.ΓSpecIso (.of (FractionRing A))).hom (eU.appTop r)) := by
    have hAffVS : IsAffine AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).1
    have discSub : ∀ (P : SchemePresheaf.{u}) (S : Scheme.{u})
        (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨op S⟩) (f₁ f₂ : x ⟶ y), f₁ = f₂ := by
      intro P S x y f₁ f₂
      exact Subsingleton.elim f₁ f₂
    -- Step 1: Lift i to pW : h_U ⟶ S' (N.sourceWhole.W.toStack)
    have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : (schemeStack U).toSchPseudofunctor.obj T),
        N.sourceWhole.W.objects.prop T ((i.app T).toFunctor.obj w) := by
      intro T w
      rw [N.source_is_whole]
      trivial
    let pW : StackInGroupoids.Hom (schemeStack U) N.sourceWhole.W.toStack :=
      N.sourceWhole.W.lift i hmem
    have hpW_comp : pW.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left = i :=
      N.sourceWhole.W.lift_comp_inclusion i hmem
    have hLift : Nonempty (Pseudofunctor.StrongTrans.Modification
        (pW.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left) i) := by
      rw [hpW_comp]
      exact ⟨Pseudofunctor.StrongTrans.Modification.id i⟩
    have hp_open : @IsOpenMap U (dmFiniteTypeProperStacks.points N.source.X)
        inferInstance (dmFiniteTypeProperStacks.pointsTopology N.source.X)
        (dmFiniteTypeProperStacks.pointOfScheme N.source.X U i) :=
      etaleChart_isOpenMap i hEt
    have hpW_open : @IsOpenMap U (dmFiniteTypeProperStacks.points N.sourceWhole.W.toStack)
        inferInstance (dmFiniteTypeProperStacks.pointsTopology N.sourceWhole.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack U pW) := by
      let invI : StackInGroupoids.Hom N.source.X N.sourceWhole.W.toStack :=
        N.sourceWhole.W.lift (Pseudofunctor.StrongTrans.id _) (fun T w => by
          rw [N.source_is_whole]; trivial)
      let ιS : StackInGroupoids.Hom N.sourceWhole.W.toStack N.source.X :=
        (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left
      let g : StackPoints N.source.X → StackPoints N.sourceWhole.W.toStack :=
        Quot.map (fun a => ⟨a.S, a.isSpecOfField, (invI.app ⟨op a.S⟩).toFunctor.obj a.x⟩) (by
          rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
          refine ⟨L, hL, i, j, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso (invI.naturality i.op.toLoc)).symm.app a.x ≪≫
            (invI.app ⟨op L⟩).toFunctor.mapIso e ≪≫
            (Cat.Hom.toNatIso (invI.naturality j.op.toLoc)).app b.x)
      let ιp : StackPoints N.sourceWhole.W.toStack → StackPoints N.source.X :=
        Quot.map (fun a => ⟨a.S, a.isSpecOfField, (ιS.app ⟨op a.S⟩).toFunctor.obj a.x⟩) (by
          rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
          refine ⟨L, hL, i, j, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso (ιS.naturality i.op.toLoc)).symm.app a.x ≪≫
            (ιS.app ⟨op L⟩).toFunctor.mapIso e ≪≫
            (Cat.Hom.toNatIso (ιS.naturality j.op.toLoc)).app b.x)
      have hgi : Function.LeftInverse g ιp := by
        intro z
        induction z using Quot.ind with
        | mk a => rfl
      have hig : Function.RightInverse g ιp := by
        intro z
        induction z using Quot.ind with
        | mk a => rfl
      have hg_cont : @Continuous _ _ (StackPoints.instTopologicalSpace N.source.X)
          (StackPoints.instTopologicalSpace N.sourceWhole.W.toStack) g := by
        refine continuous_iSup_dom.2 fun T => continuous_iSup_dom.2 fun t => ?_
        rw [continuous_coinduced_dom]
        have hfun : g ∘ StackPoints.ofScheme t =
            StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp t invI) := by
          funext s
          refine Quot.sound ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            𝟙 _, 𝟙 _, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso (N.sourceWhole.W.toStack.toSchPseudofunctor.mapId
              (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
            (Cat.Hom.toNatIso (invI.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
            (Cat.Hom.toNatIso (N.sourceWhole.W.toStack.toSchPseudofunctor.mapId
              (.mk (op (Spec (T.residueField s)))))).symm.app _
        rw [hfun]
        exact continuous_iSup_rng (i := T)
          (continuous_iSup_rng (i := Pseudofunctor.StrongTrans.vcomp t invI) continuous_coinduced_rng)
      have hιp_cont : @Continuous _ _ (StackPoints.instTopologicalSpace N.sourceWhole.W.toStack)
          (StackPoints.instTopologicalSpace N.source.X) ιp := by
        refine continuous_iSup_dom.2 fun T => continuous_iSup_dom.2 fun t => ?_
        rw [continuous_coinduced_dom]
        have hfun : ιp ∘ StackPoints.ofScheme t =
            StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp t ιS) := by
          funext s
          refine Quot.sound ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            𝟙 _, 𝟙 _, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso (N.source.X.toSchPseudofunctor.mapId
              (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
            (Cat.Hom.toNatIso (ιS.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
            (Cat.Hom.toNatIso (N.source.X.toSchPseudofunctor.mapId
              (.mk (op (Spec (T.residueField s)))))).symm.app _
        rw [hfun]
        exact continuous_iSup_rng (i := T)
          (continuous_iSup_rng (i := Pseudofunctor.StrongTrans.vcomp t ιS) continuous_coinduced_rng)
      let : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
        dmFiniteTypeProperStacks.pointsTopology N.source.X
      let : TopologicalSpace (dmFiniteTypeProperStacks.points N.sourceWhole.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology N.sourceWhole.W.toStack
      have hg_open : IsOpenMap g :=
        (Homeomorph.mk ⟨g, ιp, hig, hgi⟩ hg_cont hιp_cont).isOpenMap
      have hcomp_pt : dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack U pW =
          g ∘ dmFiniteTypeProperStacks.pointOfScheme N.source.X U i := by
        funext y
        rfl
      rw [hcomp_pt]
      exact hg_open.comp hp_open
    -- Step 3: Pullback of any nonempty open immersion j₁ : h_{W₁} ⟶ M along f = homOfStrongTrans (pW ≫ π_S) is dense in U
    let M : AlgSpace.{u} := AS.1.left
    let π_S : StackInGroupoids.Hom N.sourceWhole.W.toStack (ofAlgSpace M) := AS.2.1.left
    let V_S : Scheme.{u} := AS.2.2.1
    let j_S : yoneda.obj V_S ⟶ M.obj := AS.2.2.2.1
    have hj_S : (@IsOpenImmersion).presheaf j_S := AS.2.2.2.2.2.2.2.2.2.1
    have hCoarse := AS.2.2.2.2.2.2.2.1
    let f : yoneda.obj U ⟶ M.obj := homOfStrongTrans (pW.vcomp π_S)
    have hFieldSub : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
      intro S hS
      obtain ⟨K, hK, ⟨e⟩⟩ := hS
      let _ := hK.toField
      let e : S ≅ Spec (CommRingCat.of K) := e
      refine ⟨⟨fun y₁ y₂ => ?_⟩, ⟨e.inv default⟩⟩
      rw [← Scheme.hom_inv_apply e y₁, ← Scheme.hom_inv_apply e y₂,
        Subsingleton.elim (e.hom y₁) (e.hom y₂)]
    have hRelTrans : ∀ {a b c : FieldPoint M.obj},
        (∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (k : L ⟶ b.S),
          M.obj.map i.op a.x = M.obj.map k.op b.x) →
        (∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ b.S) (k : L ⟶ c.S),
          M.obj.map i.op b.x = M.obj.map k.op c.x) →
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (k : L ⟶ c.S),
          M.obj.map i.op a.x = M.obj.map k.op c.x := by
      rintro a b c ⟨L1, hL1, i1, j1, e1⟩ ⟨L2, hL2, i2, j2, e2⟩
      let pt1 : L1 := Classical.choice (hFieldSub hL1).2
      let pt2 : L2 := Classical.choice (hFieldSub hL2).2
      have hpt : j1 pt1 = i2 pt2 := @Subsingleton.elim _ (hFieldSub b.isSpecOfField).1 _ _
      obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j1) (g := i2) pt1 pt2 hpt
      let Q := Limits.pullback j1 i2
      let t1 : Spec (Q.residueField z) ⟶ L1 := Q.fromSpecResidueField z ≫ Limits.pullback.fst j1 i2
      let s1 : Spec (Q.residueField z) ⟶ L2 := Q.fromSpecResidueField z ≫ Limits.pullback.snd j1 i2
      have hcomp : t1 ≫ j1 = s1 ≫ i2 := by
        simp [t1, s1, Category.assoc, Limits.pullback.condition]
      refine ⟨Spec (Q.residueField z), ⟨Q.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        t1 ≫ i1, s1 ≫ j2, ?_⟩
      calc M.obj.map (t1 ≫ i1).op a.x
          = M.obj.map t1.op (M.obj.map i1.op a.x) := by simp [op_comp, Functor.map_comp]
        _ = M.obj.map t1.op (M.obj.map j1.op b.x) := by rw [e1]
        _ = M.obj.map (t1 ≫ j1).op b.x := by simp [op_comp, Functor.map_comp]
        _ = M.obj.map (s1 ≫ i2).op b.x := by rw [hcomp]
        _ = M.obj.map s1.op (M.obj.map i2.op b.x) := by simp [op_comp, Functor.map_comp]
        _ = M.obj.map s1.op (M.obj.map j2.op c.x) := by rw [e2]
        _ = M.obj.map (s1 ≫ j2).op c.x := by simp [op_comp, Functor.map_comp]
    have hMkEq : ∀ {a b : FieldPoint M.obj},
        (Points.mk a : Points M.obj) = Points.mk b →
          ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (k : L ⟶ b.S),
            M.obj.map i.op a.x = M.obj.map k.op b.x := by
      intro a b h
      have hEq : _root_.Equivalence (fun a b : FieldPoint M.obj =>
          ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (k : L ⟶ b.S),
            M.obj.map i.op a.x = M.obj.map k.op b.x) :=
        { refl := fun a => ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, rfl⟩
          symm := fun {a b} ⟨L, hL, i, k, e⟩ => ⟨L, hL, k, i, e.symm⟩
          trans := hRelTrans }
      exact hEq.eqvGen_iff.mp (Points.eqvGen_of_mk_eq h)
    have hSchemeMap : ∀ {A₁ B₁ : Scheme.{u}} (v : A₁ ⟶ B₁) (z : A₁),
        Points.map (yoneda.map v) (schemePoint A₁ z) = schemePoint B₁ (v z) := by
      intro A₁ B₁ v z
      simp only [schemePoint_eq, Points.map_mk]
      refine Points.sound ⟨Spec (A₁.residueField z), ⟨A₁.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, Spec.map (v.residueFieldMap z), ?_⟩
      simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
        Category.id_comp]
      exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField v z).symm
    let π_pts : StackPoints N.sourceWhole.W.toStack → Points M.obj :=
      Quot.lift
        (fun a => Points.mk ⟨a.S, a.isSpecOfField, pt M.obj ((π_S.app ⟨op a.S⟩).toFunctor.obj a.x)⟩)
        (by
          rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
          refine Points.sound ⟨L, hL, i, j, ?_⟩
          have h1 : M.obj.map i.op (pt M.obj ((π_S.app ⟨op a.S⟩).toFunctor.obj a.x)) =
              pt M.obj (((ofAlgSpace M).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
                ((π_S.app ⟨op a.S⟩).toFunctor.obj a.x)) :=
            (pt_map M.obj i _).symm
          have h2 : M.obj.map j.op (pt M.obj ((π_S.app ⟨op b.S⟩).toFunctor.obj b.x)) =
              pt M.obj (((ofAlgSpace M).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
                ((π_S.app ⟨op b.S⟩).toFunctor.obj b.x)) :=
            (pt_map M.obj j _).symm
          rw [h1, h2]
          exact hom_eq M.obj
            ((Cat.Hom.toNatIso (π_S.naturality i.op.toLoc)).inv.app a.x ≫
              (π_S.app ⟨op L⟩).toFunctor.map e.hom ≫
              (Cat.Hom.toNatIso (π_S.naturality j.op.toLoc)).hom.app b.x))
    have hπ_scheme : ∀ {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) N.sourceWhole.W.toStack)
        (y : T), π_pts (StackPoints.ofScheme t y) =
          Points.map (homOfStrongTrans (t.vcomp π_S)) (schemePoint T y) := by
      intro T t y
      let c := T.fromSpecResidueField y
      simp only [schemePoint_eq, Points.map_mk]
      show Points.mk (FieldPoint.mk (Spec (T.residueField y)) _ _) =
        Points.mk (FieldPoint.mk (Spec (T.residueField y)) _ _)
      congr 1
      refine congrArg (FieldPoint.mk (Spec (T.residueField y)) _) ?_
      let idObj : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ :=
        ULift.up (Discrete.mk (𝟙 T))
      let cObj : (schemeStack T).toSchPseudofunctor.obj ⟨op (Spec (T.residueField y))⟩ :=
        ULift.up (Discrete.mk c)
      have hcomp_id : ((schemeStack T).toSchPseudofunctor.map c.op.toLoc).toFunctor.obj idObj ≅
          cObj :=
        ⟨homOfEq (yoneda.obj T) (Category.comp_id c),
         homOfEq (yoneda.obj T) (Category.comp_id c).symm,
         discSub _ _ _ _ _ _, discSub _ _ _ _ _ _⟩
      have hnat := (Cat.Hom.toNatIso (t.naturality c.op.toLoc)).inv.app idObj
      exact hom_eq M.obj ((π_S.app ⟨op (Spec (T.residueField y))⟩).toFunctor.map
        (hnat ≫ (t.app ⟨op (Spec (T.residueField y))⟩).toFunctor.map hcomp_id.hom))
    have hπ_cont : @Continuous _ _ (StackPoints.instTopologicalSpace N.sourceWhole.W.toStack)
        inferInstance π_pts := by
      refine continuous_iSup_dom.2 fun T => continuous_iSup_dom.2 fun t => ?_
      rw [continuous_coinduced_dom]
      have hfun : π_pts ∘ StackPoints.ofScheme t =
          fun y : T => Points.map (homOfStrongTrans (t.vcomp π_S)) (schemePoint T y) :=
        funext (hπ_scheme t)
      rw [hfun]
      exact continuous_iSup_rng (i := T)
        (continuous_iSup_rng (i := homOfStrongTrans (t.vcomp π_S)) continuous_coinduced_rng)
    have hπ_surj : Function.Surjective π_pts := by
      intro z
      induction z using Points.ind with
      | mk a =>
        rcases a with ⟨S, ⟨R, hR, ⟨e⟩⟩, m⟩
        let : Field R := hR.toField
        let K := AlgebraicClosure R
        let i : Spec (.of K) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ e.inv
        let m' : M.obj.obj (op (Spec (.of K))) := M.obj.map i.op m
        obtain ⟨x, hq⟩ := hCoarse.2.exists_obj K m'
        let w : StackPoints N.sourceWhole.W.toStack :=
          Quot.mk _ ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, x⟩
        refine ⟨w, ?_⟩
        have hpm : pt M.obj ((π_S.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) = m' := hq
        show Points.mk _ = Points.mk _
        refine Points.sound ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, 𝟙 _, i, ?_⟩
        simp [m', hpm]
    have hPreEq : ∀ {W₁ : Scheme.{u}} {j₁ : yoneda.obj W₁ ⟶ M.obj}
        (hj₁ : (@IsOpenImmersion).presheaf j₁) {T : Scheme.{u}} (v : yoneda.obj T ⟶ M.obj),
        (fun y : T => Points.map v (schemePoint T y)) ⁻¹' Set.range (Points.map j₁) =
          Set.range (hj₁.rep.snd v) := by
      intro W₁ j₁ hj₁ T v
      ext y
      constructor
      · rintro ⟨q, hq⟩
        revert hq
        refine Points.ind ?_ q
        intro a hq
        let xy : Spec (T.residueField y) ⟶ T := T.fromSpecResidueField y
        obtain ⟨L, hL, i, k, he⟩ := hMkEq (a := ⟨a.S, a.isSpecOfField, j₁.app _ a.x⟩)
          (b := ⟨Spec (T.residueField y), ⟨T.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            v.app _ xy⟩) (by simpa only [schemePoint_eq, Points.map_mk, xy] using hq)
        have hEq : j₁.app (op L) (i ≫ a.x) = v.app (op L) (k ≫ xy) := by
          calc j₁.app (op L) (i ≫ a.x)
              = j₁.app (op L) ((yoneda.obj W₁).map i.op a.x) := by simp
            _ = M.obj.map i.op (j₁.app (op a.S) a.x) := by simpa using (j₁.naturality_apply i.op a.x)
            _ = M.obj.map k.op (v.app _ xy) := he
            _ = v.app (op L) ((yoneda.obj T).map k.op xy) := by
                simpa using (v.naturality_apply k.op xy).symm
            _ = v.app (op L) (k ≫ xy) := by simp
        have hnat : yoneda.map (i ≫ a.x) ≫ j₁ = yoneda.map (k ≫ xy) ≫ v := by
          apply yonedaEquiv.injective
          rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
          exact hEq
        let ℓ : L ⟶ hj₁.rep.pullback v := hj₁.rep.lift' (i ≫ a.x) (k ≫ xy) hnat
        let pL : L := Classical.choice (hFieldSub hL).2
        refine ⟨ℓ pL, ?_⟩
        rw [← Scheme.Hom.comp_apply ℓ (hj₁.rep.snd v), hj₁.rep.lift'_snd (i ≫ a.x) (k ≫ xy) hnat,
          Scheme.Hom.comp_apply]
        exact Scheme.fromSpecResidueField_apply y (k pL)
      · rintro ⟨z, rfl⟩
        refine ⟨Points.map (yoneda.map (hj₁.rep.fst' v)) (schemePoint (hj₁.rep.pullback v) z), ?_⟩
        have hw : yoneda.map (hj₁.rep.fst' v) ≫ j₁ = yoneda.map (hj₁.rep.snd v) ≫ v := by
          simpa [hj₁.rep.map_fst' v] using hj₁.rep.w v
        rw [← pointsMap_comp, hw, pointsMap_comp, hSchemeMap]
    have hDensePullback : ∀ (W₁ : Scheme.{u}) [Nonempty W₁] (j₁ : yoneda.obj W₁ ⟶ M.obj)
        (hj₁ : (@IsOpenImmersion).presheaf j₁),
        Dense (Set.range (hj₁.rep.snd f)) := by
      intro W₁ _ j₁ hj₁
      have hOpen_j₁ : IsOpen (Set.range (Points.map j₁)) := by
        rw [isOpen_iSup_iff]
        intro T
        rw [isOpen_iSup_iff]
        intro v
        rw [isOpen_coinduced, hPreEq hj₁ v]
        have : IsOpenImmersion (hj₁.rep.snd v) := hj₁.property_snd v
        exact IsOpenImmersion.isOpen_range (hj₁.rep.snd v)
      let : TopologicalSpace (dmFiniteTypeProperStacks.points N.sourceWhole.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology N.sourceWhole.W.toStack
      have hS'_irr : IrreducibleSpace (dmFiniteTypeProperStacks.points N.sourceWhole.W.toStack) :=
        N.sourceWhole.irreducible
      rw [dense_iff_inter_open]
      intro O hO_open hO_ne
      have hO_S_open : IsOpen (dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack U pW '' O) :=
        hpW_open O hO_open
      have hO_S_ne : (dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack U pW '' O).Nonempty :=
        hO_ne.image _
      have hU_S_open : IsOpen (π_pts ⁻¹' Set.range (Points.map j₁)) := hOpen_j₁.preimage hπ_cont
      have hU_S_ne : (π_pts ⁻¹' Set.range (Points.map j₁)).Nonempty := by
        obtain ⟨w₁⟩ := ‹Nonempty W₁›
        obtain ⟨z, hz⟩ := hπ_surj (Points.map j₁ (schemePoint W₁ w₁))
        exact ⟨z, by rw [Set.mem_preimage, hz]; exact ⟨schemePoint W₁ w₁, rfl⟩⟩
      obtain ⟨z, -, hzO, hzU⟩ := hS'_irr.isPreirreducible_univ _ _
        hO_S_open hU_S_open (hO_S_ne.imp fun w hw => ⟨Set.mem_univ w, hw⟩)
        (hU_S_ne.imp fun w hw => ⟨Set.mem_univ w, hw⟩)
      rcases hzO with ⟨y, hyO, rfl⟩
      refine ⟨y, hyO, ?_⟩
      rw [← hPreEq hj₁ f]
      change StackPoints.ofScheme pW y ∈ π_pts ⁻¹' Set.range (Points.map j₁) at hzU
      rw [Set.mem_preimage, hπ_scheme pW y] at hzU
      exact hzU
    -- Step 4: the generic point of U lies in every dense open subset of U
    let η : Spec (.of (FractionRing A)) ⟶ U :=
      Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ U.fromSpecStalk z
    have : Nonempty (Spec (.of (FractionRing A))) := inferInstance
    let ξ₀ : Spec (.of (FractionRing A)) := Classical.arbitrary _
    let x : U := η ξ₀
    have hx_mem_dense_open : ∀ D : Set U, IsOpen D → Dense D → x ∈ D := by
      intro D hD_open hD_dense
      haveI : Nonempty U := ⟨z⟩
      have hx_eq : x = genericPoint U := by
        have h1 : x = U.fromSpecStalk z (genericPoint (Spec (.of A))) := by
          change U.fromSpecStalk z
            ((Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))).base ξ₀) = _
          rw [Stacks.AlgebraicGeometry.Spec_map_base_eq_genericPoint
            (algebraMap A (FractionRing A)) (IsFractionRing.injective A (FractionRing A)) ξ₀]
        rw [h1]
        exact Stacks.AlgebraicGeometry.fromSpecStalk_genericPoint z
      rw [hx_eq]
      exact Stacks.AlgebraicGeometry.genericPoint_mem_of_isOpen hD_open hD_dense.nonempty
    -- Step 5: Construct e : Spec (Frac A) ⟶ V_S and prove IsDominant e + modification
    let qU : hj_S.rep.pullback f ⟶ U := hj_S.rep.snd f
    let qV : hj_S.rep.pullback f ⟶ V_S := hj_S.rep.fst' f
    have : IsOpenImmersion qU := hj_S.property_snd f
    have hqU_dense : Dense (Set.range qU) := hDensePullback V_S j_S hj_S
    have hrange_η : Set.range η ⊆ Set.range qU := by
      rintro _ ⟨ξ, rfl⟩
      have hξ : ξ = ξ₀ := Subsingleton.elim ξ ξ₀
      rw [hξ]
      exact hx_mem_dense_open (Set.range qU) (IsOpenImmersion.isOpen_range qU) hqU_dense
    let η' : Spec (.of (FractionRing A)) ⟶ hj_S.rep.pullback f :=
      IsOpenImmersion.lift qU η hrange_η
    let e : Spec (.of (FractionRing A)) ⟶ V_S := η' ≫ qV
    have he_fac : yoneda.map e ≫ j_S = yoneda.map η ≫ f := by
      calc yoneda.map e ≫ j_S
          = yoneda.map η' ≫ yoneda.map qV ≫ j_S := by simp [e, Functor.map_comp, Category.assoc]
        _ = yoneda.map η' ≫ yoneda.map qU ≫ f := by
            rw [hj_S.rep.map_fst' f, hj_S.rep.w f]
        _ = yoneda.map (η' ≫ qU) ≫ f := by simp [Functor.map_comp, Category.assoc]
        _ = yoneda.map η ≫ f := by rw [IsOpenImmersion.lift_fac]
    have : Mono j_S := by
      apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hj_S
      intro _ _ g _
      exact inferInstance
    have hDom : IsDominant e := by
      constructor
      rw [DenseRange, dense_iff_inter_open]
      intro O hO_open hO_ne
      let W₁ : V_S.Opens := ⟨O, hO_open⟩
      have : Nonempty W₁.toScheme := hO_ne.to_subtype
      let j₁ : yoneda.obj W₁.toScheme ⟶ M.obj := yoneda.map W₁.ι ≫ j_S
      have hj₁ : (@IsOpenImmersion).presheaf j₁ :=
        MorphismProperty.comp_mem _ _ _
          (MorphismProperty.relative_map_iff.mpr (inferInstance : IsOpenImmersion W₁.ι)) hj_S
      let qU₁ : hj₁.rep.pullback f ⟶ U := hj₁.rep.snd f
      let qW₁ : hj₁.rep.pullback f ⟶ W₁.toScheme := hj₁.rep.fst' f
      have : IsOpenImmersion qU₁ := hj₁.property_snd f
      have hqU₁_dense : Dense (Set.range qU₁) := hDensePullback W₁.toScheme j₁ hj₁
      have hrange_η₁ : Set.range η ⊆ Set.range qU₁ := by
        rintro _ ⟨ξ, rfl⟩
        rw [Subsingleton.elim ξ ξ₀]
        exact hx_mem_dense_open (Set.range qU₁) (IsOpenImmersion.isOpen_range qU₁) hqU₁_dense
      let η₁ : Spec (.of (FractionRing A)) ⟶ hj₁.rep.pullback f :=
        IsOpenImmersion.lift qU₁ η hrange_η₁
      have he_eq : e = η₁ ≫ qW₁ ≫ W₁.ι := by
        apply yoneda.map_injective
        apply (cancel_mono j_S).mp
        calc yoneda.map e ≫ j_S
            = yoneda.map η ≫ f := he_fac
          _ = yoneda.map (η₁ ≫ qU₁) ≫ f := by rw [IsOpenImmersion.lift_fac]
          _ = yoneda.map η₁ ≫ yoneda.map qU₁ ≫ f := by simp [Functor.map_comp, Category.assoc]
          _ = yoneda.map η₁ ≫ yoneda.map qW₁ ≫ j₁ := by
              rw [hj₁.rep.map_fst' f, hj₁.rep.w f]
          _ = yoneda.map (η₁ ≫ qW₁ ≫ W₁.ι) ≫ j_S := by
              simp [j₁, Functor.map_comp, Category.assoc]
      refine ⟨e ξ₀, ?_, ⟨ξ₀, rfl⟩⟩
      rw [he_eq]
      exact (qW₁ (η₁ ξ₀)).2
    -- Step 6: Modification and ring hom ρ
    have hCoarseMod : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map η)).vcomp (pW.vcomp π_S))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map e ≫ j_S))) := by
      refine ⟨{
        app := fun ⟨op T⟩ =>
          NatTrans.toCatHom₂
            { app := fun w => homOfEq M.obj (T := T) (by
                rcases w with ⟨⟨g⟩⟩
                have h := congr_fun (congrArg (fun m => (m.app (op T) : _ → _)) he_fac) g
                exact h.symm)
              naturality := fun {_ _} _ => discSub _ _ _ _ _ _ }
        naturality := fun {a b} _ => by
          rcases a with ⟨⟨T₁⟩⟩; rcases b with ⟨⟨T₂⟩⟩
          ext w
          exact discSub _ _ _ _ _ _ }⟩
    let φ : Γ(V_S, ⊤) →+* FractionRing A :=
      ((Scheme.ΓSpecIso (.of (FractionRing A))).hom.hom).comp e.appTop.hom
    have hφ_unit : ∀ r : nonZeroDivisors Γ(V_S, ⊤), IsUnit (φ r) := by
      rintro ⟨r, hr⟩
      rw [isUnit_iff_ne_zero]
      intro hzero
      have he_r0 : e.appTop r = 0 := by
        have h1 : (Scheme.ΓSpecIso (.of (FractionRing A))).hom (e.appTop r) =
            (Scheme.ΓSpecIso (.of (FractionRing A))).hom 0 := by
          simpa [φ] using hzero
        have h2 := congrArg (Scheme.ΓSpecIso (.of (FractionRing A))).inv h1
        simpa using h2
      have hpre : e ⁻¹ᵁ V_S.basicOpen r = ⊥ := by
        rw [Scheme.preimage_basicOpen_top, he_r0, Scheme.basicOpen_zero]
      have hbot : V_S.basicOpen r = ⊥ := by
        by_contra hne
        have hne' : (V_S.basicOpen r : Set V_S).Nonempty := by
          rw [← Set.ne_empty_iff_nonempty]
          intro hemp
          apply hne
          ext z
          simp [hemp]
        obtain ⟨y, hyO, ⟨z, rfl⟩⟩ :=
          (dense_iff_inter_open.mp hDom.denseRange) _ (V_S.basicOpen r).isOpen hne'
        have hz : z ∈ (e ⁻¹ᵁ V_S.basicOpen r : Set (Spec (.of (FractionRing A)))) := hyO
        rw [hpre] at hz
        exact hz
      exact nonZeroDivisors.ne_zero hr (eq_zero_of_basicOpen_eq_bot r hbot)
    let : IsFractionRing Γ(V_S, ⊤) V_S.functionField :=
      functionField_isFractionRing_of_isAffineOpen V_S ⊤ (isAffineOpen_top V_S)
    let ρ : V_S.functionField →+* FractionRing A :=
      IsLocalization.lift (M := nonZeroDivisors Γ(V_S, ⊤)) (g := φ) hφ_unit
    refine ⟨ρ, pW, e, hDom, hLift, hCoarseMod, ?_⟩
    intro r
    exact IsLocalization.lift_eq hφ_unit r
  obtain ⟨ρU, pWU, eU, hDomU, hLiftU, hCoarseU, hρU⟩ := hgen
  refine ⟨ρU, pWU, eU, hDomU, hLiftU, hCoarseU, hρU, ?_, hDVR, hDomainA⟩
  -- Identification step: the canonical iso `φ : Frac(A) ≃ κ(U)` intertwines `ρU` and `e`.
  haveI : IsAffine AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).1
  haveI : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  haveI : Nonempty AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
  let φ : FractionRing A ≃ₐ[A] U.functionField := FractionRing.algEquiv A U.functionField
  have hφ : ∀ a : A, φ (algebraMap A (FractionRing A) a) = algebraMap A U.functionField a :=
    fun a => φ.commutes a
  have hordφ : ∀ x : FractionRing A,
      Ring.ordFrac A (φ x) = Ring.ordFrac A x := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
    simp only [map_div₀, hφ, Ring.ordFrac_eq_ord]
  have hSpecMap : ∀ {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S) (x : R),
      (Scheme.ΓSpecIso (.of S)).hom.hom
          ((Spec.map (CommRingCat.ofHom ψ)).appTop ((Scheme.ΓSpecIso (.of R)).inv x)) = ψ x := by
    intro R S _ _ ψ x
    rw [Stacks.Hilbert.Chart.SpecMap_appTop_apply]
    exact CategoryTheory.Iso.hom_inv_id_apply _ _
  have hη : U.fromSpecStalk (genericPoint U) =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ U.fromSpecStalk z) := by
    obtain ⟨_, ⟨V₀, hV, rfl⟩, hzV, -⟩ :=
      U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
    have hgenV : genericPoint U ∈ V₀ :=
      Stacks.AlgebraicGeometry.genericPoint_mem_of_isOpen V₀.isOpen ⟨z, hzV⟩
    haveI : IsAffine (Scheme.Opens.toScheme V₀) := hV
    have hf1 : Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ U.fromSpecStalk z =
        (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
          Scheme.Opens.fromSpecStalkOfMem V₀ z hzV) ≫ (Scheme.Opens.ι V₀) := by
      simp only [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
    have hf2 : U.fromSpecStalk (genericPoint U) =
        Scheme.Opens.fromSpecStalkOfMem V₀ (genericPoint U) hgenV ≫ (Scheme.Opens.ι V₀) :=
      (Scheme.Opens.fromSpecStalkOfMem_ι V₀ (genericPoint U) hgenV).symm
    rw [hf2, hf1]
    simp only [← Category.assoc]
    rw [CategoryTheory.cancel_mono (Scheme.Opens.ι V₀)]
    apply AlgebraicGeometry.ext_of_isAffine
    ext s
    obtain ⟨a, rfl⟩ : ∃ a, (Scheme.Opens.topIso V₀).inv a = s :=
      ⟨(Scheme.Opens.topIso V₀).hom s, CategoryTheory.Iso.hom_inv_id_apply _ _⟩
    haveI : Nonempty V₀ := ⟨⟨z, hzV⟩⟩
    have hφ' : ∀ x : A, φ.toRingHom (algebraMap A (FractionRing A) x) =
        algebraMap A U.functionField x := fun x => φ.commutes x
    have hRHS : ((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))) ≫
          Scheme.Opens.fromSpecStalkOfMem V₀ z hzV).appTop ((Scheme.Opens.topIso V₀).inv a) =
        (Scheme.ΓSpecIso (.of U.functionField)).inv
          (φ.toRingHom (algebraMap A (FractionRing A) (U.presheaf.germ V₀ z hzV a))) := by
      calc ((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
              Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))) ≫
              Scheme.Opens.fromSpecStalkOfMem V₀ z hzV).appTop ((Scheme.Opens.topIso V₀).inv a)
          = (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop
              ((Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))).appTop
                ((Scheme.Opens.fromSpecStalkOfMem V₀ z hzV).appTop
                  ((Scheme.Opens.topIso V₀).inv a))) := rfl
        _ = (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop
              ((Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))).appTop
                ((Scheme.ΓSpecIso (.of A)).inv (U.presheaf.germ V₀ z hzV a))) :=
            congrArg (fun t => (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop
              ((Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))).appTop t))
              (Stacks.AlgebraicGeometry.appTop_fromSpecStalkOfMem_topIso_inv V₀ z hzV a)
        _ = (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop
              ((Scheme.ΓSpecIso (.of (FractionRing A))).inv
                (algebraMap A (FractionRing A) (U.presheaf.germ V₀ z hzV a))) :=
            congrArg (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop
              (Stacks.Hilbert.Chart.SpecMap_appTop_apply _ _)
        _ = (Scheme.ΓSpecIso (.of U.functionField)).inv
              (φ.toRingHom (algebraMap A (FractionRing A) (U.presheaf.germ V₀ z hzV a))) :=
            Stacks.Hilbert.Chart.SpecMap_appTop_apply _ _
    calc (Scheme.Opens.fromSpecStalkOfMem V₀ (genericPoint U) hgenV).appTop ((Scheme.Opens.topIso V₀).inv a)
        = (Scheme.ΓSpecIso (.of U.functionField)).inv
            (U.presheaf.germ V₀ (genericPoint U) hgenV a) :=
          Stacks.AlgebraicGeometry.appTop_fromSpecStalkOfMem_topIso_inv V₀ _ _ a
      _ = (Scheme.ΓSpecIso (.of U.functionField)).inv
            (algebraMap A U.functionField (U.presheaf.germ V₀ z hzV a)) :=
          congrArg _ (AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField
            U hzV a).symm
      _ = (Scheme.ΓSpecIso (.of U.functionField)).inv
            (φ.toRingHom (algebraMap A (FractionRing A) (U.presheaf.germ V₀ z hzV a))) :=
          congrArg _ (hφ' _).symm
      _ = ((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))) ≫
            Scheme.Opens.fromSpecStalkOfMem V₀ z hzV).appTop ((Scheme.Opens.topIso V₀).inv a) := hRHS.symm
  let eκ : Spec U.functionField ⟶ AS.2.2.1 :=
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ eU
  have heκ : ∀ r : Γ(AS.2.2.1, ⊤),
      (Scheme.ΓSpecIso (.of U.functionField)).hom (eκ.appTop r) =
        φ (ρU (AS.2.2.1.germToFunctionField ⊤ r)) := by
    intro r
    have hs : eU.appTop r =
        (Scheme.ΓSpecIso (.of (FractionRing A))).inv
          (ρU (AS.2.2.1.germToFunctionField ⊤ r)) := by
      have h := congrArg (⇑(Scheme.ΓSpecIso (.of (FractionRing A))).inv) (hρU r)
      simpa using h.symm
    calc (Scheme.ΓSpecIso (.of U.functionField)).hom (eκ.appTop r)
        = (Scheme.ΓSpecIso (.of U.functionField)).hom
            ((Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop (eU.appTop r)) := rfl
      _ = φ (ρU (AS.2.2.1.germToFunctionField ⊤ r)) := by
          have h2 := Stacks.Hilbert.Chart.SpecMap_appTop_apply
            (CommRingCat.ofHom φ.toRingHom) (ρU (AS.2.2.1.germToFunctionField ⊤ r))
          rw [hs, h2]
          exact CategoryTheory.Iso.hom_inv_id_apply _ _
  let gκ : Spec U.functionField ⟶ Spec AS.2.2.1.functionField :=
    Spec.map (CommRingCat.ofHom (φ.toRingHom.comp ρU))
  have hgκmap : gκ ≫ AS.2.2.1.fromSpecStalk (genericPoint AS.2.2.1) = eκ := by
    apply AlgebraicGeometry.ext_of_isAffine
    ext r
    apply (CategoryTheory.ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of U.functionField)).hom).injective
    rw [heκ r]
    have hcomp : (gκ ≫ AS.2.2.1.fromSpecStalk (genericPoint AS.2.2.1)).appTop r =
        (Spec.map (CommRingCat.ofHom (φ.toRingHom.comp ρU))).appTop
          ((AS.2.2.1.fromSpecStalk (genericPoint AS.2.2.1)).appTop r) := rfl
    rw [hcomp]
    have hfrom : (AS.2.2.1.fromSpecStalk (genericPoint AS.2.2.1)).appTop r =
        (Scheme.ΓSpecIso AS.2.2.1.functionField).inv
          (AS.2.2.1.germToFunctionField ⊤ r) := by
      simp only [Scheme.fromSpecStalk_appTop, CategoryTheory.ConcreteCategory.comp_apply]
      simp [AlgebraicGeometry.Scheme.germToFunctionField]
    rw [hfrom]
    exact hSpecMap (φ.toRingHom.comp ρU) (AS.2.2.1.germToFunctionField ⊤ r)
  let ηκ : Spec U.functionField ⟶ U := U.fromSpecStalk (genericPoint U)
  let xW : N.sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op (Spec U.functionField))) :=
    (pWU.app (.mk (op (Spec U.functionField)))).toFunctor.obj ⟨⟨ηκ⟩⟩
  obtain ⟨Mlift⟩ := hLiftU
  haveI : CategoryTheory.IsGroupoid
      (N.source.X.toSchPseudofunctor.obj (.mk (op (Spec U.functionField)))) :=
    N.source.X.isGroupoid _
  letI : CategoryTheory.Groupoid
      (N.source.X.toSchPseudofunctor.obj (.mk (op (Spec U.functionField)))) :=
    CategoryTheory.Groupoid.ofIsGroupoid
  haveI : CategoryTheory.IsIso
      ((Mlift.app (.mk (op (Spec U.functionField)))).toNatTrans.app ⟨⟨ηκ⟩⟩) :=
    CategoryTheory.IsGroupoid.all_isIso _
  let MliftIso : (((pWU.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left).app
        (.mk (op (Spec U.functionField)))).toFunctor.obj ⟨⟨ηκ⟩⟩) ≅
      ((i.app (.mk (op (Spec U.functionField)))).toFunctor.obj ⟨⟨ηκ⟩⟩) :=
    asIso ((Mlift.app (.mk (op (Spec U.functionField)))).toNatTrans.app ⟨⟨ηκ⟩⟩)
  have hxW : ∀ t : Spec U.functionField,
      StackPoints.ofObj
        (((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.app
          (.mk (op (Spec U.functionField)))).toFunctor.obj xW) t =
        StackPoints.ofScheme i (genericPoint U) := by
    intro t
    exact (coarseGenericPoint_eq_of_iso _ _ MliftIso t).trans
      (denseOpenChartGenericPointRepresents i t)
  have hgκ : (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1.app
        (op (Spec U.functionField))
        (gκ ≫ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1.fromSpecStalk
          (genericPoint (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1)) =
      pt (selectedCoarseDenseAffineOpen N.source N.sourceWhole).1.left.obj
        (((selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.1.left.app
          (.mk (op (Spec U.functionField)))).toFunctor.obj xW) := by
    obtain ⟨Mcoarse⟩ := hCoarseU
    have EqA1 : pt AS.1.left.obj
          ((((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
              U.fromSpecStalk z))).vcomp (pWU.vcomp AS.2.1.left)).app
            (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj ⟨⟨𝟙 _⟩⟩) =
        pt AS.1.left.obj (((AS.2.1.left.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
          ((pWU.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
            ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
              U.fromSpecStalk z⟩⟩))) := by
      show pt AS.1.left.obj (((AS.2.1.left.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
          ((pWU.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
            ⟨⟨𝟙 _ ≫ (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
              U.fromSpecStalk z)⟩⟩))) = _
      exact congrArg (pt AS.1.left.obj) (congrArg
        (fun f : Spec (.of (FractionRing A)) ⟶ U =>
          ((AS.2.1.left.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
            ((pWU.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj ⟨⟨f⟩⟩)))
        (Category.id_comp _))
    have EqA2 : pt AS.1.left.obj
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map eU ≫ AS.2.2.2.1)).app
            (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj ⟨⟨𝟙 _⟩⟩) =
        AS.2.2.2.1.app (op (Spec (.of (FractionRing A)))) eU :=
      congrArg (fun f : Spec (.of (FractionRing A)) ⟶ AS.2.2.1 =>
        AS.2.2.2.1.app (op (Spec (.of (FractionRing A)))) f) (Category.id_comp eU)
    have EqC : pt AS.1.left.obj
          ((((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
              U.fromSpecStalk z))).vcomp (pWU.vcomp AS.2.1.left)).app
            (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj ⟨⟨𝟙 _⟩⟩) =
        pt AS.1.left.obj
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map eU ≫ AS.2.2.2.1)).app
            (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj ⟨⟨𝟙 _⟩⟩) :=
      hom_eq AS.1.left.obj
        ((Mcoarse.app (.mk (op (Spec (.of (FractionRing A)))))).toNatTrans.app ⟨⟨𝟙 _⟩⟩)
    have eqObj : (⟨⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
          (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
            U.fromSpecStalk z)⟩⟩ :
        (schemeStack U).toSchPseudofunctor.obj (.mk (op (Spec U.functionField)))) = ⟨⟨ηκ⟩⟩ :=
      congrArg (fun f : Spec U.functionField ⟶ U =>
        (⟨⟨f⟩⟩ : (schemeStack U).toSchPseudofunctor.obj
          (.mk (op (Spec U.functionField))))) hη.symm
    have m1 : ((pWU.app (.mk (op (Spec U.functionField)))).toFunctor.obj ⟨⟨ηκ⟩⟩) ⟶
        ((N.sourceWhole.W.toStack.toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom φ.toRingHom)).op.toLoc).toFunctor.obj
          ((pWU.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
            ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
              U.fromSpecStalk z⟩⟩)) :=
      (pWU.app (.mk (op (Spec U.functionField)))).toFunctor.map (eqToHom eqObj.symm) ≫
        (CategoryTheory.Cat.Hom.toNatIso (pWU.naturality
          (Spec.map (CommRingCat.ofHom φ.toRingHom)).op.toLoc)).hom.app
            ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
              U.fromSpecStalk z⟩⟩
    have m2 : (((AS.2.1.left.app (.mk (op (Spec U.functionField)))).toFunctor.obj
          ((N.sourceWhole.W.toStack.toSchPseudofunctor.map
            (Spec.map (CommRingCat.ofHom φ.toRingHom)).op.toLoc).toFunctor.obj
            ((pWU.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
              ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
                U.fromSpecStalk z⟩⟩))) ⟶
        (((ofAlgSpace AS.1.left).toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom φ.toRingHom)).op.toLoc).toFunctor.obj
          (((AS.2.1.left.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
            ((pWU.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
              ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
                U.fromSpecStalk z⟩⟩))))) :=
      (CategoryTheory.Cat.Hom.toNatIso (AS.2.1.left.naturality
        (Spec.map (CommRingCat.ofHom φ.toRingHom)).op.toLoc)).hom.app
          ((pWU.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
            ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
              U.fromSpecStalk z⟩⟩)
    have mA : (((AS.2.1.left.app (.mk (op (Spec U.functionField)))).toFunctor.obj xW)) ⟶
        (((ofAlgSpace AS.1.left).toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom φ.toRingHom)).op.toLoc).toFunctor.obj
          (((AS.2.1.left.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
            ((pWU.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
              ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
                U.fromSpecStalk z⟩⟩)))) :=
      (AS.2.1.left.app (.mk (op (Spec U.functionField)))).toFunctor.map m1 ≫ m2
    have EqA : pt AS.1.left.obj
          (((AS.2.1.left.app (.mk (op (Spec U.functionField)))).toFunctor.obj xW)) =
        pt AS.1.left.obj (((ofAlgSpace AS.1.left).toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom φ.toRingHom)).op.toLoc).toFunctor.obj
            (((AS.2.1.left.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
              ((pWU.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
                ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
                  U.fromSpecStalk z⟩⟩)))) :=
      hom_eq AS.1.left.obj mA
    have EqB : pt AS.1.left.obj (((ofAlgSpace AS.1.left).toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom φ.toRingHom)).op.toLoc).toFunctor.obj
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map eU ≫ AS.2.2.2.1)).app
              (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj ⟨⟨𝟙 _⟩⟩)) =
        AS.2.2.2.1.app (op (Spec U.functionField)) eκ :=
      (congrArg (AS.1.left.obj.map (Spec.map (CommRingCat.ofHom φ.toRingHom)).op) EqA2).trans
        (AS.2.2.2.1.naturality_apply (Spec.map (CommRingCat.ofHom φ.toRingHom)).op eU).symm
    show AS.2.2.2.1.app (op (Spec U.functionField))
        (gκ ≫ AS.2.2.1.fromSpecStalk (genericPoint AS.2.2.1)) =
      pt AS.1.left.obj (((AS.2.1.left.app (.mk (op (Spec U.functionField)))).toFunctor.obj xW))
    rw [hgκmap]
    calc AS.2.2.2.1.app (op (Spec U.functionField)) eκ
        = pt AS.1.left.obj (((ofAlgSpace AS.1.left).toSchPseudofunctor.map
            (Spec.map (CommRingCat.ofHom φ.toRingHom)).op.toLoc).toFunctor.obj
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map eU ≫ AS.2.2.2.1)).app
                (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj ⟨⟨𝟙 _⟩⟩)) := EqB.symm
      _ = pt AS.1.left.obj (((ofAlgSpace AS.1.left).toSchPseudofunctor.map
            (Spec.map (CommRingCat.ofHom φ.toRingHom)).op.toLoc).toFunctor.obj
              ((((HodgeAtoms.Stack.ofPresheafHom
                (yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
                  U.fromSpecStalk z))).vcomp (pWU.vcomp AS.2.1.left)).app
                (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj ⟨⟨𝟙 _⟩⟩)) :=
          congrArg (fun t => AS.1.left.obj.map (Spec.map (CommRingCat.ofHom φ.toRingHom)).op t)
            EqC.symm
      _ = pt AS.1.left.obj (((ofAlgSpace AS.1.left).toSchPseudofunctor.map
            (Spec.map (CommRingCat.ofHom φ.toRingHom)).op.toLoc).toFunctor.obj
              (((AS.2.1.left.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
                ((pWU.app (.mk (op (Spec (.of (FractionRing A)))))).toFunctor.obj
                  ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
                    U.fromSpecStalk z⟩⟩)))) :=
          congrArg (fun t => AS.1.left.obj.map (Spec.map (CommRingCat.ofHom φ.toRingHom)).op t) EqA1
      _ = pt AS.1.left.obj
            (((AS.2.1.left.app (.mk (op (Spec U.functionField)))).toFunctor.obj xW)) := EqA.symm
  -- The coarse-generic identification `a` and the dense-open field iso `e`.
  let ξ : StackPoints N.source.X := StackPoints.ofScheme i (genericPoint U)
  have hξ := denseOpenChartGenericPoint N.source N.sourceWhole N.source_is_whole U i hi hi_dense
  let T₀ := hξ.choose
  let t₀ := hξ.choose_spec.choose
  let hs₀ := hξ.choose_spec.choose_spec
  let hξ_atlas : ∃ (T' : Scheme.{u})
      (t' : StackInGroupoids.Hom (schemeStack T') N.sourceWhole.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t' ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t' ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t'.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left)) :=
    ⟨T₀, t₀, hs₀.1, hs₀.2.1, hs₀.2.2.1⟩
  let a := Classical.choose (ExistsUnique.exists
    (coarseGenericFunctionField N.source N.sourceWhole ξ hξ_atlas))
  have ha_prop := Classical.choose_spec (ExistsUnique.exists
    (coarseGenericFunctionField N.source N.sourceWhole ξ hξ_atlas))
  obtain ⟨hξT, he_eq⟩ := (Classical.choice
    (denseOpenFieldEquiv N.source N.sourceWhole N.source_is_whole U i hi hi_dense)).2
  have he_eq' : e.toRingHom =
      (genericPointEvaluation N.source.X ξ U i hξT).comp a.toRingHom := he_eq
  have hgerm : ∀ r : Γ(AS.2.2.1, ⊤),
      φ (ρU (AS.2.2.1.germToFunctionField ⊤ r)) =
        e (AS.2.2.1.germToFunctionField ⊤ r) := by
    intro r
    have hap := ha_prop (Spec U.functionField) xW inferInstance hxW gκ hgκ
      (AS.2.2.1.germToFunctionField ⊤ r)
    have hpair : (a (AS.2.2.1.germToFunctionField ⊤ r)).1
          ⟨⟨Spec U.functionField,
            (i.app (.mk (op (Spec U.functionField)))).toFunctor.obj ⟨⟨ηκ⟩⟩⟩,
            inferInstance, hξT⟩ =
        (a (AS.2.2.1.germToFunctionField ⊤ r)).1
          ⟨⟨Spec U.functionField,
            (((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.app
              (.mk (op (Spec U.functionField)))).toFunctor.obj xW)⟩, inferInstance, hxW⟩ := by
      have hmem := (a (AS.2.2.1.germToFunctionField ⊤ r)).property
      have hiso : (((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.app
            (.mk (op (Spec U.functionField)))).toFunctor.obj xW) ≅
          ((N.source.X.toSchPseudofunctor.map (𝟙 (Spec U.functionField)).op.toLoc).toFunctor.obj
            ((i.app (.mk (op (Spec U.functionField)))).toFunctor.obj ⟨⟨ηκ⟩⟩)) :=
        MliftIso.trans ((CategoryTheory.Cat.Hom.toNatIso (N.source.X.toSchPseudofunctor.mapId
          (.mk (op (Spec U.functionField))))).symm.app _)
      have h := hmem ⟨⟨Spec U.functionField,
            (i.app (.mk (op (Spec U.functionField)))).toFunctor.obj ⟨⟨ηκ⟩⟩⟩, inferInstance, hξT⟩
          ⟨⟨Spec U.functionField,
            (((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.app
              (.mk (op (Spec U.functionField)))).toFunctor.obj xW)⟩, inferInstance, hxW⟩
          (𝟙 (Spec U.functionField)) ⟨hiso⟩
      simpa using h.symm
    have hev : e (AS.2.2.1.germToFunctionField ⊤ r) =
        (Scheme.ΓSpecIso U.functionField).hom.hom
          ((a (AS.2.2.1.germToFunctionField ⊤ r)).1
            ⟨⟨Spec U.functionField,
              (i.app (.mk (op (Spec U.functionField)))).toFunctor.obj ⟨⟨ηκ⟩⟩⟩,
              inferInstance, hξT⟩) := by
      show e.toRingHom (AS.2.2.1.germToFunctionField ⊤ r) = _
      exact (RingHom.ext_iff.mp he_eq' (AS.2.2.1.germToFunctionField ⊤ r)).trans
        (genericPointEvaluation_apply ξ U i hξT _)
    rw [hev, hpair, hap]
    exact (hSpecMap (φ.toRingHom.comp ρU) (AS.2.2.1.germToFunctionField ⊤ r)).symm
  letI : IsFractionRing Γ(AS.2.2.1, ⊤) AS.2.2.1.functionField :=
    functionField_isFractionRing_of_isAffineOpen AS.2.2.1 ⊤ (isAffineOpen_top AS.2.2.1)
  have hρeHom : φ.toRingHom.comp ρU = e.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := Γ(AS.2.2.1, ⊤))
    intro r
    exact hgerm r
  have hρe : ∀ g : AS.2.2.1.functionField, φ (ρU g) = e g :=
    fun g => RingHom.ext_iff.mp hρeHom g
  intro g
  rw [← hordφ (ρU g), hρe g]
  exact (hordDef (e g)).symm

end HodgeAtoms.Stack
