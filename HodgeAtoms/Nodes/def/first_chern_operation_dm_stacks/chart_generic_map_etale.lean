module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.FunctionField
import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineChart
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormula
import StacksFrontier.AlgebraicGeometry.Topologies.V.PhVFlatteningModification

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

universe u

/-- For an integral locally Noetherian scheme `U` with a representable étale chart
`i : h_U ⟶ S` of the source of a normalization datum (no surjectivity assumption) and a point
`z` of `U`, the generic-point pullback of rational functions along `i` is given by a dominant
map from the spectrum of the fraction field of the stalk at `z` to the selected dense affine
open of the coarse space of the source, compatible through the coarse map, exactly as in
`chartRationalPullback_genericMap` but without any surjectivity assumption on `i`. -/
@[blueprint "chart_generic_map_etale_chart"]
theorem chartPullback_genericMap_of_etaleChart {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W)
    (U : Scheme.{u}) [AlgebraicGeometry.IsIntegral U] [IsLocallyNoetherian U]
    (i : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hi : IsRepresentableWith (HoldsViaSome @Etale) i) (z : U) :
    let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
    letI : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    letI : Nonempty AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
    let A := U.presheaf.stalk z
    ∃ (ρU : AS.2.2.1.functionField →+* FractionRing A)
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
      ∀ r : Γ(AS.2.2.1, ⊤), ρU (AS.2.2.1.germToFunctionField ⊤ r) =
        (Scheme.ΓSpecIso (.of (FractionRing A))).hom (eU.appTop r) := by
  classical
  intro AS A
  let : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  let : Nonempty AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
  have hNormal : IsNormalScheme U := N.normal_etale_chart U i hi
  haveI : IsNormalScheme U := hNormal
  haveI : IsDomain A := hNormal.isDomain_stalk z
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
      etaleChart_isOpenMap i hi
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
  exact hgen

end HodgeAtoms.Stack
