module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion

/-!
# The generic point of an étale chart on the coarse space

Step of `chartRationalPullback_existsUnique`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For an étale surjective chart `p : h_U ⟶ S` of the source `S` of a normalization datum and
`u ∈ U`, with `A = O_{U,u}`: `U` is normal by the normality field of the datum applied to `p`, so
`A` is a domain and `Frac(A)` is its fraction field. The generic-point map
`Spec Frac(A) ⟶ Spec A ⟶ U` is `eta`. Then `p` lifts to `pW : h_U ⟶ S'` into the whole integral
substack (composite with the inclusion `S' ⟶ S` modifying to `p`), and the point
`eta ⟶ U ⟶ S' ⟶ M` of the coarse space factors through a dominant morphism `e` to the selected
dense affine open `V_S` (its image contains the generic point of `V_S`). The ring map
`ρ : κ(S) → Frac(A)` is pullback along `e` on global functions of `V_S`, extended to the function
field. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_rational_pullback_generic_map"]
theorem chartRationalPullback_genericMap {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W) (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (_hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (_hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) (u : U) :
    let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
    letI : IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    letI : Nonempty AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
    let A := U.presheaf.stalk u
    ∃ (ρ : AS.2.2.1.functionField →+* FractionRing A)
      (pW : StackInGroupoids.Hom (schemeStack U) N.sourceWhole.W.toStack)
      (e : Spec (.of (FractionRing A)) ⟶ AS.2.2.1),
      IsDominant e ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (pW.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left) p) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
            U.fromSpecStalk u))).vcomp (pW.vcomp AS.2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map e ≫ AS.2.2.2.1))) ∧
      ∀ r : Γ(AS.2.2.1, ⊤), ρ (AS.2.2.1.germToFunctionField ⊤ r) =
        (Scheme.ΓSpecIso (.of (FractionRing A))).hom (e.appTop r) := by
  classical
  intro AS A
  let : IsIntegral AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  let : Nonempty AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
  have hAffVS : IsAffine AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).1
  have hNormal : IsNormalScheme U := N.normal U p _hEt _hSurj
  have : IsDomain A := hNormal.isDomain_stalk u
  have hLFT : LocallyOfFiniteType (N.source.str ((p.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) :=
    chart_locallyOfFiniteType N.source N.sourceWhole.isFiniteType U p _hEt
  have : IsLocallyNoetherian U :=
    LocallyOfFiniteType.isLocallyNoetherian
      (N.source.str ((p.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))
  have discSub : ∀ (P : SchemePresheaf.{u}) (S : Scheme.{u})
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨op S⟩) (f₁ f₂ : x ⟶ y), f₁ = f₂ := by
    intro P S x y f₁ f₂
    cases f₁; cases f₂; congr
  -- Step 1: Lift p to pW : h_U ⟶ S' (N.sourceWhole.W.toStack)
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : (schemeStack U).toSchPseudofunctor.obj T),
      N.sourceWhole.W.objects.prop T ((p.app T).toFunctor.obj w) := by
    intro T w
    rw [N.source_is_whole]
    trivial
  let pW : StackInGroupoids.Hom (schemeStack U) N.sourceWhole.W.toStack :=
    N.sourceWhole.W.lift p hmem
  have hpW_comp : pW.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left = p :=
    N.sourceWhole.W.lift_comp_inclusion p hmem
  have hLift : Nonempty (Pseudofunctor.StrongTrans.Modification
      (pW.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left) p) := by
    rw [hpW_comp]
    exact ⟨Pseudofunctor.StrongTrans.Modification.id p⟩
  -- Step 2: Point map from U to |S'| is open
  have hpSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    refine ⟨_hEt.1, _hEt.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := _hEt.2.2 T t
    exact ⟨R, π, inferInstance⟩
  let A_S : SmoothAtlas N.source.X.toSchPseudofunctor :=
    { U := U
      map := p
      isSmooth := hpSmooth
      isSurjective := _hSurj }
  have hp_open : @IsOpenMap U (dmFiniteTypeProperStacks.points N.source.X)
      inferInstance (dmFiniteTypeProperStacks.pointsTopology N.source.X)
      (dmFiniteTypeProperStacks.pointOfScheme N.source.X U p) :=
    smoothAtlas_pointOfScheme_isOpenMap N.source.X A_S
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
        g ∘ dmFiniteTypeProperStacks.pointOfScheme N.source.X U p := by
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
    have hEq : Equivalence (fun a b : FieldPoint M.obj =>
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
  -- Step 4: Every dense open subset of U contains x = η ξ₀
  let η : Spec (.of (FractionRing A)) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ U.fromSpecStalk u
  have : Nonempty (Spec (.of (FractionRing A))) := inferInstance
  let ξ₀ : Spec (.of (FractionRing A)) := Classical.arbitrary _
  let x : U := η ξ₀
  have hx_mem_dense_open : ∀ D : Set U, IsOpen D → Dense D → x ∈ D := by
    intro D hD_open hD_dense
    -- Show Spec.map (algebraMap A (FractionRing A)) ξ₀ = ⊥
    have hξ_bot : Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ξ₀ =
        (⊥ : PrimeSpectrum A) := by
      apply PrimeSpectrum.ext
      ext r
      change (algebraMap A (FractionRing A)) r ∈ ξ₀.asIdeal ↔ r ∈ (⊥ : Ideal A)
      rw [Ideal.mem_bot, Subsingleton.elim ξ₀ (⊥ : PrimeSpectrum (FractionRing A))]
      change (algebraMap A (FractionRing A)) r ∈ (⊥ : Ideal (FractionRing A)) ↔ r = 0
      rw [Ideal.mem_bot]
      exact map_eq_zero_iff (algebraMap A (FractionRing A))
        (IsFractionRing.injective A (FractionRing A))
    have hx_eq : x = U.fromSpecStalk u (⊥ : PrimeSpectrum A) := by
      change U.fromSpecStalk u (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ξ₀) = _
      rw [hξ_bot]
    have hxu : x ⤳ u := by
      rw [hx_eq]
      have hbot_le : (⊥ : PrimeSpectrum A) ⤳ IsLocalRing.closedPoint A := by
        rw [← PrimeSpectrum.le_iff_specializes]
        exact bot_le
      exact (hbot_le.map (U.fromSpecStalk u).continuous).trans
        (specializes_of_eq (Scheme.fromSpecStalk_closedPoint (X := U) (x := u)))
    -- Pick an affine open V ∋ u; Γ(U, V) is Noetherian
    obtain ⟨_, ⟨V₀, hV, rfl⟩, huV, -⟩ :=
      U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ u) isOpen_univ
    let V : U.Opens := V₀
    have hxV : x ∈ V := hxu.mem_open V.is_open' huV
    have : IsNoetherianRing Γ(U, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
    let eV : V.toScheme ≅ Spec Γ(U, V) := hV.isoSpec
    let 𝔮_u : PrimeSpectrum Γ(U, V) := hV.primeIdealOf ⟨u, huV⟩
    let 𝔮_x : PrimeSpectrum Γ(U, V) := eV.hom ⟨x, hxV⟩
    have hLoc := hV.isLocalization_stalk ⟨u, huV⟩
    have h𝔮_x_eq : 𝔮_x = Spec.map (U.presheaf.germ V u huV) (⊥ : PrimeSpectrum A) := by
      have hfrom : V.fromSpecStalkOfMem u huV (⊥ : PrimeSpectrum A) = ⟨x, hxV⟩ := by
        apply Subtype.ext
        have h1 := congrArg (fun m : Spec (U.presheaf.stalk u) ⟶ U => m (⊥ : PrimeSpectrum A))
          (Scheme.Opens.fromSpecStalkOfMem_ι V u huV)
        exact h1.trans hx_eq.symm
      have h2 := congrArg (fun m : Spec (U.presheaf.stalk u) ⟶ Spec Γ(U, V) =>
          m (⊥ : PrimeSpectrum A)) (Scheme.Opens.fromSpecStalkOfMem_toSpecΓ V u huV)
      change V.toSpecΓ ⟨x, hxV⟩ = _
      rw [← hfrom]
      exact h2
    have h𝔮_x_le_u : 𝔮_x.asIdeal ≤ 𝔮_u.asIdeal := by
      change 𝔮_x ≤ 𝔮_u
      rw [PrimeSpectrum.le_iff_specializes]
      have hxVu : (⟨x, hxV⟩ : V.toScheme) ⤳ ⟨u, huV⟩ :=
        V.ι.isOpenEmbedding.isInducing.specializes_iff.mp hxu
      exact hxVu.map eV.hom.continuous
    have h𝔮_x_min : 𝔮_x.asIdeal ∈ minimalPrimes Γ(U, V) := by
      let : Algebra Γ(U, V) (U.presheaf.stalk (⟨u, huV⟩ : V)) :=
        TopCat.Presheaf.algebra_section_stalk U.presheaf ⟨u, huV⟩
      refine ⟨⟨𝔮_x.isPrime, bot_le⟩, fun I ⟨hI_prime, _⟩ hI_le => ?_⟩
      intro r hr
      have hr_zero : algebraMap Γ(U, V) (U.presheaf.stalk (⟨u, huV⟩ : V)) r = 0 := by
        rw [h𝔮_x_eq] at hr
        exact hr
      obtain ⟨⟨s, hs⟩, hsr⟩ :=
        (IsLocalization.map_eq_zero_iff 𝔮_u.asIdeal.primeCompl
          (U.presheaf.stalk (⟨u, huV⟩ : V)) r).mp hr_zero
      have hsI : s ∉ I := fun h => hs (h𝔮_x_le_u (hI_le h))
      have hsrI : s * r ∈ I := by rw [hsr]; exact I.zero_mem
      exact (hI_prime.mem_or_mem hsrI).resolve_left hsI
    -- Now in Spec Γ(U, V), D_R = eV.inv ⁻¹' (V.ι ⁻¹' D) is open and dense, so 𝔮_x ∈ D_R
    let D_R : Set (PrimeSpectrum Γ(U, V)) := eV.inv ⁻¹' (V.ι ⁻¹' D)
    have hDR_open : IsOpen D_R := (hD_open.preimage V.ι.continuous).preimage eV.inv.continuous
    have hDR_dense : Dense D_R := by
      rw [dense_iff_inter_open]
      intro W₀ hW₀_open hW₀_ne
      have hW₀_V_open : IsOpen (V.ι '' (eV.hom ⁻¹' W₀)) :=
        V.ι.isOpenEmbedding.isOpenMap _ (hW₀_open.preimage eV.hom.continuous)
      have hW₀_V_ne : (V.ι '' (eV.hom ⁻¹' W₀)).Nonempty := by
        obtain ⟨q, hq⟩ := hW₀_ne
        refine ⟨V.ι (eV.inv q), ⟨eV.inv q, ?_, rfl⟩⟩
        change eV.hom (eV.inv q) ∈ W₀
        rw [Scheme.inv_hom_apply eV q]
        exact hq
      obtain ⟨y, ⟨z, hzW, rfl⟩, hyD⟩ :=
        (dense_iff_inter_open.mp hD_dense) _ hW₀_V_open hW₀_V_ne
      refine ⟨eV.hom z, hzW, ?_⟩
      change V.ι (eV.inv (eV.hom z)) ∈ D
      rw [Scheme.hom_inv_apply eV z]
      exact hyD
    have hfin : (minimalPrimes Γ(U, V)).Finite := minimalPrimes.finite_of_isNoetherianRing Γ(U, V)
    let Z : Set (PrimeSpectrum Γ(U, V)) :=
      ⋃ (I ∈ minimalPrimes Γ(U, V)) (_ : I ≠ 𝔮_x.asIdeal), PrimeSpectrum.zeroLocus (I : Set Γ(U, V))
    have hZ_closed : IsClosed Z := by
      refine hfin.isClosed_biUnion fun I _ => ?_
      by_cases hI : I = 𝔮_x.asIdeal
      · subst hI
        have hemp : (⋃ (_ : 𝔮_x.asIdeal ≠ 𝔮_x.asIdeal),
            PrimeSpectrum.zeroLocus (𝔮_x.asIdeal : Set Γ(U, V))) = ∅ := by
          ext; simp
        rw [hemp]
        exact isClosed_empty
      · have hne : I ≠ 𝔮_x.asIdeal := hI
        have heq : (⋃ (_ : I ≠ 𝔮_x.asIdeal), PrimeSpectrum.zeroLocus (I : Set Γ(U, V))) =
            PrimeSpectrum.zeroLocus (I : Set Γ(U, V)) := by
          ext; simp [hne]
        rw [heq]
        exact PrimeSpectrum.isClosed_zeroLocus _
    have h𝔮_x_not_Z : 𝔮_x ∉ Z := by
      simp only [Z, Set.mem_iUnion, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
      rintro ⟨I, hI_min, hI_ne, hI_le⟩
      exact hI_ne (le_antisymm hI_le (h𝔮_x_min.2 hI_min.1 hI_le))
    obtain ⟨w, hwZ, hwD⟩ :=
      (dense_iff_inter_open.mp hDR_dense) Zᶜ hZ_closed.isOpen_compl ⟨𝔮_x, h𝔮_x_not_Z⟩
    obtain ⟨I, hI_min, hI_le⟩ := Ideal.exists_minimalPrimes_le (J := w.asIdeal) bot_le
    have hI_eq : I = 𝔮_x.asIdeal := by
      by_contra hne
      apply hwZ
      simp only [Z, Set.mem_iUnion, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
      exact ⟨I, hI_min, hne, hI_le⟩
    have hSpec_w : 𝔮_x ⤳ w := by
      rw [← PrimeSpectrum.le_iff_specializes]
      change 𝔮_x.asIdeal ≤ w.asIdeal
      rw [← hI_eq]
      exact hI_le
    have h𝔮_x_in_DR : 𝔮_x ∈ D_R := hSpec_w.mem_open hDR_open hwD
    change V.ι (eV.inv (eV.hom ⟨x, hxV⟩)) ∈ D at h𝔮_x_in_DR
    rw [Scheme.hom_inv_apply eV ⟨x, hxV⟩] at h𝔮_x_in_DR
    exact h𝔮_x_in_DR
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

end HodgeAtoms.Stack.IntegralSubstack
