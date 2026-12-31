module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_point_over_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.compatible_dense_affine_opens
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

local notation "XZ" Z =>
  HodgeAtoms.Stack.StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

namespace HodgeAtoms.Stack

universe u

/-- For a finite surjective scheme cover `p : X_Z ⟶ S` and a whole integral closed substack
`ZW` of `X_Z`, the rational function `f` on `W`, transported to the normalization source `S`
by `ν.fieldIso`, pulls back along `p` to a nonzero rational function `g` on `ZW`: there is a
ring homomorphism `ψ` of function fields that is the pullback along the restricted morphism
`ZW ⟶ S`, and `g` is the image of `f` under it. -/
@[blueprint "finite_cover_function_field_pullback_unit"]
theorem finiteCover_exists_pullbackUnit
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (m : ℤ) (hm : 0 ≤ m)
    (W : IntegralSubstack.IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : IntegralSubstack.normalizationDatum Y W)
    (Z : Over (Spec (CommRingCat.of K)))
    [AlgebraicGeometry.IsIntegral Z.left]
    [IsNormalScheme Z.left]
    (p : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ν.source)
    (hpCover : IsFiniteSurjectiveSchemeCoverDMStack ν.source Z p)
    (f : (substackFunctionField Y W)ˣ)
    (ZW : IntegralSubstack.IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (hZW : ZW.W.objects.prop = ⊤) :
    ∃ (gZ : StackOver.Hom (ZW.W.toStackOver
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
        (ν.sourceWhole.W.toStackOver ν.source))
      (_ : Nonempty (((show ZW.W.toStack.toSchPseudofunctor ⟶
          ν.sourceWhole.W.toStack.toSchPseudofunctor from
          gZ.left) ≫
          (show ν.sourceWhole.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (ν.sourceWhole.W.inclusionOver ν.source).left)) ≅
        (show ZW.W.toStack.toSchPseudofunctor ⟶ (XZ Z).X.toSchPseudofunctor from
          (ZW.W.inclusionOver (XZ Z)).left) ≫
          (show (XZ Z).X.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            p.left)))
      (ψ : substackFunctionField ν.source ν.sourceWhole →+*
        substackFunctionField
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW)
      (_ : IntegralSubstack.SubstackFunctionFieldPullback ν.source
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom)))
        ν.sourceWhole ZW gZ ψ)
      (g : (substackFunctionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW)ˣ),
      g = Units.map ψ.toMonoidHom (Units.map ν.fieldIso.toMonoidHom f) := by
  classical
  have hcover := hpCover
  obtain ⟨hDM_S, hSep_S, hFT_S, hSepZ, hLFTZ, hQCZ, hRep, hSurj⟩ := hpCover
  haveI : IsSeparated Z.hom := hSepZ
  haveI : LocallyOfFiniteType Z.hom := hLFTZ
  haveI : QuasiCompact Z.hom := hQCZ
  have hgood := @schemeStackOver_dm_ft (Spec (CommRingCat.of K)) Z
    inferInstance inferInstance inferInstance
  have hZ : IsDeligneMumford (XZ Z).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (XZ Z) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (XZ Z) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.1
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.1
    · simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.2
  have hfin : IsRepresentableWith
      (fun {Z' : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z' ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z'),
          IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left :=
    ⟨hRep.1, hRep.2.1, fun T t => let ⟨R, hR⟩ := hRep.2.2 T t; ⟨R, hR.2⟩⟩
  have hS : IsDeligneMumford ν.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩
  have hp : IsProperMorphismDMStacks hZ hS p :=
    ⟨isProperMorphismDMStacks_of_representable_finite_qc hZ hS p hfin,
      isProperMorphismDMStacks_of_representable_finite_lft hZ hS p hfin,
      isProperMorphismDMStacks_of_representable_finite_separated hZ hS p hfin,
      isProperMorphismDMStacks_of_representable_finite_closed hZ hS p hfin⟩
  -- The restricted morphism `gZ : ZW ⟶ sourceWhole` (the target is whole, so membership is trivial).
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : ZW.W.toStack.toSchPseudofunctor.obj T),
      ν.sourceWhole.W.objects.prop T
        (((Pseudofunctor.StrongTrans.vcomp (ZW.W.inclusionOver (XZ Z)).left
          p.left).app T).toFunctor.obj w) :=
    fun T w => by rw [ν.source_is_whole]; trivial
  let φ : StackInGroupoids.Hom ZW.W.toStack ν.source.X :=
    Pseudofunctor.StrongTrans.vcomp (ZW.W.inclusionOver (XZ Z)).left p.left
  let gZ : StackOver.Hom (ZW.W.toStackOver (XZ Z))
      (ν.sourceWhole.W.toStackOver ν.source) :=
    ZW.W.liftOver ν.sourceWhole.W p hmem
  have hfac := ν.sourceWhole.W.lift_comp_inclusion φ hmem
  have hcomm : Nonempty (((show ZW.W.toStack.toSchPseudofunctor ⟶
          ν.sourceWhole.W.toStack.toSchPseudofunctor from
          gZ.left) ≫
          (show ν.sourceWhole.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (ν.sourceWhole.W.inclusionOver ν.source).left)) ≅
        (show ZW.W.toStack.toSchPseudofunctor ⟶ (XZ Z).X.toSchPseudofunctor from
          (ZW.W.inclusionOver (XZ Z)).left) ≫
          (show (XZ Z).X.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            p.left)) := ⟨eqToIso hfac⟩
  have hZWprops := closedSubstack_inherits_stack_properties (XZ Z) ZW
  have hSWprops := closedSubstack_inherits_stack_properties ν.source ν.sourceWhole
  have hgZproper : IsProperMorphismDMStacks hZWprops hSWprops gZ :=
    isProperMorphismDMStacks_of_closedSubstacks hZ hS p hp ZW.W ν.sourceWhole.W
      hZWprops hSWprops gZ hcomm
  -- Density of the image on points: a field point over the generic point of `sourceWhole`.
  obtain ⟨z, w₀, hzmap, hw₀generic⟩ :=
    finiteCover_point_overGeneric ν.source hS Z p hcover hZ hp ν.sourceWhole
  obtain ⟨ι, hιclosed, hιspec⟩ := ν.sourceWhole.W.exists_isClosedEmbedding_points
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let rz : StackFieldPoint (XZ Z).X.toSchPseudofunctor := Quot.out z
  have hrzD : ZW.W.objects.prop ⟨op rz.S⟩ rz.x := by
    rw [hZW]; trivial
  let aD : StackFieldPoint ZW.W.toStack.toSchPseudofunctor :=
    ⟨rz.S, rz.isSpecOfField, ⟨rz.x, hrzD⟩⟩
  let ar : StackFieldPoint ν.sourceWhole.W.toStack.toSchPseudofunctor :=
    ⟨aD.S, aD.isSpecOfField, (gZ.left.app ⟨op aD.S⟩).toFunctor.obj aD.x⟩
  have ecanon := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (eqToIso hfac)
    ⟨op aD.S⟩)).app aD.x
  have hfac_app : ((ν.sourceWhole.W.inclusionOver ν.source).left.app
        ⟨op aD.S⟩).toFunctor.obj
        ((gZ.left.app ⟨op aD.S⟩).toFunctor.obj aD.x) ≅
      (p.left.app ⟨op rz.S⟩).toFunctor.obj rz.x :=
    ecanon.trans (Iso.refl _)
  have hfull :
      (ν.source.X.toSchPseudofunctor.map (𝟙 rz.S).op.toLoc).toFunctor.obj
        ((gZ.left.app ⟨op aD.S⟩).toFunctor.obj aD.x).obj ≅
        (ν.source.X.toSchPseudofunctor.map (𝟙 rz.S).op.toLoc).toFunctor.obj
          ((p.left.app ⟨op rz.S⟩).toFunctor.obj rz.x) :=
    (Cat.Hom.toNatIso (ν.source.X.toSchPseudofunctor.mapId ⟨op rz.S⟩)).app _
      ≪≫ hfac_app
      ≪≫ ((Cat.Hom.toNatIso (ν.source.X.toSchPseudofunctor.mapId ⟨op rz.S⟩)).app _).symm
  have hmap : ι (Quot.mk _ ar) =
      Quot.mk _ ⟨aD.S, aD.isSpecOfField,
        ((gZ.left.app ⟨op aD.S⟩).toFunctor.obj aD.x).obj⟩ :=
    hιspec ar
  have hchoose : (Classical.choose (exists_continuous_points_map_mk
        (ν.sourceWhole.W.inclusionOver ν.source).left)) w₀ = ι w₀ := by
    obtain ⟨a₀, ha₀⟩ := Quot.exists_rep w₀
    have hs1 : (Classical.choose (exists_continuous_points_map_mk
          (ν.sourceWhole.W.inclusionOver ν.source).left)) (Quot.mk _ a₀) =
        Quot.mk _ ⟨a₀.S, a₀.isSpecOfField,
          ((ν.sourceWhole.W.inclusionOver ν.source).left.app ⟨op a₀.S⟩).toFunctor.obj
            a₀.x⟩ :=
      (Classical.choose_spec (exists_continuous_points_map_mk
        (ν.sourceWhole.W.inclusionOver ν.source).left)).2 a₀
    have hAIm2 : ι (Quot.mk _ a₀) = Quot.mk _ ⟨a₀.S, a₀.isSpecOfField, a₀.x.obj⟩ :=
      hιspec a₀
    have hsnd :
        (Quot.mk _ ⟨a₀.S, a₀.isSpecOfField,
          ((ν.sourceWhole.W.inclusionOver ν.source).left.app
            ⟨op a₀.S⟩).toFunctor.obj a₀.x⟩ :
          dmFiniteTypeProperStacks.points ν.source.X) =
        Quot.mk _ ⟨a₀.S, a₀.isSpecOfField, a₀.x.obj⟩ :=
      Quot.sound ⟨a₀.S, a₀.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
    rw [← ha₀]
    exact hs1.trans (hsnd.trans hAIm2.symm)
  have hEqD : ι (Quot.mk _ ar) = ι w₀ := by
    have hcls :
        (Quot.mk _ ⟨aD.S, aD.isSpecOfField,
          ((gZ.left.app ⟨op aD.S⟩).toFunctor.obj aD.x).obj⟩ :
          dmFiniteTypeProperStacks.points ν.source.X) =
        Quot.mk _ ⟨rz.S, rz.isSpecOfField,
          (p.left.app ⟨op rz.S⟩).toFunctor.obj rz.x⟩ :=
      Quot.sound ⟨rz.S, rz.isSpecOfField, 𝟙 _, 𝟙 _, ⟨hfull⟩⟩
    have hs3' : (Classical.choose (exists_continuous_points_map_mk p.left))
        (Quot.mk _ rz) =
        Quot.mk _ ⟨rz.S, rz.isSpecOfField,
          (p.left.app ⟨op rz.S⟩).toFunctor.obj rz.x⟩ :=
      (Classical.choose_spec (exists_continuous_points_map_mk p.left)).2 rz
    have htrans : (Classical.choose (exists_continuous_points_map_mk p.left))
        (Quot.mk _ rz) = ι w₀ := by
      refine Eq.trans (congrArg _ (Quot.out_eq z)) ?_
      exact hzmap.trans hchoose
    exact hmap.trans (hcls.trans (hs3'.symm.trans htrans))
  have hw₀mem : w₀ ∈ {y | ∃ a : StackFieldPoint ZW.W.toStack.toSchPseudofunctor,
      y = (show dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, (gZ.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    have hEq : w₀ =
        (show dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack from
          Quot.mk _ ⟨aD.S, aD.isSpecOfField,
            (gZ.left.app ⟨op aD.S⟩).toFunctor.obj aD.x⟩) :=
      (hιclosed.isEmbedding.injective hEqD).symm
    rw [hEq]
    exact ⟨aD, rfl⟩
  have hdense : @Dense (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology ν.sourceWhole.W.toStack)
      {y | ∃ a : StackFieldPoint ZW.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (gZ.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hScl : closure {w₀} ⊆ closure {y |
        ∃ a : StackFieldPoint ZW.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (gZ.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} :=
        closure_mono (Set.singleton_subset_iff.mpr hw₀mem)
    rw [hw₀generic] at hScl
    exact dense_iff_closure_eq.mpr ((hScl.antisymm (Set.subset_univ _)).symm)
  -- Coarse morphism `c` and its modification from the compatible-opens lemma.
  obtain ⟨A, B, gAB, hAint, hBint, hgdom, c, jA, jB, hcdense, hmod, hAaff, hAne,
    hBaff, hBne, hjAopen, hjAdense, hjBopen, hjBdense, hchartAB, -⟩ :=
    compatibleDenseAffineOpens ZW ν.sourceWhole gZ hgZproper hdense
  -- Helpers on scheme points (copied from `compatibleDenseAffineOpens`).
  have schemePoint_surj : ∀ (T : Scheme.{u}) (p : Points (yoneda.obj T)),
      ∃ x : T, schemePoint T x = p := by
    intro T p
    refine Points.ind (fun fp => ?_) p
    obtain ⟨K, hK, ⟨e⟩⟩ := fp.isSpecOfField
    let _ := hK.toField
    let e : fp.S ≅ Spec (CommRingCat.of K) := e
    let s0 : fp.S := e.inv default
    let φ : fp.S ⟶ T := fp.x
    refine ⟨φ s0, Points.sound ⟨Spec (fp.S.residueField s0),
      ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0
  have schemePoint_map : ∀ {U Y : Scheme.{u}} (v : U ⟶ Y) (z : U),
      Points.map (yoneda.map v) (schemePoint U z) = schemePoint Y (v z) := by
    intro U Y v z
    simp only [schemePoint, Points.map_mk]
    refine Points.sound ⟨Spec (U.residueField z),
      ⟨U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (v.residueFieldMap z), ?_⟩
    simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
      Category.id_comp]
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField v z).symm
  have isSpecOfField_subsingleton : ∀ {S : Scheme.{u}}, IsSpecOfField S →
      Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun x y => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e x, ← Scheme.hom_inv_apply e y,
      Subsingleton.elim (e.hom x) (e.hom y)]
  have points_mk_eq_iff : ∀ {M : SchemePresheaf.{u}} {x y : FieldPoint M},
      (Points.mk x : Points M) = Points.mk y ↔
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ x.S) (j : L ⟶ y.S),
          M.map i.op x.x = M.map j.op y.x := by
    intro M x y
    have hEq : _root_.Equivalence (fun u v : FieldPoint M =>
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ u.S) (j : L ⟶ v.S),
          M.map i.op u.x = M.map j.op v.x) :=
      { refl := fun u => ⟨u.S, u.isSpecOfField, 𝟙 u.S, 𝟙 u.S, rfl⟩
        symm := fun {u v} ⟨L, hL, i, j, e⟩ => ⟨L, hL, j, i, e.symm⟩
        trans := fun {u v w} ⟨L1, hL1, i1, j1, e1⟩ ⟨L2, hL2, i2, j2, e2⟩ => by
          let pt1 : L1 := Classical.choice (isSpecOfField_subsingleton hL1).2
          let pt2 : L2 := Classical.choice (isSpecOfField_subsingleton hL2).2
          have hpt : j1 pt1 = i2 pt2 :=
            @Subsingleton.elim _ (isSpecOfField_subsingleton v.isSpecOfField).1 _ _
          obtain ⟨z, -, -⟩ :=
            Scheme.Pullback.exists_preimage_pullback (f := j1) (g := i2) pt1 pt2 hpt
          let P := Limits.pullback j1 i2
          let t : Spec (P.residueField z) ⟶ L1 :=
            P.fromSpecResidueField z ≫ Limits.pullback.fst j1 i2
          let s : Spec (P.residueField z) ⟶ L2 :=
            P.fromSpecResidueField z ≫ Limits.pullback.snd j1 i2
          have hcomp : t ≫ j1 = s ≫ i2 := by
            simp [t, s, Category.assoc, Limits.pullback.condition]
          refine ⟨Spec (P.residueField z), ⟨P.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            t ≫ i1, s ≫ j2, ?_⟩
          calc M.map (t ≫ i1).op u.x
              = M.map t.op (M.map i1.op u.x) := by
                simp [op_comp, Functor.map_comp]
            _ = M.map t.op (M.map j1.op v.x) := by rw [e1]
            _ = M.map (t ≫ j1).op v.x := by
                simp [op_comp, Functor.map_comp]
            _ = M.map (s ≫ i2).op v.x := by rw [hcomp]
            _ = M.map s.op (M.map i2.op v.x) := by
                simp [op_comp, Functor.map_comp]
            _ = M.map s.op (M.map j2.op w.x) := by rw [e2]
            _ = M.map (s ≫ j2).op w.x := by
                simp [op_comp, Functor.map_comp] }
    exact ⟨fun h => hEq.eqvGen_iff.mp (Points.eqvGen_of_mk_eq h), fun h => Points.sound h⟩
  have chartPreimage_eq_sndRange : ∀ {M : SchemePresheaf.{u}} {V0 U0 : Scheme.{u}}
      (φ : yoneda.obj V0 ⟶ M) (hφ : (@IsOpenImmersion).presheaf φ) (u : yoneda.obj U0 ⟶ M),
      (fun y : U0 => Points.map u (schemePoint U0 y)) ⁻¹' Set.range (Points.map φ) =
        Set.range (hφ.rep.snd u) := by
    intro M V0 U0 φ hφ u
    ext y
    constructor
    · rintro ⟨q0, hq0⟩
      revert hq0
      refine Points.ind (fun a0 hq0 => ?_) q0
      let xy : Spec (U0.residueField y) ⟶ U0 := U0.fromSpecResidueField y
      obtain ⟨L, hL, i, l0, he⟩ := (points_mk_eq_iff
        (x := ⟨a0.S, a0.isSpecOfField, φ.app _ a0.x⟩)
        (y := ⟨Spec (U0.residueField y), ⟨U0.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          u.app _ xy⟩)).1 (by simpa only [schemePoint, Points.map_mk, xy] using hq0)
      have hEq : φ.app (op L) (i ≫ a0.x) = u.app (op L) (l0 ≫ xy) := by
        calc φ.app (op L) (i ≫ a0.x)
            = φ.app (op L) ((yoneda.obj V0).map i.op a0.x) := by simp
          _ = M.map i.op (φ.app (op a0.S) a0.x) := by simpa using (φ.naturality_apply i.op a0.x)
          _ = M.map l0.op (u.app _ xy) := he
          _ = u.app (op L) ((yoneda.obj U0).map l0.op xy) := by
              simpa using (u.naturality_apply l0.op xy).symm
          _ = u.app (op L) (l0 ≫ xy) := by simp
      have hnat : yoneda.map (i ≫ a0.x) ≫ φ = yoneda.map (l0 ≫ xy) ≫ u := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
        exact hEq
      let ℓ : L ⟶ hφ.rep.pullback u := hφ.rep.lift' (i ≫ a0.x) (l0 ≫ xy) hnat
      let ptL : L := Classical.choice (isSpecOfField_subsingleton hL).2
      refine ⟨ℓ ptL, ?_⟩
      rw [← Scheme.Hom.comp_apply ℓ (hφ.rep.snd u), hφ.rep.lift'_snd (i ≫ a0.x) (l0 ≫ xy) hnat,
        Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply y (l0 ptL)
    · rintro ⟨z, rfl⟩
      refine ⟨Points.map (yoneda.map (hφ.rep.fst' u)) (schemePoint (hφ.rep.pullback u) z), ?_⟩
      have hw : yoneda.map (hφ.rep.fst' u) ≫ φ = yoneda.map (hφ.rep.snd u) ≫ u := by
        simpa [hφ.rep.map_fst' u] using hφ.rep.w u
      rw [← pointsMap_comp, hw, pointsMap_comp, schemePoint_map]
  -- Selected dense affine opens and the common chart `U`.
  let VZ : Scheme.{u} := (selectedCoarseDenseAffineOpen (XZ Z) ZW).2.2.1
  let jZ : yoneda.obj VZ ⟶ (selectedCoarseDenseAffineOpen (XZ Z) ZW).1.left.obj :=
    (selectedCoarseDenseAffineOpen (XZ Z) ZW).2.2.2.1
  have hVZ : IsAffine VZ ∧ Nonempty VZ ∧ AlgebraicGeometry.IsIntegral VZ :=
    (selectedCoarseDenseAffineOpen (XZ Z) ZW).2.2.2.2.2.2.2.2.1
  have hjZopen : (@IsOpenImmersion).presheaf jZ :=
    (selectedCoarseDenseAffineOpen (XZ Z) ZW).2.2.2.2.2.2.2.2.2.1
  have hdZ : DenseRange (Points.map jZ) :=
    (selectedCoarseDenseAffineOpen (XZ Z) ZW).2.2.2.2.2.2.2.2.2.2
  let VS : Scheme.{u} := (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1
  let jS : yoneda.obj VS ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj :=
    (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
  have hVS : IsAffine VS ∧ Nonempty VS ∧ AlgebraicGeometry.IsIntegral VS :=
    (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.2.2.2.2.2.1
  have hjSopen : (@IsOpenImmersion).presheaf jS :=
    (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.2.2.2.2.2.2.1
  have hdS : DenseRange (Points.map jS) :=
    (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.2.2.2.2.2.2.2
  haveI : AlgebraicGeometry.IsIntegral VZ := hVZ.2.2
  haveI : AlgebraicGeometry.IsIntegral VS := hVS.2.2
  let U : Scheme.{u} := hjSopen.rep.pullback (jZ ≫ c.left.hom)
  let i : U ⟶ VZ := hjSopen.rep.snd (jZ ≫ c.left.hom)
  let j : U ⟶ VS := hjSopen.rep.fst' (jZ ≫ c.left.hom)
  have hiopen : IsOpenImmersion i := hjSopen.property_snd _
  have hchart : yoneda.map i ≫ jZ ≫ c.left.hom = yoneda.map j ≫ jS := by
    have hw : yoneda.map (hjSopen.rep.fst' (jZ ≫ c.left.hom)) ≫ jS =
        yoneda.map (hjSopen.rep.snd (jZ ≫ c.left.hom)) ≫ (jZ ≫ c.left.hom) := by
      simpa [hjSopen.rep.map_fst' (jZ ≫ c.left.hom)] using
        hjSopen.rep.w (jZ ≫ c.left.hom)
    rw [← hw]
  have hjS_range_open : IsOpen (Set.range (Points.map jS)) := by
    rw [isOpen_iSup_iff]
    intro U0
    rw [isOpen_iSup_iff]
    intro u
    rw [isOpen_coinduced, chartPreimage_eq_sndRange jS hjSopen u]
    have _ : IsOpenImmersion (hjSopen.rep.snd u) := hjSopen.property_snd u
    exact (hjSopen.rep.snd u).isOpenEmbedding.isOpen_range
  have hUne : Nonempty U := by
    have hjS_ne : (Set.range (Points.map jS)).Nonempty := by
      obtain ⟨b0⟩ := hVS.2.1
      exact ⟨Points.map jS (schemePoint VS b0), ⟨schemePoint VS b0, rfl⟩⟩
    have hpre_open : IsOpen ((Points.map c.left.hom) ⁻¹' Set.range (Points.map jS)) :=
      hjS_range_open.preimage (pointsMap_continuous c.left.hom)
    have hpre_ne : ((Points.map c.left.hom) ⁻¹' Set.range (Points.map jS)).Nonempty := by
      obtain ⟨x, hx⟩ := hcdense.exists_mem_open hjS_range_open hjS_ne
      exact ⟨x, hx⟩
    obtain ⟨pw, hz_pre⟩ := hdZ.exists_mem_open hpre_open hpre_ne
    obtain ⟨w, rfl⟩ := schemePoint_surj VZ pw
    have hmem : w ∈ Set.range i := by
      rw [← chartPreimage_eq_sndRange jS hjSopen (jZ ≫ c.left.hom)]
      change Points.map (jZ ≫ c.left.hom) (schemePoint VZ w) ∈ Set.range (Points.map jS)
      rw [pointsMap_comp]
      exact hz_pre
    obtain ⟨u0, _⟩ := hmem
    exact ⟨u0⟩
  haveI : Nonempty U := hUne
  have hUint : AlgebraicGeometry.IsIntegral U := by
    haveI : IsOpenImmersion i := hiopen
    exact isIntegral_of_isOpenImmersion i
  haveI : AlgebraicGeometry.IsIntegral U := hUint
  have hdens_i : DenseRange i := by
    haveI : IsOpenImmersion i := hiopen
    exact i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty i)
  have hdomi : IsDominant i := ⟨hdens_i⟩
  have hdU : DenseRange (Points.map (yoneda.map i ≫ jZ)) := by
    rw [DenseRange, dense_iff_inter_open]
    intro O hO hOne
    obtain ⟨pw, hzO⟩ := hdZ.exists_mem_open hO hOne
    obtain ⟨w, rfl⟩ := schemePoint_surj VZ pw
    have hcont_chart : Continuous (fun y : VZ => Points.map jZ (schemePoint VZ y)) :=
      continuous_iSup_rng (i := VZ) (continuous_iSup_rng (i := jZ) continuous_coinduced_rng)
    obtain ⟨x, hxO⟩ := hdens_i.exists_mem_open (hO.preimage hcont_chart) ⟨w, hzO⟩
    refine ⟨Points.map (yoneda.map i ≫ jZ) (schemePoint U x), ?_, ⟨schemePoint U x, rfl⟩⟩
    change Points.map (yoneda.map i ≫ jZ) (schemePoint U x) ∈ O
    rw [pointsMap_comp, schemePoint_map]
    exact hxO
  have hdomj : IsDominant j := by
    refine ⟨?_⟩
    rw [DenseRange, dense_iff_inter_open]
    intro W0 hW0 hW0ne
    -- Image of `W0` in the coarse space under `jS` is open and nonempty.
    have hchart_open : IsOpen ((fun y : VS => Points.map jS (schemePoint VS y)) '' W0) := by
      rw [isOpen_iSup_iff]
      intro U0
      rw [isOpen_iSup_iff]
      intro u
      rw [isOpen_coinduced]
      have hset : (fun z : U0 => Points.map u (schemePoint U0 z)) ⁻¹'
          ((fun y : VS => Points.map jS (schemePoint VS y)) '' W0) =
          hjSopen.rep.snd u '' (hjSopen.rep.fst' u ⁻¹' W0) := by
        ext z
        constructor
        · rintro ⟨y, hyW0, hyz⟩
          let xy : Spec (VS.residueField y) ⟶ VS := VS.fromSpecResidueField y
          let xz : Spec (U0.residueField z) ⟶ U0 := U0.fromSpecResidueField z
          obtain ⟨L, hL, i1, i2, he⟩ := (points_mk_eq_iff
            (x := ⟨Spec (VS.residueField y), ⟨VS.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              jS.app _ xy⟩)
            (y := ⟨Spec (U0.residueField z), ⟨U0.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              u.app _ xz⟩)).1 (by simpa only [schemePoint, Points.map_mk, xy, xz] using hyz)
          have hEq : jS.app (op L) (i1 ≫ xy) = u.app (op L) (i2 ≫ xz) := by
            calc jS.app (op L) (i1 ≫ xy)
                = jS.app (op L) ((yoneda.obj VS).map i1.op xy) := by simp
              _ = (selectedCoarseDenseAffineOpen ν.source
                    ν.sourceWhole).1.left.obj.map i1.op (jS.app _ xy) := by
                  simpa using (jS.naturality_apply i1.op xy)
              _ = (selectedCoarseDenseAffineOpen ν.source
                    ν.sourceWhole).1.left.obj.map i2.op (u.app _ xz) := he
              _ = u.app (op L) ((yoneda.obj U0).map i2.op xz) := by
                  simpa using (u.naturality_apply i2.op xz).symm
              _ = u.app (op L) (i2 ≫ xz) := by simp
          have hnat : yoneda.map (i1 ≫ xy) ≫ jS = yoneda.map (i2 ≫ xz) ≫ u := by
            apply yonedaEquiv.injective
            rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map,
              yonedaEquiv_yoneda_map]
            exact hEq
          let ℓ : L ⟶ hjSopen.rep.pullback u := hjSopen.rep.lift' (i1 ≫ xy) (i2 ≫ xz) hnat
          let ptL : L := Classical.choice (isSpecOfField_subsingleton hL).2
          refine ⟨ℓ ptL, ?_, ?_⟩
          · rw [Set.mem_preimage, ← Scheme.Hom.comp_apply ℓ (hjSopen.rep.fst' u),
              hjSopen.rep.lift'_fst (i1 ≫ xy) (i2 ≫ xz) hnat, Scheme.Hom.comp_apply,
              Scheme.fromSpecResidueField_apply y (i1 ptL)]
            exact hyW0
          · rw [← Scheme.Hom.comp_apply ℓ (hjSopen.rep.snd u),
              hjSopen.rep.lift'_snd (i1 ≫ xy) (i2 ≫ xz) hnat, Scheme.Hom.comp_apply]
            exact Scheme.fromSpecResidueField_apply z (i2 ptL)
        · rintro ⟨p0, hp0, rfl⟩
          refine ⟨hjSopen.rep.fst' u p0, hp0, ?_⟩
          have hw : yoneda.map (hjSopen.rep.fst' u) ≫ jS = yoneda.map (hjSopen.rep.snd u) ≫ u := by
            simpa [hjSopen.rep.map_fst' u] using hjSopen.rep.w u
          calc Points.map jS (schemePoint VS (hjSopen.rep.fst' u p0))
              = Points.map (yoneda.map (hjSopen.rep.fst' u) ≫ jS)
                  (schemePoint (hjSopen.rep.pullback u) p0) := by
                rw [pointsMap_comp, schemePoint_map]
            _ = Points.map (yoneda.map (hjSopen.rep.snd u) ≫ u)
                  (schemePoint (hjSopen.rep.pullback u) p0) := by rw [hw]
            _ = Points.map u (schemePoint U0 (hjSopen.rep.snd u p0)) := by
                rw [pointsMap_comp, schemePoint_map]
      rw [hset]
      have hpre : IsOpen (hjSopen.rep.fst' u ⁻¹' W0) :=
        hW0.preimage (hjSopen.rep.fst' u).continuous
      have _ : IsOpenImmersion (hjSopen.rep.snd u) := hjSopen.property_snd u
      exact (hjSopen.rep.snd u).isOpenEmbedding.isOpenMap _ hpre
    have hchart_ne : ((fun y : VS => Points.map jS (schemePoint VS y)) '' W0).Nonempty :=
      hW0ne.image _
    have hcomp_dense : DenseRange (Points.map ((yoneda.map i ≫ jZ) ≫ c.left.hom)) := by
      have hfun : Points.map ((yoneda.map i ≫ jZ) ≫ c.left.hom) =
          Points.map c.left.hom ∘ Points.map (yoneda.map i ≫ jZ) :=
        funext fun x => pointsMap_comp (yoneda.map i ≫ jZ) c.left.hom x
      rw [hfun]
      exact hcdense.comp hdU (pointsMap_continuous c.left.hom)
    obtain ⟨pa, y, hyW0, hpa⟩ :=
      hcomp_dense.exists_mem_open hchart_open hchart_ne
    obtain ⟨x, rfl⟩ := schemePoint_surj U pa
    have hpt_eq : Points.map jS (schemePoint VS (j x)) = Points.map jS (schemePoint VS y) := by
      calc Points.map jS (schemePoint VS (j x))
          = Points.map (yoneda.map j ≫ jS) (schemePoint U x) := by
            rw [pointsMap_comp, schemePoint_map]
        _ = Points.map ((yoneda.map i ≫ jZ) ≫ c.left.hom) (schemePoint U x) := by
            rw [hchart.symm, Category.assoc]
        _ = Points.map jS (schemePoint VS y) := hpa.symm
    have _ : Mono jS := by
      apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hjSopen
      intro C D φ _
      exact (inferInstance : Mono φ)
    let xy1 : Spec (VS.residueField (j x)) ⟶ VS := VS.fromSpecResidueField (j x)
    let xy2 : Spec (VS.residueField y) ⟶ VS := VS.fromSpecResidueField y
    obtain ⟨L, hL, i1, i2, he⟩ := (points_mk_eq_iff
      (x := ⟨Spec (VS.residueField (j x)),
        ⟨VS.residueField (j x), Field.toIsField _, ⟨Iso.refl _⟩⟩, jS.app _ xy1⟩)
      (y := ⟨Spec (VS.residueField y),
        ⟨VS.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, jS.app _ xy2⟩)).1 (by
        simpa only [schemePoint, Points.map_mk, xy1, xy2] using hpt_eq)
    have hEq : jS.app (op L) (i1 ≫ xy1) = jS.app (op L) (i2 ≫ xy2) := by
      calc jS.app (op L) (i1 ≫ xy1)
          = jS.app (op L) ((yoneda.obj VS).map i1.op xy1) := by simp
        _ = (selectedCoarseDenseAffineOpen ν.source
              ν.sourceWhole).1.left.obj.map i1.op (jS.app _ xy1) := by
            simpa using (jS.naturality_apply i1.op xy1)
        _ = (selectedCoarseDenseAffineOpen ν.source
              ν.sourceWhole).1.left.obj.map i2.op (jS.app _ xy2) := he
        _ = jS.app (op L) ((yoneda.obj VS).map i2.op xy2) := by
            simpa using (jS.naturality_apply i2.op xy2).symm
        _ = jS.app (op L) (i2 ≫ xy2) := by simp
    have hnat : yoneda.map (i1 ≫ xy1) ≫ jS = yoneda.map (i2 ≫ xy2) ≫ jS := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      exact hEq
    have hmor : i1 ≫ xy1 = i2 ≫ xy2 := yoneda.map_injective ((cancel_mono jS).mp hnat)
    let ptL : L := Classical.choice (isSpecOfField_subsingleton hL).2
    have hjx : j x = y := by
      have h1 := Scheme.fromSpecResidueField_apply (j x) (i1 ptL)
      have h2 := Scheme.fromSpecResidueField_apply y (i2 ptL)
      rw [← h1, ← h2]
      exact congrArg (fun φ : L ⟶ VS => φ ptL) hmor
    exact ⟨y, hyW0, ⟨x, hjx⟩⟩
  have hψ : ∃ ψ : substackFunctionField ν.source ν.sourceWhole →+*
        substackFunctionField
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW,
      IntegralSubstack.SubstackFunctionFieldPullback ν.source
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom)))
        ν.sourceWhole ZW gZ ψ := by
    haveI : IsDominant i := hdomi
    haveI : IsDominant j := hdomj
    haveI : IsOpenImmersion i := hiopen
    let ψ' : VS.functionField →+* VZ.functionField :=
      (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)).inv.hom.comp
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap j).hom
    refine ⟨ψ', ?_⟩
    refine (IntegralSubstack.substackFunctionFieldPullback_def ν.source (XZ Z)
      ν.sourceWhole ZW gZ ψ').mpr
      ⟨c, U, i, j, hmod, hchart, hiopen, hdens_i, hUint, hdomi, hdomj, ?_⟩
    intro _ _ _ x
    have key : ∀ y : ↥U.functionField,
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap i).hom
          ((inv (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)).hom y) = y := by
      intro y
      have h := IsIso.inv_hom_id
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)
      have hy := congrFun (congrArg (fun φ : U.functionField ⟶ U.functionField =>
        (ConcreteCategory.hom φ : U.functionField → U.functionField)) h) y
      simpa using hy
    exact key _
  obtain ⟨ψ, hψ⟩ := hψ
  exact ⟨gZ, hcomm, ψ, hψ,
    Units.map ψ.toMonoidHom (Units.map ν.fieldIso.toMonoidHom f), rfl⟩

end HodgeAtoms.Stack
