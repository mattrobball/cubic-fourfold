module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper

import HodgeAtoms.Nodes.«def».stack_layer.separated_dm_isom_scheme_finite
import HodgeAtoms.Nodes.«def».scheme_point.finite_residue_point_over
import HodgeAtoms.Nodes.«def».projective_variety.finite_comp_projective
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_morphism_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change_public.isProjective_pullback_snd
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import TauCeti.AlgebraicGeometry.Chow.Basic
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" U ")" => (⟨schemeStack (Over.left U), schemeStackMap (Over.hom U)⟩ : StackOver S)
set_option quotPrecheck false in
local notation3 "PointCycle(" U ", " d ", " x ", " β ")" =>
  (∃ hx : x ∈ Chow.pointsOfDimension (Over.left U) ((d : ℕ) : ℤ),
    LinearMap.lTensor ℚ (exists_addEquiv_cyclesOfDimension_schemeStack (Over.left U)
          ((d : ℕ) : ℤ)).choose.toAddMonoidHom.toIntLinearMap
        ((rationalCycleBasisComparison Rep(U) (schemeStackOver_dm_ft U) ((d : ℕ) : ℤ)).choose β) =
      (1 : ℚ) ⊗ₜ[ℤ] ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)

variable {G : StackOver S}

/-- Two maps from projective schemes to a separated DM stack which agree at the generic points
have an isomorphism scheme over their product with a point over the generic point. -/
private theorem exists_isom_point_over (hG : IsSeparatedDMFiniteType G)
    (U U' : Over S) [AlgebraicGeometry.IsIntegral U.left] [AlgebraicGeometry.IsIntegral U'.left]
    (h : StackOver.Hom Rep(U) G) (h' : StackOver.Hom Rep(U') G)
    (hpt : StackPoints.ofScheme h.left (genericPoint U.left) =
      StackPoints.ofScheme h'.left (genericPoint U'.left)) :
    ∃ (I : Scheme.{0}) (f : I ⟶ Limits.pullback U.hom U'.hom) (_ : IsFinite f) (z : I),
      (f ≫ Limits.pullback.fst U.hom U'.hom) z = genericPoint U.left ∧
      Nonempty ((h.left.app (.mk (op I))).toFunctor.obj
          (StacksBridge.mapObj (f ≫ Limits.pullback.fst U.hom U'.hom)) ≅
        (h'.left.app (.mk (op I))).toFunctor.obj
          (StacksBridge.mapObj (f ≫ Limits.pullback.snd U.hom U'.hom))) := by
  classical
  let pr1 := Limits.pullback.fst U.hom U'.hom
  let pr2 := Limits.pullback.snd U.hom U'.hom
  let a : StackInGroupoids.Hom (schemeStack (Limits.pullback U.hom U'.hom)) G.X :=
    (schemeStackMap pr1).vcomp h.left
  let b : StackInGroupoids.Hom (schemeStack (Limits.pullback U.hom U'.hom)) G.X :=
    (schemeStackMap pr2).vcomp h'.left
  have hmap : ∀ {W V L : Scheme.{0}} (m : W ⟶ V) (t : L ⟶ W),
      ((schemeStackMap m).app (.mk (op L))).toFunctor.obj (StacksBridge.mapObj t) =
        StacksBridge.mapObj (t ≫ m) := by
    intro W V L m t
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) (op L)).injective
    simp only [HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
    rfl
  have haobj : ∀ {L : Scheme.{0}} (t : L ⟶ Limits.pullback U.hom U'.hom),
      (a.app (.mk (op L))).toFunctor.obj (StacksBridge.mapObj t) =
        (h.left.app (.mk (op L))).toFunctor.obj (StacksBridge.mapObj (t ≫ pr1)) :=
    fun t => congrArg (h.left.app _).toFunctor.obj (hmap pr1 t)
  have hbobj : ∀ {L : Scheme.{0}} (t : L ⟶ Limits.pullback U.hom U'.hom),
      (b.app (.mk (op L))).toFunctor.obj (StacksBridge.mapObj t) =
        (h'.left.app (.mk (op L))).toFunctor.obj (StacksBridge.mapObj (t ≫ pr2)) :=
    fun t => congrArg (h'.left.app _).toFunctor.obj (hmap pr2 t)
  have hstrU : ∀ {L : Scheme.{0}} (t : L ⟶ U.left),
      G.str ((h.left.app (.mk (op L))).toFunctor.obj (StacksBridge.mapObj t)) = t ≫ U.hom := by
    intro L t
    rw [StackOver.Hom.str_app]
    simp only [StackOver.str, HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
    rfl
  have hstrU' : ∀ {L : Scheme.{0}} (t : L ⟶ U'.left),
      G.str ((h'.left.app (.mk (op L))).toFunctor.obj (StacksBridge.mapObj t)) = t ≫ U'.hom := by
    intro L t
    rw [StackOver.Hom.str_app]
    simp only [StackOver.str, HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
    rfl
  have hab : G.str ((a.app (.mk (op _))).toFunctor.obj (StacksBridge.mapObj (𝟙 _))) =
      G.str ((b.app (.mk (op _))).toFunctor.obj (StacksBridge.mapObj (𝟙 _))) := by
    rw [haobj, hbobj, hstrU, hstrU', Category.id_comp, Category.id_comp]
    exact Limits.pullback.condition
  obtain ⟨I, f, hf, e, he⟩ :=
    exists_finite_isomScheme hG.1 hG.2.1 _ a b hab
  -- A field over which the two generic points agree.
  have hfield : ∃ (L : Scheme.{0}) (_ : IsSpecOfField L) (t₁ : L ⟶ U.left) (t₂ : L ⟶ U'.left)
      (_ : Nonempty L), (∀ l : L, t₁ l = genericPoint U.left) ∧
      Nonempty ((h.left.app (.mk (op L))).toFunctor.obj (StacksBridge.mapObj t₁) ≅
        (h'.left.app (.mk (op L))).toFunctor.obj (StacksBridge.mapObj t₂)) := by
    have heqv : ∀ {x y : StackFieldPoint G.X.toSchPseudofunctor},
        Relation.EqvGen StackPoints.Rel x y → StackPoints.Rel x y := by
      intro x y hxy
      induction hxy with
      | rel _ _ hab => exact hab
      | refl x =>
        exact StackPoints.rel_iff.mpr ⟨x.S, x.isSpecOfField, 𝟙 x.S, 𝟙 x.S, ⟨Iso.refl _⟩⟩
      | symm _ _ _ ih =>
        obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp ih
        exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩
      | trans _ _ _ _ _ ih₁ ih₂ =>
        exact StackPoints.rel_iff.mpr
          (StackPoints.rel_trans (StackPoints.rel_iff.mp ih₁) (StackPoints.rel_iff.mp ih₂))
    let x : StackFieldPoint G.X.toSchPseudofunctor :=
      ⟨Spec (U.left.residueField (genericPoint U.left)),
        ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (G.X.toSchPseudofunctor.map
          (U.left.fromSpecResidueField (genericPoint U.left)).op.toLoc).toFunctor.obj
          ((h.left.app (.mk (op U.left))).toFunctor.obj (show ULift.{1} (Discrete (U.left ⟶ U.left)) from ⟨⟨𝟙 U.left⟩⟩))⟩
    let y : StackFieldPoint G.X.toSchPseudofunctor :=
      ⟨Spec (U'.left.residueField (genericPoint U'.left)),
        ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (G.X.toSchPseudofunctor.map
          (U'.left.fromSpecResidueField (genericPoint U'.left)).op.toLoc).toFunctor.obj
          ((h'.left.app (.mk (op U'.left))).toFunctor.obj (show ULift.{1} (Discrete (U'.left ⟶ U'.left)) from ⟨⟨𝟙 U'.left⟩⟩))⟩
    have hxy : StackPoints.mk x = StackPoints.mk y := hpt
    rw [StackPoints.mk_eq_mk] at hxy
    obtain ⟨L, hL, i, j, ⟨ε⟩⟩ := StackPoints.rel_iff.mp (heqv hxy)
    have hne : Nonempty L := by
      obtain ⟨K, hK, ⟨eK⟩⟩ := hL
      let _ := hK.toField
      exact ⟨eK.inv (IsLocalRing.closedPoint K)⟩
    have hpull : ∀ {V : Scheme.{0}} (φ : StackInGroupoids.Hom (schemeStack V) G.X)
        {W : Scheme.{0}} (r : W ⟶ V) (k : L ⟶ W),
        Nonempty ((φ.app (.mk (op L))).toFunctor.obj (StacksBridge.mapObj (k ≫ r)) ≅
          (G.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
            ((G.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
              ((φ.app (.mk (op V))).toFunctor.obj (show ULift.{1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)))) := by
      intro V φ W r k
      have e₁ := StacksBridge.appCompIso φ k r
      have e₂ := StacksBridge.appCompIso φ r (𝟙 V)
      rw [Category.comp_id, StacksBridge.mapObj_eq (𝟙 V)] at e₂
      exact ⟨e₁ ≪≫ (G.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.mapIso e₂⟩
    obtain ⟨α⟩ := hpull h.left (U.left.fromSpecResidueField (genericPoint U.left)) i
    obtain ⟨β⟩ := hpull h'.left (U'.left.fromSpecResidueField (genericPoint U'.left)) j
    exact ⟨L, hL, i ≫ U.left.fromSpecResidueField _, j ≫ U'.left.fromSpecResidueField _, hne,
      fun l => U.left.fromSpecResidueField_apply _ (i l), ⟨α ≪≫ ε ≪≫ β.symm⟩⟩
  obtain ⟨L, _, t₁, t₂, ⟨l⟩, ht₁, ⟨ε⟩⟩ := hfield
  have hcomm : t₁ ≫ U.hom = t₂ ≫ U'.hom := by
    rw [← hstrU, ← hstrU']
    exact hom_eq (yoneda.obj S) (((G.toBase.app (.mk (op L))).toFunctor).mapIso ε).hom
  let t : L ⟶ Limits.pullback U.hom U'.hom := Limits.pullback.lift t₁ t₂ hcomm
  have ht1 : t ≫ pr1 = t₁ := Limits.pullback.lift_fst _ _ _
  have ht2 : t ≫ pr2 = t₂ := Limits.pullback.lift_snd _ _ _
  have ι : (a.app (.mk (op L))).toFunctor.obj (StacksBridge.mapObj t) ≅
      (b.app (.mk (op L))).toFunctor.obj (StacksBridge.mapObj t) :=
    eqToIso (by rw [haobj, ht1]) ≪≫ ε ≪≫ eqToIso (by rw [hbobj, ht2])
  -- The point of the isomorphism scheme given by this field-valued isomorphism.
  let v : (StacksBridge.isomPointwise a b).obj (op L) := ⟨t, ι⟩
  let s : L ⟶ I := e.inv.app (op L) v
  have hs : s ≫ f = t := by
    have h1 := congrArg (fun q => q.app (op L) s) he
    have h2 : e.hom.app (op L) s = v := by
      simp [s]
    change (StacksBridge.isomPointwiseToBase a b).app (op L) (e.hom.app (op L) s) = s ≫ f at h1
    rw [h2, StacksBridge.isomPointwiseToBase_app] at h1
    exact h1.symm
  have huniv : Nonempty ((a.app (.mk (op I))).toFunctor.obj (StacksBridge.mapObj f) ≅
      (b.app (.mk (op I))).toFunctor.obj (StacksBridge.mapObj f)) := by
    have h1 := congrArg (fun q => q.app (op I) (𝟙 I)) he
    change (StacksBridge.isomPointwiseToBase a b).app (op I) (e.hom.app (op I) (𝟙 I)) =
      𝟙 I ≫ f at h1
    rw [StacksBridge.isomPointwiseToBase_app, Category.id_comp] at h1
    generalize e.hom.app (op I) (𝟙 I) = w at h1
    obtain ⟨p, κ⟩ := w
    subst h1
    exact ⟨κ⟩
  obtain ⟨κ⟩ := huniv
  refine ⟨I, f, hf, s l, ?_, ⟨eqToIso (haobj f).symm ≪≫ κ ≪≫ eqToIso (hbobj f)⟩⟩
  change (s ≫ f ≫ pr1) l = genericPoint U.left
  rw [← Category.assoc, hs, ht1]
  exact ht₁ l

/-- Two projective varieties mapping to a separated DM stack whose generic points have the same
image are covered by a third projective variety, generically finite over the first, on which the
two maps to the stack agree. -/
theorem exists_common_cover_over_point (hG : IsSeparatedDMFiniteType G)
    (U U' : Over S) [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left]
    [IsProjective U.hom] [AlgebraicGeometry.IsIntegral U'.left] [IsLocallyNoetherian U'.left]
    [IsProjective U'.hom] (h : StackOver.Hom Rep(U) G) (h' : StackOver.Hom Rep(U') G)
    (hpt : StackPoints.ofScheme h.left (genericPoint U.left) =
      StackPoints.ofScheme h'.left (genericPoint U'.left))
    (d : ℕ) (hd : genericPoint U.left ∈ Chow.pointsOfDimension U.left (d : ℤ)) :
    ∃ (T : Over S) (_ : AlgebraicGeometry.IsIntegral T.left) (_ : IsLocallyNoetherian T.left)
      (_ : IsProjective T.hom) (p : T ⟶ U) (q : T ⟶ U') (_ : IsProper p.left) (_ : IsProper q.left),
      genericPoint T.left ∈ Chow.pointsOfDimension T.left (d : ℤ) ∧
      p.left (genericPoint T.left) = genericPoint U.left ∧
      Nonempty ((show (schemeStack T.left).toSchPseudofunctor ⟶ G.X.toSchPseudofunctor from
          (schemeStackMap p.left).vcomp h.left) ≅ (schemeStackMap q.left).vcomp h'.left) := by
  obtain ⟨I, f, hf, z₀, hz₀, ⟨κ⟩⟩ := exists_isom_point_over hG U U' h h' hpt
  let pr1 := Limits.pullback.fst U.hom U'.hom
  let pr2 := Limits.pullback.snd U.hom U'.hom
  have : IsProper U.hom := inferInstance
  have : IsProper U'.hom := inferInstance
  obtain ⟨z, hz, hres⟩ := exists_apply_eq_residueDegree_ne_zero (f ≫ pr1) z₀
  rw [hz₀] at hz
  let J := Scheme.IdealSheafData.vanishingIdeal (X := I) ⟨closure {z}, isClosed_closure⟩
  let i : J.subscheme ⟶ I := J.subschemeι
  have : AlgebraicGeometry.IsIntegral J.subscheme :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure_singleton z
  have hiz : i (genericPoint J.subscheme) = z :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton z
  have hsProj : AlgebraicGeometry.IsProjective (pr1 ≫ U.hom) := by
    rw [Limits.pullback.condition]
    exact projectiveMorphism_comp _ _ (isProjective_pullback_snd U'.hom inferInstance)
      inferInstance
  have hTProj : AlgebraicGeometry.IsProjective ((i ≫ f) ≫ pr1 ≫ U.hom) :=
    isProjective_finite_comp (i ≫ f) (pr1 ≫ U.hom)
  let T : Over S := Over.mk ((i ≫ f) ≫ pr1 ≫ U.hom)
  let p : T ⟶ U := Over.homMk ((i ≫ f) ≫ pr1) (by simp [T])
  let q : T ⟶ U' := Over.homMk ((i ≫ f) ≫ pr2) (by
    simp only [T, Over.mk_hom, Category.assoc]
    rw [Limits.pullback.condition])
  have hTproper : IsProper T.hom := by dsimp [T]; infer_instance
  have hT : IsLocallyNoetherian T.left :=
    LocallyOfFiniteType.isLocallyNoetherian T.hom
  have hTint : AlgebraicGeometry.IsIntegral T.left := ‹AlgebraicGeometry.IsIntegral J.subscheme›
  have hp : IsProper p.left := by dsimp [p]; infer_instance
  have hq : IsProper q.left := by dsimp [q]; infer_instance
  have hpη : p.left (genericPoint T.left) = genericPoint U.left := by
    change (f ≫ pr1) (i (genericPoint J.subscheme)) = genericPoint U.left
    rw [hiz, hz]
  refine ⟨T, hTint, hT, hTProj, p, q, hp, hq, ?_, hpη, ?_⟩
  · obtain ⟨n, hn, hnd⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp hd
    refine TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨n, ?_, hnd⟩
    let : I.Over S := ⟨(f ≫ pr1) ≫ U.hom⟩
    let : U.left.Over S := ⟨U.hom⟩
    let : J.subscheme.Over S := ⟨i ≫ (f ≫ pr1) ≫ U.hom⟩
    have : LocallyOfFiniteType (I ↘ S) :=
      inferInstanceAs (LocallyOfFiniteType ((f ≫ pr1) ≫ U.hom))
    have : LocallyOfFiniteType (U.left ↘ S) := inferInstanceAs (LocallyOfFiniteType U.hom)
    have : LocallyOfFiniteType (J.subscheme ↘ S) :=
      inferInstanceAs (LocallyOfFiniteType (i ≫ (f ≫ pr1) ≫ U.hom))
    have : (f ≫ pr1).IsOver S := ⟨rfl⟩
    have : i.IsOver S := ⟨rfl⟩
    have hsurj : Function.Surjective (i.residueFieldMap (genericPoint J.subscheme)) := by
      intro y
      obtain ⟨z', rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨w, rfl⟩ := i.stalkMap_surjective (genericPoint J.subscheme) z'
      exact ⟨IsLocalRing.residue _ w, rfl⟩
    have hi : i.residueDegree (genericPoint J.subscheme) ≠ 0 :=
      (i.residueDegree_ne_zero_iff _).mpr (RingHom.Finite.of_surjective _ hsurj)
    change Order.height (genericPoint J.subscheme) = n
    rw [← TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero ℂ i hi, hiz,
      ← TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero ℂ (f ≫ pr1)
        hres, hz]
    exact hn
  · have key : ∀ {W : Scheme.{0}} (m : T.left ⟶ W),
        ((schemeStackMap m).app (.mk (op T.left))).toFunctor.obj
            (show ULift.{1} (Discrete (T.left ⟶ T.left)) from ⟨⟨𝟙 T.left⟩⟩) =
          StacksBridge.mapObj m := by
      intro W m
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) (op T.left)).injective
      simp only [HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
      exact Category.id_comp m
    have e₁ := StacksBridge.appCompIso h.left i (f ≫ pr1)
    have e₂ := StacksBridge.appCompIso h'.left i (f ≫ pr2)
    have e : (h.left.app (.mk (op T.left))).toFunctor.obj (StacksBridge.mapObj p.left) ≅
        (h'.left.app (.mk (op T.left))).toFunctor.obj (StacksBridge.mapObj q.left) :=
      eqToIso (by simp only [p, Over.homMk_left, Category.assoc]; rfl) ≪≫ e₁ ≪≫
        (G.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.mapIso κ ≪≫ e₂.symm ≪≫
        eqToIso (by simp only [q, Over.homMk_left, Category.assoc]; rfl)
    refine ⟨(TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv T.left G.X).functor.preimageIso
      (?_ : (h.left.app (.mk (op T.left))).toFunctor.obj
          (((schemeStackMap p.left).app (.mk (op T.left))).toFunctor.obj
            (show ULift.{1} (Discrete (T.left ⟶ T.left)) from ⟨⟨𝟙 T.left⟩⟩)) ≅
        (h'.left.app (.mk (op T.left))).toFunctor.obj
          (((schemeStackMap q.left).app (.mk (op T.left))).toFunctor.obj
            (show ULift.{1} (Discrete (T.left ⟶ T.left)) from ⟨⟨𝟙 T.left⟩⟩)))⟩
    exact eqToIso (congrArg (h.left.app (.mk (op T.left))).toFunctor.obj (key p.left)) ≪≫ e ≪≫
      eqToIso (congrArg (h'.left.app (.mk (op T.left))).toFunctor.obj (key q.left)).symm

end HodgeAtoms.Stack
