module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.stalk_spectrum_reduced

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The generic fibre of a reduced etale chart over an integral dense coarse open
is reduced and locally quasi-finite; its points all represent the generic stack point. -/
@[blueprint "coarse_generic_chart_geometry"]
theorem coarseGenericChart_geometry {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (V : IntegralClosedSubstack X)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (U B : Scheme.{u}) (s : U ⟶ B) (hU : IsReduced U) (hB : IsIntegral B)
    (j : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hj : (@IsOpenImmersion).presheaf j) (hdj : DenseRange (Points.map j))
    (a : StackInGroupoids.Hom (schemeStack U) V.W.toStack)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hco : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map s ≫ j)))) :
    let t := B.fromSpecStalk (genericPoint B)
    IsReduced (Limits.pullback s t) ∧
      LocallyQuasiFinite (Limits.pullback.snd s t) ∧
      ∀ y : (Limits.pullback (C := Scheme.{u}) s t),
        let r := (HodgeAtoms.schemeStackMap
          ((Limits.pullback s t).fromSpecResidueField y ≫ Limits.pullback.fst s t)).vcomp a
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L)
          (i : L ⟶ Spec ((Limits.pullback s t).residueField y))
          (j : L ⟶ Spec (CommRingCat.of F)),
          Nonempty (((r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk i))) ≅
            ((rV.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk j)))) := by
  have : IsIntegral B := hB
  have : IsReduced U := hU
  refine ⟨HodgeAtoms.isReduced_pullback_fromSpecStalk s (genericPoint B), ?_⟩
  classical
  generalize hselected : selectedCoarseDenseAffineOpen X V = data at j hco
  obtain ⟨M, π, A, jA, hDM, hSep, hFT, hCoarse, hA⟩ := data
  obtain ⟨e, he⟩ := coarseMap_pointsHomeomorph_overBase
    (V.W.toStackOver X) hDM hSep hFT M.left π.left hCoarse
  let e : StackPoints V.W.toStack ≃ₜ StackPoints (ofAlgSpace M.left) := e
  have he : ∀ b : StackFieldPoint V.W.toStack.toSchPseudofunctor,
      e (Quot.mk _ b) = (Quot.mk _ ⟨b.S, b.isSpecOfField,
        (π.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩ : StackPoints (ofAlgSpace M.left)) := he
  obtain ⟨q, hq⟩ := points_space_agreement_homeomorph M.left
  let q : Points M.left.obj ≃ₜ StackPoints (ofAlgSpace M.left) := q
  have hq : ∀ b : FieldPoint M.left.obj,
      q (Points.mk b) = (Quot.mk _ ⟨b.S, b.isSpecOfField,
        ULift.up (Discrete.mk b.x)⟩ : StackPoints (ofAlgSpace M.left)) := hq
  have hpoint (x : U) :
      e (StackPoints.ofScheme (X := V.W.toStack) a x) = q (Points.map j (schemePoint B (s x))) := by
    obtain ⟨m⟩ := hco
    rw [StackPoints.ofScheme_eq_ofObj a x, StackPoints.ofObj_eq_quot_mk, he]
    rw [← schemePoint_map s x, ← pointsMap_comp, schemePoint_eq, Points.map_mk, hq]
    apply Quot.sound
    refine ⟨Spec (U.residueField x),
      ⟨U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    apply ((ofAlgSpace M.left).toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
    let idU : (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) := ⟨⟨𝟙 U⟩⟩
    let c := U.fromSpecResidueField x
    let z : (schemeStack U).toSchPseudofunctor.obj (.mk (op (Spec (U.residueField x)))) :=
      ⟨⟨c⟩⟩
    have hz : ((schemeStack U).toSchPseudofunctor.map c.op.toLoc).toFunctor.obj idU = z := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) _).injective
      exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
        (P := yoneda.obj U) c.op.toLoc idU).trans (Category.comp_id c)
    let en := (Cat.Hom.toNatIso (a.naturality c.op.toLoc)).app idU
    let em := asIso ((m.app (.mk (op (Spec (U.residueField x))))).toNatTrans.app z)
    exact (π.left.app _).toFunctor.mapIso (en.symm ≪≫
      (a.app _).toFunctor.mapIso (eqToIso hz)) ≪≫ em
  have hgenB : IsGenericPoint (schemePoint B (genericPoint B)) Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro p
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    obtain ⟨b, rfl⟩ := Points.exists_rep p
    obtain ⟨l⟩ := (isSpecOfField_subsingleton b.isSpecOfField).2
    let f : b.S ⟶ B := b.x
    have hb : Points.mk b = schemePoint B (f l) := by
      rw [← schemePoint_map f l, schemePoint_eq, Points.map_mk]
      exact Points.sound ⟨Spec (b.S.residueField l),
        ⟨b.S.residueField l, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        b.S.fromSpecResidueField l, 𝟙 _, by simp [f]⟩
    rw [hb]
    rw [specializes_iff_forall_open]
    intro O hO hx
    have hopen : IsOpen (schemePoint B ⁻¹' O) := by
      have h := isOpen_iSup_iff.mp (isOpen_iSup_iff.mp hO B) (𝟙 (yoneda.obj B))
      rw [isOpen_coinduced] at h
      have hid : (fun y => Points.map (𝟙 (yoneda.obj B)) (schemePoint B y)) =
          schemePoint B := funext fun y => pointsMap_id _ _
      rwa [hid] at h
    exact ((genericPoint_spec B).specializes (Set.mem_univ (f l))).mem_open hopen hx
  have hgenM : IsGenericPoint (Points.map j (schemePoint B (genericPoint B))) Set.univ := by
    have hg := hgenB.image (pointsMap_continuous j)
    rwa [Set.image_univ, hdj.closure_eq] at hg
  have hgstack (x : U) (hsx : s x = genericPoint B) :
      IsGenericPoint (StackPoints.ofScheme (X := V.W.toStack) a x) Set.univ := by
    have hqgen := hgenM.image q.continuous
    rw [Set.image_univ, q.surjective.range_eq, closure_univ] at hqgen
    have hegen := hqgen.image e.symm.continuous
    rw [Set.image_univ, e.symm.surjective.range_eq, closure_univ] at hegen
    have hp : e.symm (q (Points.map j (schemePoint B (genericPoint B)))) =
        StackPoints.ofScheme (X := V.W.toStack) a x := by
      apply e.injective
      rw [e.apply_symm_apply, hpoint, hsx]
    exact hp ▸ hegen
  refine ⟨?_, ?_⟩
  · let τ : M.left.obj ⟶ yoneda.obj (Spec (CommRingCat.of K)) := M.hom.hom
    let b : B ⟶ Spec (CommRingCat.of K) := yoneda.preimage (j ≫ τ)
    have hb : yoneda.map b = j ≫ τ := yoneda.map_preimage _
    let idU : (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) := ⟨⟨𝟙 U⟩⟩
    let o := (a.app (.mk (op U))).toFunctor.obj idU
    have hstr : s ≫ b = (V.W.toStackOver X).str o := by
      rw [← π.str_app U o]
      have hbase : (StackOver.ofAlgSpace M).str
          ((π.left.app (.mk (op U))).toFunctor.obj o) =
          τ.app (op U) (pt M.left.obj ((π.left.app (.mk (op U))).toFunctor.obj o)) :=
        StackOver.ofAlgSpace_str M _
      apply Eq.trans ?_ hbase.symm
      obtain ⟨m⟩ := hco
      have helem := hom_eq M.left.obj (((m.app (.mk (op U))).toNatTrans.app idU))
      have ho : pt M.left.obj ((π.left.app (.mk (op U))).toFunctor.obj o) = j.app (op U) s := by
        have happ : pt M.left.obj
            (((ofPresheafHom (yoneda.map s ≫ j)).app (.mk (op U))).toFunctor.obj idU) =
            (yoneda.map s ≫ j).app (op U) (𝟙 U) :=
          Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj (yoneda.map s ≫ j) idU
        have hcomp : ((a.vcomp π.left).app (.mk (op U))).toFunctor.obj idU =
            (π.left.app (.mk (op U))).toFunctor.obj ((a.app (.mk (op U))).toFunctor.obj idU) := by
          rfl
        have helem' := (congrArg (pt M.left.obj) hcomp.symm).trans helem
        simpa only [o, NatTrans.comp_app, yoneda_map_app, TypeCat.ofHom_apply,
          types_comp_apply, Category.id_comp] using helem'.trans happ
      rw [ho]
      calc
        s ≫ b = yonedaEquiv ((yoneda.map s ≫ j) ≫ τ) := by
          rw [Category.assoc, ← hb, ← yoneda.map_comp, yonedaEquiv_yoneda_map]
        _ = τ.app (op U) (j.app (op U) s) := by
          rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    have hlft := chart_locallyOfFiniteType (V.W.toStackOver X) hFT U a ha
    have : LocallyOfFiniteType (s ≫ b) := hstr.symm ▸ hlft
    have : LocallyOfFiniteType s := locallyOfFiniteType_of_comp s b
    have : IsZariskiLocalAtSource @LocallyQuasiFinite :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyQuasiFinite)
    have hqs : LocallyQuasiFinite s := by
      apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyQuasiFinite) U.affineCover).mpr
      intro i
      let c := U.affineCover.f i
      apply LocallyQuasiFinite.of_finite_preimage_singleton (c ≫ s)
      intro z
      by_cases hn : ((c ≫ s) ⁻¹' {z}).Nonempty
      · obtain ⟨x, hx⟩ := hn
        have hc : IsOpenImmersion c := U.affineCover.map_prop i
        let W := c.opensRange
        have hW : IsCompact (W : Set U) := (isAffineOpen_opensRange c).isCompact
        have hfinite : {u : U | u ∈ W ∧ StackPoints.ofScheme (X := V.W.toStack) a u =
            StackPoints.ofScheme (X := V.W.toStack) a (c x)}.Finite :=
          etaleAtlas_fibre_inter_finite (V.W.toStackOver X)
            ⟨hDM, hSep, hFT⟩ a ha W hW (StackPoints.ofScheme (X := V.W.toStack) a (c x))
        apply (hfinite.preimage c.isOpenEmbedding.injective.injOn).subset
        intro v hv
        refine ⟨⟨v, rfl⟩, ?_⟩
        apply e.injective
        rw [hpoint (c v), hpoint (c x)]
        have hv' : s (c v) = z := hv
        have hx' : s (c x) = z := hx
        rw [hv', hx']
      · exact Set.not_nonempty_iff_eq_empty.mp hn ▸ Set.finite_empty
    have : LocallyQuasiFinite s := hqs
    infer_instance
  · intro y
    dsimp only
    let T := Limits.pullback s (B.fromSpecStalk (genericPoint B))
    let f : Spec (T.residueField y) ⟶ U :=
      T.fromSpecResidueField y ≫ Limits.pullback.fst s (B.fromSpecStalk (genericPoint B))
    let r := (HodgeAtoms.schemeStackMap f).vcomp a
    have hxy : StackPoints.ofScheme (X := V.W.toStack) r (IsLocalRing.closedPoint (T.residueField y)) =
        StackPoints.ofScheme (X := V.W.toStack) rV (IsLocalRing.closedPoint F) := by
      dsimp only [r]
      rw [HodgeAtoms.schemeStackMap_def]
      apply Eq.trans (StackPoints.ofScheme_precomp a f (IsLocalRing.closedPoint (T.residueField y)))
      have hsx : s (f (IsLocalRing.closedPoint (T.residueField y))) = genericPoint B := by
        have hf : f (IsLocalRing.closedPoint (T.residueField y)) =
            Limits.pullback.fst s (B.fromSpecStalk (genericPoint B)) y :=
          (Scheme.Hom.comp_apply (T.fromSpecResidueField y)
            (Limits.pullback.fst s (B.fromSpecStalk (genericPoint B))) _).trans
            (congrArg (Limits.pullback.fst s (B.fromSpecStalk (genericPoint B)))
              (Scheme.fromSpecResidueField_apply y _))
        have hc := congrArg (fun g : T ⟶ B => g y)
          (Limits.pullback.condition (f := s) (g := B.fromSpecStalk (genericPoint B)))
        simp only [Scheme.Hom.comp_apply] at hc
        exact (congrArg s hf).trans
          (hc.trans (eq_genericPoint_of_mem_range_fromSpecStalk ⟨_, rfl⟩))
      exact stackPoints_generic_eq_qs_base (V.W.toStackOver X) ⟨hDM, hSep, hFT⟩
        _ _ (hgstack _ hsx) hgen
    obtain ⟨L, hL, i, j, _, _, hi⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint r rV
        (IsLocalRing.closedPoint (T.residueField y)) (IsLocalRing.closedPoint F) hxy
    exact ⟨L, hL, i, j, hi⟩

end HodgeAtoms.Stack
