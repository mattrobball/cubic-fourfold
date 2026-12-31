module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition.dimension_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.prestable_curve_stack_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_scheme_smooth_pure_dim
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.dm_etale_atlas_criterion.etale_family_covering_stack_points_is_dm
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fibre_dimension_helpers
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.AffineLineExample
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.Topology.KrullDimension.Local
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Stacks' local Krull dimension and TauCeti's agree: both are the infimum of the
dimensions of open neighbourhoods. -/
private lemma dimAt_stacks_eq_tauceti {X : Type*} [TopologicalSpace X] (x : X) :
    Stacks.topologicalKrullDimAt X x = TauCeti.topologicalKrullDimAt X x := by
  rw [TauCeti.topologicalKrullDimAt_eq_iInf]
  apply le_antisymm
  · refine le_iInf fun ⟨U, hUo, hxU⟩ => ?_
    exact iInf_le_of_le ⟨U, hxU, hUo⟩ le_rfl
  · refine le_iInf fun ⟨U, hxU, hUo⟩ => ?_
    exact iInf_le_of_le ⟨U, hUo, hxU⟩ le_rfl

/-- Uniqueness of representing objects: any two universal stable genus-zero `r`-marked
curve families over the same base scheme are isomorphic over the base. -/
private lemma univIso {S : Scheme.{u}} {N P : Over S} {r : ℕ} (V : universalStableMarkedCurve N r)
    (W : universalStableMarkedCurve P r) : Nonempty (N ≅ P) := by
  obtain ⟨α, ⟨eα⟩, -⟩ := V.existsUnique_classifyingMap P W.family
  obtain ⟨β, ⟨eβ⟩, -⟩ := W.existsUnique_classifyingMap N V.family
  have hβα : β ≫ α = 𝟙 N := by
    obtain ⟨c, -, hc⟩ := V.existsUnique_classifyingMap N V.family
    have ecomp : Nonempty (V.family ≅
        ((stableMapSlicePseudofunctor (𝟙 S) r).map (β ≫ α).op.toLoc).toFunctor.obj
          V.family) :=
      ⟨eβ ≪≫ ((stableMapSlicePseudofunctor (𝟙 S) r).map β.op.toLoc).toFunctor.mapIso eα ≪≫
        ((Cat.Hom.toNatIso ((stableMapSlicePseudofunctor (𝟙 S) r).mapComp'
          α.op.toLoc β.op.toLoc (β ≫ α).op.toLoc)).app V.family).symm⟩
    have eid : Nonempty (V.family ≅
        ((stableMapSlicePseudofunctor (𝟙 S) r).map (𝟙 N).op.toLoc).toFunctor.obj
          V.family) :=
      ⟨((Cat.Hom.toNatIso ((stableMapSlicePseudofunctor (𝟙 S) r).mapId
        (LocallyDiscrete.mk (op N)))).app V.family).symm⟩
    exact (hc _ ecomp).trans (hc _ eid).symm
  have hαβ : α ≫ β = 𝟙 P := by
    obtain ⟨c, -, hc⟩ := W.existsUnique_classifyingMap P W.family
    have ecomp : Nonempty (W.family ≅
        ((stableMapSlicePseudofunctor (𝟙 S) r).map (α ≫ β).op.toLoc).toFunctor.obj
          W.family) :=
      ⟨eα ≪≫ ((stableMapSlicePseudofunctor (𝟙 S) r).map α.op.toLoc).toFunctor.mapIso eβ ≪≫
        ((Cat.Hom.toNatIso ((stableMapSlicePseudofunctor (𝟙 S) r).mapComp'
          β.op.toLoc α.op.toLoc (α ≫ β).op.toLoc)).app W.family).symm⟩
    have eid : Nonempty (W.family ≅
        ((stableMapSlicePseudofunctor (𝟙 S) r).map (𝟙 P).op.toLoc).toFunctor.obj
          W.family) :=
      ⟨((Cat.Hom.toNatIso ((stableMapSlicePseudofunctor (𝟙 S) r).mapId
        (LocallyDiscrete.mk (op P)))).app W.family).symm⟩
    exact (hc _ ecomp).trans (hc _ eid).symm
  exact ⟨⟨β, α, hβα, hαβ⟩⟩

/-- The fine moduli scheme of stable genus-zero `r`-marked curves (`r ≥ 3`) is smooth of relative
dimension `r - 3` over its base (Knudsen, Math. Scand. 52 (1983), Theorem 2.7, over `Spec ℤ`,
base changed to `S`; `r = 3` gives `M = S`). -/
@[blueprint "stable_marked_curve_scheme_smooth"]
theorem stableMarkedCurveScheme_smooth {S : Scheme.{u}} (r : ℕ) (hr : 3 ≤ r)
    (M : Over S) (U : universalStableMarkedCurve M r) :
    SmoothOfRelativeDimension (r - 3) M.hom := by
  classical
  -- The diagonal atlas of the prestable stack over `S`, with stable charts `Mdl m`.
  obtain ⟨hG, hS, hAlg, -, Mdl, q, hq, hfL, -, A, eAtlas, he, -⟩ :=
    diagonalAndMarkedAtlas S r
  let B : StackOver S := StackOver.ofSlice (prestableCurveStack r S) hG hS
  obtain ⟨-, hqbase0, U0, -⟩ := hq ⟨0, hr⟩
  -- Uniqueness of representing objects: `M` is isomorphic over `S` to the `m = 0` chart.
  obtain ⟨e⟩ := univIso U U0
  haveI : IsIso e.hom.left :=
    ⟨e.inv.left,
      congrArg (fun f : M ⟶ M => f.left) e.hom_inv_id,
      congrArg (fun f : (Mdl ⟨0, hr⟩) ⟶ (Mdl ⟨0, hr⟩) => f.left) e.inv_hom_id⟩
  -- The prestable stack is smooth over `S` (nodal deformations), hence so is every atlas.
  have hSmB : IsSmoothOver B := prestableCurveStack_smooth r hG hS
  have hAtlasSmooth : Smooth (B.atlasStr A) :=
    (isSmoothOver_iff_forall_atlas B hAlg).mp hSmB A
  -- Structure maps along morphisms and along the atlas map.
  have str_eq_of_hom : ∀ {T : Scheme.{u}}
      {x x' : B.X.toSchPseudofunctor.obj (.mk (op T))} (φ : x ⟶ x'),
      B.str x = B.str x' := by
    intro T x x' φ
    exact hom_eq (yoneda.obj S) ((B.toBase.app (.mk (op T))).toFunctor.map φ)
  have str_pullback : ∀ {U' W : Scheme.{u}} (f : U' ⟶ W)
      (x : B.X.toSchPseudofunctor.obj (.mk (op W))),
      B.str ((B.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) =
        f ≫ B.str x := by
    intro U' W f x
    have hnat := (Cat.Hom.toNatIso (B.toBase.naturality f.op.toLoc)).hom.app x
    exact hom_eq (yoneda.obj S) hnat
  have str_atlasMap : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      B.str ((A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ B.atlasStr A := by
    intro T h
    let x : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)) :=
      show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩
    let x₀ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op A.U)) :=
      show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩
    have e : x ⟶ ((schemeStack A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj x₀ :=
      homOfEq (yoneda.obj A.U) (Category.comp_id h).symm
    refine (str_eq_of_hom ((A.map.app (.mk (op T))).toFunctor.map e)).trans ?_
    refine (str_eq_of_hom ((Cat.Hom.toNatIso (A.map.naturality h.op.toLoc)).hom.app _)).trans ?_
    exact str_pullback h _
  -- The `m = 0` chart is over `S` through the atlas structure map.
  have hstr_q : B.str (((q ⟨0, hr⟩).app (.mk (op (Mdl ⟨0, hr⟩).left))).toFunctor.obj
      (show ULift.{u + 1} (Discrete ((Mdl ⟨0, hr⟩).left ⟶ (Mdl ⟨0, hr⟩).left))
        from ⟨⟨𝟙 _⟩⟩)) = (Mdl ⟨0, hr⟩).hom := by
    let φ : yoneda.obj (Mdl ⟨0, hr⟩).left ⟶ yoneda.obj S :=
      homOfStrongTrans ((q ⟨0, hr⟩).vcomp B.toBase)
    have hφeq : φ = yoneda.map (Mdl ⟨0, hr⟩).hom := hqbase0
    have hφ : (yoneda.map (yoneda.preimage φ)).app (op (Mdl ⟨0, hr⟩).left)
        (𝟙 (Mdl ⟨0, hr⟩).left) =
        φ.app (op (Mdl ⟨0, hr⟩).left) (𝟙 (Mdl ⟨0, hr⟩).left) :=
      congrArg (fun ψ : yoneda.obj (Mdl ⟨0, hr⟩).left ⟶ yoneda.obj S =>
        ψ.app (op (Mdl ⟨0, hr⟩).left) (𝟙 (Mdl ⟨0, hr⟩).left)) (yoneda.map_preimage φ)
    have hpre : yoneda.preimage φ = (Mdl ⟨0, hr⟩).hom := by
      rw [hφeq, Functor.preimage_map]
    change φ.app (op (Mdl ⟨0, hr⟩).left) (𝟙 (Mdl ⟨0, hr⟩).left) = (Mdl ⟨0, hr⟩).hom
    rw [← hφ, hpre]
    exact Category.id_comp (Mdl ⟨0, hr⟩).hom
  have hfac : (Mdl ⟨0, hr⟩).hom =
      (Sigma.ι (fun j => (Mdl j).left) ⟨0, hr⟩ ≫ eAtlas.hom) ≫ B.atlasStr A := by
    rw [← hstr_q]
    refine (str_eq_of_hom (he ⟨0, hr⟩).some.hom).symm.trans ?_
    exact str_atlasMap (Mdl ⟨0, hr⟩).left
      (Sigma.ι (fun j => (Mdl j).left) ⟨0, hr⟩ ≫ eAtlas.hom)
  have hSmoothM0 : Smooth (Mdl ⟨0, hr⟩).hom := by
    rw [hfac]
    haveI : IsOpenImmersion (Sigma.ι (fun j => (Mdl j).left) ⟨0, hr⟩) := inferInstance
    haveI : IsOpenImmersion eAtlas.hom := IsOpenImmersion.of_isIso _
    haveI : Smooth (B.atlasStr A) := hAtlasSmooth
    infer_instance
  -- Relative dimension `r - 3`: pure relative dimension of the chart over `S`.
  have hPure : TauCeti.AlgebraicGeometry.PureRelativeDimension (r - 3)
      (Mdl ⟨0, hr⟩).hom := by
    classical
    set f := (Mdl ⟨0, hr⟩).hom with hf
    -- The stable model over `Spec ℤ`, base changed to `S`, is obtained from the chart by the
    -- universal property; transfer the pullback square to the chart itself.
    have hZ := stableMarkedCurveSchemes.{u} r hr
    obtain ⟨Zmod, -, UZ, hB⟩ := hZ
    obtain ⟨PS, -, WS, pS, -, -, hpS, -, -, -, -, -⟩ := hB S
    obtain ⟨eS⟩ := univIso U0 WS
    haveI : IsIso eS.hom.left :=
      ⟨eS.inv.left,
        congrArg (fun g : (Mdl ⟨0, hr⟩) ⟶ (Mdl ⟨0, hr⟩) => g.left) eS.hom_inv_id,
        congrArg (fun g : PS ⟶ PS => g.left) eS.inv_hom_id⟩
    have hPS := (IsPullback.of_horiz_isIso
      (CommSq.mk (by rw [Category.comp_id]; exact Over.w eS.hom) :
        CommSq eS.hom.left (Mdl ⟨0, hr⟩).hom PS.hom (𝟙 S))).paste_horiz hpS
    rw [Category.id_comp] at hPS
    -- The local Krull dimension of every fiber at every point equals `r - 3`.
    have hdimpoint : ∀ (z : (Mdl ⟨0, hr⟩).left) {y : S} (v : f.fiber y) (hz : f z = y)
        (hv : f.fiberι y v = z),
        TauCeti.topologicalKrullDimAt (f.fiber y) v = ((r - 3 : ℕ∞) : WithBot ℕ∞) := by
      intro z y v hz hv
      subst hz
      have hv' : v = f.asFiber z := (f.fiberι (f z)).isEmbedding.injective
        (hv.trans (Scheme.Hom.fiberι_asFiber f z).symm)
      rw [hv']
      -- Lift `z` to a geometric point of an algebraically closed field.
      let L : Type u := AlgebraicClosure ↥((Mdl ⟨0, hr⟩).left.residueField z)
      let cL : ↥(Spec (CommRingCat.of L)) := IsLocalRing.closedPoint L
      haveI := Stacks.AlgebraicGeometry.isLocallyNoetherian_Spec_of_field L
      let tL : Spec (CommRingCat.of L) ⟶ (Mdl ⟨0, hr⟩).left :=
        Spec.map (CommRingCat.ofHom
          (algebraMap ↥((Mdl ⟨0, hr⟩).left.residueField z) L)) ≫
          (Mdl ⟨0, hr⟩).left.fromSpecResidueField z
      let l : Spec (CommRingCat.of L) ⟶ S := tL ≫ f
      let w : Spec (CommRingCat.of L) ⟶ Limits.pullback f l :=
        Limits.pullback.lift tL (𝟙 _) (Category.id_comp (tL ≫ f)).symm
      have hw_fst : w ≫ Limits.pullback.fst f l = tL :=
        Limits.pullback.lift_fst _ _ _
      have hw_snd : w ≫ Limits.pullback.snd f l = 𝟙 _ :=
        Limits.pullback.lift_snd _ _ _
      have htL_base : tL.base cL = z :=
        Scheme.fromSpecResidueField_apply z _
      -- The `Spec (CommRingCat.of L)`-copy of the moduli problem, and the stable chart over it.
      obtain ⟨hGL, hSL, hAlgL, -, MdlL, qL, hqL, hfLK, -, AL, eAL, heL, -⟩ :=
        diagonalAndMarkedAtlas (Spec (CommRingCat.of L)) r
      let BL : StackOver (Spec (CommRingCat.of L)) :=
        StackOver.ofSlice (prestableCurveStack r (Spec (CommRingCat.of L))) hGL hSL
      obtain ⟨PK, -, WK, pK, -, -, hpK, -, -, -, -, -⟩ := hB (Spec (CommRingCat.of L))
      obtain ⟨UK0, -⟩ := (hqL ⟨0, hr⟩).2.2
      obtain ⟨eK⟩ := univIso UK0 WK
      haveI : IsIso eK.hom.left :=
        ⟨eK.inv.left,
          congrArg (fun g : (MdlL ⟨0, hr⟩) ⟶ (MdlL ⟨0, hr⟩) => g.left) eK.hom_inv_id,
          congrArg (fun g : PK ⟶ PK => g.left) eK.inv_hom_id⟩
      have hPK := (IsPullback.of_horiz_isIso
        (CommSq.mk (by rw [Category.comp_id]; exact Over.w eK.hom) :
          CommSq eK.hom.left (MdlL ⟨0, hr⟩).hom PK.hom (𝟙 (Spec (CommRingCat.of L))))).paste_horiz hpK
      rw [Category.id_comp] at hPK
      have hZBK : specULiftZIsTerminal.from (Spec (CommRingCat.of L)) =
          l ≫ specULiftZIsTerminal.from S :=
        (IsTerminal.comp_from specULiftZIsTerminal l).symm
      rw [hZBK] at hPK
      have hPULL := IsPullback.of_right' hPK hPS
      have hinv_snd : hPULL.isoPullback.inv ≫ (MdlL ⟨0, hr⟩).hom =
          Limits.pullback.snd f l := by
        have e : hPULL.isoPullback.inv ≫ (MdlL ⟨0, hr⟩).hom =
            hPULL.isoPullback.inv ≫
              (hPULL.isoPullback.hom ≫ Limits.pullback.snd f l) :=
          congrArg (fun g => hPULL.isoPullback.inv ≫ g) hPULL.isoPullback_hom_snd.symm
        rw [e, ← Category.assoc, hPULL.isoPullback.inv_hom_id, Category.id_comp]
      set c : Spec (CommRingCat.of L) ⟶ (MdlL ⟨0, hr⟩).left :=
        w ≫ hPULL.isoPullback.inv with hc
      have hc_over : c ≫ (MdlL ⟨0, hr⟩).hom = 𝟙 (Spec (CommRingCat.of L)) := by
        have e1 : c ≫ (MdlL ⟨0, hr⟩).hom =
            w ≫ (hPULL.isoPullback.inv ≫ (MdlL ⟨0, hr⟩).hom) := by
          rw [hc]; exact (Category.assoc w _ _).symm
        rw [e1, hinv_snd]
        exact hw_snd
      -- The open immersion of the `m = 0` chart into the atlas, and `u`.
      let ι' : (MdlL ⟨0, hr⟩).left ⟶ AL.U :=
        Sigma.ι (fun j => (MdlL j).left) ⟨0, hr⟩ ≫ eAL.hom
      haveI : IsOpenImmersion (Sigma.ι (fun j => (MdlL j).left) ⟨0, hr⟩) := inferInstance
      haveI : IsIso eAL.hom := eAL.isIso_hom
      haveI : IsOpenImmersion eAL.hom := IsOpenImmersion.of_isIso _
      let u : Spec (CommRingCat.of L) ⟶ AL.U := c ≫ ι'
      -- The family classified by `a`, and its universal property applied to the chart.
      let a := ((qL ⟨0, hr⟩).app (.mk (op (Spec (CommRingCat.of L))))).toFunctor.obj ⟨⟨c⟩⟩
      let x : (markedCurveStack r).obj ⟨op (Over.mk (SliceExtension.g a)).left⟩ :=
        (SliceExtension.base_eq a).symm ▸ a.1.fiber
      obtain ⟨t, ⟨ht⟩, Q, hQsm, hQlfp, hH⟩ :=
        hfLK ⟨0, hr⟩ (Over.mk (SliceExtension.g a)) x
      let xG : GeometricPoint BL.X := ⟨L, t⟩
      let ht' : (t.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor.obj ⟨⟨𝟙 _⟩⟩ ≅ a :=
        SliceExtension.mk_eta a ▸ ht
      -- Transport `a` along the atlas maps: `(AL.map.app K).obj ⟨⟨u⟩⟩`.
      let iso₁ := (Cat.Hom.toNatIso (AL.map.naturality c.op.toLoc)).app ⟨⟨ι'⟩⟩
      let iso₂ := (BL.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.mapIso (heL ⟨0, hr⟩).some
      let iso₃ := (Cat.Hom.toNatIso ((qL ⟨0, hr⟩).naturality c.op.toLoc)).app ⟨⟨𝟙 (MdlL ⟨0, hr⟩).left⟩⟩
      let iso₄ := ((qL ⟨0, hr⟩).app (.mk (op (Spec (CommRingCat.of L))))).toFunctor.mapIso
        (eqToIso (congrArg (fun g : Spec (CommRingCat.of L) ⟶ (MdlL ⟨0, hr⟩).left =>
          (⟨⟨g⟩⟩ : ULift (Discrete
            (Spec (CommRingCat.of L) ⟶ (MdlL ⟨0, hr⟩).left)))) (Category.comp_id c)))
      let hPS' : (AL.map.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor.obj ⟨⟨u⟩⟩ ≅ a :=
        iso₁ ≪≫ iso₂ ≪≫ iso₃.symm ≪≫ iso₄
      let φ : (AL.map.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor.obj ⟨⟨u⟩⟩ ≅
          (xG.point.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor.obj ⟨⟨𝟙 _⟩⟩ :=
        hPS' ≪≫ ht'.symm
      -- Nodal deformations: the prestable stack over `L` is smooth, and its geometric fibres
      -- have dimension `r - 3` (used for the comparison and the lift at the end).
      have hSmBL : IsSmoothOver BL := prestableCurveStack_smooth r _ _
      have hAtlasSmoothBL : Smooth (BL.atlasStr AL) :=
        (isSmoothOver_iff_forall_atlas BL hAlgL).mp hSmBL AL
      haveI := hAtlasSmoothBL
      have hdim : HasDimensionAt BL xG ((r : ℤ) - 3) :=
        prestableCurveStack_relativeDimension r L _ _ xG
      -- `R`, the representation of the fibre of the atlas over `xG`, with its smooth
      -- `L`-structure.
      obtain ⟨R, hR⟩ := AL.isSmooth.2.2 (Spec (CommRingCat.of L)) xG.point
      obtain ⟨ρ, hρ⟩ := hR
      have _ := hρ
      have _ := R.isEquivalence (op (Spec (CommRingCat.of L)))
      -- The point of `R.space` corresponding to `(u, 𝟙, φ)`.
      let c₀ : Limits.CategoricalPullback
          (AL.map.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor
          (xG.point.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor :=
        ⟨⟨⟨u⟩⟩, ⟨⟨𝟙 _⟩⟩, φ⟩
      let ξ₀ := (R.equiv (op (Spec (CommRingCat.of L)))).asEquivalence.inverse.obj c₀
      let ξ : R.space.obj (op (Spec (CommRingCat.of L))) :=
        Pseudofunctor.ofPresheaf.objEquiv (P := R.space) _ ξ₀
      have hξ_iso : Nonempty ((R.equiv (op (Spec (CommRingCat.of L)))).obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := R.space)
            (op (Spec (CommRingCat.of L)))).symm ξ) ≅ c₀) :=
        ⟨(R.equiv (op (Spec (CommRingCat.of L)))).asEquivalence.counitIso.app c₀⟩
      -- The `m = 0`-space's étale presentation is étale over `Spec L` (smooth of relative
      -- dimension `0`).
      obtain ⟨π, hπ⟩ := hQsm
      let qπ := yoneda.preimage (π.a ≫ Q.toBase)
      have hiff := AlgebraicGeometry.Etale.iff_smoothOfRelativeDimension_zero (f := qπ)
      have hEt_q : Etale qπ := hiff.mpr hπ
      haveI := hEt_q
      -- The open immersion `ι'` induces a comparison of the representing spaces.
      have heq :
          (Pseudofunctor.yonedaEquiv.{u + 1} (F := BL.X.toSchPseudofunctor)
            (X := (MdlL ⟨0, hr⟩).left)).functor.obj
            (Pseudofunctor.ofPresheafMap (yoneda.map ι') ≫ AL.map) =
          (AL.map.app (.mk (op (MdlL ⟨0, hr⟩).left))).toFunctor.obj ⟨⟨ι'⟩⟩ := by
        show (AL.map.app (.mk (op (MdlL ⟨0, hr⟩).left))).toFunctor.obj
            ⟨⟨𝟙 _ ≫ ι'⟩⟩ = _
        rw [Category.id_comp]
      let α :=
        (Pseudofunctor.yonedaEquiv.{u + 1} (F := BL.X.toSchPseudofunctor)
          (X := (MdlL ⟨0, hr⟩).left)).fullyFaithfulFunctor.preimageIso
            (eqToIso heq ≪≫ (heL ⟨0, hr⟩).some)
      obtain ⟨j, hjb, hpb⟩ :=
        exists_spaceRep_pullback_open ι' AL.map (qL ⟨0, hr⟩) xG.point α R Q
      -- `j` is étale (base change of the open immersion `ι'` to the representing spaces).
      have hι'_open : MorphismProperty.presheaf @IsOpenImmersion (yoneda.map ι') :=
        MorphismProperty.relative_map (F := yoneda) (P := @IsOpenImmersion.{u})
          (show IsOpenImmersion ι' from inferInstance)
      have hj_open : MorphismProperty.presheaf @IsOpenImmersion j := by
        have hbase : (MorphismProperty.presheaf @IsOpenImmersion.{u}).IsStableUnderBaseChange :=
          MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
            (P := @IsOpenImmersion.{u})
        exact MorphismProperty.of_isPullback (P := MorphismProperty.presheaf @IsOpenImmersion.{u})
          hpb.flip hι'_open
      have hj_et : MorphismProperty.presheaf @Etale j :=
        ⟨hj_open.rep, fun {a} {b} g f₁ f₂ sq => by
          have hof : IsOpenImmersion f₂ :=
            hj_open.property (a := a) (b := b) g f₁ f₂ sq
          infer_instance⟩
      have hcomp' : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
        MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
      have he : MorphismProperty.presheaf @Etale (π.a ≫ j) :=
        MorphismProperty.comp_mem _ _ _ π.isEtaleAtlas.etale hj_et
      -- The point of `R.space` as a morphism of stacks from `h_K`.
      let ξh : yoneda.obj (Spec (CommRingCat.of L)) ⟶ R.space := yonedaEquiv.symm ξ
      have hsrc : ξh ≫ R.toSource = yoneda.map c ≫ yoneda.map ι' := by
        rw [← Functor.map_comp]
        apply yonedaEquiv.injective
        rw [yonedaEquiv_yoneda_map, yonedaEquiv_apply]
        show (R.toSource.app (op (Spec (CommRingCat.of L))))
            (ξh.app (op (Spec (CommRingCat.of L))) (𝟙 _)) = u
        have hξh : ξh.app (op (Spec (CommRingCat.of L))) (𝟙 _) = ξ :=
          (yonedaEquiv_apply ξh).symm.trans (Equiv.apply_symm_apply yonedaEquiv ξ)
        rw [hξh, SpaceRep.toSource_app]
        obtain ⟨i⟩ := hξ_iso
        have h2 := Pseudofunctor.ofPresheaf.eq_of_hom i.hom.fst
        exact h2
      -- Lift `ξ` to `Q.space`.
      let η : yoneda.obj (Spec (CommRingCat.of L)) ⟶ Q.space := hpb.lift ξh (yoneda.map c) hsrc
      -- Pull `π` back along `η`: a `Z` over `Spec L` mapping to `π.U`.
      let Z := π.isEtaleAtlas.relativelyRepresentable.pullback η
      let b := π.isEtaleAtlas.relativelyRepresentable.fst' η
      let s := π.isEtaleAtlas.relativelyRepresentable.snd η
      have hSurj_s : Surjective s := π.isEtaleAtlas.surjective_snd η
      have hsq_Z : yoneda.map b ≫ π.a = yoneda.map s ≫ η := by
        rw [show yoneda.map b = π.isEtaleAtlas.relativelyRepresentable.fst η from
          π.isEtaleAtlas.relativelyRepresentable.map_fst' η]
        exact (π.isEtaleAtlas.relativelyRepresentable.isPullback η).w
      obtain ⟨z₀, _⟩ := hSurj_s.surj (IsLocalRing.closedPoint L)
      -- Pull `ρ` back along `g := π.a ≫ j`.
      let g := π.a ≫ j
      let W := ρ.isEtaleAtlas.relativelyRepresentable.pullback g
      let p := ρ.isEtaleAtlas.relativelyRepresentable.snd g
      let k := ρ.isEtaleAtlas.relativelyRepresentable.fst' g
      have hk : Etale k := by
        have sq := (ρ.isEtaleAtlas.relativelyRepresentable.isPullback' g).flip
        exact he.property ρ.a (yoneda.map p) k sq
      have hp_surj : Surjective p := ρ.isEtaleAtlas.surjective_snd g
      have hp_et : Etale p := ρ.isEtaleAtlas.etale_snd g
      haveI := hk
      haveI := hp_et
      have hwk : yoneda.map k ≫ ρ.a = yoneda.map p ≫ g :=
        (ρ.isEtaleAtlas.relativelyRepresentable.isPullback' g).w
      -- The point `y : W` over `b z₀ : π.U`.
      obtain ⟨y₀, hy₀⟩ := hp_surj.surj (b z₀)
      let E := Limits.pullback p b
      let m : E ⟶ W := Limits.pullback.fst p b
      let nZ : E ⟶ Z := Limits.pullback.snd p b
      obtain ⟨v, hvm, hvn⟩ := Scheme.Pullback.exists_preimage_pullback y₀ z₀ hy₀
      let y : W := m v
      have hcond : m ≫ p = nZ ≫ b := Limits.pullback.condition
      have hpy : p y = b z₀ := by
        have h1 : (m ≫ p) v = (nZ ≫ b) v := congrArg (fun φ : E ⟶ π.U => φ v) hcond
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hvn] at h1
        exact h1
      -- The local dimension of `ρ.U` at `k y` is zero.
      have hv : TauCeti.topologicalKrullDimAt ρ.U (k y) = ((0 : ℕ∞) : WithBot ℕ∞) := by
        have e1 : TauCeti.topologicalKrullDimAt ρ.U (k y) =
            Stacks.topologicalKrullDimAt ρ.U (k y) := (dimAt_stacks_eq_tauceti _).symm
        have e2 : Stacks.topologicalKrullDimAt ρ.U (k y) =
            Stacks.topologicalKrullDimAt W y :=
          (Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale k y).symm
        have e3 : Stacks.topologicalKrullDimAt W y =
            Stacks.topologicalKrullDimAt π.U (p y) :=
          Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale p y
        have e4 : Stacks.topologicalKrullDimAt π.U (p y) = ((0 : ℕ∞) : WithBot ℕ∞) := by
          have h := Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale qπ (p y)
          rw [h]
          have h0 : topologicalKrullDim (Spec (CommRingCat.of L)) =
              ((0 : ℕ∞) : WithBot ℕ∞) := by
            rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec]
            exact ringKrullDim_eq_zero_of_isField (Field.toIsField L)
          apply le_antisymm
          · calc Stacks.topologicalKrullDimAt (Spec (CommRingCat.of L)) (qπ (p y))
                ≤ topologicalKrullDim (Spec (CommRingCat.of L)) := by
                  rw [Stacks.AlgebraicGeometry.topologicalKrullDim_eq_iSup_dimAt]
                  exact le_iSup _ _
            _ = 0 := h0
          · exact Stacks.topologicalKrullDimAt_nonneg (qπ (p y))
        rw [e1, e2, e3, e4]
      -- The point of `ρ.U` maps to `ξ`.
      have hsq' : yoneda.map (m ≫ k) ≫ ρ.a =
          yoneda.map (nZ ≫ s) ≫ yonedaEquiv.symm ξ := by
        have h1 : yoneda.map (m ≫ k) ≫ ρ.a =
            yoneda.map m ≫ yoneda.map p ≫ g := by
          rw [Functor.map_comp, Category.assoc, hwk]
        rw [h1, ← Category.assoc, ← Functor.map_comp, hcond, Functor.map_comp,
          Category.assoc]
        show yoneda.map nZ ≫ (yoneda.map b ≫ (π.a ≫ j)) = _
        rw [← Category.assoc (yoneda.map b) π.a j, hsq_Z,
          Category.assoc (yoneda.map s) η j, hpb.lift_fst,
          ← Category.assoc, ← Functor.map_comp]
      have hyk : k y = (m ≫ k) v := by
        rw [Scheme.Hom.comp_apply]
      have hpt : Points.map ρ.a (schemePoint ρ.U (k y)) =
          Points.mk ⟨Spec (CommRingCat.of L),
            IsSpecOfField.ofSpec (CommRingCat.of L) (Field.toIsField L), ξ⟩ := by
        rw [hyk]
        exact points_map_schemePoint_of_square ρ.a ξ (m ≫ k) (nZ ≫ s) hsq' v
      -- The local dimension of the atlas at `u₀` is a natural number.
      have hn : ∃ n : ℕ, TauCeti.topologicalKrullDimAt AL.U
          (u.base cL) = ((n : ℕ∞) : WithBot ℕ∞) := by
        set u₀ := u.base cL with hu₀
        have hdimAt_ne_top : Stacks.topologicalKrullDimAt AL.U u₀ ≠ ⊤ := by
          obtain ⟨R', f', hf', y', hy'⟩ := AL.U.exists_Spec_apply_eq u₀
          have hle1 : Stacks.topologicalKrullDimAt AL.U u₀
              ≤ topologicalKrullDim (Set.range f'.base) :=
            (Stacks.topologicalKrullDimAt_isLeast AL.U u₀).2
              ⟨Set.range f'.base, ⟨y', hy'⟩, IsOpenImmersion.isOpen_range f', rfl⟩
          have hle2 : topologicalKrullDim (Set.range f'.base)
              ≤ topologicalKrullDim (Spec R') := by
            have hemb := f'.isOpenEmbedding.toIsEmbedding.toHomeomorph
            exact hemb.symm.isInducing.topologicalKrullDim_le
          have hne : topologicalKrullDim (Spec R') ≠ ⊤ := by
            have hft : LocallyOfFiniteType (f' ≫ BL.atlasStr AL) := inferInstance
            obtain ⟨φ', hφ'⟩ : ∃ φ', Spec.map φ' = f' ≫ BL.atlasStr AL :=
              ⟨_, Spec.map_preimage _⟩
            let := φ'.hom.toAlgebra
            have hfin : Algebra.FiniteType L R' :=
              (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
                (φ := φ')).mp (hφ' ▸ hft)
            rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec]
            cases subsingleton_or_nontrivial R' with
            | inl h =>
              rw [ringKrullDim_eq_bot_of_subsingleton]
              exact bot_ne_top
            | inr h =>
              have := TauCeti.finiteRingKrullDim_of_finiteType L R'
              exact ringKrullDim_ne_top
          exact ne_top_of_le_ne_top hne (hle1.trans hle2)
        obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp (Stacks.topologicalKrullDimAt_ne_bot u₀)
        have he_ne_top : e ≠ ⊤ := by
          intro htop
          apply hdimAt_ne_top
          rw [← he, htop]
          rfl
        obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp he_ne_top
        exact ⟨n, (dimAt_stacks_eq_tauceti _).symm.trans he.symm⟩
      -- Assemble the `HasDimensionAt` witness with fibre term zero.
      obtain ⟨a_n, hnA⟩ := hn
      have hback : HasDimensionAt BL xG (a_n : ℤ) :=
        (hasDimensionAt_def BL xG (a_n : ℤ)).mpr
          ⟨AL, inferInstance, u, φ, R, ξ, hξ_iso, a_n, 0, hnA, ⟨ρ, k y, hpt, hv⟩, by omega⟩
      have hn_eq : (a_n : ℤ) = (r : ℤ) - 3 := hasDimensionAt_unique hAlgL hback hdim
      have hn_nat : a_n = r - 3 := by omega
      haveI : LocallyOfFiniteType f := by
        haveI := (hq ⟨0, hr⟩).1
        infer_instance
      -- Transfer the pullback point to the `m = 0` chart and then to the atlas.
      have hwfst : (Limits.pullback.fst f l).base (w.base cL) = z := by
        rw [← Scheme.Hom.comp_apply, hw_fst, htL_base]
      have hfib : TauCeti.topologicalKrullDimAt (f.fiber (f z)) (f.asFiber z) =
          TauCeti.topologicalKrullDimAt ↥(Limits.pullback f l)
            (w.base cL) := by
        rw [← dimAt_stacks_eq_tauceti, ← dimAt_stacks_eq_tauceti]
        exact (HodgeAtoms.Stack.dimAt_pullback_eq_fibre f l z
          (w.base cL) hwfst).symm
      have hpw : TauCeti.topologicalKrullDimAt (MdlL ⟨0, hr⟩).left
          (c.base cL) =
          TauCeti.topologicalKrullDimAt ↥(Limits.pullback f l)
            (w.base cL) := by
        have hh := TauCeti.topologicalKrullDimAt_of_isHomeomorph
          (⇑(Scheme.homeoOfIso hPULL.isoPullback))
          (Scheme.homeoOfIso hPULL.isoPullback).isHomeomorph
          (c.base cL)
        have hch : (Scheme.homeoOfIso hPULL.isoPullback)
            (c.base cL) = w.base cL := by
          have h1 : c ≫ hPULL.isoPullback.hom = w := by
            show (w ≫ hPULL.isoPullback.inv) ≫ hPULL.isoPullback.hom = w
            calc (w ≫ hPULL.isoPullback.inv) ≫ hPULL.isoPullback.hom
                = w ≫ (hPULL.isoPullback.inv ≫ hPULL.isoPullback.hom) :=
                  Category.assoc _ _ _
              _ = w ≫ 𝟙 _ := by rw [hPULL.isoPullback.inv_hom_id]
              _ = w := Category.comp_id _
          rw [Scheme.homeoOfIso_apply]
          exact congrArg (fun (φ : Spec (CommRingCat.of L) ⟶
            Limits.pullback f l) => φ.base cL) h1
        rw [hch] at hh
        exact hh
      have hopen : TauCeti.topologicalKrullDimAt (MdlL ⟨0, hr⟩).left
          (c.base cL) =
          TauCeti.topologicalKrullDimAt AL.U (u.base cL) := by
        have e : ι'.base (c.base cL) =
            u.base cL := rfl
        rw [← e]
        exact Topology.IsOpenEmbedding.topologicalKrullDimAt_eq ι'.isOpenEmbedding
          (c.base cL)
      calc TauCeti.topologicalKrullDimAt (f.fiber (f z)) (f.asFiber z)
          = TauCeti.topologicalKrullDimAt ↥(Limits.pullback f l)
            (w.base cL) := hfib
        _ = TauCeti.topologicalKrullDimAt (MdlL ⟨0, hr⟩).left
            (c.base cL) := hpw.symm
        _ = TauCeti.topologicalKrullDimAt AL.U
            (u.base cL) := hopen
        _ = ((a_n : ℕ∞) : WithBot ℕ∞) := hnA
        _ = ((r - 3 : ℕ∞) : WithBot ℕ∞) := by rw [hn_nat]; congr 1
    have hd : ∀ (y : S) (v : f.fiber y),
        TauCeti.topologicalKrullDimAt (f.fiber y) v = ((r - 3 : ℕ∞) : WithBot ℕ∞) := by
      intro y v
      have hz : f (f.fiberι y v) = y := by
        have h := congrArg (fun φ : f.fiber y ⟶ S => φ v) (Scheme.Hom.fiber_fac f y)
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
          Scheme.fromSpecResidueField_apply] at h
        exact h
      exact hdimpoint (f.fiberι y v) v hz rfl
    rw [TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber
      f]
    refine ⟨⟨fun y => ?_⟩, fun y => ?_⟩
    · rw [TauCeti.iSup_topologicalKrullDimAt]
      refine iSup_le fun v => ?_
      rw [hd y v]
      exact le_rfl
    · let _instOver : (f.fiber y).Over (Spec (.of ↥(S.residueField y))) :=
        ⟨(pullback.snd f (S.fromSpecResidueField y) :
          f.fiber y ⟶ Spec (.of ↥(S.residueField y)))⟩
      have hlf : AlgebraicGeometry.LocallyOfFiniteType
          (f.fiber y ↘ (Spec (.of ↥(S.residueField y)))) := by
        change AlgebraicGeometry.LocallyOfFiniteType
          (pullback.snd f (S.fromSpecResidueField y))
        infer_instance
      have _instLft := hlf
      exact isPureDimensional_of_forall_topologicalKrullDimAt_eq
        (k := ↥(S.residueField y)) (fun v => hd y v)
  haveI hM0 : SmoothOfRelativeDimension (r - 3) (Mdl ⟨0, hr⟩).hom :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      (Mdl ⟨0, hr⟩).hom).mpr ⟨hSmoothM0, hPure⟩
  have hfin : SmoothOfRelativeDimension (r - 3) M.hom := by
    have h := smoothOfRelativeDimension_comp 0 (r - 3) e.hom.left (Mdl ⟨0, hr⟩).hom
    rwa [zero_add, Over.w e.hom] at h
  exact hfin

end HodgeAtoms.Stack
