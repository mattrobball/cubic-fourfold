module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlasRepresents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_height_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- If `x` has no codimension-one lift to the reduced support on the étale chart,
then (given that the image of `x` has height `k`, one less than the height of `ζ`)
the image lies outside the closure of `ζ`, every full fibre of a normalization
divisor over the field representative `r` is empty, and the weighted branch sum
vanishes. -/
@[blueprint "def.chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.weighted_branch_sum.weighted_branch_sum_eq_zero_of_no_lift"]
theorem weightedBranchSum_eq_zero_of_no_lift {K F : Type u} [Field K] [Field F]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (U₀ : Scheme.{u}) (t₀ : StackInGroupoids.Hom (schemeStack U₀) W.W.toStack)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (hts₀ : IsRepresentableWith (HoldsViaSome @Surjective) t₀)
    (ζ : StackPoints Y.X)
    (hζ : closure {ζ} = Set.range (StackPoints.ofScheme
      (t₀.vcomp (ClosedSubstack.inclusionOver Y W.W).left)))
    (a : substackFunctionField Y W ≃+* functionField Y.X ζ)
    (ha : a = (coarseGenericFunctionField Y W ζ ⟨U₀, t₀, ht₀, hts₀, hζ⟩).exists.choose)
    (ν : normalizationDatum Y W) (f' : (substackFunctionField Y W)ˣ)
    {U : Scheme.{u}} [IsLocallyNoetherian U]
    (p : StackInGroupoids.Hom (schemeStack U) Y.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (x : U)
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.X)
    (hr : StackPoints.ofScheme r (IsLocalRing.closedPoint F) =
      StackPoints.ofScheme p x)
    (hη : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints Y.X))
      (StackPoints.ofScheme p x) = m ∧ (m : ℤ) = k)
    (hno : ¬ ∃ z : reducedClosedSubscheme (ordAtlasSupport ζ p),
      reducedClosedSubschemeι (ordAtlasSupport ζ p) z = x ∧ Order.coheight z = 1) :
    (let pS : ν.source.toOver ⟶ Y.toOver := ν.nu ≫ ClosedSubstack.inclusionOver Y W.W
     let z := principalDivisor K Y k W hW ν f'
     ∑ D ∈ z.support, (finitePointFiberDegree
       ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp pS.left) r : ℚ) * z D) = 0 := by
  classical
  obtain ⟨m, hmη, hmk⟩ := hη
  obtain ⟨N, hNζ, hNk⟩ := stackDivAnchorHeightWitness Y hY k W hW U₀ t₀ ht₀ hts₀ ζ hζ
  have hNm : N = m + 1 := by omega
  have hηnotmem : StackPoints.ofScheme p x ∉
      closure ({ζ} : Set (StackPoints Y.X)) := by
    intro hmem
    apply hno
    have hspecζ : ζ ⤳ StackPoints.ofScheme p x :=
      specializes_iff_mem_closure.mpr hmem
    obtain ⟨u', hu'spec, hu'img⟩ :=
      etaleChart_lift_generization Y hY p hp x ζ hspecζ
    let S := ordAtlasSupport ζ p
    let V := reducedClosedSubscheme S
    let i : V ⟶ U := reducedClosedSubschemeι S
    letI : Preorder V := specializationPreorder V
    letI : Preorder U := specializationPreorder U
    letI : Preorder (StackPoints Y.X) := specializationPreorder (StackPoints Y.X)
    have hxS : x ∈ S := by
      change StackPoints.ofScheme p x ∈ closure ({ζ} : Set (StackPoints Y.X))
      exact hmem
    have hu'S : u' ∈ S := by
      change StackPoints.ofScheme p u' ∈ closure ({ζ} : Set (StackPoints Y.X))
      rw [hu'img]
      exact subset_closure rfl
    let z0 : V := ⟨x, hxS⟩
    let wV : V := ⟨u', hu'S⟩
    have hiz : i z0 = x := rfl
    have hiw : i wV = u' := rfl
    refine ⟨z0, hiz, ?_⟩
    have hspecV : wV ⤳ z0 :=
      (i.isClosedEmbedding.isInducing).specializes_iff.mp hu'spec
    have hleV : z0 ≤ wV := hspecV
    have hneV : z0 ≠ wV := by
      intro h
      have hxu : x = u' := congrArg (fun v : V => i v) h
      have hζeq : ζ = StackPoints.ofScheme p x := by
        rw [← hu'img, hxu]
      rw [hζeq, hmη] at hNζ
      have hmN : m = N := by exact_mod_cast hNζ
      omega
    have hcontp : Continuous (StackPoints.ofScheme p) :=
      continuous_iSup_rng (i := U) (continuous_iSup_rng (i := p) continuous_coinduced_rng)
    have hnotmax : ¬ IsMax z0 := by
      intro hmax
      have h1 : wV ≤ z0 := hmax hleV
      have hspec1 : z0 ⤳ wV := h1
      have hspecU : x ⤳ u' :=
        (i.isClosedEmbedding.isInducing).specializes_iff.mpr hspec1
      have hleY : ζ ≤ StackPoints.ofScheme p x :=
        hu'img ▸ (hspecU.map hcontp)
      have hleN : (N : ℕ∞) ≤ (m : ℕ∞) := by
        calc (N : ℕ∞) = Order.height ζ := hNζ.symm
          _ ≤ Order.height (StackPoints.ofScheme p x) := Order.height_mono hleY
          _ = (m : ℕ∞) := hmη
      have hNm' : N ≤ m := by exact_mod_cast hleN
      omega
    have hge1 : (1 : ℕ∞) ≤ Order.coheight z0 :=
      Order.one_le_iff_pos.mpr (Order.coheight_pos.mpr hnotmax)
    have hmemY : ∀ v : V, StackPoints.ofScheme p (i v) ∈
        closure ({ζ} : Set (StackPoints Y.X)) := by
      intro v
      have hvS : i v ∈ S := by
        change v.1 ∈ S
        exact v.2
      change i v ∈ S
      exact hvS
    have hle1 : Order.coheight z0 ≤ ((1 : ℕ) : ℕ∞) := by
      rw [Order.coheight_le_coe_iff]
      intro y hy
      have hcoy0 : Order.coheight y = 0 := by
        rw [Order.coheight_eq_zero]
        intro v hv
        by_contra hnotle
        have hyltv : y < v := lt_of_le_not_ge hv hnotle
        have hspecUy : i y ⤳ x := by
          have h1 : y ⤳ z0 := hy.le
          exact (i.isClosedEmbedding.isInducing).specializes_iff.mpr h1
        have hspecUv : i v ⤳ i y := by
          have h1 : v ⤳ y := hv
          exact (i.isClosedEmbedding.isInducing).specializes_iff.mpr h1
        have hleηy : StackPoints.ofScheme p x ≤ StackPoints.ofScheme p (i y) :=
          hspecUy.map hcontp
        have hleyv : StackPoints.ofScheme p (i y) ≤ StackPoints.ofScheme p (i v) :=
          hspecUv.map hcontp
        have hney : StackPoints.ofScheme p (i y) ≠ StackPoints.ofScheme p x := by
          intro heq
          have hix : i y = x :=
            etaleChart_eq_of_specializes_of_map_eq Y hY p hp (i y) x hspecUy heq
          have hyz : y = z0 := Subtype.ext hix
          exact hy.not_ge (le_of_eq hyz)
        have hnev : StackPoints.ofScheme p (i v) ≠ StackPoints.ofScheme p (i y) := by
          intro heq
          have hiv : i v = i y :=
            etaleChart_eq_of_specializes_of_map_eq Y hY p hp (i v) (i y) hspecUv heq
          have hvy : v = y := Subtype.ext hiv
          exact hyltv.not_ge (le_of_eq hvy)
        have hnotge_y : ¬ StackPoints.ofScheme p (i y) ≤ StackPoints.ofScheme p x := by
          intro hge
          have hspec : StackPoints.ofScheme p x ⤳ StackPoints.ofScheme p (i y) := hge
          obtain ⟨w2, hw2spec, hw2img⟩ :=
            etaleChart_lift_generization Y hY p hp (i y) (StackPoints.ofScheme p x) hspec
          have hw2x : w2 ⤳ x := hw2spec.trans hspecUy
          have hw2eq : w2 = x :=
            etaleChart_eq_of_specializes_of_map_eq Y hY p hp w2 x hw2x hw2img
          have hxiy : x ⤳ i y := hw2eq ▸ hw2spec
          have hleV' : y ≤ z0 :=
            (i.isClosedEmbedding.isInducing).specializes_iff.mp hxiy
          exact hy.not_ge hleV'
        have hnotge_v : ¬ StackPoints.ofScheme p (i v) ≤ StackPoints.ofScheme p (i y) := by
          intro hge
          have hspec : StackPoints.ofScheme p (i y) ⤳ StackPoints.ofScheme p (i v) := hge
          obtain ⟨w2, hw2spec, hw2img⟩ :=
            etaleChart_lift_generization Y hY p hp (i v) (StackPoints.ofScheme p (i y)) hspec
          have hw2y : w2 ⤳ i y := hw2spec.trans hspecUv
          have hw2eq : w2 = i y :=
            etaleChart_eq_of_specializes_of_map_eq Y hY p hp w2 (i y) hw2y hw2img
          have hiyv : i y ⤳ i v := hw2eq ▸ hw2spec
          have hleV' : v ≤ y :=
            (i.isClosedEmbedding.isInducing).specializes_iff.mp hiyv
          exact hyltv.not_ge hleV'
        have hltηy : StackPoints.ofScheme p x < StackPoints.ofScheme p (i y) :=
          lt_of_le_not_ge hleηy hnotge_y
        have hltyv : StackPoints.ofScheme p (i y) < StackPoints.ofScheme p (i v) :=
          lt_of_le_not_ge hleyv hnotge_v
        have hleyζ : StackPoints.ofScheme p (i y) ≤ ζ :=
          specializes_iff_mem_closure.mpr (hmemY y)
        have hlevζ : StackPoints.ofScheme p (i v) ≤ ζ :=
          specializes_iff_mem_closure.mpr (hmemY v)
        have hheight_y_le : Order.height (StackPoints.ofScheme p (i y)) ≤ (N : ℕ∞) := by
          calc Order.height (StackPoints.ofScheme p (i y))
              ≤ Order.height ζ := Order.height_mono hleyζ
            _ = (N : ℕ∞) := hNζ
        have hheight_v_le : Order.height (StackPoints.ofScheme p (i v)) ≤ (N : ℕ∞) := by
          calc Order.height (StackPoints.ofScheme p (i v))
              ≤ Order.height ζ := Order.height_mono hlevζ
            _ = (N : ℕ∞) := hNζ
        have hfiny : Order.height (StackPoints.ofScheme p (i y)) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top N) hheight_y_le
        obtain ⟨ny, hny⟩ := ENat.ne_top_iff_exists.mp hfiny
        have hfinv : Order.height (StackPoints.ofScheme p (i v)) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top N) hheight_v_le
        obtain ⟨nv, hnv⟩ := ENat.ne_top_iff_exists.mp hfinv
        have hny' : Order.height (StackPoints.ofScheme p (i y)) = (ny : ℕ∞) := hny.symm
        have hnv' : Order.height (StackPoints.ofScheme p (i v)) = (nv : ℕ∞) := hnv.symm
        have hny_le : ny ≤ N := by
          rw [hny'] at hheight_y_le
          exact_mod_cast hheight_y_le
        have hnv_le : nv ≤ N := by
          rw [hnv'] at hheight_v_le
          exact_mod_cast hheight_v_le
        have hlt1 : m < ny := by
          have h := (Order.height_le_coe_iff.mp (le_of_eq hny'))
            (StackPoints.ofScheme p x) hltηy
          rw [hmη] at h
          exact_mod_cast h
        have hlt2 : ny < nv := by
          have h := (Order.height_le_coe_iff.mp (le_of_eq hnv'))
            (StackPoints.ofScheme p (i y)) hltyv
          rw [hny'] at h
          exact_mod_cast h
        omega
      rw [hcoy0]
      exact_mod_cast Nat.zero_lt_one
    exact le_antisymm hle1 hge1
  let pS : ν.source.toOver ⟶ Y.toOver := ν.nu ≫ ClosedSubstack.inclusionOver Y W.W
  have hdeg : ∀ D ∈ (principalDivisor K Y k W hW ν f').support,
      finitePointFiberDegree
        ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp pS.left) r = 0 := by
    intro D _hD
    by_contra hne_deg
    let φD := (ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp pS.left
    have hne' : finitePointFiberDegree φD r ≠ 0 := hne_deg
    obtain ⟨R, T, e, _hfin, ⟨tz⟩⟩ := exists_nonempty_finite_fiber_of_ne_zero φD r hne'
    let L : Scheme.{u} := Spec (T.residueField tz)
    have hL : IsSpecOfField L := ⟨T.residueField tz, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let uL : L ⟶ T := T.fromSpecResidueField tz
    let xSpace : R.space.obj (op L) := (e.hom.app (op L)) uL
    let objPb := (R.equiv (op L)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op L))) from ⟨⟨xSpace⟩⟩)
    let w : D.1.W.toStack.toSchPseudofunctor.obj (.mk (op L)) := objPb.fst
    have hη_eq : StackPoints.ofScheme r (IsLocalRing.closedPoint F) =
        (Quot.mk _ ⟨L, hL, (φD.app (.mk (op L))).toFunctor.obj w⟩ :
          StackPoints Y.X) := by
      let S₀ : Scheme.{u} := Spec (CommRingCat.of F)
      let x₀ : S₀ := IsLocalRing.closedPoint F
      let j₀ : Spec (S₀.residueField x₀) ⟶ S₀ := S₀.fromSpecResidueField x₀
      let fL : L ⟶ S₀ := pt (yoneda.obj S₀) objPb.snd
      let zL : L := IsLocalRing.closedPoint (T.residueField tz)
      let L' : Scheme.{u} := Spec (L.residueField zL)
      have hL' : IsSpecOfField L' := ⟨L.residueField zL, Field.toIsField _, ⟨Iso.refl _⟩⟩
      have hfx : fL.base zL = x₀ := Subsingleton.elim _ _
      let α : L' ⟶ Spec (S₀.residueField x₀) :=
        Spec.map (fL.residueFieldMap zL) ≫
          eqToHom (congrArg (fun x => Spec (S₀.residueField x)) hfx)
      let β : L' ⟶ L := L.fromSpecResidueField zL
      have hcomm : α ≫ j₀ = β ≫ fL := by
        have h1 : ∀ (y : S₀) (h : fL.base zL = y),
            eqToHom (congrArg (fun x => Spec (S₀.residueField x)) h) ≫
              S₀.fromSpecResidueField y = S₀.fromSpecResidueField (fL.base zL) := by
          intro y h
          subst h
          simp
        change (Spec.map (fL.residueFieldMap zL) ≫
          eqToHom (congrArg (fun x => Spec (S₀.residueField x)) hfx)) ≫
          S₀.fromSpecResidueField x₀ = L.fromSpecResidueField zL ≫ fL
        rw [Category.assoc, h1 x₀ hfx]
        simp
      refine Quot.sound ⟨L', hL', α, β, ⟨?_⟩⟩
      let FX := Y.X.toSchPseudofunctor
      have hcomp1 := Cat.Hom.toNatIso (FX.mapComp j₀.op.toLoc α.op.toLoc)
      have hcomp2 := Cat.Hom.toNatIso (FX.mapComp fL.op.toLoc β.op.toLoc)
      have hnatR := Cat.Hom.toNatIso (r.naturality fL.op.toLoc)
      have hmid : (FX.map (α ≫ j₀).op.toLoc).toFunctor.obj
          ((r.app (.mk (op S₀))).toFunctor.obj ⟨⟨𝟙 S₀⟩⟩) ≅
          (FX.map (β ≫ fL).op.toLoc).toFunctor.obj
          ((r.app (.mk (op S₀))).toFunctor.obj ⟨⟨𝟙 S₀⟩⟩) :=
        eqToIso (by rw [hcomm])
      have hsnd_eq : ((schemeStack S₀).toSchPseudofunctor.map fL.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S₀ ⟶ S₀)) from ⟨⟨𝟙 S₀⟩⟩) = objPb.snd := by
        apply ULift.ext
        apply Discrete.ext
        change fL ≫ 𝟙 S₀ = pt (yoneda.obj S₀) objPb.snd
        exact Category.comp_id fL
      exact (hcomp1.app _).symm ≪≫ hmid ≪≫ hcomp2.app _ ≪≫
        (FX.map β.op.toLoc).toFunctor.mapIso
          ((hnatR.app _).symm ≪≫ (r.app (.mk (op L))).toFunctor.mapIso (eqToIso hsnd_eq) ≪≫
            objPb.iso.symm ≪≫ Iso.refl _)
    let wS : ν.source.X.toSchPseudofunctor.obj (.mk (op L)) :=
      ((ClosedSubstack.inclusionOver ν.source D.1.W).left.app (.mk (op L))).toFunctor.obj w
    let wW : W.W.toStack.toSchPseudofunctor.obj (.mk (op L)) :=
      (ν.nu.left.app (.mk (op L))).toFunctor.obj wS
    have hφw : (φD.app (.mk (op L))).toFunctor.obj w =
        ((ClosedSubstack.inclusionOver Y W.W).left.app (.mk (op L))).toFunctor.obj wW := rfl
    have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t₀ :=
      ⟨ht₀.1, ht₀.2.1, fun S a => (ht₀.2.2 S a).imp fun R' hR' => hR'.imp fun π hπ => by
        have : Etale (yoneda.preimage (π.a ≫ R'.toBase)) := hπ
        infer_instance⟩
    have hsurj : Function.Surjective (StackPoints.ofScheme t₀) :=
      smoothAtlas_pointOfScheme_surjective W.W.toStack ⟨U₀, t₀, hsmooth, hts₀⟩
    obtain ⟨u0, hu0⟩ := hsurj (Quot.mk _ ⟨L, hL, wW⟩ : StackPoints W.W.toStack)
    have hηW : StackPoints.ofScheme r (IsLocalRing.closedPoint F) =
        stackPointsMap (ClosedSubstack.inclusionOver Y W.W).left
          (Quot.mk _ ⟨L, hL, wW⟩ : StackPoints W.W.toStack) :=
      hη_eq.trans (by rw [hφw]; rfl) |>.trans
        (stackPointsMap_mk (ClosedSubstack.inclusionOver Y W.W).left L hL wW).symm
    have hηrange : StackPoints.ofScheme r (IsLocalRing.closedPoint F) ∈
        Set.range (StackPoints.ofScheme
          (t₀.vcomp (ClosedSubstack.inclusionOver Y W.W).left)) := by
      refine ⟨u0, ?_⟩
      exact (stackPointsMap_ofScheme_comp t₀
        (ClosedSubstack.inclusionOver Y W.W).left u0).symm.trans
        ((congrArg (stackPointsMap (ClosedSubstack.inclusionOver Y W.W).left) hu0).trans
          hηW.symm)
    rw [← hζ, hr] at hηrange
    exact hηnotmem hηrange
  refine Finset.sum_eq_zero fun D hD => ?_
  rw [hdeg D hD]
  simp

end HodgeAtoms.Stack
