module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_r_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.map_ofObj
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through.point_lift.point_map_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.birational_chart_j_open_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import TauCeti.AlgebraicGeometry.Stack.FullyFaithful

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The 2-fibre product source `S̄ ×_{W̄} W` has irreducible point space: the first
projection to `S̄` is a representable open immersion (base change of the open immersion
`r`), so the point space of the fibre product is a nonempty open part of the irreducible
point space of `S̄`. -/
@[blueprint "localization_normalization_restrict_source_irreducible"]
theorem localizationNormalizationRestrictSourceIrreducible
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (Wbar : IntegralClosedSubstack X)
    (νbar : normalizationDatum X Wbar)
    (r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X))
    (hcart : Nonempty (TwoCartesianSquareAt (Wbar.W.inclusionOver X).left
      (Z₀.openComplement X).2.left r.left (W.W.inclusionOver (Z₀.openComplement X).1).left)) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (StackOver.twoFibreProduct νbar.nu r).X) :=
      dmFiniteTypeProperStacks.pointsTopology (StackOver.twoFibreProduct νbar.nu r).X
    IrreducibleSpace (dmFiniteTypeProperStacks.points
      (StackOver.twoFibreProduct νbar.nu r).X) := by
  have hr : representableOpenImmersion (Wbar.W.toStackOver X).X.toSchPseudofunctor
      (W.W.toStackOver (Z₀.openComplement X).1).X.toSchPseudofunctor r.left :=
    localizationOpenRRepresentable X Z₀ W Wbar r hcart
  have hfstRep : representableOpenImmersion νbar.source.X.toSchPseudofunctor
      (StackOver.twoFibreProduct νbar.nu r).X.toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} νbar.nu.left r.left) :=
    representableOpenImmersion_of_twoCartesian
      (stackTwoFibreProductCartesianCell_isTwoCartesian νbar.nu.left r.left) hr
  have hsrcIrr : @IrreducibleSpace (dmFiniteTypeProperStacks.points νbar.source.X)
      (dmFiniteTypeProperStacks.pointsTopology νbar.source.X) := by
    let inclS : StackInGroupoids.Hom νbar.sourceWhole.W.toStack νbar.source.X :=
      (ClosedSubstack.inclusionOver νbar.source νbar.sourceWhole.W).left
    obtain ⟨f, hf_cont, hf_field⟩ := stackPoints_map_continuous inclS
    have hSurj : Function.Surjective f := by
      intro y
      obtain ⟨⟨S, hS, x⟩, rfl⟩ := Quot.exists_rep y
      have hmem : νbar.sourceWhole.W.objects.prop (.mk (Opposite.op S)) x := by
        have h1 : νbar.sourceWhole.W.objects.prop = ⊤ := νbar.source_is_whole
        simp [h1]
      exact ⟨Quot.mk _ ⟨S, hS, ⟨x, hmem⟩⟩,
        hf_field { S := S, isSpecOfField := hS, x := ⟨x, hmem⟩ }⟩
    have hPre : @IsPreirreducible (dmFiniteTypeProperStacks.points νbar.source.X)
        (dmFiniteTypeProperStacks.pointsTopology νbar.source.X) Set.univ := by
      intro U V hU hV hUne hVne
      rw [Set.univ_inter] at hUne hVne
      have hU' : @IsOpen (dmFiniteTypeProperStacks.points νbar.sourceWhole.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology νbar.sourceWhole.W.toStack)
          (f ⁻¹' U) :=
        @Continuous.isOpen_preimage _ _
          (dmFiniteTypeProperStacks.pointsTopology νbar.sourceWhole.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology νbar.source.X) f hf_cont _ hU
      have hV' : @IsOpen (dmFiniteTypeProperStacks.points νbar.sourceWhole.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology νbar.sourceWhole.W.toStack)
          (f ⁻¹' V) :=
        @Continuous.isOpen_preimage _ _
          (dmFiniteTypeProperStacks.pointsTopology νbar.sourceWhole.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology νbar.source.X) f hf_cont _ hV
      have hUne' : (f ⁻¹' U).Nonempty := by
        obtain ⟨u, hu⟩ := hUne; obtain ⟨w, rfl⟩ := hSurj u; exact ⟨w, hu⟩
      have hVne' : (f ⁻¹' V).Nonempty := by
        obtain ⟨v, hv⟩ := hVne; obtain ⟨w, rfl⟩ := hSurj v; exact ⟨w, hv⟩
      have hw := νbar.sourceWhole.irreducible.toPreirreducibleSpace.isPreirreducible_univ
        (f ⁻¹' U) (f ⁻¹' V) hU' hV' (by simpa using hUne') (by simpa using hVne')
      obtain ⟨w, hw⟩ := hw
      exact ⟨f w, by simp at hw ⊢; exact ⟨hw.1, hw.2⟩⟩
    obtain ⟨w0⟩ := νbar.sourceWhole.irreducible.toNonempty
    let : TopologicalSpace (dmFiniteTypeProperStacks.points νbar.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology νbar.source.X
    exact @IrreducibleSpace.mk _ (dmFiniteTypeProperStacks.pointsTopology νbar.source.X)
      ⟨hPre⟩ ⟨f w0⟩
  have hne : Nonempty (dmFiniteTypeProperStacks.points
      (StackOver.twoFibreProduct νbar.nu r).X) := by
    obtain ⟨fr, hfr_cont, hfr_eq⟩ := points_map_continuous r.left
    let fb := Classical.choose (points_map_continuous νbar.birationalOpenMap.left)
    have hfb_eq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) νbar.birationalOpen.X) (s : T),
        fb (dmFiniteTypeProperStacks.pointOfScheme νbar.birationalOpen.X T t s) =
          dmFiniteTypeProperStacks.pointOfScheme (Wbar.W.toStackOver X).X T
            (Pseudofunctor.StrongTrans.vcomp t νbar.birationalOpenMap.left) s :=
      (Classical.choose_spec (points_map_continuous νbar.birationalOpenMap.left)).2
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (Wbar.W.toStackOver X).X) :=
      dmFiniteTypeProperStacks.pointsTopology (Wbar.W.toStackOver X).X
    haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points (Wbar.W.toStackOver X).X) :=
      Wbar.irreducible
    obtain ⟨w0⟩ : Nonempty (dmFiniteTypeProperStacks.points
        (W.W.toStackOver (Z₀.openComplement X).1).X) := W.irreducible.toNonempty
    have hrangeOpen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology
        (Wbar.W.toStackOver X).X) (Set.range fr) :=
      representableOpenImmersion_points_range_isOpen r.left hr fr hfr_eq
    have hrangeNe : (Set.range fr).Nonempty := ⟨fr w0, w0, rfl⟩
    have hd : @Dense _ (dmFiniteTypeProperStacks.pointsTopology
        (Wbar.W.toStackOver X).X) (Set.range fb) := νbar.birationalDense
    obtain ⟨y, ⟨wpoint, hw⟩, ⟨vpoint, hv⟩⟩ :=
      hd.inter_open_nonempty (Set.range fr) hrangeOpen hrangeNe
    obtain ⟨⟨Sw, hSw, wobj⟩, rfl⟩ := Quot.exists_rep wpoint
    obtain ⟨⟨Sv, hSv, vobj⟩, rfl⟩ := Quot.exists_rep vpoint
    have hspec : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
      intro S hS
      obtain ⟨K₀, hK₀, ⟨e⟩⟩ := hS
      let _ := hK₀.toField
      let e : S ≅ Spec (CommRingCat.of K₀) := e
      refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
      rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
        Subsingleton.elim (e.hom a) (e.hom b)]
    have hofObj_field : ∀ {Z : StackInGroupoids.{u}} {S : Scheme.{u}}
        (hS : IsSpecOfField S) (x : Z.toSchPseudofunctor.obj (.mk (op S))) (s : S),
        StackPoints.ofObj x s = Quot.mk _ ⟨S, hS, x⟩ := by
      intro Z S hS x s
      rw [StackPoints.ofObj_eq_quot_mk]
      refine Quot.sound ⟨Spec (S.residueField s),
        ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, S.fromSpecResidueField s, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId
        (.mk (op (Spec (S.residueField s)))))).app _
    obtain ⟨sw⟩ := (hspec hSw).2
    obtain ⟨sv⟩ := (hspec hSv).2
    have hfrRep : fr (Quot.mk _ ⟨Sw, hSw, wobj⟩ :
        dmFiniteTypeProperStacks.points (W.W.toStackOver (Z₀.openComplement X).1).X) =
        Quot.mk _ ⟨Sw, hSw, (r.left.app ⟨op Sw⟩).toFunctor.obj wobj⟩ :=
      calc fr (Quot.mk _ ⟨Sw, hSw, wobj⟩ :
            dmFiniteTypeProperStacks.points (W.W.toStackOver (Z₀.openComplement X).1).X)
          = fr (StackPoints.ofObj wobj sw) :=
            congrArg fr (hofObj_field hSw wobj sw).symm
        _ = StackPoints.ofObj ((r.left.app ⟨op Sw⟩).toFunctor.obj wobj) sw :=
            points_map_ofObj r.left fr hfr_eq Sw wobj sw
        _ = Quot.mk _ ⟨Sw, hSw, (r.left.app ⟨op Sw⟩).toFunctor.obj wobj⟩ :=
            hofObj_field hSw _ sw
    have hfbRep : fb (Quot.mk _ ⟨Sv, hSv, vobj⟩ :
        dmFiniteTypeProperStacks.points νbar.birationalOpen.X) =
        Quot.mk _ ⟨Sv, hSv, (νbar.birationalOpenMap.left.app ⟨op Sv⟩).toFunctor.obj vobj⟩ :=
      calc fb (Quot.mk _ ⟨Sv, hSv, vobj⟩ :
            dmFiniteTypeProperStacks.points νbar.birationalOpen.X)
          = fb (StackPoints.ofObj vobj sv) :=
            congrArg fb (hofObj_field hSv vobj sv).symm
        _ = StackPoints.ofObj
              ((νbar.birationalOpenMap.left.app ⟨op Sv⟩).toFunctor.obj vobj) sv :=
            points_map_ofObj νbar.birationalOpenMap.left fb hfb_eq Sv vobj sv
        _ = Quot.mk _ ⟨Sv, hSv,
              (νbar.birationalOpenMap.left.app ⟨op Sv⟩).toFunctor.obj vobj⟩ :=
            hofObj_field hSv _ sv
    have hEqW : (Quot.mk _ ⟨Sw, hSw, (r.left.app ⟨op Sw⟩).toFunctor.obj wobj⟩ :
        dmFiniteTypeProperStacks.points (Wbar.W.toStackOver X).X) =
        Quot.mk _ ⟨Sv, hSv,
          (νbar.birationalOpenMap.left.app ⟨op Sv⟩).toFunctor.obj vobj⟩ :=
      hfrRep.symm.trans (hw.trans (hv.symm.trans hfbRep))
    have hrel : ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (iw : L ⟶ Sw) (iv : L ⟶ Sv),
        Nonempty (((Wbar.W.toStackOver X).X.toSchPseudofunctor.map
            iw.op.toLoc).toFunctor.obj ((r.left.app ⟨op Sw⟩).toFunctor.obj wobj) ≅
          ((Wbar.W.toStackOver X).X.toSchPseudofunctor.map
            iv.op.toLoc).toFunctor.obj
            ((νbar.birationalOpenMap.left.app ⟨op Sv⟩).toFunctor.obj vobj)) := by
      have equiv : Equivalence (StackPoints.Rel (X := (Wbar.W.toStackOver X).X)) :=
        ⟨fun z => StackPoints.rel_iff.mpr ⟨z.S, z.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩,
          fun {_ _} h => by
            obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp h
            exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩,
          fun {_ _ _} h₁ h₂ => StackPoints.rel_iff.mpr
            (StackPoints.rel_trans (StackPoints.rel_iff.mp h₁) (StackPoints.rel_iff.mp h₂))⟩
      have h := equiv.eqvGen_iff.mp
        (Relation.EqvGen.mono (fun c d hab => StackPoints.rel_iff.mpr hab) _ _
          (Quot.eqvGen_exact hEqW))
      exact StackPoints.rel_iff.mp h
    obtain ⟨L, hL, iw, iv, ⟨ε⟩⟩ := hrel
    -- Lift `vobj` through the birational equivalence to an object of the source.
    let sndQ : StackInGroupoids.Hom
        (twoFibreProductStack νbar.nu.left νbar.birationalOpenMap.left)
        νbar.birationalOpen.X :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} νbar.nu.left νbar.birationalOpenMap.left
    have hEquivQ : sndQ.IsFiberwiseEquiv := νbar.birationalProjectionEquivalence
    have hEqv : ((sndQ.app (.mk (op Sv))).toFunctor).IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff sndQ).mp hEquivQ Sv
    haveI := hEqv
    obtain ⟨qobj, ⟨eqv⟩⟩ := Functor.EssSurj.mem_essImage
      (F := (sndQ.app (.mk (op Sv))).toFunctor) vobj
    have eqv' : qobj.snd ≅ vobj := eqv
    let sL := (νbar.source.X.toSchPseudofunctor.map iv.op.toLoc).toFunctor.obj qobj.fst
    let wL := ((W.W.toStackOver (Z₀.openComplement X).1).X.toSchPseudofunctor.map
      iw.op.toLoc).toFunctor.obj wobj
    let vL := (νbar.birationalOpen.X.toSchPseudofunctor.map
      iv.op.toLoc).toFunctor.obj vobj
    have e1 : (νbar.nu.left.app ⟨op L⟩).toFunctor.obj sL ≅
        ((Wbar.W.toStackOver X).X.toSchPseudofunctor.map iv.op.toLoc).toFunctor.obj
          ((νbar.nu.left.app ⟨op Sv⟩).toFunctor.obj qobj.fst) :=
      (Cat.Hom.toNatIso (νbar.nu.left.naturality iv.op.toLoc)).app qobj.fst
    have e2 : ((Wbar.W.toStackOver X).X.toSchPseudofunctor.map
          iv.op.toLoc).toFunctor.obj ((νbar.nu.left.app ⟨op Sv⟩).toFunctor.obj qobj.fst) ≅
        ((Wbar.W.toStackOver X).X.toSchPseudofunctor.map iv.op.toLoc).toFunctor.obj
          ((νbar.birationalOpenMap.left.app ⟨op Sv⟩).toFunctor.obj vobj) :=
      ((Wbar.W.toStackOver X).X.toSchPseudofunctor.map iv.op.toLoc).toFunctor.mapIso
        (qobj.iso ≪≫ (νbar.birationalOpenMap.left.app ⟨op Sv⟩).toFunctor.mapIso eqv')
    have e4 : ((Wbar.W.toStackOver X).X.toSchPseudofunctor.map
          iv.op.toLoc).toFunctor.obj
          ((νbar.birationalOpenMap.left.app ⟨op Sv⟩).toFunctor.obj vobj) ≅
        (νbar.birationalOpenMap.left.app ⟨op L⟩).toFunctor.obj vL :=
      ((Cat.Hom.toNatIso (νbar.birationalOpenMap.left.naturality iv.op.toLoc)).app vobj).symm
    have e5 : ((Wbar.W.toStackOver X).X.toSchPseudofunctor.map
          iw.op.toLoc).toFunctor.obj ((r.left.app ⟨op Sw⟩).toFunctor.obj wobj) ≅
        (r.left.app ⟨op L⟩).toFunctor.obj wL :=
      ((Cat.Hom.toNatIso (r.left.naturality iw.op.toLoc)).app wobj).symm
    let isoP : (νbar.nu.left.app ⟨op L⟩).toFunctor.obj sL ≅
        (r.left.app ⟨op L⟩).toFunctor.obj wL :=
      e1 ≪≫ e2 ≪≫ ε.symm ≪≫ e5
    exact ⟨Quot.mk _ ⟨L, hL, (⟨sL, wL, isoP⟩ :
      (StackOver.twoFibreProduct νbar.nu r).X.toSchPseudofunctor.obj ⟨op L⟩)⟩⟩
  have hopenEmb : @Topology.IsOpenEmbedding _
      (dmFiniteTypeProperStacks.points νbar.source.X)
      (dmFiniteTypeProperStacks.pointsTopology (StackOver.twoFibreProduct νbar.nu r).X)
      (dmFiniteTypeProperStacks.pointsTopology νbar.source.X)
      (stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} νbar.nu.left r.left)) := by
    have hrFF : ∀ b : Scheme.{u}ᵒᵖ,
        (r.left.app ⟨b⟩).toFunctor.Faithful ∧ (r.left.app ⟨b⟩).toFunctor.Full := by
      intro b
      refine ⟨⟨fun {u₁ u₂} φ₁ φ₂ h => ?_⟩, ⟨fun {u₁ u₂} α => ?_⟩⟩
      · let t₂ := pointTrans (Wbar.W.toStackOver X).X.toSchPseudofunctor b.unop
          ((r.left.app ⟨b⟩).toFunctor.obj u₂)
        obtain ⟨R, _, _, _⟩ := hr.2.2 b.unop t₂
        let idB : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
            (yoneda.obj b.unop)).obj ⟨b⟩ :=
          ULift.up (Discrete.mk (𝟙 b.unop))
        let η₂ : (r.left.app ⟨b⟩).toFunctor.obj u₂ ≅ (t₂.app ⟨b⟩).toFunctor.obj idB :=
          (Cat.Hom.toNatIso ((Wbar.W.toStackOver X).X.toSchPseudofunctor.mapId ⟨b⟩)).symm.app
            ((r.left.app ⟨b⟩).toFunctor.obj u₂)
        exact R.map_injective_of_groupoid
          (W.W.toStackOver (Z₀.openComplement X).1).X.isGroupoid ⟨u₂, idB, η₂⟩ φ₁ φ₂ h
      · have : IsGroupoid ((Wbar.W.toStackOver X).X.toSchPseudofunctor.obj ⟨b⟩) :=
          (Wbar.W.toStackOver X).X.isGroupoid b.unop
        have : IsIso α := IsGroupoid.all_isIso α
        let t₂ := pointTrans (Wbar.W.toStackOver X).X.toSchPseudofunctor b.unop
          ((r.left.app ⟨b⟩).toFunctor.obj u₂)
        obtain ⟨R, U₀, eU, hOpen⟩ := hr.2.2 b.unop t₂
        let g : U₀ ⟶ b.unop := yoneda.preimage (eU.inv ≫ R.toBase)
        have : IsOpenImmersion g := hOpen
        have hg_eq : yoneda.map g = eU.inv ≫ R.toBase := yoneda.map_preimage _
        have hR_base_inj : ∀ x y : R.space.obj b,
            R.toBase.app b x = R.toBase.app b y → x = y := by
          intro x y hxy
          have heq : eU.hom ≫ yoneda.map g = R.toBase := by
            rw [hg_eq, Iso.hom_inv_id_assoc]
          have hx : (eU.hom.app b x : b.unop ⟶ U₀) ≫ g = R.toBase.app b x :=
            ConcreteCategory.congr_hom (NatTrans.congr_app heq b) x
          have hy : (eU.hom.app b y : b.unop ⟶ U₀) ≫ g = R.toBase.app b y :=
            ConcreteCategory.congr_hom (NatTrans.congr_app heq b) y
          have h_eq : (eU.hom.app b x : b.unop ⟶ U₀) = (eU.hom.app b y : b.unop ⟶ U₀) :=
            (cancel_mono g).1 (hx.trans (hxy.trans hy.symm))
          have h2 := congrArg (eU.inv.app b) h_eq
          have hix : eU.inv.app b (eU.hom.app b x) = x :=
            ConcreteCategory.congr_hom (NatTrans.congr_app eU.hom_inv_id b) x
          have hiy : eU.inv.app b (eU.hom.app b y) = y :=
            ConcreteCategory.congr_hom (NatTrans.congr_app eU.hom_inv_id b) y
          exact hix.symm.trans (h2.trans hiy)
        let idB : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
            (yoneda.obj b.unop)).obj ⟨b⟩ :=
          ULift.up (Discrete.mk (𝟙 b.unop))
        let η₂ : (r.left.app ⟨b⟩).toFunctor.obj u₂ ≅ (t₂.app ⟨b⟩).toFunctor.obj idB :=
          (Cat.Hom.toNatIso ((Wbar.W.toStackOver X).X.toSchPseudofunctor.mapId ⟨b⟩)).symm.app
            ((r.left.app ⟨b⟩).toFunctor.obj u₂)
        let c₁ : Limits.CategoricalPullback (r.left.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
          ⟨u₁, idB, asIso α ≪≫ η₂⟩
        let c₂ : Limits.CategoricalPullback (r.left.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
          ⟨u₂, idB, η₂⟩
        have hbase : ∀ c : Limits.CategoricalPullback (r.left.app ⟨b⟩).toFunctor
            (t₂.app ⟨b⟩).toFunctor,
            R.toBase.app b (R.pointOf c) = pt (yoneda.obj b.unop) c.snd := by
          intro c
          obtain ⟨e⟩ := (R.pointOf_eq_iff (c := R.objOf (R.pointOf c)) (d := c)).1
            (R.pointOf_objOf _)
          exact hom_eq (yoneda.obj b.unop) e.hom.snd
        have hpt : R.pointOf c₁ = R.pointOf c₂ :=
          hR_base_inj _ _ ((hbase c₁).trans (hbase c₂).symm)
        obtain ⟨e⟩ := (R.pointOf_eq_iff).1 hpt
        refine ⟨e.hom.fst, ?_⟩
        have hsnd : e.hom.snd = 𝟙 idB := Discrete.hom_eq
        have hw := e.hom.w
        rw [hsnd, (t₂.app ⟨b⟩).toFunctor.map_id, Category.comp_id] at hw
        exact (cancel_mono η₂.hom).1 hw
    let fstHom : StackInGroupoids.Hom (StackOver.twoFibreProduct νbar.nu r).X
        νbar.source.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} νbar.nu.left r.left
    obtain ⟨fFst, hfFst_cont, hfFst_eq⟩ := points_map_continuous fstHom
    have hFstEq : ∀ v, fFst v = stackPointsMap fstHom v :=
      chartRegularRep_openRestriction_factorThrough_pointLift_pointMapEq
        fstHom fFst hfFst_eq
    have hcontStack : @Continuous _ _
        (dmFiniteTypeProperStacks.pointsTopology (StackOver.twoFibreProduct νbar.nu r).X)
        (dmFiniteTypeProperStacks.pointsTopology νbar.source.X)
        (stackPointsMap fstHom) := by
      rw [← funext hFstEq]
      exact hfFst_cont
    have hrIFFF : r.left.IsFiberwiseFullyFaithful :=
      (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff
        r.left).mpr fun T => ⟨(hrFF (Opposite.op T)).2, (hrFF (Opposite.op T)).1⟩
    have hFstFF : fstHom.IsFiberwiseFullyFaithful :=
      TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.isFiberwiseFullyFaithful_fst
        νbar.nu.left r.left hrIFFF
    have hinj : Function.Injective (stackPointsMap fstHom) :=
      stackPointsMap_injective_of_fullyFaithful _ fun U => by
        haveI := ((TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff
          fstHom).mp hFstFF U).1
        haveI := ((TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff
          fstHom).mp hFstFF U).2
        exact CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _
    have hopenMapFst : @IsOpenMap _ _
        (dmFiniteTypeProperStacks.pointsTopology (StackOver.twoFibreProduct νbar.nu r).X)
        (dmFiniteTypeProperStacks.pointsTopology νbar.source.X) fFst :=
      birationalChart_j_openMap fstHom hfstRep fFst hfFst_eq
    have hopenStack : @IsOpenMap _ _
        (dmFiniteTypeProperStacks.pointsTopology (StackOver.twoFibreProduct νbar.nu r).X)
        (dmFiniteTypeProperStacks.pointsTopology νbar.source.X)
        (stackPointsMap fstHom) := by
      rw [← funext hFstEq]
      exact hopenMapFst
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (StackOver.twoFibreProduct νbar.nu r).X) :=
      dmFiniteTypeProperStacks.pointsTopology (StackOver.twoFibreProduct νbar.nu r).X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points νbar.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology νbar.source.X
    exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      hcontStack hinj hopenStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points νbar.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology νbar.source.X
  haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points νbar.source.X) := hsrcIrr
  haveI : Nonempty (dmFiniteTypeProperStacks.points
      (StackOver.twoFibreProduct νbar.nu r).X) := hne
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (StackOver.twoFibreProduct νbar.nu r).X) :=
    dmFiniteTypeProperStacks.pointsTopology (StackOver.twoFibreProduct νbar.nu r).X
  exact hopenEmb.irreducibleSpace

end HodgeAtoms.Stack
