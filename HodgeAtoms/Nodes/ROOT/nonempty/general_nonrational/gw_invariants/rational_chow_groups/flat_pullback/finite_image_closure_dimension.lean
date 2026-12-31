module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.image_dimension_le
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.closed_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.spaceRep_cancel_of_fullyFaithful
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.spaceRep_base_property_of_eq
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
  TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Finite maps preserve the dimension of image closures: the image closure of an integral
closed substack of a normalization source, under the normalization map followed by the
inclusion of the normalized substack, is an integral closed substack of the ambient stack
of the same dimension, whose field points are exactly the field points in the closure of
the image. -/
@[blueprint "flat_pullback_finite_image_closure_dimension"]
theorem finite_image_closure_dimension
    (K : Type u) [Field K] {Tgt : StackOver (Spec (CommRingCat.of K))}
    (hTgt : IsDeligneMumford Tgt.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Tgt ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Tgt)
    (B : IntegralClosedSubstack Tgt) (datum : normalizationDatum Tgt B)
    (A : IntegralClosedSubstack datum.source) :
    ∃ (F : IntegralClosedSubstack Tgt), F.dimension = A.dimension ∧
      ∀ b : StackFieldPoint Tgt.X.toSchPseudofunctor,
        F.W.objects.prop ⟨op b.S⟩ b.x ↔
          (show dmFiniteTypeProperStacks.points Tgt.X from
            Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩) ∈
            @closure _ (dmFiniteTypeProperStacks.pointsTopology Tgt.X)
              (Set.range (stackPointsMap
                ((ClosedSubstack.inclusionOver datum.source A.W).left ≫ datum.nu.left ≫
                  (ClosedSubstack.inclusionOver Tgt B.W).left))) := by
  classical
  -- The composite `S → Tgt` and `A → Tgt`.
  let p : StackOver.Hom datum.source Tgt :=
    show datum.source.toOver ⟶ Tgt.toOver from
      datum.nu ≫ (ClosedSubstack.inclusionOver Tgt B.W)
  let φ : StackInGroupoids.Hom A.W.toStack Tgt.X :=
    Pseudofunctor.StrongTrans.vcomp (ClosedSubstack.inclusionOver datum.source A.W).left p.left
  have hsource : IsDeligneMumford datum.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack datum.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack datum.source :=
    ⟨datum.sourceWhole.isDeligneMumford, datum.sourceWhole.isSeparated,
      datum.sourceWhole.isFiniteType⟩
  have hAprops := closedSubstack_inherits_stack_properties datum.source A
  -- `p` is proper: `ν` is proper and the closed inclusion of `B` is proper.
  have hp : IsProperMorphismDMStacks hsource hTgt p :=
    dmStackProperComposition hsource (closedSubstack_inherits_stack_properties Tgt B) hTgt
      datum.nu (ClosedSubstack.inclusionOver Tgt B.W)
      (normalization_morphism_proper Tgt B datum) (closed_inclusion_proper Tgt B)
  -- The image closure `F` in `Tgt`.
  obtain ⟨g, hgcont, hgmk⟩ := exists_continuous_points_map_mk φ
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points A.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology A.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Tgt.X) :=
    dmFiniteTypeProperStacks.pointsTopology Tgt.X
  haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points A.W.toStack) := A.irreducible
  have hirr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology Tgt.X)
      (closure (Set.range g)) := by
    have h1 := (IrreducibleSpace.isIrreducible_univ
      (dmFiniteTypeProperStacks.points A.W.toStack)).image g hgcont.continuousOn
    rw [Set.image_univ] at h1
    exact h1.closure
  obtain ⟨F, hF⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible Tgt hTgt _
    isClosed_closure hirr
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points F.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology F.W.toStack
  have hFprops := closedSubstack_inherits_stack_properties Tgt F
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : A.W.toStack.toSchPseudofunctor.obj T),
      F.W.objects.prop T ((φ.app T).toFunctor.obj w) :=
    IntegralClosedSubstack.map_mem_of_fieldPoints A φ F.W (fun a =>
      (hF ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩).2
        (subset_closure ⟨_, hgmk a⟩))
  let q : StackOver.Hom (A.W.toStackOver datum.source) (F.W.toStackOver Tgt) :=
    A.W.liftOver F.W p hmem
  have hfac : Pseudofunctor.StrongTrans.vcomp q.left
      (ClosedSubstack.inclusionOver Tgt F.W).left = φ :=
    F.W.lift_comp_inclusion φ hmem
  have hqproper : IsProperMorphismDMStacks hAprops hFprops q :=
    isProperMorphismDMStacks_of_closedSubstacks hsource hTgt p hp A.W F.W hAprops hFprops q
      ⟨eqToIso hfac⟩
  -- Density of the image of `q`.
  have hqdense : @Dense (dmFiniteTypeProperStacks.points F.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology F.W.toStack)
      {y | ∃ a : StackFieldPoint A.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points F.W.toStack from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints F.W.toStack))} := by
    obtain ⟨i, hi, hi'⟩ := F.W.exists_isClosedEmbedding_points
    have hrange : ∀ z, i z ∈ closure (Set.range g) := by
      intro z
      induction z using Quot.ind with
      | mk b =>
        have h2 := hi' ⟨b.S, b.isSpecOfField, b.x⟩
        refine h2 ▸ ?_
        exact (hF ⟨b.S, b.isSpecOfField, b.x.obj⟩).1 b.x.property
    refine dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun z => ?_)
    rw [hi.isEmbedding.closure_eq_preimage_closure_image]
    refine closure_mono ?_ (hrange z)
    rintro _ ⟨y, rfl⟩
    induction y using Quot.ind with
    | mk b =>
      refine ⟨_, ⟨⟨b.S, b.isSpecOfField, b.x⟩, rfl⟩, ?_⟩
      exact (hi' ⟨b.S, b.isSpecOfField, (q.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩).trans
        (hgmk ⟨b.S, b.isSpecOfField, b.x⟩).symm
  have hdim_le : F.dimension ≤ A.dimension :=
    image_dimension_le A F q hqproper hqdense
  -- The reverse inequality: `q` is finite representable.
  have htoHolds : ∀ {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G},
      IsRepresentableWith (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}}
        (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z),
          IsFinite (yoneda.preimage (e.hom ≫ q))) f →
      IsRepresentableWith (HoldsViaSome @IsFinite) f := by
    intro F G f hf
    refine ⟨hf.1, hf.2.1, fun T t => ?_⟩
    obtain ⟨R, U, e, hfin⟩ := hf.2.2 T t
    exact ⟨R, ⟨⟨U, e.hom, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso e.hom⟩, hfin⟩⟩
  have hfinν : IsRepresentableWith (HoldsViaSome @IsFinite) datum.nu.left :=
    htoHolds ⟨datum.finite.1, datum.finite.2.1, fun T t =>
      let ⟨R, hR⟩ := datum.finite.2.2 T t
      ⟨R, (finite_presheaf_iff R.toBase).mp hR⟩⟩
  have hfinA : IsRepresentableWith (HoldsViaSome @IsFinite)
      (ClosedSubstack.inclusionOver datum.source A.W).left :=
    htoHolds (ClosedSubstack.inclusionOver_finite datum.source A.W)
  have hfinB : IsRepresentableWith (HoldsViaSome @IsFinite)
      (ClosedSubstack.inclusionOver Tgt B.W).left :=
    htoHolds (ClosedSubstack.inclusionOver_finite Tgt B.W)
  have hcompP : ∀ {X Y Z : Scheme.{u}} (k : X ⟶ Y) (l : Y ⟶ Z),
      IsFinite k → IsFinite l → IsFinite (k ≫ l) := by
    intro X Y Z k l hk hl
    haveI := hk
    haveI := hl
    infer_instance
  have hΘfin : IsRepresentableWith (HoldsViaSome @IsFinite) φ := by
    have h1 := compositionRepresentable_of_comp hcompP datum.nu.left
      (ClosedSubstack.inclusionOver Tgt B.W).left hfinν hfinB
    have h2 := compositionRepresentable_of_comp hcompP
      (ClosedSubstack.inclusionOver datum.source A.W).left _ hfinA h1
    exact h2
  have hqfin : IsRepresentableWith (HoldsViaSome @IsFinite) q.left := by
    have hcomp : IsRepresentableWith (HoldsViaSome @IsFinite)
        (q.left ≫ (ClosedSubstack.inclusionOver Tgt F.W).left) := by
      show IsRepresentableWith (HoldsViaSome @IsFinite)
        (Pseudofunctor.StrongTrans.vcomp q.left (ClosedSubstack.inclusionOver Tgt F.W).left)
      rw [hfac]
      exact hΘfin
    refine isRepresentableWith_of_fiberwise_cancel q.left
      (ClosedSubstack.inclusionOver Tgt F.W).left ?_ hcomp ?_
    · intro T
      exact F.W.toStack.isGroupoid T
    · intro T t R hP
      refine spaceRep_cancel_of_fullyFaithful q.left
        (ClosedSubstack.inclusionOver Tgt F.W).left ?_ T t R hP
      intro S
      have hff := closedSubstack_inclusionOver_fullyFaithful Tgt F.W (op S)
      exact ⟨hff.full, hff.faithful⟩
  have hdim_ge : A.dimension ≤ F.dimension := by
    obtain ⟨U_F, tF, htFE, htFS⟩ := F.etaleAtlas_exists
    obtain ⟨Rq, hRqfin⟩ := hqfin.2.2 U_F tF
    obtain ⟨π, hπfin⟩ := (holdsViaSome_iff_exists Rq.toBase).mp hRqfin
    -- The presentation map `π.a` is representable étale and surjective.
    have hπR : ∀ (T : Scheme.{u})
        (t : (schemeStack T).toSchPseudofunctor.StrongTrans
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Rq.space)),
        ∃ R : SpaceRep (ofPresheafHom π.a) t,
          HoldsViaSome @Etale R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
      intro T t
      have subDisc : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
          {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩}
          (p q : x ⟶ y), p = q := by
        intro F b x y p q
        rcases p with ⟨p⟩; rcases q with ⟨q⟩; rfl
      have eqOfDiscHom : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
          {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩}
          (h : x ⟶ y), x = y := by
        intro F b x y h
        rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩; cases h with | mk h => cases h; rfl
      let s : yoneda.obj T ⟶ Rq.space := homOfStrongTrans t
      let hr := π.isEtaleAtlas.relativelyRepresentable
      let W := hr.pullback s
      let qS : W ⟶ π.U := yoneda.preimage (hr.fst s)
      let qT : W ⟶ T := hr.snd s
      have hpb : IsPullback (yoneda.map qS) (yoneda.map qT) π.a s := by
        simpa [qS, qT] using hr.isPullback s
      have hcomm : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ W),
          π.a.app b (x ≫ qS) = s.app b (x ≫ qT) := by
        intro b x
        have h := congrFun (congrArg (fun η => η.app b) hpb.w) x
        exact h
      let equivF (b : Scheme.{u}ᵒᵖ) :
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj ⟨b⟩) ⥤
            CategoricalPullback
              ((ofPresheafHom π.a).app ⟨b⟩).toFunctor
              ((t.app ⟨b⟩).toFunctor) :=
        { obj := fun x =>
            { fst := ⟨⟨x.down.as ≫ qS⟩⟩
              snd := ⟨⟨x.down.as ≫ qT⟩⟩
              iso := eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ :
                ULift.{u + 1} (Discrete (Rq.space.obj b)))) (hcomm b x.down.as)) }
          map := fun {x y} k => by
            obtain rfl := eqOfDiscHom k
            exact 𝟙 _
          map_id := fun _ => rfl
          map_comp := fun {x y z} k₁ k₂ => by
            obtain rfl := eqOfDiscHom k₁
            obtain rfl := eqOfDiscHom k₂
            simp }
      have hequiv : ∀ b : Scheme.{u}ᵒᵖ, (equivF b).IsEquivalence := by
        intro b
        refine
          { faithful := ⟨fun {_ _} _ _ _ => subDisc _ _⟩
            full := ⟨fun {x y} k => by
              have hS_eq : x.down.as ≫ qS = y.down.as ≫ qS := hom_eq (yoneda.obj π.U) k.fst
              have hT_eq : x.down.as ≫ qT = y.down.as ≫ qT := hom_eq (yoneda.obj T) k.snd
              have hxy : x.down.as = y.down.as := by
                apply yoneda.map_injective
                apply hpb.hom_ext
                · simp [← Functor.map_comp, hS_eq]
                · simp [← Functor.map_comp, hT_eq]
              have hxy' : x = y := by
                rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
                exact congrArg (fun z => (⟨⟨z⟩⟩ :
                  ULift.{u + 1} (Discrete (b.unop ⟶ W)))) hxy
              subst hxy'
              exact ⟨𝟙 x, CategoricalPullback.hom_ext (subDisc _ _) (subDisc _ _)⟩⟩
            essSurj := ⟨fun c => by
              have hc : π.a.app b c.fst.down.as = s.app b c.snd.down.as :=
                hom_eq Rq.space c.iso.hom
              have hsq : yoneda.map c.fst.down.as ≫ π.a =
                  yoneda.map c.snd.down.as ≫ s :=
                yonedaEquiv.injective (by simpa [yonedaEquiv] using hc)
              let u : b.unop ⟶ W := yoneda.preimage (hpb.lift (yoneda.map c.fst.down.as)
                (yoneda.map c.snd.down.as) hsq)
              have huS : u ≫ qS = c.fst.down.as := by
                apply yoneda.map_injective
                rw [Functor.map_comp, yoneda.map_preimage, hpb.lift_fst]
              have huT : u ≫ qT = c.snd.down.as := by
                apply yoneda.map_injective
                rw [Functor.map_comp, yoneda.map_preimage, hpb.lift_snd]
              refine ⟨⟨⟨u⟩⟩, ⟨CategoricalPullback.mkIso
                (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ :
                  ULift.{u + 1} (Discrete (b.unop ⟶ π.U)))) huS))
                (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ :
                  ULift.{u + 1} (Discrete (b.unop ⟶ T)))) huT))
                (subDisc _ _)⟩⟩⟩ }
      let R : SpaceRep (ofPresheafHom π.a) t :=
        { space := yoneda.obj W
          isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj W
          equiv := equivF
          isEquivalence := hequiv
          naturality := fun {b b'} m =>
            NatIso.ofComponents
              (fun x => CategoricalPullback.mkIso
                (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ :
                  ULift.{u + 1} (Discrete (b'.unop ⟶ π.U))))
                  (Category.assoc m.unop x.down.as qS)))
                (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ :
                  ULift.{u + 1} (Discrete (b'.unop ⟶ T))))
                  (Category.assoc m.unop x.down.as qT)))
                (subDisc _ _))
              (fun {x y} k => by
                obtain rfl := eqOfDiscHom k
                exact CategoricalPullback.hom_ext (subDisc _ _) (subDisc _ _)) }
      have htoBase : R.toBase = yoneda.map qT := by
        ext b x
        exact SpaceRep.toBase_app R b x
      refine ⟨R, ?_, ?_⟩
      · rw [htoBase]
        exact ⟨⟨W, 𝟙 _, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, by
          simpa [qT] using π.isEtaleAtlas.etale_snd s⟩
      · rw [htoBase]
        exact ⟨⟨W, 𝟙 _, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, by
          simpa [qT] using π.isEtaleAtlas.surjective_snd s⟩
    have hπE : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom π.a) := by
      refine ⟨(schemeStack π.U).isGroupoid, fun _ => inferInstance, fun T t => ?_⟩
      obtain ⟨R, hE, _hS⟩ := hπR T t
      exact ⟨R, hE⟩
    have hπS : IsRepresentableWith (HoldsViaSome @Surjective) (ofPresheafHom π.a) := by
      refine ⟨(schemeStack π.U).isGroupoid, fun _ => inferInstance, fun T t => ?_⟩
      obtain ⟨R, _hE, hS⟩ := hπR T t
      exact ⟨R, hS⟩
    -- The pullback scheme `π.U` is an étale atlas of `A`, finite over `U_F`.
    let tA : StackInGroupoids.Hom (schemeStack π.U) A.W.toStack :=
      ofPresheafHom π.a ≫ Rq.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left tF
    have hfstE : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left tF) :=
      twoFiberProductFst_isRepresentableWith_gen q.left tF
        (fun T => A.W.toStack.isGroupoid T) (fun T => (schemeStack U_F).isGroupoid T) htFE
    have hfstS : IsRepresentableWith (HoldsViaSome @Surjective)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left tF) :=
      twoFiberProductFst_isRepresentableWith_gen q.left tF
        (fun T => A.W.toStack.isGroupoid T) (fun T => (schemeStack U_F).isGroupoid T) htFS
    have hbicat_fstE : IsRepresentableWith (HoldsViaSome @Etale)
        (Rq.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left tF) :=
      IsRepresentableWith.comp_equivalence Rq.bicategoricalEquivalence hfstE
    have hbicat_fstS : IsRepresentableWith (HoldsViaSome @Surjective)
        (Rq.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left tF) :=
      IsRepresentableWith.comp_equivalence Rq.bicategoricalEquivalence hfstS
    have htAE : IsRepresentableWith (HoldsViaSome @Etale) tA :=
      compositionRepresentableEtale _ _ hπE hbicat_fstE
    have htAS : IsRepresentableWith (HoldsViaSome @Surjective) tA :=
      compositionRepresentableSurjective _ _ hπE hπS hbicat_fstS
    have hdimT' : topologicalKrullDim π.U = A.dimension :=
      A.dimension_eq_atlas π.U tA htAE htAS
    have hdimUF : topologicalKrullDim U_F = F.dimension :=
      F.dimension_eq_atlas U_F tF htFE htFS
    haveI : IsFinite (yoneda.preimage (π.a ≫ Rq.toBase)) := hπfin
    have hle : topologicalKrullDim π.U ≤ topologicalKrullDim U_F :=
      (yoneda.preimage (π.a ≫ Rq.toBase)).topologicalKrullDim_le
    rw [hdimT', hdimUF] at hle
    exact hle
  refine ⟨F, le_antisymm hdim_le hdim_ge, fun b => ?_⟩
  have hrange : Set.range g = Set.range (stackPointsMap
      ((ClosedSubstack.inclusionOver datum.source A.W).left ≫ datum.nu.left ≫
        (ClosedSubstack.inclusionOver Tgt B.W).left)) := by
    congr 1
    funext z
    induction z using Quot.ind with
    | mk a =>
      exact (hgmk a).trans (stackPointsMap_mk _ a.S a.isSpecOfField a.x).symm
  refine (hF b).trans ?_
  rw [hrange]
  exact Iff.rfl

end HodgeAtoms.Stack
