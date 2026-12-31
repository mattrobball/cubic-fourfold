module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.closed_chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder


@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Over a locally Noetherian base, every maximal integral closed substack `Z` of `W`
is detected by a generic component point of a locally Noetherian étale scheme atlas of
`W`. This point and the generic point of `Z` have the same image in `X`. -/
@[blueprint "dm_closed_substack_witness_atlas_exists"]
theorem closedSubstack_witnessAtlas_exists
    {B : Scheme.{u}} [IsLocallyNoetherian B] {X : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W : ClosedSubstack X.X) (Z : IntegralClosedSubstack X)
    (hZW : Z.W ≤ W)
    (hmax : ∀ Y : IntegralClosedSubstack X, Y.W ≤ W → Z.W ≤ Y.W → Y.W ≤ Z.W) :
    ∃ (A : Scheme.{u}) (_ : IsLocallyNoetherian A)
      (p : StackInGroupoids.Hom (schemeStack A) W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      ∃ a : A, a ∈ genericPoints A ∧
        IsSubstackGenericPointImage X.X Z.W
          (dmFiniteTypeProperStacks.pointOfScheme X.X A (p.vcomp (W.inclusionOver X).left) a) := by
  open Bicategory Opposite Limits TauCeti in
  classical
  obtain ⟨hXdm, hXsep, hXft⟩ := hX
  have hAtlasW : ∃ (A : Scheme.{u}) (_ : IsLocallyNoetherian A)
      (p : StackInGroupoids.Hom (schemeStack A) W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p := by
    obtain ⟨U, q, hqE, hqS⟩ := hXdm.exists_etale_atlas
    let i := (W.inclusionOver X).left
    obtain ⟨R, hR⟩ : ∃ R : SpaceRep i q,
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase :=
      W.isClosedImmersion.2.2 U q
    let g : yoneda.obj U ⟶ yoneda.obj U := 𝟙 _
    let A : Scheme.{u} := hR.1.pullback g
    let j : A ⟶ U := hR.1.snd g
    have hClosed : AlgebraicGeometry.IsClosedImmersion j := hR.property_snd g
    let fst : yoneda.obj A ⟶ R.space := hR.1.fst g
    have hpb : IsPullback fst (yoneda.map j) R.toBase g := hR.1.isPullback g
    have hfst : IsIso fst := hpb.isIso_fst_of_isIso
    let ePS : (schemeStack A).toSchPseudofunctor ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
      HodgeAtoms.Stack.ofPresheafHom fst
    let eInvPS : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶ (schemeStack A).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (inv fst)
    have thinA : ∀ (b : Scheme.{u}ᵒᵖ)
        (x y : (schemeStack A).toSchPseudofunctor.obj ⟨b⟩) (k l : x ⟶ y), k = l := by
      intro b x y k l
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj A).obj b)) := x
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj A).obj b)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    have thinR : ∀ (b : Scheme.{u}ᵒᵖ)
        (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) (k l : x ⟶ y), k = l := by
      intro b x y k l
      let x' : ULift.{u + 1} (Discrete (R.space.obj b)) := x
      let y' : ULift.{u + 1} (Discrete (R.space.obj b)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    let eEquiv (b : Scheme.{u}ᵒᵖ) :
        CategoryTheory.Equivalence.{u, u} ((schemeStack A).toSchPseudofunctor.obj ⟨b⟩)
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) :=
      CategoryTheory.Equivalence.mk
        (ePS.app ⟨b⟩).toFunctor
        (eInvPS.app ⟨b⟩).toFunctor
        (NatIso.ofComponents
          (fun x => eqToIso (by
            cases x with | up x => cases x with | mk x =>
            change ULift.up (Discrete.mk x) =
              ULift.up (Discrete.mk ((inv fst).app b (fst.app b x)))
            have h := congrArg (fun φ : yoneda.obj A ⟶ yoneda.obj A => φ.app b x)
              (IsIso.hom_inv_id fst)
            exact congrArg (fun y => ULift.up (Discrete.mk y)) h.symm))
          (fun _ => thinA b _ _ _ _))
        (NatIso.ofComponents
          (fun x => eqToIso (by
            cases x with | up x => cases x with | mk x =>
            change ULift.up (Discrete.mk (fst.app b ((inv fst).app b x))) =
              ULift.up (Discrete.mk x)
            have h := congrArg (fun φ : R.space ⟶ R.space => φ.app b x) (IsIso.inv_hom_id fst)
            exact congrArg (fun y => ULift.up (Discrete.mk y)) h))
          (fun _ => thinR b _ _ _ _))
    let R' : SpaceRep i q :=
      { space := yoneda.obj A
        isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj A
        equiv := fun b => (ePS.app ⟨b⟩).toFunctor ⋙ R.equiv b
        isEquivalence := fun b =>
          @Functor.isEquivalence_trans _ _ _ _ _ _ (ePS.app ⟨b⟩).toFunctor (R.equiv b)
            (eEquiv b).isEquivalence_functor (R.isEquivalence b)
        naturality := fun {b b'} u =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (Cat.Hom.toNatIso (ePS.naturality u.toLoc)) _ ≪≫
            Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (R.naturality u) ≪≫
            (Functor.associator _ _ _).symm }
    let e := R'.bicategoricalEquivalence
    obtain ⟨pW, hpWE, hpWS⟩ := closed_chart_atlas X W U q hqE hqS A e
    have hqSmooth : IsRepresentableWith (HoldsViaSome @Smooth) q := by
      refine ⟨hqE.1, hqE.2.1, fun T t => ?_⟩
      obtain ⟨R₀, π, hπ⟩ := hqE.2.2 T t
      have : Etale (yoneda.preimage (π.a ≫ R₀.toBase)) := hπ
      exact ⟨R₀, π, inferInstance⟩
    let AU : SmoothAtlas X.X.toSchPseudofunctor :=
      { U := U, map := q, isSmooth := hqSmooth, isSurjective := hqS }
    obtain ⟨_, U₀, _, hLFT₀⟩ := hXft
    have hLFTU : LocallyOfFiniteType
        (X.str ((q.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) :=
      finite_type_atlas_lft_transfer _ hXdm.isAlgebraicStack U₀ AU hLFT₀
    have hU : IsLocallyNoetherian U :=
      LocallyOfFiniteType.isLocallyNoetherian
        (X.str ((q.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))
    let : AlgebraicGeometry.IsClosedImmersion j := hClosed
    let : IsLocallyNoetherian U := hU
    have hA : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian j
    exact ⟨A, hA, pW, hpWE, hpWS⟩
  rcases hAtlasW with ⟨A, hA, p, hpE, hpS⟩
  have hGeneric : ∃ a : A, a ∈ genericPoints A ∧
      IsSubstackGenericPointImage X.X Z.W
        (dmFiniteTypeProperStacks.pointOfScheme X.X A
          (p.vcomp (W.inclusionOver X).left) a) := by
    let : X.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := X.X.isStack
    let : W.toStack.toSchPseudofunctor.IsStack Scheme.fppfTopology := W.toStack.isStack
    let A_atlas : SmoothAtlas W.toStack.toSchPseudofunctor :=
      { U := A
        map := p
        isSmooth := ⟨hpE.1, hpE.2.1, fun S s => by
          obtain ⟨R, π, hπ⟩ := hpE.2.2 S s
          have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
          exact ⟨R, π, inferInstance⟩⟩
        isSurjective := hpS }
    have hπA_surj : Function.Surjective (dmFiniteTypeProperStacks.pointOfScheme W.toStack A p) :=
      (points_atlas_and_space_agreement.2 A_atlas).2.2
    let : TopologicalSpace (dmFiniteTypeProperStacks.points W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    let : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
    obtain ⟨ιW, hιW_emb, hιW_mk⟩ := W.exists_isClosedEmbedding_points
    obtain ⟨ιZ, hιZ_emb, hιZ_mk⟩ := Z.W.exists_isClosedEmbedding_points
    have hFieldSub : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
      intro S hS
      obtain ⟨K, hK, ⟨e⟩⟩ := hS
      let _ := hK.toField
      let e : S ≅ Spec (CommRingCat.of K) := e
      refine ⟨⟨fun s₁ s₂ => ?_⟩, ⟨e.inv (Classical.arbitrary (PrimeSpectrum K))⟩⟩
      rw [← Scheme.hom_inv_apply e s₁, ← Scheme.hom_inv_apply e s₂,
        Subsingleton.elim (e.hom s₁) (e.hom s₂)]
    have hStackPoints_eq : ∀ {G : StackInGroupoids.{u}}
        {a b : StackFieldPoint G.toSchPseudofunctor},
        (Quot.mk _ a : StackPoints G) = Quot.mk _ b →
          ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
            Nonempty ((G.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
              (G.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
      intro G a b h
      let rel (x y : StackFieldPoint G.toSchPseudofunctor) : Prop :=
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ x.S) (j : L ⟶ y.S),
          Nonempty ((G.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x.x ≅
            (G.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y.x)
      have hEq : Equivalence rel :=
        { refl := fun x => ⟨x.S, x.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
          symm := fun {x y} ⟨L, hL, i, j, ⟨e⟩⟩ => ⟨L, hL, j, i, ⟨e.symm⟩⟩
          trans := by
            rintro x y z ⟨L1, hL1, i1, j1, ⟨e1⟩⟩ ⟨L2, hL2, i2, j2, ⟨e2⟩⟩
            let pt1 : L1 := Classical.choice (hFieldSub hL1).2
            let pt2 : L2 := Classical.choice (hFieldSub hL2).2
            have hpt : j1 pt1 = i2 pt2 := @Subsingleton.elim _ (hFieldSub y.isSpecOfField).1 _ _
            obtain ⟨q, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j1) (g := i2) pt1 pt2 hpt
            let Q := Limits.pullback j1 i2
            let t1 : Spec (Q.residueField q) ⟶ L1 := Q.fromSpecResidueField q ≫ Limits.pullback.fst j1 i2
            let s1 : Spec (Q.residueField q) ⟶ L2 := Q.fromSpecResidueField q ≫ Limits.pullback.snd j1 i2
            have hcomp : t1 ≫ j1 = s1 ≫ i2 := by
              simp [t1, s1, Category.assoc, Limits.pullback.condition]
            let iso1 := (Cat.Hom.toNatIso (G.toSchPseudofunctor.mapComp i1.op.toLoc t1.op.toLoc)).app x.x
            let iso2 := (Cat.Hom.toNatIso (G.toSchPseudofunctor.mapComp j1.op.toLoc t1.op.toLoc)).app y.x
            let iso3 := (Cat.Hom.toNatIso (G.toSchPseudofunctor.mapComp i2.op.toLoc s1.op.toLoc)).app y.x
            let iso4 := (Cat.Hom.toNatIso (G.toSchPseudofunctor.mapComp j2.op.toLoc s1.op.toLoc)).app z.x
            have heq_map : (G.toSchPseudofunctor.map (t1 ≫ j1).op.toLoc).toFunctor.obj y.x ≅
                (G.toSchPseudofunctor.map (s1 ≫ i2).op.toLoc).toFunctor.obj y.x :=
              eqToIso (by rw [hcomp])
            refine ⟨Spec (Q.residueField q), ⟨Q.residueField q, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              t1 ≫ i1, s1 ≫ j2, ⟨?_⟩⟩
            exact iso1 ≪≫ (G.toSchPseudofunctor.map t1.op.toLoc).toFunctor.mapIso e1 ≪≫
              iso2.symm ≪≫ heq_map ≪≫ iso3 ≪≫
              (G.toSchPseudofunctor.map s1.op.toLoc).toFunctor.mapIso e2 ≪≫ iso4.symm }
      exact hEq.eqvGen_iff.mp (Quot.eqvGen_exact h)
    have hιW_scheme : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W.toStack)
        (s : T), ιW (dmFiniteTypeProperStacks.pointOfScheme W.toStack T t s) =
          dmFiniteTypeProperStacks.pointOfScheme X.X T (t.vcomp (W.inclusionOver X).left) s := by
      intro T t s
      have h1 := hιW_mk ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
          ((t.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩)⟩
      refine h1.trans ?_
      refine Quot.sound ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
        (Cat.Hom.toNatIso ((W.inclusionOver X).left.naturality
          (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
        (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField s)))))).symm.app _
    have hιZ_scheme : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack)
        (s : T), ιZ (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t s) =
          dmFiniteTypeProperStacks.pointOfScheme X.X T (t.vcomp (Z.W.inclusionOver X).left) s := by
      intro T t s
      have h1 := hιZ_mk ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (Z.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
          ((t.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩)⟩
      refine h1.trans ?_
      refine Quot.sound ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
        (Cat.Hom.toNatIso ((Z.W.inclusionOver X).left.naturality
          (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
        (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField s)))))).symm.app _
    -- Step 1: `|Z|` has a generic point `η`.
    obtain ⟨η, hη⟩ := integral_points_generic Z
    -- Step 2: Field-point membership in `W` via `Set.range ιW`.
    have hW_mem : ∀ b : StackFieldPoint X.X.toSchPseudofunctor,
        (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩) ∈ Set.range ιW →
          W.objects.prop ⟨op b.S⟩ b.x := by
      rintro b ⟨q, hq⟩
      obtain ⟨⟨S_q, hS_q, y_q⟩, rfl⟩ := Quot.exists_rep (show StackPoints W.toStack from q)
      rw [hιW_mk ⟨S_q, hS_q, y_q⟩] at hq
      obtain ⟨L, hL, iL, jL, ⟨eL⟩⟩ := hStackPoints_eq hq.symm
      have hiso := W.isClosedUnderIsomorphisms
      have hres := W.isClosedUnderMapObj
      have hci := W.isClosedImmersion
      let PW : X.X.toSchPseudofunctor.ObjectProperty := W.objects
      have hwL : W.objects.prop ⟨op L⟩ ((X.X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj b.x) := by
        have h1 : W.objects.prop ⟨op L⟩ ((X.X.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj y_q.obj) :=
          ((W.toStack.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj y_q).property
        have := hiso.isClosedUnderIsomorphisms ⟨op L⟩
        exact (PW.prop ⟨op L⟩).prop_of_iso eL.symm h1
      let qS : StackInGroupoids.Hom (schemeStack b.S) X.X :=
        pointTrans X.X.toSchPseudofunctor b.S b.x
      obtain ⟨_, _, hrep⟩ := hci
      obtain ⟨R, hR⟩ := hrep b.S qS
      have hrepBase : yoneda.relativelyRepresentable R.toBase := hR.rep
      let g_id : yoneda.obj b.S ⟶ yoneda.obj b.S := 𝟙 _
      let Z_S : Scheme.{u} := hrepBase.pullback g_id
      let iZ_S : Z_S ⟶ b.S := hrepBase.snd g_id
      have hpb : IsPullback (hrepBase.fst g_id) (yoneda.map iZ_S) R.toBase g_id :=
        hrepBase.isPullback g_id
      have hiZ_S : AlgebraicGeometry.IsClosedImmersion iZ_S :=
        hR.property g_id (hrepBase.fst g_id) iZ_S hpb
      have : IsIso (hrepBase.fst g_id) := hpb.isIso_fst_of_isIso
      let eR : yoneda.obj Z_S ≅ R.space := asIso (hrepBase.fst g_id)
      have heR : eR.hom ≫ R.toBase = yoneda.map iZ_S := by
        simpa [eR, g_id] using hpb.w
      have hsurj : Surjective iZ_S := by
        refine ⟨fun u => ?_⟩
        let g_obj : (schemeStack b.S).toSchPseudofunctor.obj ⟨op L⟩ :=
          show ULift.{u + 1} (Discrete (L ⟶ b.S)) from ⟨⟨iL⟩⟩
        let c : Limits.CategoricalPullback (PW.ι.app ⟨op L⟩).toFunctor (qS.app ⟨op L⟩).toFunctor :=
          { fst := ⟨(qS.app ⟨op L⟩).toFunctor.obj g_obj, hwL⟩
            snd := g_obj
            iso := Iso.refl _ }
        have := R.isEquivalence (op L)
        let x_obj := (R.equiv (op L)).objPreimage c
        let α : (R.equiv (op L)).obj x_obj ≅ c := (R.equiv (op L)).objObjPreimageIso c
        let x_pt : R.space.obj (op L) := pt R.space x_obj
        have hx_pt : R.toBase.app (op L) x_pt = iL := hom_eq (yoneda.obj b.S) α.hom.snd
        let z_map : L ⟶ Z_S := eR.inv.app (op L) x_pt
        have hz_map : z_map ≫ iZ_S = iL := by
          calc z_map ≫ iZ_S
            _ = (yoneda.map iZ_S).app (op L) z_map := rfl
            _ = (eR.hom ≫ R.toBase).app (op L) (eR.inv.app (op L) x_pt) := by rw [← heR]
            _ = R.toBase.app (op L) ((eR.inv ≫ eR.hom).app (op L) x_pt) := rfl
            _ = R.toBase.app (op L) x_pt := by simp
            _ = iL := hx_pt
        let l₀ : L := Classical.choice (hFieldSub hL).2
        refine ⟨z_map l₀, ?_⟩
        rw [← Scheme.Hom.comp_apply, hz_map]
        exact @Subsingleton.elim _ (hFieldSub b.isSpecOfField).1 _ _
      have hRedS : IsReduced b.S := by
        obtain ⟨K, hK, ⟨eS⟩⟩ := b.isSpecOfField
        let _ := hK.toField
        exact isReduced_of_isOpenImmersion eS.hom
      have hiZ_iso : IsIso iZ_S := AlgebraicGeometry.isIso_of_isClosedImmersion_of_surjective iZ_S
      let g_S : b.S ⟶ Z_S := inv iZ_S
      let x_S : R.space.obj (op b.S) := eR.hom.app (op b.S) g_S
      let c_S := (R.equiv (op b.S)).obj
        (show ULift.{u + 1} (Discrete (R.space.obj (op b.S))) from ⟨⟨x_S⟩⟩)
      have hpt_S : pt (yoneda.obj b.S) c_S.snd = 𝟙 b.S := by
        change R.toBase.app (op b.S) (eR.hom.app (op b.S) g_S) = 𝟙 b.S
        change (eR.hom ≫ R.toBase).app (op b.S) g_S = 𝟙 b.S
        rw [heR]
        change g_S ≫ iZ_S = 𝟙 b.S
        simp [g_S]
      have hc_S_eq : c_S.snd = (show ULift.{u + 1} (Discrete (b.S ⟶ b.S)) from ⟨⟨𝟙 b.S⟩⟩) :=
        ULift.ext (Discrete.ext hpt_S)
      have h1 : W.objects.prop ⟨op b.S⟩ ((qS.app ⟨op b.S⟩).toFunctor.obj c_S.snd) := by
        have := hiso.isClosedUnderIsomorphisms ⟨op b.S⟩
        exact (PW.prop ⟨op b.S⟩).prop_of_iso c_S.iso c_S.fst.property
      rw [hc_S_eq] at h1
      have := hiso.isClosedUnderIsomorphisms ⟨op b.S⟩
      exact (PW.prop ⟨op b.S⟩).prop_of_iso
        ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op b.S)))).app b.x) h1
    -- Step 3: Lift `η` to `a₀ ∈ A`, take a generic point `a ∈ genericPoints A` specializing to `a₀`,
    -- and use maximality of `Z` in `W` to show `g a` is a generic point image of `|Z|`.
    obtain ⟨⟨S_η, hS_η, z_η⟩, hη_eq⟩ := Quot.exists_rep (show StackPoints Z.W.toStack from η)
    have hw_η : W.objects.prop ⟨op S_η⟩ z_η.obj :=
      ClosedSubstack.le_iff.mp hZW ⟨op S_η⟩ z_η.obj z_η.property
    let w_η : W.toStack.toSchPseudofunctor.obj ⟨op S_η⟩ := ⟨z_η.obj, hw_η⟩
    let q_η : dmFiniteTypeProperStacks.points W.toStack := Quot.mk _ ⟨S_η, hS_η, w_η⟩
    obtain ⟨a₀, ha₀⟩ := hπA_surj q_η
    let g : A → dmFiniteTypeProperStacks.points X.X :=
      fun s => dmFiniteTypeProperStacks.pointOfScheme X.X A (p.vcomp (W.inclusionOver X).left) s
    have hg_eq : ∀ s : A, g s = ιW (dmFiniteTypeProperStacks.pointOfScheme W.toStack A p s) :=
      fun s => (hιW_scheme A p s).symm
    have hg_cont : Continuous g := by
      change Continuous (StackPoints.ofScheme (p.vcomp (W.inclusionOver X).left))
      exact continuous_iSup_rng (i := A)
        (continuous_iSup_rng (i := p.vcomp (W.inclusionOver X).left) continuous_coinduced_rng)
    have hga₀ : g a₀ = ιZ η := by
      rw [hg_eq a₀, ha₀, hιW_mk ⟨S_η, hS_η, w_η⟩, ← hη_eq]
      exact (hιZ_mk ⟨S_η, hS_η, z_η⟩).symm
    let C : Set A := irreducibleComponent a₀
    have hC_mem : C ∈ irreducibleComponents A := irreducibleComponent_mem_irreducibleComponents a₀
    have hC_closed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC_mem
    let a : A := hC_mem.1.genericPoint
    have ha_C : IsGenericPoint a C := hC_mem.1.isGenericPoint_genericPoint hC_closed
    have ha_gen : a ∈ genericPoints A := by
      change closure ({a} : Set A) ∈ irreducibleComponents A
      rw [ha_C]
      exact hC_mem
    have ha_spec : a ⤳ a₀ := ha_C.specializes mem_irreducibleComponent
    have hga_spec : g a ⤳ ιZ η := hga₀ ▸ ha_spec.map hg_cont
    let T' : Set (dmFiniteTypeProperStacks.points X.X) := closure {g a}
    have hT'_closed : IsClosed T' := isClosed_closure
    have hT'_irr : IsIrreducible T' := isIrreducible_singleton.closure
    have hZ_sub_T' : Set.range ιZ ⊆ T' := by
      rintro _ ⟨z, rfl⟩
      have hz : z ∈ closure ({η} : Set _) := by rw [hη]; exact Set.mem_univ z
      have h1 : ιZ z ∈ closure (ιZ '' ({η} : Set _)) :=
        image_closure_subset_closure_image hιZ_emb.continuous ⟨z, hz, rfl⟩
      rw [Set.image_singleton] at h1
      exact (isClosed_closure.closure_subset_iff.2
        (Set.singleton_subset_iff.2 hga_spec.mem_closure)) h1
    have hT'_sub_W : T' ⊆ Set.range ιW := by
      refine closure_minimal (Set.singleton_subset_iff.2 ?_) hιW_emb.isClosed_range
      exact ⟨dmFiniteTypeProperStacks.pointOfScheme W.toStack A p a, (hg_eq a).symm⟩
    obtain ⟨Z', hZ'⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible X
      ⟨hXdm, hXsep, hXft⟩ T' hT'_closed hT'_irr
    have hZ'_le_W : Z'.W ≤ W := by
      apply ClosedSubstack.le_iff.mpr
      intro T_loc z hz
      exact IntegralClosedSubstack.map_mem_of_fieldPoints Z' (Z'.W.inclusionOver X).left W
        (fun b => hW_mem ⟨b.S, b.isSpecOfField, b.x.obj⟩
          (hT'_sub_W ((hZ' ⟨b.S, b.isSpecOfField, b.x.obj⟩).mp b.x.property)))
        T_loc ⟨z, hz⟩
    have hZ_le_Z' : Z.W ≤ Z'.W := by
      apply ClosedSubstack.le_iff.mpr
      intro T_loc z hz
      exact IntegralClosedSubstack.map_mem_of_fieldPoints Z (Z.W.inclusionOver X).left Z'.W
        (fun b => (hZ' ⟨b.S, b.isSpecOfField, b.x.obj⟩).mpr
          (hZ_sub_T' ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩, hιZ_mk b⟩))
        T_loc ⟨z, hz⟩
    have hZ'_le_Z : Z'.W ≤ Z.W := hmax Z' hZ'_le_W hZ_le_Z'
    have hT'_sub_Z : T' ⊆ Set.range ιZ := by
      intro q hq
      obtain ⟨⟨S_q, hS_q, x_q⟩, rfl⟩ := Quot.exists_rep (show StackPoints X.X from q)
      have hxqZ' : Z'.W.objects.prop ⟨op S_q⟩ x_q := (hZ' ⟨S_q, hS_q, x_q⟩).mpr hq
      have hxqZ : Z.W.objects.prop ⟨op S_q⟩ x_q := ClosedSubstack.le_iff.mp hZ'_le_Z ⟨op S_q⟩ x_q hxqZ'
      exact ⟨Quot.mk _ ⟨S_q, hS_q, ⟨x_q, hxqZ⟩⟩, hιZ_mk ⟨S_q, hS_q, ⟨x_q, hxqZ⟩⟩⟩
    obtain ⟨z', hz'⟩ := hT'_sub_Z (subset_closure (Set.mem_singleton (g a)))
    have hz'_gen : IsGenericPoint z' Set.univ := by
      rw [IsGenericPoint]
      rw [hιZ_emb.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton, hz']
      refine Set.eq_univ_of_forall fun u => ?_
      exact hZ_sub_T' ⟨u, rfl⟩
    obtain ⟨⟨T, hT, w⟩, hw_eq⟩ := Quot.exists_rep (show StackPoints Z.W.toStack from z')
    let t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack :=
      pointTrans Z.W.toStack.toSchPseudofunctor T w
    let x : T := Classical.choice (hFieldSub hT).2
    have htx : dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x = z' := by
      rw [← hw_eq]
      refine Quot.sound ⟨Spec (T.residueField x), ⟨T.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, T.fromSpecResidueField x, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField x)))))).app _ ≪≫
        (Z.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField x).op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId (.mk (op T)))).app w)
    refine ⟨a, ha_gen, T, t, x, htx.symm ▸ hz'_gen, ?_⟩
    change dmFiniteTypeProperStacks.pointOfScheme X.X T (t.vcomp (Z.W.inclusionOver X).left) x = _
    rw [← hιZ_scheme T t x, htx, hz']
  exact ⟨A, hA, p, hpE, hpS, hGeneric⟩

end HodgeAtoms.Stack
