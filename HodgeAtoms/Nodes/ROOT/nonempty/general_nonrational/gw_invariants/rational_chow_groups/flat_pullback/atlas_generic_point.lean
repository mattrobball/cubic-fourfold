module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order

@[expose] public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A generic point of an etale surjective atlas of the scheme-theoretic inverse image lies
over the generic point of the reduced component `Z`. -/
@[blueprint "dm_stack_atlas_generic_point"]
theorem atlas_generic_point
    {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f V Z)
    (A : Scheme.{u})
    (p : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left))
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    ∃ (a : A), a ∈ genericPoints A ∧
      (∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack) (x : T),
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x) Set.univ ∧
        dmFiniteTypeProperStacks.pointOfScheme X.X T
          (t.vcomp (Z.W.inclusionOver X).left) x =
          dmFiniteTypeProperStacks.pointOfScheme X.X A
            (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)) a) := by
  classical
  let _ := hY
  let : X.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := X.X.isStack
  let : Y.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := Y.X.isStack
  let : V.W.toStack.toSchPseudofunctor.IsStack Scheme.fppfTopology := V.W.toStack.isStack
  -- Package the 2-fibre product `X ×_Y V` as a `StackInGroupoids`.
  let P : StackInGroupoids.{u} :=
    { toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left
      isGroupoid := fun T => hpE.2.1 T
      isStack := twoFibreProduct_isStack.{u, u + 1} Scheme.fppfTopology f.left (V.W.inclusionOver Y).left }
  let fst : StackInGroupoids.Hom P X.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left
  -- `p : h_A ⟶ P` is an étale surjective atlas, hence a smooth atlas; its map on points is surjective.
  let A_atlas : SmoothAtlas P.toSchPseudofunctor :=
    { U := A
      map := p
      isSmooth := ⟨hpE.1, hpE.2.1, fun S s => by
        obtain ⟨R, π, hπ⟩ := hpE.2.2 S s
        have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
        exact ⟨R, π, inferInstance⟩⟩
      isSurjective := hpS }
  have hπA_surj : Function.Surjective (dmFiniteTypeProperStacks.pointOfScheme P A p) :=
    (points_atlas_and_space_agreement.2 A_atlas).2.2
  -- Continuous maps on stack points: `|P| → |X|` and `|X| → |Y|`, and closed embeddings `|Z|, |V|`.
  let : TopologicalSpace (dmFiniteTypeProperStacks.points P) :=
    dmFiniteTypeProperStacks.pointsTopology P
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  obtain ⟨φ, hφ_cont, hφ_mk⟩ := exists_continuous_points_map_mk fst
  obtain ⟨fbar, hfbar_cont, hfbar_mk⟩ := exists_continuous_points_map_mk f.left
  obtain ⟨ιZ, hιZ_emb, hιZ_mk⟩ := Z.W.exists_isClosedEmbedding_points
  obtain ⟨ιV, hιV_emb, hιV_mk⟩ := V.W.exists_isClosedEmbedding_points
  have hFieldSub : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun s₁ s₂ => ?_⟩, ⟨e.inv (Classical.arbitrary (PrimeSpectrum K))⟩⟩
    rw [← Scheme.hom_inv_apply e s₁, ← Scheme.hom_inv_apply e s₂,
      Subsingleton.elim (e.hom s₁) (e.hom s₂)]
  -- Equivalence-relation characterization of equality in `StackPoints`.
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
  have hφ_scheme : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) P) (s : T),
      φ (dmFiniteTypeProperStacks.pointOfScheme P T t s) =
        dmFiniteTypeProperStacks.pointOfScheme X.X T (t.vcomp fst) s := by
    intro T t s
    have h1 := hφ_mk ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (P.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
        ((t.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩)⟩
    refine h1.trans ?_
    refine Quot.sound ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
        (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
      (Cat.Hom.toNatIso (fst.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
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
  have hZ_gen : ∃ η : dmFiniteTypeProperStacks.points Z.W.toStack,
      IsGenericPoint η Set.univ := integral_points_generic Z
  -- Step 2: Field-point membership in a closed substack via `Set.range ιV`.
  have hV_mem : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ Set.range ιV →
        V.W.objects.prop ⟨op a.S⟩ a.x := by
    rintro a ⟨q, hq⟩
    obtain ⟨⟨S_q, hS_q, y_q⟩, rfl⟩ := Quot.exists_rep (show StackPoints V.W.toStack from q)
    rw [hιV_mk ⟨S_q, hS_q, y_q⟩] at hq
    obtain ⟨L, hL, iL, jL, ⟨eL⟩⟩ := hStackPoints_eq hq.symm
    have hiso := V.W.isClosedUnderIsomorphisms
    have hres := V.W.isClosedUnderMapObj
    have hstack := V.W.isStack
    have hci := V.W.isClosedImmersion
    let PV : Y.X.toSchPseudofunctor.ObjectProperty := V.W.objects
    have hvL : V.W.objects.prop ⟨op L⟩ ((Y.X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj a.x) := by
      have h1 : V.W.objects.prop ⟨op L⟩ ((Y.X.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj y_q.obj) :=
        ((V.W.toStack.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj y_q).property
      have := hiso.isClosedUnderIsomorphisms ⟨op L⟩
      exact (PV.prop ⟨op L⟩).prop_of_iso eL.symm h1
    -- Base-change the closed immersion `V.W ⟶ Y` along `pointTrans Y a.S a.x : h_{a.S} ⟶ Y`.
    let qS : StackInGroupoids.Hom (schemeStack a.S) Y.X :=
      pointTrans Y.X.toSchPseudofunctor a.S a.x
    obtain ⟨_, _, hrep⟩ := hci
    obtain ⟨R, hR⟩ := hrep a.S qS
    have hrepBase : yoneda.relativelyRepresentable R.toBase := hR.rep
    let g_id : yoneda.obj a.S ⟶ yoneda.obj a.S := 𝟙 _
    let Z_S : Scheme.{u} := hrepBase.pullback g_id
    let iZ_S : Z_S ⟶ a.S := hrepBase.snd g_id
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
      let g_obj : (schemeStack a.S).toSchPseudofunctor.obj ⟨op L⟩ :=
        show ULift.{u + 1} (Discrete (L ⟶ a.S)) from ⟨⟨iL⟩⟩
      let c : Limits.CategoricalPullback (PV.ι.app ⟨op L⟩).toFunctor (qS.app ⟨op L⟩).toFunctor :=
        { fst := ⟨(qS.app ⟨op L⟩).toFunctor.obj g_obj, hvL⟩
          snd := g_obj
          iso := Iso.refl _ }
      have := R.isEquivalence (op L)
      let x_obj := (R.equiv (op L)).objPreimage c
      let α : (R.equiv (op L)).obj x_obj ≅ c := (R.equiv (op L)).objObjPreimageIso c
      let x_pt : R.space.obj (op L) := pt R.space x_obj
      have hx_pt : R.toBase.app (op L) x_pt = iL := hom_eq (yoneda.obj a.S) α.hom.snd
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
      exact @Subsingleton.elim _ (hFieldSub a.isSpecOfField).1 _ _
    have hRedS : IsReduced a.S := by
      obtain ⟨K, hK, ⟨eS⟩⟩ := a.isSpecOfField
      let _ := hK.toField
      exact isReduced_of_isOpenImmersion eS.hom
    have hiZ_iso : IsIso iZ_S := AlgebraicGeometry.isIso_of_isClosedImmersion_of_surjective iZ_S
    let g_S : a.S ⟶ Z_S := inv iZ_S
    let x_S : R.space.obj (op a.S) := eR.hom.app (op a.S) g_S
    let c_S := (R.equiv (op a.S)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op a.S))) from ⟨⟨x_S⟩⟩)
    have hpt_S : pt (yoneda.obj a.S) c_S.snd = 𝟙 a.S := by
      change R.toBase.app (op a.S) (eR.hom.app (op a.S) g_S) = 𝟙 a.S
      change (eR.hom ≫ R.toBase).app (op a.S) g_S = 𝟙 a.S
      rw [heR]
      change g_S ≫ iZ_S = 𝟙 a.S
      simp [g_S]
    have hc_S_eq : c_S.snd = (show ULift.{u + 1} (Discrete (a.S ⟶ a.S)) from ⟨⟨𝟙 a.S⟩⟩) :=
      ULift.ext (Discrete.ext hpt_S)
    have h1 : V.W.objects.prop ⟨op a.S⟩ ((qS.app ⟨op a.S⟩).toFunctor.obj c_S.snd) := by
      have := hiso.isClosedUnderIsomorphisms ⟨op a.S⟩
      exact (PV.prop ⟨op a.S⟩).prop_of_iso c_S.iso c_S.fst.property
    rw [hc_S_eq] at h1
    have := hiso.isClosedUnderIsomorphisms ⟨op a.S⟩
    exact (PV.prop ⟨op a.S⟩).prop_of_iso
      ((Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId (.mk (op a.S)))).app a.x) h1
  -- Step 3: Lift `η` to `a₀ ∈ A`, take a generic point `a ∈ genericPoints A` specializing to `a₀`,
  -- and use maximality of `Z` to show `g a` is a generic point of `|Z|`.
  obtain ⟨η, hη⟩ := hZ_gen
  obtain ⟨⟨S_η, hS_η, z_η⟩, hη_eq⟩ := Quot.exists_rep (show StackPoints Z.W.toStack from η)
  have hv_η : V.W.objects.prop ⟨op S_η⟩ ((f.left.app ⟨op S_η⟩).toFunctor.obj z_η.obj) :=
    (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 ⟨op S_η⟩ z_η.obj z_η.property
  let p_η : P.toSchPseudofunctor.obj ⟨op S_η⟩ :=
    ⟨z_η.obj, ⟨(f.left.app ⟨op S_η⟩).toFunctor.obj z_η.obj, hv_η⟩, Iso.refl _⟩
  let q_η : dmFiniteTypeProperStacks.points P := Quot.mk _ ⟨S_η, hS_η, p_η⟩
  obtain ⟨a₀, ha₀⟩ := hπA_surj q_η
  let g : A → dmFiniteTypeProperStacks.points X.X :=
    fun s => dmFiniteTypeProperStacks.pointOfScheme X.X A (p.vcomp fst) s
  have hg_eq : ∀ s : A, g s = φ (dmFiniteTypeProperStacks.pointOfScheme P A p s) :=
    fun s => (hφ_scheme A p s).symm
  have hg_cont : Continuous g := by
    change Continuous (StackPoints.ofScheme (p.vcomp fst))
    exact continuous_iSup_rng (i := A) (continuous_iSup_rng (i := p.vcomp fst)
      continuous_coinduced_rng)
  have hga₀ : g a₀ = ιZ η := by
    rw [hg_eq a₀, ha₀, hφ_mk ⟨S_η, hS_η, p_η⟩, ← hη_eq]
    exact (hιZ_mk ⟨S_η, hS_η, z_η⟩).symm
  -- Choose an irreducible component `C` of `A` containing `a₀` and its generic point `a`.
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
  -- Consider `T' = closure {g a} ⊆ |X|`.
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
  have hT'_sub_K : T' ⊆ fbar ⁻¹' Set.range ιV := by
    have hK_closed : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology X.X)
        (fbar ⁻¹' Set.range ιV) :=
      @IsClosed.preimage _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
        (dmFiniteTypeProperStacks.pointsTopology Y.X) fbar hfbar_cont _
        hιV_emb.isClosed_range
    refine closure_minimal (Set.singleton_subset_iff.2 ?_) hK_closed
    show fbar (g a) ∈ Set.range ιV
    obtain ⟨⟨S_a, hS_a, x_P⟩, hx_eq⟩ :=
      Quot.exists_rep (dmFiniteTypeProperStacks.pointOfScheme P A p a)
    have e1 : g a = (Quot.mk _ ⟨S_a, hS_a, x_P.fst⟩ :
        dmFiniteTypeProperStacks.points X.X) := by
      rw [hg_eq a, ← hx_eq]
      exact hφ_mk ⟨S_a, hS_a, x_P⟩
    have e2 : fbar (g a) =
        (Quot.mk _ ⟨S_a, hS_a, (f.left.app ⟨op S_a⟩).toFunctor.obj x_P.fst⟩ :
          dmFiniteTypeProperStacks.points Y.X) := by
      rw [e1]
      exact hfbar_mk ⟨S_a, hS_a, x_P.fst⟩
    rw [e2]
    refine ⟨Quot.mk _ ⟨S_a, hS_a, x_P.snd⟩, ?_⟩
    rw [hιV_mk ⟨S_a, hS_a, x_P.snd⟩]
    exact Quot.sound ⟨S_a, hS_a, 𝟙 S_a, 𝟙 S_a,
      ⟨(Y.X.toSchPseudofunctor.map (𝟙 (op S_a)).toLoc).toFunctor.mapIso x_P.iso.symm⟩⟩
  -- Build the integral closed substack `Z'` on `T'`.
  obtain ⟨Z', hZ'⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hX T'
    hT'_closed hT'_irr
  have hZ'_in_inv : IsContainedInInverseImage f.left V.W Z'.W := by
    apply (isContainedInInverseImage_iff f.left V.W Z'.W).mpr
    intro T_loc z hz
    have hmem := IntegralClosedSubstack.map_mem_of_fieldPoints Z'
      ((Z'.W.inclusionOver X).left.vcomp f.left) V.W (fun b => by
        have hbT' : (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) ∈ T' :=
          (hZ' ⟨b.S, b.isSpecOfField, b.x.obj⟩).mp b.x.property
        have hbV : fbar (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) ∈ Set.range ιV :=
          hT'_sub_K hbT'
        rw [hfbar_mk ⟨b.S, b.isSpecOfField, b.x.obj⟩] at hbV
        exact hV_mem ⟨b.S, b.isSpecOfField, (f.left.app ⟨op b.S⟩).toFunctor.obj b.x.obj⟩ hbV)
      T_loc ⟨z, hz⟩
    exact hmem
  have hZ_le_Z' : Z.W ≤ Z'.W := by
    apply ClosedSubstack.le_iff.mpr
    intro T_loc z hz
    exact IntegralClosedSubstack.map_mem_of_fieldPoints Z (Z.W.inclusionOver X).left Z'.W
      (fun b => (hZ' ⟨b.S, b.isSpecOfField, b.x.obj⟩).mpr
        (hZ_sub_T' ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩, hιZ_mk b⟩))
      T_loc ⟨z, hz⟩
  have hZ'_le_Z : Z'.W ≤ Z.W := hZ.2 Z' hZ'_in_inv hZ_le_Z'
  have hT'_sub_Z : T' ⊆ Set.range ιZ := by
    intro q hq
    obtain ⟨⟨S_q, hS_q, x_q⟩, rfl⟩ := Quot.exists_rep (show StackPoints X.X from q)
    have hxqZ' : Z'.W.objects.prop ⟨op S_q⟩ x_q := (hZ' ⟨S_q, hS_q, x_q⟩).mpr hq
    have hxqZ : Z.W.objects.prop ⟨op S_q⟩ x_q := ClosedSubstack.le_iff.mp hZ'_le_Z ⟨op S_q⟩ x_q hxqZ'
    exact ⟨Quot.mk _ ⟨S_q, hS_q, ⟨x_q, hxqZ⟩⟩, hιZ_mk ⟨S_q, hS_q, ⟨x_q, hxqZ⟩⟩⟩
  -- Hence `g a ∈ Set.range ιZ`, and its preimage `z'` in `|Z|` is a generic point of `|Z|`.
  obtain ⟨z', hz'⟩ := hT'_sub_Z (subset_closure (Set.mem_singleton (g a)))
  have hz'_gen : IsGenericPoint z' Set.univ := by
    rw [IsGenericPoint]
    rw [hιZ_emb.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton, hz']
    refine Set.eq_univ_of_forall fun u => ?_
    exact hZ_sub_T' ⟨u, rfl⟩
  -- Witness `z'` by a scheme point `(T, t, x)`.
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
  rw [← hιZ_scheme T t x, htx, hz']

end HodgeAtoms.Stack
