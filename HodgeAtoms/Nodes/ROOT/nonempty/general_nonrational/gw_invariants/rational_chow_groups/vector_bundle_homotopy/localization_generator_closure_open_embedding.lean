module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.point_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.closed_substack_avoidance_open_factor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ResidueField

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The map on point spaces induced by the inclusion of the complementary open substack
of a closed substack is an open embedding. -/
@[blueprint "localization_generator_closure_open_embedding"]
theorem openComplementPointsMap_isOpenEmbedding {B : Scheme.{u}} (X : StackOver B)
    (Z₀ : ClosedSubstack X.X) :
    @Topology.IsOpenEmbedding _ _
      (dmFiniteTypeProperStacks.pointsTopology (Z₀.openComplement X).1.X)
      (dmFiniteTypeProperStacks.pointsTopology X.X)
      (stackPointsMap (Z₀.openComplement X).2.left) := by
  let _ : TopologicalSpace (StackPoints (Z₀.openComplement X).1.X) :=
    StackPoints.instTopologicalSpace _
  let _ : TopologicalSpace (StackPoints X.X) := StackPoints.instTopologicalSpace _
  let f : StackPoints (Z₀.openComplement X).1.X → StackPoints X.X :=
    stackPointsMap (Z₀.openComplement X).2.left
  have hspec : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    rcases hS with ⟨R, hR, ⟨eS⟩⟩
    let _ : Field R := hR.toField
    let eS' : S ≅ Spec (CommRingCat.of R) := eS
    refine ⟨⟨fun a b => ?_⟩, ⟨eS'.inv default⟩⟩
    rw [← Scheme.hom_inv_apply eS' a, ← Scheme.hom_inv_apply eS' b,
      Subsingleton.elim (eS'.hom a) (eS'.hom b)]
  have hEqIff : ∀ {Z : StackInGroupoids.{u}} (a b : StackFieldPoint Z.toSchPseudofunctor),
      (Quot.mk _ a : StackPoints Z) = Quot.mk _ b ↔
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i₁ : L ⟶ a.S) (j₁ : L ⟶ b.S),
          Nonempty ((Z.toSchPseudofunctor.map i₁.op.toLoc).toFunctor.obj a.x ≅
            (Z.toSchPseudofunctor.map j₁.op.toLoc).toFunctor.obj b.x) := by
    intro Z a b
    have hEquiv : Equivalence (fun a b : StackFieldPoint Z.toSchPseudofunctor =>
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i₁ : L ⟶ a.S) (j₁ : L ⟶ b.S),
          Nonempty ((Z.toSchPseudofunctor.map i₁.op.toLoc).toFunctor.obj a.x ≅
            (Z.toSchPseudofunctor.map j₁.op.toLoc).toFunctor.obj b.x)) :=
      { refl := fun a => ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨Iso.refl _⟩⟩
        symm := fun ⟨L, hL, i₁, j₁, ⟨α⟩⟩ => ⟨L, hL, j₁, i₁, ⟨α.symm⟩⟩
        trans := fun {a b c} ⟨L1, hL1, i1, j1, ⟨α1⟩⟩ ⟨L2, hL2, i2, j2, ⟨α2⟩⟩ => by
          let pt1 : L1 := Classical.choice (hspec hL1).2
          let pt2 : L2 := Classical.choice (hspec hL2).2
          have hpt : j1 pt1 = i2 pt2 :=
            @Subsingleton.elim _ (hspec b.isSpecOfField).1 _ _
          obtain ⟨z, -, -⟩ :=
            Scheme.Pullback.exists_preimage_pullback (f := j1) (g := i2) pt1 pt2 hpt
          let P := Limits.pullback j1 i2
          let p1 : Spec (P.residueField z) ⟶ L1 :=
            P.fromSpecResidueField z ≫ Limits.pullback.fst j1 i2
          let p2 : Spec (P.residueField z) ⟶ L2 :=
            P.fromSpecResidueField z ≫ Limits.pullback.snd j1 i2
          have hcomp : p1 ≫ j1 = p2 ≫ i2 := by
            simp [p1, p2, Category.assoc, Limits.pullback.condition]
          refine ⟨Spec (P.residueField z),
            ⟨P.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, p1 ≫ i1, p2 ≫ j2, ⟨?_⟩⟩
          let F := Z.toSchPseudofunctor
          have iso1 : (F.map (p1 ≫ i1).op.toLoc).toFunctor.obj a.x ≅
              (F.map p1.op.toLoc).toFunctor.obj ((F.map i1.op.toLoc).toFunctor.obj a.x) :=
            (Cat.Hom.toNatIso (F.mapComp i1.op.toLoc p1.op.toLoc)).app a.x
          have iso2 : (F.map p1.op.toLoc).toFunctor.obj ((F.map j1.op.toLoc).toFunctor.obj b.x) ≅
              (F.map (p1 ≫ j1).op.toLoc).toFunctor.obj b.x :=
            (Cat.Hom.toNatIso (F.mapComp j1.op.toLoc p1.op.toLoc)).symm.app b.x
          have iso3 : (F.map (p1 ≫ j1).op.toLoc).toFunctor.obj b.x ≅
              (F.map (p2 ≫ i2).op.toLoc).toFunctor.obj b.x :=
            eqToIso (by rw [hcomp])
          have iso4 : (F.map (p2 ≫ i2).op.toLoc).toFunctor.obj b.x ≅
              (F.map p2.op.toLoc).toFunctor.obj ((F.map i2.op.toLoc).toFunctor.obj b.x) :=
            (Cat.Hom.toNatIso (F.mapComp i2.op.toLoc p2.op.toLoc)).app b.x
          have iso5 : (F.map p2.op.toLoc).toFunctor.obj ((F.map j2.op.toLoc).toFunctor.obj c.x) ≅
              (F.map (p2 ≫ j2).op.toLoc).toFunctor.obj c.x :=
            (Cat.Hom.toNatIso (F.mapComp j2.op.toLoc p2.op.toLoc)).symm.app c.x
          exact iso1 ≪≫ (F.map p1.op.toLoc).toFunctor.mapIso α1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4 ≪≫
            (F.map p2.op.toLoc).toFunctor.mapIso α2 ≪≫ iso5 }
    exact ⟨fun h => hEquiv.eqvGen_iff.mp (Quot.eqvGen_exact h), fun h => Quot.sound h⟩
  have hpull : ∀ {Z : StackInGroupoids.{u}} {T S : Scheme.{u}}
      (p : StackInGroupoids.Hom (schemeStack T) Z) (g : S ⟶ T),
      Nonempty ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((p.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
        (p.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g))) := by
    intro Z T S p g
    have nat := (Cat.Hom.toNatIso (p.naturality g.op.toLoc)).symm.app
      (ULift.up (Discrete.mk (𝟙 T)))
    exact ⟨nat ≪≫ (p.app ⟨op S⟩).toFunctor.mapIso
      (eqToIso (by
        change ULift.up (Discrete.mk (g ≫ 𝟙 T)) = ULift.up (Discrete.mk g)
        rw [Category.comp_id]))⟩
  have hofScheme_comp : ∀ {Z : StackInGroupoids.{u}} {S T : Scheme.{u}}
      (p : StackInGroupoids.Hom (schemeStack T) Z) (g : S ⟶ T) (s : S),
      StackPoints.ofScheme p (g.base s) =
        Quot.mk _ ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (p.app ⟨op (Spec (S.residueField s))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (S.fromSpecResidueField s ≫ g)))⟩ := by
    intro Z S T p g s
    rw [StackPoints.ofScheme, StackPoints.ofObj]
    apply (hEqIff _ _).mpr
    let L := Spec (S.residueField s)
    have hL : IsSpecOfField L := ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let k : L ⟶ Spec (T.residueField (g.base s)) := Spec.map (g.residueFieldMap s)
    have hk : k ≫ T.fromSpecResidueField (g.base s) = S.fromSpecResidueField s ≫ g :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g s
    obtain ⟨β⟩ := hpull p (S.fromSpecResidueField s ≫ g)
    refine ⟨L, hL, k, 𝟙 L, ⟨?_⟩⟩
    let F := Z.toSchPseudofunctor
    have iso1 : (F.map k.op.toLoc).toFunctor.obj
          ((F.map (T.fromSpecResidueField (g.base s)).op.toLoc).toFunctor.obj
            ((p.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) ≅
        (F.map (k ≫ T.fromSpecResidueField (g.base s)).op.toLoc).toFunctor.obj
          ((p.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) :=
      (Cat.Hom.toNatIso (F.mapComp (T.fromSpecResidueField (g.base s)).op.toLoc
        k.op.toLoc)).symm.app _
    have iso2 : (F.map (k ≫ T.fromSpecResidueField (g.base s)).op.toLoc).toFunctor.obj
          ((p.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
        (F.map (S.fromSpecResidueField s ≫ g).op.toLoc).toFunctor.obj
          ((p.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) :=
      eqToIso (by rw [hk])
    have iso3 : (p.app ⟨op L⟩).toFunctor.obj
          (ULift.up (Discrete.mk (S.fromSpecResidueField s ≫ g))) ≅
        (F.map (𝟙 L).op.toLoc).toFunctor.obj
          ((p.app ⟨op L⟩).toFunctor.obj
            (ULift.up (Discrete.mk (S.fromSpecResidueField s ≫ g)))) :=
      (Cat.Hom.toNatIso (F.mapId ⟨op L⟩)).symm.app _
    exact iso1 ≪≫ iso2 ≪≫ β ≪≫ iso3
  have hFF : ∀ S : Scheme.{u},
      CategoryTheory.Functor.FullyFaithful
        (((Z₀.openComplement X).2.left.app ⟨op S⟩).toFunctor) := by
    intro S
    change CategoryTheory.Functor.FullyFaithful
      (((Z₀.openComplementObjects X.X).ι.app ⟨op S⟩).toFunctor)
    rw [CategoryTheory.Pseudofunctor.ObjectProperty.ι_app_toFunctor]
    exact CategoryTheory.ObjectProperty.fullyFaithfulι _
  have hcomp : ∀ (U : Scheme.{u})
      (p : StackInGroupoids.Hom (schemeStack U) (Z₀.openComplement X).1.X) (s : U),
      f (StackPoints.ofScheme p s) =
        StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.vcomp p (Z₀.openComplement X).2.left) s := by
    intro U p s
    have hL : IsSpecOfField (Spec (U.residueField s)) :=
      ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
    have e1 : f (StackPoints.ofScheme p s) =
        Quot.mk _ ⟨Spec (U.residueField s), hL,
          ((Z₀.openComplement X).2.left.app ⟨op (Spec (U.residueField s))⟩).toFunctor.obj
            (((Z₀.openComplement X).1.X.toSchPseudofunctor.map
                (U.fromSpecResidueField s).op.toLoc).toFunctor.obj
              ((p.app ⟨op U⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))⟩ := by
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
      exact stackPointsMap_mk _ _ _ _
    have e2 : StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.vcomp p (Z₀.openComplement X).2.left) s =
        Quot.mk _ ⟨Spec (U.residueField s),
          ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (X.X.toSchPseudofunctor.map (U.fromSpecResidueField s).op.toLoc).toFunctor.obj
            (((Pseudofunctor.StrongTrans.vcomp p
                (Z₀.openComplement X).2.left).app ⟨op U⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))⟩ := by
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
      rfl
    rw [e1, e2]
    refine (hEqIff _ _).mpr
      ⟨Spec (U.residueField s), hL, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso
        (X.X.toSchPseudofunctor.mapId ⟨op (Spec (U.residueField s))⟩)).app _ ≪≫
      (Cat.Hom.toNatIso
        ((Z₀.openComplement X).2.left.naturality
          (U.fromSpecResidueField s).op.toLoc)).app _ ≪≫
      ((Cat.Hom.toNatIso
        (X.X.toSchPseudofunctor.mapId ⟨op (Spec (U.residueField s))⟩)).app _).symm
  have hcont : Continuous f := by
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun p => ?_
    rw [continuous_coinduced_dom]
    have hfun : f ∘ StackPoints.ofScheme p =
        StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.vcomp p (Z₀.openComplement X).2.left) :=
      funext (hcomp U p)
    rw [hfun]
    exact continuous_iSup_rng (i := U)
      (continuous_iSup_rng
        (i := Pseudofunctor.StrongTrans.vcomp p (Z₀.openComplement X).2.left)
        continuous_coinduced_rng)
  have hinj : Function.Injective f :=
    stackPointsMap_injective_of_fullyFaithful _ hFF
  have hopen : IsOpenMap f := by
    intro O hO
    refine (StackPoints.isOpen_iff_ofScheme).mpr ?_
    intro T t
    have hclosed := Z₀.isClosedImmersion
    obtain ⟨R, hR⟩ := hclosed.2.2 T t
    obtain ⟨V, hV⟩ := @closedSubstackAvoidanceOpenFactor _ X Z₀ _ t
      Z₀.isClosedUnderMapObj R hR
    let P : X.X.toSchPseudofunctor.ObjectProperty := Z₀.openComplementObjects X.X
    let tVobj := (t.app ⟨op V.toScheme⟩).toFunctor.obj
      (ULift.up (Discrete.mk V.ι))
    have htV : P.prop ⟨op V.toScheme⟩ tVobj :=
      (hV V.toScheme V.ι).mpr ⟨𝟙 V.toScheme, Category.id_comp V.ι⟩
    let uV : (Z₀.openComplement X).1.X.toSchPseudofunctor.obj ⟨op V.toScheme⟩ :=
      ⟨tVobj, htV⟩
    let r : StackInGroupoids.Hom (schemeStack V.toScheme) (Z₀.openComplement X).1.X :=
      pointTrans (Z₀.openComplement X).1.X.toSchPseudofunctor V.toScheme uV
    have hr : ∀ x : V.toScheme, StackPoints.ofScheme r x = StackPoints.ofObj uV x := by
      intro x
      have h := stackPoints_ofObj_pointTrans uV
        (show ULift.{u + 1} (Discrete (V.toScheme ⟶ V.toScheme)) from ⟨⟨𝟙 V.toScheme⟩⟩) x
      rw [StackPoints.ofScheme_eq_ofObj]
      exact h
    have hcont_r : Continuous (StackPoints.ofScheme r) :=
      continuous_iSup_rng (i := V.toScheme)
        (continuous_iSup_rng (i := r) continuous_coinduced_rng)
    have key : ∀ x : V.toScheme,
        f (StackPoints.ofScheme r x) = StackPoints.ofScheme t (V.ι.base x) := by
      intro x
      have hLV : IsSpecOfField (Spec (V.toScheme.residueField x)) :=
        ⟨V.toScheme.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩
      have e1 : f (StackPoints.ofObj uV x) =
          Quot.mk _ ⟨Spec (V.toScheme.residueField x), hLV,
            ((Z₀.openComplement X).2.left.app
                ⟨op (Spec (V.toScheme.residueField x))⟩).toFunctor.obj
              (((Z₀.openComplement X).1.X.toSchPseudofunctor.map
                  (V.toScheme.fromSpecResidueField x).op.toLoc).toFunctor.obj uV)⟩ := by
        rw [StackPoints.ofObj_eq_quot_mk]
        exact stackPointsMap_mk _ _ _ _
      obtain ⟨eι⟩ := hpull t V.ι
      obtain ⟨e2⟩ := hpull t (V.toScheme.fromSpecResidueField x ≫ V.ι)
      rw [hr x, e1, hofScheme_comp t V.ι x]
      refine (hEqIff _ _).mpr ⟨Spec (V.toScheme.residueField x), hLV, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId _)).app _ ≪≫
        (X.X.toSchPseudofunctor.map
            (V.toScheme.fromSpecResidueField x).op.toLoc).toFunctor.mapIso eι.symm ≪≫
        (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp V.ι.op.toLoc
            (V.toScheme.fromSpecResidueField x).op.toLoc)).symm.app _ ≪≫
        e2 ≪≫
        ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId _)).app _).symm
    have hset : StackPoints.ofScheme t ⁻¹' (f '' O) =
        V.ι.base '' (StackPoints.ofScheme r ⁻¹' O) := by
      ext s
      constructor
      · rintro ⟨a, haO, haf⟩
        obtain ⟨aFP, rfl⟩ := Quot.exists_rep a
        obtain ⟨L, hL, uL⟩ := aFP
        rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk] at haf
        have haf2 := (stackPointsMap_mk _ L hL uL).symm.trans haf
        obtain ⟨M, hM, iL, jK, ⟨α⟩⟩ := (hEqIff _ _).mp haf2
        let bT : M ⟶ T := jK ≫ T.fromSpecResidueField s
        obtain ⟨eT⟩ := hpull t bT
        have α2 : (X.X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj
              (((Z₀.openComplement X).2.left.app ⟨op L⟩).toFunctor.obj uL) ≅
            (t.app ⟨op M⟩).toFunctor.obj (ULift.up (Discrete.mk bT)) :=
          α ≪≫ (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp
              (T.fromSpecResidueField s).op.toLoc jK.op.toLoc)).symm.app _ ≪≫ eT
        have hPpull : P.prop ⟨op M⟩
            ((X.X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj
              (((Z₀.openComplement X).2.left.app ⟨op L⟩).toFunctor.obj uL)) :=
          (((Z₀.openComplement X).1.X.toSchPseudofunctor.map
              iL.op.toLoc).toFunctor.obj uL).property
        have hPbT : P.prop ⟨op M⟩
            ((t.app ⟨op M⟩).toFunctor.obj (ULift.up (Discrete.mk bT))) :=
          (P.prop ⟨op M⟩).prop_of_iso α2 hPpull
        obtain ⟨ℓ, hℓ⟩ := (hV M bT).mp hPbT
        obtain ⟨l₀⟩ := (hspec hM).2
        have heq : StackPoints.ofScheme r (ℓ.base l₀) = Quot.mk _ ⟨L, hL, uL⟩ := by
          obtain ⟨eι⟩ := hpull t V.ι
          have coreX : (X.X.toSchPseudofunctor.map ℓ.op.toLoc).toFunctor.obj tVobj ≅
              (X.X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj
                (((Z₀.openComplement X).2.left.app ⟨op L⟩).toFunctor.obj uL) := by
            exact (X.X.toSchPseudofunctor.map ℓ.op.toLoc).toFunctor.mapIso eι.symm ≪≫
              (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp V.ι.op.toLoc
                  ℓ.op.toLoc)).symm.app _ ≪≫
              eqToIso (by
                have h2 : V.ι.op.toLoc ≫ ℓ.op.toLoc = bT.op.toLoc :=
                  Quiver.Hom.op_toLoc_comp_op_toLoc hℓ
                rw [h2]) ≪≫ eT ≪≫ α2.symm
          have coreU : ((Z₀.openComplement X).1.X.toSchPseudofunctor.map
                ℓ.op.toLoc).toFunctor.obj uV ≅
              ((Z₀.openComplement X).1.X.toSchPseudofunctor.map
                iL.op.toLoc).toFunctor.obj uL :=
            (hFF M).preimageIso coreX
          rw [hr, StackPoints.ofObj_eq_quot_mk]
          refine (hEqIff _ _).mpr ⟨Spec (M.residueField l₀),
            ⟨M.residueField l₀, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            Spec.map (ℓ.residueFieldMap l₀), M.fromSpecResidueField l₀ ≫ iL, ⟨?_⟩⟩
          have hk : Spec.map (ℓ.residueFieldMap l₀) ≫
                V.toScheme.fromSpecResidueField (ℓ.base l₀) =
              M.fromSpecResidueField l₀ ≫ ℓ :=
            Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField ℓ l₀
          exact (Cat.Hom.toNatIso
                ((Z₀.openComplement X).1.X.toSchPseudofunctor.mapComp
                  (V.toScheme.fromSpecResidueField (ℓ.base l₀)).op.toLoc
                  (Spec.map (ℓ.residueFieldMap l₀)).op.toLoc)).symm.app uV ≪≫
            eqToIso (congrArg (fun g : Spec (M.residueField l₀) ⟶ V.toScheme =>
              ((Z₀.openComplement X).1.X.toSchPseudofunctor.map
                g.op.toLoc).toFunctor.obj uV) hk) ≪≫
            (Cat.Hom.toNatIso
              ((Z₀.openComplement X).1.X.toSchPseudofunctor.mapComp ℓ.op.toLoc
                (M.fromSpecResidueField l₀).op.toLoc)).app uV ≪≫
            ((Z₀.openComplement X).1.X.toSchPseudofunctor.map
                (M.fromSpecResidueField l₀).op.toLoc).toFunctor.mapIso coreU ≪≫
            (Cat.Hom.toNatIso
              ((Z₀.openComplement X).1.X.toSchPseudofunctor.mapComp iL.op.toLoc
                (M.fromSpecResidueField l₀).op.toLoc)).symm.app uL
        refine ⟨ℓ.base l₀, ?_, ?_⟩
        · show StackPoints.ofScheme r (ℓ.base l₀) ∈ O
          rw [heq]
          exact haO
        · calc V.ι.base (ℓ.base l₀) = (ℓ ≫ V.ι).base l₀ := rfl
            _ = bT.base l₀ := by rw [hℓ]
            _ = s := T.fromSpecResidueField_apply s (jK.base l₀)
      · rintro ⟨x, hxO, rfl⟩
        exact ⟨StackPoints.ofScheme r x, hxO, key x⟩
    rw [hset]
    exact V.ι.isOpenEmbedding.isOpenMap _ (hO.preimage hcont_r)
  have hmain := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen
  exact hmain

end HodgeAtoms.Stack
