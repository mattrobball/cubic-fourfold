module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
public import Mathlib.AlgebraicGeometry.Artinian
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A nonempty scheme with a representable open immersion of dense range into the source of a
normalization is integral and locally Noetherian. -/
@[blueprint "birational_alg_space.open_order.chart_integral"]
theorem isIntegral_isLocallyNoetherian_of_normalization_open {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (N : normalizationDatum X W)
    (U : Scheme.{u}) (hU : Nonempty U)
    (i : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hi : representableOpenImmersion _ _ i)
    (hi_dense : DenseRange (StackPoints.ofScheme i)) :
    IsIntegral U ∧ IsLocallyNoetherian U := by
  have _ := hi_dense
  -- An open immersion of schemes is étale, and the identity of the representing scheme is an
  -- étale atlas, so `i` is a representable étale chart of the source.
  have hEt : IsRepresentableWith (HoldsViaSome @Etale) i := by
    obtain ⟨hY, hX, hrep⟩ := hi
    refine ⟨hY, hX, fun T t => ?_⟩
    obtain ⟨R, V, e, hopen⟩ := hrep T t
    refine ⟨R, ⟨⟨V, e.inv, EtaleAtlas.of_isIso e.inv⟩, ?_⟩⟩
    have : IsOpenImmersion (yoneda.preimage (e.inv ≫ R.toBase)) := hopen
    infer_instance
  have hNormal : IsNormalScheme U := N.normal_etale_chart U i hEt
  have : IsNormalScheme U := hNormal
  let f : U ⟶ Spec (CommRingCat.of K) :=
    N.source.str ((i.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
  have hf : LocallyOfFiniteType f :=
    chart_locallyOfFiniteType N.source N.sourceWhole.isFiniteType U i hEt
  have hNoeth : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian f
  -- The whole closed substack is the source, so its point space maps continuously and
  -- surjectively onto the point space of the source. A continuous image of an irreducible
  -- space is irreducible.
  have hsurj : Function.Surjective N.sourceWhole.W.pointsMap := by
    intro q
    refine Quot.inductionOn q ?_
    intro a
    have hmem : N.sourceWhole.W.objects.prop ⟨op a.S⟩ a.x := by
      rw [N.source_is_whole]
      trivial
    exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hmem⟩⟩, rfl⟩
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points N.sourceWhole.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology N.sourceWhole.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology N.source.X
  have _ : IrreducibleSpace (dmFiniteTypeProperStacks.points N.sourceWhole.W.toStack) :=
    N.sourceWhole.irreducible
  have hSrc : IrreducibleSpace (StackPoints N.source.X) :=
    hsurj.irreducibleSpace N.sourceWhole.W.pointsMap_embedding.continuous
  -- `i` is a representable open immersion, so `StackPoints.ofScheme i` is injective and open;
  -- hence nonempty `U` inherits irreducibility from `StackPoints N.source.X`.
  have hSpecField : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    rintro S ⟨R, hR, ⟨eS⟩⟩
    let _ : Field R := hR.toField
    let eS' : S ≅ Spec (CommRingCat.of R) := eS
    refine ⟨⟨fun a b => ?_⟩, ⟨eS'.inv default⟩⟩
    rw [← Scheme.hom_inv_apply eS' a, ← Scheme.hom_inv_apply eS' b,
      Subsingleton.elim (eS'.hom a) (eS'.hom b)]
  have hStackPts_eq_iff : ∀ {Z : StackInGroupoids.{u}}
      (a b : StackFieldPoint Z.toSchPseudofunctor),
      (Quot.mk _ a : StackPoints Z) = Quot.mk _ b ↔
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i₁ : L ⟶ a.S) (j₁ : L ⟶ b.S),
          Nonempty ((Z.toSchPseudofunctor.map i₁.op.toLoc).toFunctor.obj a.x ≅
            (Z.toSchPseudofunctor.map j₁.op.toLoc).toFunctor.obj b.x) := by
    intro Z a b
    have hEq : Equivalence (fun a b : StackFieldPoint Z.toSchPseudofunctor =>
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i₁ : L ⟶ a.S) (j₁ : L ⟶ b.S),
          Nonempty ((Z.toSchPseudofunctor.map i₁.op.toLoc).toFunctor.obj a.x ≅
            (Z.toSchPseudofunctor.map j₁.op.toLoc).toFunctor.obj b.x)) :=
      { refl := fun a => ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨Iso.refl _⟩⟩
        symm := fun {a b} ⟨L, hL, i₁, j₁, ⟨α⟩⟩ => ⟨L, hL, j₁, i₁, ⟨α.symm⟩⟩
        trans := fun {a b c} ⟨L1, hL1, i1, j1, ⟨α1⟩⟩ ⟨L2, hL2, i2, j2, ⟨α2⟩⟩ => by
          let pt1 : L1 := Classical.choice (hSpecField hL1).2
          let pt2 : L2 := Classical.choice (hSpecField hL2).2
          have hpt : j1 pt1 = i2 pt2 := @Subsingleton.elim _ (hSpecField b.isSpecOfField).1 _ _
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
    exact ⟨fun h => hEq.eqvGen_iff.mp (Quot.eqvGen_exact h), fun h => Quot.sound h⟩
  have hPullScheme : ∀ {Z : StackInGroupoids.{u}} {S L : Scheme.{u}}
      (p : StackInGroupoids.Hom (schemeStack S) Z) (g : L ⟶ S),
      Nonempty ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((p.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) ≅
        (p.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk g))) := by
    intro Z S L p g
    refine ⟨(Cat.Hom.toNatIso (p.naturality g.op.toLoc)).symm.app
        (ULift.up (Discrete.mk (𝟙 S))) ≪≫ eqToIso ?_⟩
    change (p.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ 𝟙 S))) =
      (p.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk g))
    rw [Category.comp_id]
  have hOfSchemeComp : ∀ {Z : StackInGroupoids.{u}} {S T : Scheme.{u}}
      (p : StackInGroupoids.Hom (schemeStack T) Z) (g : S ⟶ T) (s : S),
      StackPoints.ofScheme p (g.base s) =
        Quot.mk _ ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (p.app ⟨op (Spec (S.residueField s))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (S.fromSpecResidueField s ≫ g)))⟩ := by
    intro Z S T p g s
    rw [StackPoints.ofScheme, StackPoints.ofObj]
    refine (hStackPts_eq_iff _ _).mpr ?_
    let L := Spec (S.residueField s)
    have hL : IsSpecOfField L := ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let k : L ⟶ Spec (T.residueField (g.base s)) := Spec.map (g.residueFieldMap s)
    have hk : k ≫ T.fromSpecResidueField (g.base s) = S.fromSpecResidueField s ≫ g :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g s
    obtain ⟨β⟩ := hPullScheme p (S.fromSpecResidueField s ≫ g)
    refine ⟨L, hL, k, 𝟙 L, ⟨?_⟩⟩
    let F := Z.toSchPseudofunctor
    have iso1 : (F.map k.op.toLoc).toFunctor.obj
          ((F.map (T.fromSpecResidueField (g.base s)).op.toLoc).toFunctor.obj
            ((p.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) ≅
        (F.map (k ≫ T.fromSpecResidueField (g.base s)).op.toLoc).toFunctor.obj
          ((p.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) :=
      (Cat.Hom.toNatIso (F.mapComp (T.fromSpecResidueField (g.base s)).op.toLoc k.op.toLoc)).symm.app _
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
  have hCommonField : ∀ {Z : StackInGroupoids.{u}} {S T : Scheme.{u}}
      (p : StackInGroupoids.Hom (schemeStack S) Z)
      (q : StackInGroupoids.Hom (schemeStack T) Z)
      (y : S) (s : T),
      StackPoints.ofScheme p y = StackPoints.ofScheme q s →
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (aS : L ⟶ S) (aT : L ⟶ T),
        (∀ l : L, aS.base l = y) ∧ (∀ l : L, aT.base l = s) ∧
        Nonempty ((p.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aS)) ≅
          (q.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aT))) := by
    intro Z S T p q y s heq
    rw [StackPoints.ofScheme, StackPoints.ofObj, StackPoints.ofScheme, StackPoints.ofObj] at heq
    obtain ⟨L, hL, iS, jT, ⟨α⟩⟩ := (hStackPts_eq_iff _ _).mp heq
    let aS : L ⟶ S := iS ≫ S.fromSpecResidueField y
    let aT : L ⟶ T := jT ≫ T.fromSpecResidueField s
    obtain ⟨βS⟩ := hPullScheme p aS
    obtain ⟨βT⟩ := hPullScheme q aT
    refine ⟨L, hL, aS, aT, ?_, ?_, ⟨?_⟩⟩
    · intro l
      exact S.fromSpecResidueField_apply y (iS.base l)
    · intro l
      exact T.fromSpecResidueField_apply s (jT.base l)
    · let F := Z.toSchPseudofunctor
      have isoS : (F.map aS.op.toLoc).toFunctor.obj
            ((p.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) ≅
          (F.map iS.op.toLoc).toFunctor.obj
            ((F.map (S.fromSpecResidueField y).op.toLoc).toFunctor.obj
              ((p.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S))))) :=
        (Cat.Hom.toNatIso (F.mapComp (S.fromSpecResidueField y).op.toLoc iS.op.toLoc)).app _
      have isoT : (F.map jT.op.toLoc).toFunctor.obj
            ((F.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
              ((q.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) ≅
          (F.map aT.op.toLoc).toFunctor.obj
            ((q.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) :=
        (Cat.Hom.toNatIso (F.mapComp (T.fromSpecResidueField s).op.toLoc jT.op.toLoc)).symm.app _
      exact βS.symm ≪≫ isoS ≪≫ α ≪≫ isoT ≪≫ βT
  have hLiftRep : ∀ {T : Scheme.{u}} {t : StackInGroupoids.Hom (schemeStack T) N.source.X}
      (Rp : SpaceRep i t) (V : Scheme.{u}) (e : Rp.space ≅ yoneda.obj V)
      {L : Scheme.{u}} (aU : L ⟶ U) (aT : L ⟶ T)
      (_ : (i.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aU)) ≅
        (t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aT))),
      ∃ ℓ : L ⟶ V,
        ℓ ≫ yoneda.preimage (e.inv ≫ Rp.toSource) = aU ∧
        ℓ ≫ yoneda.preimage (e.inv ≫ Rp.toBase) = aT := by
    intro T t Rp V e L aU aT α
    let obj : CategoricalPullback (i.app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
      CategoricalPullback.mk (ULift.up (Discrete.mk aU)) (ULift.up (Discrete.mk aT)) α
    have := Rp.isEquivalence (op L)
    let Ep := (Rp.equiv (op L)).asEquivalence
    let z : Rp.space.obj (op L) := (Ep.inverse.obj obj).down.as
    have hzBase : Rp.toBase.app (op L) z = aT :=
      hom_eq (yoneda.obj T) (Ep.counitIso.app obj).hom.snd
    have hzSrc : Rp.toSource.app (op L) z = aU :=
      hom_eq (yoneda.obj U) (Ep.counitIso.app obj).hom.fst
    let ℓ : L ⟶ V := e.hom.app (op L) z
    refine ⟨ℓ, ?_, ?_⟩
    · change (yoneda.map (yoneda.preimage (e.inv ≫ Rp.toSource))).app (op L) (e.hom.app (op L) z) = aU
      rw [Functor.map_preimage]
      change Rp.toSource.app (op L) ((e.hom ≫ e.inv).app (op L) z) = aU
      rw [e.hom_inv_id]
      exact hzSrc
    · change (yoneda.map (yoneda.preimage (e.inv ≫ Rp.toBase))).app (op L) (e.hom.app (op L) z) = aT
      rw [Functor.map_preimage]
      change Rp.toBase.app (op L) ((e.hom ≫ e.inv).app (op L) z) = aT
      rw [e.hom_inv_id]
      exact hzBase
  have hf_inj : Function.Injective (StackPoints.ofScheme i) := by
    obtain ⟨Rp, V, e, hq_open⟩ := hi.2.2 U i
    let pU : V ⟶ U := yoneda.preimage (e.inv ≫ Rp.toSource)
    let q : V ⟶ U := yoneda.preimage (e.inv ≫ Rp.toBase)
    have : IsOpenImmersion q := hq_open
    obtain ⟨Δ, hΔp, hΔq⟩ := hLiftRep Rp V e (𝟙 U) (𝟙 U) (Iso.refl _)
    have hqΔ : q ≫ Δ = 𝟙 V := by
      apply (cancel_mono q).mp
      rw [Category.assoc, hΔq, Category.comp_id, Category.id_comp]
    have hpq : pU = q := by
      calc pU = 𝟙 V ≫ pU := (Category.id_comp pU).symm
        _ = (q ≫ Δ) ≫ pU := by rw [hqΔ]
        _ = q ≫ (Δ ≫ pU) := Category.assoc _ _ _
        _ = q ≫ 𝟙 U := by rw [hΔp]
        _ = q := Category.comp_id q
    intro u₁ u₂ heq
    obtain ⟨L, hL, a₁, a₂, ha₁, ha₂, ⟨α⟩⟩ := hCommonField i i u₁ u₂ heq
    obtain ⟨ℓ, hℓ₁, hℓ₂⟩ := hLiftRep Rp V e a₁ a₂ α
    have ha : a₁ = a₂ := by
      rw [← hℓ₁, ← hℓ₂]
      exact congrArg (ℓ ≫ ·) hpq
    let l₀ : L := Classical.choice (hSpecField hL).2
    rw [← ha₁ l₀, ← ha₂ l₀, ha]
  have hf_open : IsOpenMap (StackPoints.ofScheme i) := by
    intro O hO
    show @IsOpen _ (StackPoints.instTopologicalSpace N.source.X) (StackPoints.ofScheme i '' O)
    rw [StackPoints.instTopologicalSpace, isOpen_iSup_iff]
    intro T
    rw [isOpen_iSup_iff]
    intro t
    change IsOpen (StackPoints.ofScheme t ⁻¹' (StackPoints.ofScheme i '' O))
    obtain ⟨Rp, V, e, hq_open⟩ := hi.2.2 T t
    let q : V ⟶ T := yoneda.preimage (e.inv ≫ Rp.toBase)
    let pU : V ⟶ U := yoneda.preimage (e.inv ≫ Rp.toSource)
    have hEqSet : StackPoints.ofScheme t ⁻¹' (StackPoints.ofScheme i '' O) =
        q.base '' (pU.base ⁻¹' O) := by
      ext s
      constructor
      · rintro ⟨u, huO, hut⟩
        obtain ⟨L, hL, aU, aT, haU, haT, ⟨α⟩⟩ := hCommonField i t u s hut
        obtain ⟨ℓ, hℓU, hℓT⟩ := hLiftRep Rp V e aU aT α
        let l₀ : L := Classical.choice (hSpecField hL).2
        refine ⟨ℓ.base l₀, ?_, ?_⟩
        · show pU.base (ℓ.base l₀) ∈ O
          have h1 : pU.base (ℓ.base l₀) = (ℓ ≫ pU).base l₀ := rfl
          rw [h1, hℓU, haU l₀]
          exact huO
        · have h1 : q.base (ℓ.base l₀) = (ℓ ≫ q).base l₀ := rfl
          rw [h1, hℓT, haT l₀]
      · rintro ⟨x, hxO, rfl⟩
        refine ⟨pU.base x, hxO, ?_⟩
        rw [hOfSchemeComp i pU x, hOfSchemeComp t q x]
        refine (hStackPts_eq_iff _ _).mpr ?_
        let L := Spec (V.residueField x)
        have hL : IsSpecOfField L := ⟨V.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩
        let cx : L ⟶ V := V.fromSpecResidueField x
        let z : Rp.space.obj (op L) := e.inv.app (op L) cx
        let obj := (Rp.equiv (op L)).obj (ULift.up (Discrete.mk z))
        have hfst : pt (yoneda.obj U) obj.fst = cx ≫ pU := by
          have h1 : (e.inv ≫ Rp.toSource).app (op L) cx = (yoneda.map pU).app (op L) cx := by
            simp [pU]
          exact h1
        have hsnd : pt (yoneda.obj T) obj.snd = cx ≫ q := by
          have h1 : (e.inv ≫ Rp.toBase).app (op L) cx = (yoneda.map q).app (op L) cx := by
            simp [q]
          exact h1
        have hobjFst : obj.fst = ULift.up (Discrete.mk (cx ≫ pU)) := by
          apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj U) (op L)).injective
          exact hfst
        have hobjSnd : obj.snd = ULift.up (Discrete.mk (cx ≫ q)) := by
          apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op L)).injective
          exact hsnd
        refine ⟨L, hL, 𝟙 L, 𝟙 L, ⟨?_⟩⟩
        let F := N.source.X.toSchPseudofunctor
        exact (Cat.Hom.toNatIso (F.mapId ⟨op L⟩)).app _ ≪≫
          eqToIso (by rw [← hobjFst]; rfl) ≪≫ obj.iso ≪≫ eqToIso (by rw [hobjSnd]; rfl) ≪≫
          (Cat.Hom.toNatIso (F.mapId ⟨op L⟩)).symm.app _
    rw [hEqSet]
    have : IsOpenImmersion q := hq_open
    exact q.isOpenEmbedding.isOpenMap _ (hO.preimage pU.continuous)
  have hIrr : IrreducibleSpace U := by
    refine { toPreirreducibleSpace := ⟨?_⟩, toNonempty := hU }
    intro s t hs ht hne_s hne_t
    have h1 : (StackPoints.ofScheme i '' s).Nonempty := by
      simpa using hne_s.image (StackPoints.ofScheme i)
    have h2 : (StackPoints.ofScheme i '' t).Nonempty := by
      simpa using hne_t.image (StackPoints.ofScheme i)
    obtain ⟨_, -, ⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, heq⟩⟩ :=
      hSrc.isPreirreducible_univ _ _ (hf_open s hs) (hf_open t ht)
        (by simpa using h1) (by simpa using h2)
    have hEqU : u₂ = u₁ := hf_inj heq
    exact ⟨u₁, trivial, hu₁, hEqU ▸ hu₂⟩
  have hInt : IsIntegral U := isIntegral_of_irreducibleSpace_of_isReduced U
  exact ⟨hInt, hNoeth⟩

end HodgeAtoms.Stack
