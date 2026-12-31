module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import TauCeti.Topology.KrullDimension.Basic
public import Mathlib.Topology.Sober
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.strict_transform.dimension_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.scheme_dense_open_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open HodgeAtoms.Stack.IntegralSubstack
open Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem isSpecOfField_subsingleton_nonempty {S : Scheme.{u}} (hS : IsSpecOfField S) :
    Subsingleton S ∧ Nonempty S := by
  rcases hS with ⟨R, hR, ⟨eS⟩⟩
  let _ : Field R := hR.toField
  let eS' : S ≅ Spec (CommRingCat.of R) := eS
  refine ⟨⟨fun a b => ?_⟩, ⟨eS'.inv default⟩⟩
  rw [← Scheme.hom_inv_apply eS' a, ← Scheme.hom_inv_apply eS' b,
    Subsingleton.elim (eS'.hom a) (eS'.hom b)]

private theorem stackPoints_eq_iff {Z : StackInGroupoids.{u}}
    (a b : StackFieldPoint Z.toSchPseudofunctor) :
    (Quot.mk _ a : StackPoints Z) = Quot.mk _ b ↔
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i₁ : L ⟶ a.S) (j₁ : L ⟶ b.S),
        Nonempty ((Z.toSchPseudofunctor.map i₁.op.toLoc).toFunctor.obj a.x ≅
          (Z.toSchPseudofunctor.map j₁.op.toLoc).toFunctor.obj b.x) := by
  have hEq : Equivalence (fun a b : StackFieldPoint Z.toSchPseudofunctor =>
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i₁ : L ⟶ a.S) (j₁ : L ⟶ b.S),
        Nonempty ((Z.toSchPseudofunctor.map i₁.op.toLoc).toFunctor.obj a.x ≅
          (Z.toSchPseudofunctor.map j₁.op.toLoc).toFunctor.obj b.x)) :=
    { refl := fun a => ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨Iso.refl _⟩⟩
      symm := fun {a b} ⟨L, hL, i₁, j₁, ⟨α⟩⟩ => ⟨L, hL, j₁, i₁, ⟨α.symm⟩⟩
      trans := fun {a b c} ⟨L1, hL1, i1, j1, ⟨α1⟩⟩ ⟨L2, hL2, i2, j2, ⟨α2⟩⟩ => by
        let pt1 : L1 := Classical.choice (isSpecOfField_subsingleton_nonempty hL1).2
        let pt2 : L2 := Classical.choice (isSpecOfField_subsingleton_nonempty hL2).2
        have hpt : j1 pt1 = i2 pt2 :=
          @Subsingleton.elim _ (isSpecOfField_subsingleton_nonempty b.isSpecOfField).1 _ _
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

private theorem pullScheme_iso {Z : StackInGroupoids.{u}} {T S : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack T) Z) (g : S ⟶ T) :
    Nonempty ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((p.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
      (p.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g))) := by
  have nat := (Cat.Hom.toNatIso (p.naturality g.op.toLoc)).symm.app
    (ULift.up (Discrete.mk (𝟙 T)))
  exact ⟨nat ≪≫ (p.app ⟨op S⟩).toFunctor.mapIso
    (eqToIso (by change ULift.up (Discrete.mk (g ≫ 𝟙 T)) = ULift.up (Discrete.mk g); rw [Category.comp_id]))⟩

private theorem ofScheme_comp {Z : StackInGroupoids.{u}} {S T : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack T) Z) (g : S ⟶ T) (s : S) :
    StackPoints.ofScheme p (g.base s) =
      Quot.mk _ ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (p.app ⟨op (Spec (S.residueField s))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (S.fromSpecResidueField s ≫ g)))⟩ := by
  rw [StackPoints.ofScheme, StackPoints.ofObj]
  apply (stackPoints_eq_iff _ _).mpr
  let L := Spec (S.residueField s)
  have hL : IsSpecOfField L := ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let k : L ⟶ Spec (T.residueField (g.base s)) := Spec.map (g.residueFieldMap s)
  have hk : k ≫ T.fromSpecResidueField (g.base s) = S.fromSpecResidueField s ≫ g :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g s
  obtain ⟨β⟩ := pullScheme_iso p (S.fromSpecResidueField s ≫ g)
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

private theorem commonField_of_ofScheme_eq {Z : StackInGroupoids.{u}} {S T : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack S) Z)
    (q : StackInGroupoids.Hom (schemeStack T) Z)
    (y : S) (s : T)
    (heq : StackPoints.ofScheme p y = StackPoints.ofScheme q s) :
    ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (aS : L ⟶ S) (aT : L ⟶ T),
      (∀ l : L, aS.base l = y) ∧ (∀ l : L, aT.base l = s) ∧
      Nonempty ((p.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aS)) ≅
        (q.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aT))) := by
  rw [StackPoints.ofScheme, StackPoints.ofObj, StackPoints.ofScheme, StackPoints.ofObj] at heq
  obtain ⟨L, hL, iS, jT, ⟨α⟩⟩ := (stackPoints_eq_iff _ _).mp heq
  let aS : L ⟶ S := iS ≫ S.fromSpecResidueField y
  let aT : L ⟶ T := jT ≫ T.fromSpecResidueField s
  obtain ⟨βS⟩ := pullScheme_iso p aS
  obtain ⟨βT⟩ := pullScheme_iso q aT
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

private theorem liftRep_of_spaceRep {Z : StackInGroupoids.{u}} {U T : Scheme.{u}}
    {i : StackInGroupoids.Hom (schemeStack U) Z}
    {t : StackInGroupoids.Hom (schemeStack T) Z}
    (Rp : SpaceRep i t) (V : Scheme.{u}) (e : Rp.space ≅ yoneda.obj V)
    {L : Scheme.{u}} (aU : L ⟶ U) (aT : L ⟶ T)
    (α : (i.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aU)) ≅
      (t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aT))) :
    ∃ ℓ : L ⟶ V,
      ℓ ≫ yoneda.preimage (e.inv ≫ Rp.toSource) = aU ∧
      ℓ ≫ yoneda.preimage (e.inv ≫ Rp.toBase) = aT := by
  let obj : Limits.CategoricalPullback (i.app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
    Limits.CategoricalPullback.mk (ULift.up (Discrete.mk aU)) (ULift.up (Discrete.mk aT)) α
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

private theorem openImmersion_ofScheme_isOpenEmbedding {Z : StackInGroupoids.{u}} {U : Scheme.{u}}
    (i : StackInGroupoids.Hom (schemeStack U) Z)
    (hi : representableOpenImmersion Z.toSchPseudofunctor (schemeStack U).toSchPseudofunctor i) :
    let : TopologicalSpace (StackPoints Z) := StackPoints.instTopologicalSpace Z
    Topology.IsOpenEmbedding (StackPoints.ofScheme i) := by
  let : TopologicalSpace (StackPoints Z) := StackPoints.instTopologicalSpace Z
  have hf_cont : Continuous (StackPoints.ofScheme i) :=
    continuous_iSup_rng (i := U) (continuous_iSup_rng (i := i) continuous_coinduced_rng)
  have hf_inj : Function.Injective (StackPoints.ofScheme i) := by
    obtain ⟨Rp, V, e, hq_open⟩ := hi.2.2 U i
    let pU : V ⟶ U := yoneda.preimage (e.inv ≫ Rp.toSource)
    let q : V ⟶ U := yoneda.preimage (e.inv ≫ Rp.toBase)
    have : IsOpenImmersion q := hq_open
    obtain ⟨Δ, hΔp, hΔq⟩ := liftRep_of_spaceRep Rp V e (𝟙 U) (𝟙 U) (Iso.refl _)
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
    obtain ⟨L, hL, a₁, a₂, ha₁, ha₂, ⟨α⟩⟩ := commonField_of_ofScheme_eq i i u₁ u₂ heq
    obtain ⟨ℓ, hℓ₁, hℓ₂⟩ := liftRep_of_spaceRep Rp V e a₁ a₂ α
    have ha : a₁ = a₂ := by
      rw [← hℓ₁, ← hℓ₂]
      exact congrArg (ℓ ≫ ·) hpq
    let l₀ : L := Classical.choice (isSpecOfField_subsingleton_nonempty hL).2
    rw [← ha₁ l₀, ← ha₂ l₀, ha]
  have hf_open : IsOpenMap (StackPoints.ofScheme i) := by
    intro O hO
    show @IsOpen _ (StackPoints.instTopologicalSpace Z) (StackPoints.ofScheme i '' O)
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
        obtain ⟨L, hL, aU, aT, haU, haT, ⟨α⟩⟩ := commonField_of_ofScheme_eq i t u s hut
        obtain ⟨ℓ, hℓU, hℓT⟩ := liftRep_of_spaceRep Rp V e aU aT α
        let l₀ : L := Classical.choice (isSpecOfField_subsingleton_nonempty hL).2
        refine ⟨ℓ.base l₀, ?_, ?_⟩
        · show pU.base (ℓ.base l₀) ∈ O
          have h1 : pU.base (ℓ.base l₀) = (ℓ ≫ pU).base l₀ := rfl
          rw [h1, hℓU, haU l₀]
          exact huO
        · have h1 : q.base (ℓ.base l₀) = (ℓ ≫ q).base l₀ := rfl
          rw [h1, hℓT, haT l₀]
      · rintro ⟨x, hxO, rfl⟩
        refine ⟨pU.base x, hxO, ?_⟩
        rw [ofScheme_comp i pU x, ofScheme_comp t q x]
        refine (stackPoints_eq_iff _ _).mpr ?_
        let L := Spec (V.residueField x)
        have hL : IsSpecOfField L := ⟨V.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩
        let cx : L ⟶ V := V.fromSpecResidueField x
        let z0 : Rp.space.obj (op L) := e.inv.app (op L) cx
        let obj := (Rp.equiv (op L)).obj (ULift.up (Discrete.mk z0))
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
        let F := Z.toSchPseudofunctor
        exact (Cat.Hom.toNatIso (F.mapId ⟨op L⟩)).app _ ≪≫
          eqToIso (by rw [← hobjFst]; rfl) ≪≫ obj.iso ≪≫ eqToIso (by rw [hobjSnd]; rfl) ≪≫
          (Cat.Hom.toNatIso (F.mapId ⟨op L⟩)).symm.app _
    rw [hEqSet]
    have : IsOpenImmersion q := hq_open
    exact q.isOpenEmbedding.isOpenMap _ (hO.preimage pU.continuous)
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont hf_inj hf_open

private theorem denseOpen_krullDim_eq_atlas {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hIrr : @IrreducibleSpace (StackPoints Y.X) (StackPoints.instTopologicalSpace Y.X))
    {A Z : Scheme.{u}} (hZ : Nonempty Z)
    (p : StackInGroupoids.Hom (schemeStack A) Y.X)
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (i : StackInGroupoids.Hom (schemeStack Z) Y.X)
    (hi : representableOpenImmersion Y.X.toSchPseudofunctor (schemeStack Z).toSchPseudofunctor i) :
    topologicalKrullDim Z = topologicalKrullDim A := by
  let : TopologicalSpace (StackPoints Y.X) := StackPoints.instTopologicalSpace Y.X
  obtain ⟨R₁, π₁, h₁E⟩ := hpE.2.2 Z i
  obtain ⟨R₁', π₁', h₁S'⟩ := hpS.2.2 Z i
  have hRS : HoldsViaSome @Surjective R₁.toBase :=
    (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl)) R₁' R₁).mp
      ⟨π₁', h₁S'⟩
  have h₁S : Surjective (yoneda.preimage (π₁.a ≫ R₁.toBase)) :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
      R₁.isAlgebraicSpace R₁.toBase).mp hRS π₁
  obtain ⟨R₂, P, e₂, hfA_open⟩ := hi.2.2 A p
  let fZ : π₁.U ⟶ Z := yoneda.preimage (π₁.a ≫ R₁.toBase)
  let fA : P ⟶ A := yoneda.preimage (e₂.inv ≫ R₂.toBase)
  have : Etale fZ := h₁E
  have : Surjective fZ := h₁S
  have : IsOpenImmersion fA := hfA_open
  obtain ⟨R₂', hspace, _⟩ :=
    atlas_pair_common_smooth_refinement_chart_projection_swapped_representation i p R₂
  obtain ⟨e', _⟩ := space_representation_iso_over_base R₂' R₁
  let e : R₂.space ≅ R₁.space := eqToIso hspace.symm ≪≫ e'
  let eP : R₁.space ≅ yoneda.obj P := e.symm ≪≫ e₂
  let τ : yoneda.obj π₁.U ⟶ yoneda.obj P := π₁.a ≫ eP.hom
  have hτ : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas τ := π₁.isEtaleAtlas.comp_iso eP
  let g : π₁.U ⟶ P := yoneda.preimage τ
  have hg_eq : yoneda.map g = τ := yoneda.map_preimage τ
  have hpb_g : IsPullback (𝟙 (yoneda.obj π₁.U)) (yoneda.map g) τ (𝟙 (yoneda.obj P)) := by
    refine IsPullback.of_horiz_isIso ?_
    exact ⟨by simp [hg_eq]⟩
  have : Etale g := hτ.etale.2 (𝟙 (yoneda.obj P)) (𝟙 (yoneda.obj π₁.U)) g hpb_g
  have : Surjective g := hτ.surjective.2 (𝟙 (yoneda.obj P)) (𝟙 (yoneda.obj π₁.U)) g hpb_g
  have hZ_eq_Q : topologicalKrullDim π₁.U = topologicalKrullDim Z :=
    fZ.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite
  have hQ_eq_P : topologicalKrullDim π₁.U = topologicalKrullDim P :=
    g.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite
  have hP_eq_range : topologicalKrullDim P = topologicalKrullDim (fA.opensRange : A.Opens) := by
    let eH : P ≃ₜ fA.opensRange := fA.isOpenEmbedding.toHomeomorph
    exact eH.isHomeomorph.topologicalKrullDim_eq
  -- Show `Set.range fA` is dense in `A`
  have hi_emb := openImmersion_ofScheme_isOpenEmbedding i hi
  have hRange_open : IsOpen (Set.range (StackPoints.ofScheme i)) := hi_emb.isOpen_range
  have hRange_ne : (Set.range (StackPoints.ofScheme i)).Nonempty :=
    ⟨StackPoints.ofScheme i (Classical.choice hZ), ⟨Classical.choice hZ, rfl⟩⟩
  have hRange_dense : Dense (Set.range (StackPoints.ofScheme i)) := by
    rw [dense_iff_inter_open]
    intro O hO hOne
    exact hIrr.isPreirreducible_univ O (Set.range (StackPoints.ofScheme i)) hO hRange_open
      (by simpa using hOne) (by simpa using hRange_ne) |> fun ⟨y, _, hyO, hyR⟩ => ⟨y, hyO, hyR⟩
  let S_atlas : SmoothAtlas Y.X.toSchPseudofunctor :=
    { U := A
      map := p
      isSmooth := ⟨hpE.1, hpE.2.1, fun S s => by
        obtain ⟨R, π, hπ⟩ := hpE.2.2 S s
        have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
        exact ⟨R, π, inferInstance⟩⟩
      isSurjective := hpS }
  have hp_open : IsOpenMap (StackPoints.ofScheme p) :=
    (points_atlas_and_space_agreement.2 S_atlas).2.1
  have hpre_sub : StackPoints.ofScheme p ⁻¹' Set.range (StackPoints.ofScheme i) ⊆ Set.range fA := by
    rintro a ⟨w, hw⟩
    obtain ⟨L, hL, aZ, aA, _, haA, ⟨α⟩⟩ := commonField_of_ofScheme_eq i p w a hw
    obtain ⟨ℓ, _, hℓA⟩ := liftRep_of_spaceRep R₂ P e₂ aZ aA α
    let l₀ : L := Classical.choice (isSpecOfField_subsingleton_nonempty hL).2
    refine ⟨ℓ.base l₀, ?_⟩
    have h1 : fA.base (ℓ.base l₀) = (ℓ ≫ fA).base l₀ := rfl
    rw [h1, hℓA, haA l₀]
  have hfA_dense : Dense (fA.opensRange : Set A) := by
    rw [Scheme.Hom.coe_opensRange]
    refine Dense.mono hpre_sub ?_
    rw [dense_iff_inter_open]
    intro O hO hOne
    obtain ⟨y, ⟨a, haO, rfl⟩, hyR⟩ :=
      dense_iff_inter_open.mp hRange_dense (StackPoints.ofScheme p '' O) (hp_open O hO)
        (hOne.image _)
    exact ⟨a, haO, hyR⟩
  let fStr : A ⟶ Spec (CommRingCat.of K) :=
    Y.str ((p.app (.mk (op A))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A ⟶ A)) from ⟨⟨𝟙 A⟩⟩))
  have hfStr : LocallyOfFiniteType fStr := chart_locallyOfFiniteType Y hFT A p hpE
  have hRange_eq_A : topologicalKrullDim (fA.opensRange : A.Opens) = topologicalKrullDim A :=
    HodgeAtoms.scheme_denseOpen_dimension_eq fStr fA.opensRange hfA_dense
  exact hZ_eq_Q.symm.trans (hQ_eq_P.trans (hP_eq_range.trans hRange_eq_A))

private theorem height_ofScheme_eq_height_of_openImmersion
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (U : Scheme.{u})
    (i : StackInGroupoids.Hom (schemeStack U) X.X)
    (hi : representableOpenImmersion X.X.toSchPseudofunctor (schemeStack U).toSchPseudofunctor i)
    (z : U) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    (@height _ (specializationPreorder (dmFiniteTypeProperStacks.points X.X))
        (StackPoints.ofScheme i z) : WithBot ℕ∞) =
      (Order.height z : WithBot ℕ∞) := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let x : dmFiniteTypeProperStacks.points X.X := StackPoints.ofScheme i z
  let T : Set (dmFiniteTypeProperStacks.points X.X) := closure ({x} : Set _)
  obtain ⟨V, hV_iff⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hX T
    isClosed_closure isIrreducible_singleton.closure
  have hV_range : Set.range V.W.pointsMap = T := by
    ext q
    constructor
    · rintro ⟨w, rfl⟩
      refine Quot.inductionOn w fun a => ?_
      exact (hV_iff ⟨a.S, a.isSpecOfField, a.x.1⟩).mp a.x.2
    · intro hq
      refine Quot.inductionOn q (fun a ha => ?_) hq
      have hmem : V.W.objects.prop ⟨op a.S⟩ a.x := (hV_iff a).mpr ha
      exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hmem⟩⟩, rfl⟩
  have hgen : IsGenericPoint x (Set.range V.W.pointsMap) := by
    rw [hV_range]
    exact isGenericPoint_closure
  have hXdim : (@height _ (specializationPreorder (dmFiniteTypeProperStacks.points X.X)) x :
      WithBot ℕ∞) = V.dimension :=
    (strictTransform_dimension_eq_height X hX V x hgen).symm
  -- Pull back `V.W` along `i : schemeStack U ⟶ X.X`
  obtain ⟨R, hR⟩ := V.W.isClosedImmersion.2.2 U i
  let g1 : yoneda.obj U ⟶ yoneda.obj U := 𝟙 _
  let Z : Scheme.{u} := hR.1.pullback g1
  let j : Z ⟶ U := hR.1.snd g1
  have hClosed : AlgebraicGeometry.IsClosedImmersion j := hR.property_snd g1
  let fst : yoneda.obj Z ⟶ R.space := hR.1.fst g1
  have hpb : IsPullback fst (yoneda.map j) R.toBase g1 := hR.1.isPullback g1
  have : IsIso fst := hpb.isIso_fst_of_isIso
  let eZ : R.space ≅ yoneda.obj Z := (asIso fst).symm
  have heZ : eZ.inv ≫ R.toBase = yoneda.map j := by
    simpa [eZ, g1] using hpb.w
  let _ : V.W.objects.IsClosedUnderIsomorphisms := V.W.isClosedUnderIsomorphisms
  let _ : V.W.objects.IsClosedUnderMapObj := V.W.isClosedUnderMapObj
  obtain ⟨iV, _, hiV_rep⟩ :=
    fullSubstack_pullback_atlas (Z := X) V.W.objects V.W.isStack i j R eZ heZ
  have hiV : representableOpenImmersion V.W.toStack.toSchPseudofunctor
      (schemeStack Z).toSchPseudofunctor iV :=
    hiV_rep _ hi
  -- Show `Set.range j = closure {z}`
  have hj_range : Set.range j = closure ({z} : Set U) := by
    have hi_emb := openImmersion_ofScheme_isOpenEmbedding i hi
    ext u
    have hcl : u ∈ closure ({z} : Set U) ↔ StackPoints.ofScheme i u ∈ T := by
      rw [hi_emb.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
      rfl
    rw [hcl]
    constructor
    · rintro ⟨w, rfl⟩
      let L := Spec (Z.residueField w)
      have hL : IsSpecOfField L := ⟨Z.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let cw : L ⟶ Z := Z.fromSpecResidueField w
      let r0 : R.space.obj (op L) := eZ.inv.app (op L) cw
      let obj := (R.equiv (op L)).obj (ULift.up (Discrete.mk r0))
      have hsnd : pt (yoneda.obj U) obj.snd = cw ≫ j := by
        have h1 : (eZ.inv ≫ R.toBase).app (op L) cw = (yoneda.map j).app (op L) cw := by
          rw [heZ]
        exact h1
      have hobjSnd : obj.snd = ULift.up (Discrete.mk (cw ≫ j)) := by
        apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj U) (op L)).injective
        exact hsnd
      have hmem1 : V.W.objects.prop ⟨op L⟩ ((i.app ⟨op L⟩).toFunctor.obj
          (ULift.up (Discrete.mk (cw ≫ j)))) := by
        have hIso : (V.W.objects.ι.app ⟨op L⟩).toFunctor.obj obj.fst ≅
            (i.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (cw ≫ j))) :=
          obj.iso ≪≫ eqToIso (by rw [← hobjSnd])
        exact (V.W.objects.prop ⟨op L⟩).prop_of_iso hIso obj.fst.2
      have hmem2 : (Quot.mk _ ⟨L, hL, (i.app ⟨op L⟩).toFunctor.obj
          (ULift.up (Discrete.mk (cw ≫ j)))⟩ : StackPoints X.X) ∈ T :=
        (hV_iff ⟨L, hL, (i.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (cw ≫ j)))⟩).mp hmem1
      rw [← ofScheme_comp i j w] at hmem2
      exact hmem2
    · intro huT
      let L := Spec (U.residueField u)
      have hL : IsSpecOfField L := ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let cu : L ⟶ U := U.fromSpecResidueField u
      obtain ⟨β⟩ := pullScheme_iso i cu
      have hmem0 : V.W.objects.prop ⟨op L⟩
          ((X.X.toSchPseudofunctor.map cu.op.toLoc).toFunctor.obj
            ((i.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))))) :=
        (hV_iff ⟨L, hL, _⟩).mpr huT
      have hmem1 : V.W.objects.prop ⟨op L⟩
          ((i.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk cu))) :=
        (V.W.objects.prop ⟨op L⟩).prop_of_iso β hmem0
      let obj : Limits.CategoricalPullback (V.W.objects.ι.app ⟨op L⟩).toFunctor
          (i.app ⟨op L⟩).toFunctor :=
        Limits.CategoricalPullback.mk ⟨_, hmem1⟩ (ULift.up (Discrete.mk cu)) (Iso.refl _)
      have := R.isEquivalence (op L)
      let ER := (R.equiv (op L)).asEquivalence
      let r0 : R.space.obj (op L) := (ER.inverse.obj obj).down.as
      have hrBase : R.toBase.app (op L) r0 = cu :=
        hom_eq (yoneda.obj U) (ER.counitIso.app obj).hom.snd
      let ℓ : L ⟶ Z := eZ.hom.app (op L) r0
      have hℓj : ℓ ≫ j = cu := by
        change (yoneda.map j).app (op L) (eZ.hom.app (op L) r0) = cu
        rw [← heZ]
        change R.toBase.app (op L) ((eZ.hom ≫ eZ.inv).app (op L) r0) = cu
        rw [eZ.hom_inv_id]
        exact hrBase
      refine ⟨ℓ.base (default : L), ?_⟩
      have h1 : j.base (ℓ.base (default : L)) = (ℓ ≫ j).base (default : L) := rfl
      rw [h1, hℓj]
      exact U.fromSpecResidueField_apply u (default : L)
  have hZ_ne : Nonempty Z := by
    obtain ⟨w, _⟩ := hj_range.symm.subset (subset_closure (Set.mem_singleton z))
    exact ⟨w⟩
  obtain ⟨A, p, hpE, hpS⟩ := V.etaleAtlas_exists
  have hV_ft : dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver X) :=
    closedSubstack_is_finite_type X V
  have hZ_eq_A : topologicalKrullDim Z = topologicalKrullDim A :=
    denseOpen_krullDim_eq_atlas (V.W.toStackOver X) hV_ft V.irreducible hZ_ne p hpE hpS iV hiV
  have hA_eq_V : topologicalKrullDim A = V.dimension := V.dimension_eq_atlas A p hpE hpS
  have hZ_eq_cl : topologicalKrullDim Z = topologicalKrullDim (closure ({z} : Set U)) := by
    rw [← hj_range]
    exact (j.isClosedEmbedding.isEmbedding.toHomeomorph).isHomeomorph.topologicalKrullDim_eq
  have hcl_eq_ht : (Order.height z : WithBot ℕ∞) = topologicalKrullDim (closure ({z} : Set U)) :=
    TauCeti.height_eq_topologicalKrullDim_closure_singleton z
  rw [hXdim, ← hA_eq_V, ← hZ_eq_A, hZ_eq_cl, ← hcl_eq_ht]

/-- Birational invariance of the height of a point of a common open: for separated finite-type
Deligne–Mumford stacks `X` and `Y` over a field sharing a common open `U` whose base change
identifies them, every point `z` of `U` has images in `|X|` and `|Y|` of equal height in the two
specialization orders. -/
@[blueprint "birational_alg_space.strict_transform_exists.dimension.height"]
theorem strictTransform_birational_height {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y)
    (U : Scheme.{u})
    (i : StackInGroupoids.Hom (schemeStack U) X.X)
    (j : StackInGroupoids.Hom (schemeStack U) Y.X)
    (hi : representableOpenImmersion _ _ i) (hj : representableOpenImmersion _ _ j)
    (hcomm : Nonempty
      (((show (schemeStack U).toSchPseudofunctor ⟶ _ from i) ≫
          (show _ ⟶ Y.X.toSchPseudofunctor from p.left)) ≅
        (show (schemeStack U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from j)))
    (hpb : ∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left j).app ⟨b⟩).toFunctor.IsEquivalence)
    (z : U) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
      dmFiniteTypeProperStacks.pointsTopology Y.X
    (@height _ (specializationPreorder
        (dmFiniteTypeProperStacks.points X.X)) (StackPoints.ofScheme i z) : WithBot ℕ∞) =
    (@height _ (specializationPreorder
        (dmFiniteTypeProperStacks.points Y.X)) (StackPoints.ofScheme j z) : WithBot ℕ∞) := by
  have _ := p
  have _ := hcomm
  have _ := hpb
  exact (height_ofScheme_eq_height_of_openImmersion X hX U i hi z).trans
    (height_ofScheme_eq_height_of_openImmersion Y hY U j hj z).symm

end HodgeAtoms.Stack
