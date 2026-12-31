module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.closed_inclusion_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A quasi-compact morphism of Deligne–Mumford stacks has quasi-compact inverse images on
point spaces after every scheme base change. -/
@[blueprint "normalization_morphism_proper.finite_quasi_compact.qc_stack_hom_intrinsic"]
theorem isQuasiCompactStackHom_intrinsicallyRelativelyQuasiCompact {B : Scheme.{u}}
    {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y)
    (hp : dmFiniteTypeProperStacks.IsQuasiCompactStackHom p.left) :
    let pT : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
        dmFiniteTypeProperStacks.points (twoFibreProductStack p.left t) →
          dmFiniteTypeProperStacks.points (schemeStack T) := fun T t =>
      Classical.choose (points_map_continuous (X := twoFibreProductStack p.left t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
        (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
        @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
        @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) (pT T t ⁻¹' V)) := by
  intro pT T t V hVopen hVcompact
  classical
  let W := twoFibreProductStack p.left t
  let pr : StackPoints W → StackPoints (schemeStack T) := pT T t
  change Set (StackPoints (schemeStack T)) at V
  change IsOpen V at hVopen
  change IsCompact V at hVcompact
  change IsCompact (pr ⁻¹' V)
  obtain ⟨R, hR⟩ := hp.2.2 T t
  obtain ⟨e, -, he⟩ := closedInclusion_schemeHomeo T
  have hcompare : ∃ g : Points R.space → StackPoints W,
      Continuous g ∧ Function.Surjective g ∧
      ∀ (a : FieldPoint R.space) (s : a.S),
        e.symm (pr (g (Points.mk a))) = (show a.S ⟶ T from R.toBase.app (op a.S) a.x) s := by
    let liftObj {S : Scheme.{u}} (x : R.space.obj (op S)) :
        W.toSchPseudofunctor.obj ⟨op S⟩ :=
      (R.equiv (op S)).obj ⟨⟨x⟩⟩
    let g : Points R.space → StackPoints W :=
      Points.lift (fun a : FieldPoint R.space =>
        (Quot.mk _ ⟨a.S, a.isSpecOfField, liftObj a.x⟩ : StackPoints W))
        (by
          rintro a b ⟨L, hL, i, j, hab⟩
          refine Quot.sound ⟨L, hL, i, j, ⟨?_⟩⟩
          let wrap (x : R.space.obj (op L)) : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op L⟩ :=
            ⟨⟨x⟩⟩
          exact (R.naturality i.op).symm.app ⟨⟨a.x⟩⟩ ≪≫
            (R.equiv (op L)).mapIso (eqToIso (congrArg wrap hab)) ≪≫
            (R.naturality j.op).app ⟨⟨b.x⟩⟩)
    have hg_mk (a : FieldPoint R.space) :
        g (Points.mk a) = (Quot.mk _ ⟨a.S, a.isSpecOfField, liftObj a.x⟩ : StackPoints W) :=
      Points.lift_mk _ _ a
    have hthin (b : Scheme.{u}ᵒᵖ) {x y : W.toSchPseudofunctor.obj ⟨b⟩}
        (k l : x ⟶ y) : k = l := by
      let _ := R.isEquivalence b
      have hdisc {a a' : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩} (f g : a ⟶ a') :
          f = g := by
        rcases f with ⟨f⟩
        rcases g with ⟨g⟩
        rfl
      exact (R.equiv b).asEquivalence.inverse.map_injective (hdisc _ _)
    let chart (S : Scheme.{u}) (a : yoneda.obj S ⟶ R.space) :
        StackInGroupoids.Hom (schemeStack S) W :=
      let aMap := HodgeAtoms.Stack.ofPresheafHom a
      { app b := ((aMap.app b).toFunctor ⋙ R.equiv b.as).toCatHom
        naturality {b c} i := Cat.Hom.isoMk
          ((CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (Cat.Hom.toNatIso (aMap.naturality i))
              (R.equiv c.as) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (aMap.app b).toFunctor (R.naturality i.as))
        naturality_naturality {b c i j} η := by
          ext x
          exact hthin c.as _ _
        naturality_id b := by
          ext x
          exact hthin b.as _ _
        naturality_comp {b c d} i j := by
          ext x
          exact hthin d.as _ _ }
    have hchart (S : Scheme.{u}) (a : yoneda.obj S ⟶ R.space) (s : S) :
        g (Points.map a (schemePoint S s)) = StackPoints.ofScheme (chart S a) s := by
      let L := Spec (S.residueField s)
      let i : L ⟶ S := S.fromSpecResidueField s
      have hL : IsSpecOfField L := ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
      have ha : a.app (op L) i = R.space.map i.op (a.app (op S) (𝟙 S)) := by
        simpa [i, L] using a.naturality_apply i.op (𝟙 S)
      rw [schemePoint, Points.map_mk, hg_mk]
      refine Quot.sound ⟨L, hL, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      let atId : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op S⟩ :=
        ⟨⟨a.app (op S) (𝟙 S)⟩⟩
      let wrap (x : R.space.obj (op L)) : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op L⟩ :=
        ⟨⟨x⟩⟩
      exact (W.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.mapIso
        ((R.equiv (op L)).mapIso (eqToIso (congrArg wrap ha)) ≪≫ (R.naturality i.op).app atId)
    refine ⟨g, ?_, ?_, ?_⟩
    · refine continuous_iSup_dom.2 fun S => continuous_iSup_dom.2 fun a => ?_
      rw [continuous_coinduced_dom, show g ∘ (fun s => Points.map a (schemePoint S s)) =
        StackPoints.ofScheme (chart S a) from
        funext (hchart S a)]
      exact continuous_iSup_rng (i := S)
        (continuous_iSup_rng (i := chart S a) continuous_coinduced_rng)
    · intro w
      refine Quot.ind (β := fun w : StackPoints W => ∃ z, g z = w)
        (fun ⟨L, hL, x⟩ => ?_) w
      let _ := R.isEquivalence (op L)
      let y := (R.equiv (op L)).asEquivalence.inverse.obj x
      refine ⟨Points.mk ⟨L, hL, pt R.space y⟩, ?_⟩
      rw [hg_mk]
      refine Quot.sound ⟨L, hL, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (W.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.mapIso
        ((R.equiv (op L)).asEquivalence.counitIso.app x)
    · intro a s
      let b : yoneda.obj a.S ⟶ R.space := yonedaEquiv.symm a.x
      have hb : b.app (op a.S) (𝟙 a.S) = a.x := by simp [b]
      have hpoint : Points.map b (schemePoint a.S s) = Points.mk a := by
        let i := a.S.fromSpecResidueField s
        simp only [schemePoint, Points.map_mk]
        refine Points.sound ⟨_, ⟨a.S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, i, ?_⟩
        simp only [op_id, CategoryTheory.Functor.map_id, types_id_apply]
        have hnat := b.naturality_apply i.op (𝟙 a.S)
        simp only [yoneda_obj_map, Quiver.Hom.unop_op, hb] at hnat
        exact hnat.symm
      let ρ : StackInGroupoids.Hom W (schemeStack T) :=
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t
      have hpr := (Classical.choose_spec (points_map_continuous ρ)).2 a.S (chart a.S b) s
      change pr (StackPoints.ofScheme (chart a.S b) s) =
        StackPoints.ofScheme ((chart a.S b).vcomp ρ) s at hpr
      rw [← hpoint, hchart, hpr, he]
      let η := homOfStrongTrans ((chart a.S b).vcomp ρ)
      have hη := ConcreteCategory.congr_hom (congr_app (yoneda.map_preimage η) (op a.S)) (𝟙 a.S)
      change 𝟙 a.S ≫ yoneda.preimage η = R.toBase.app (op a.S) (b.app (op a.S) (𝟙 a.S)) at hη
      rw [Category.id_comp, hb] at hη
      exact congrArg (fun q : a.S ⟶ T => q s) hη
  obtain ⟨g, hg, hsurj, hfield⟩ := hcompare
  have hpre : ∀ (U : Set T), IsOpen U → IsCompact U →
      IsCompact ((e.symm ∘ pr ∘ g) ⁻¹' U) := by
    let f : Points R.space → T := e.symm ∘ pr ∘ g
    have hAff (A : T.Opens) (hA : IsAffineOpen A) :
        IsCompact (f ⁻¹' (A : Set T)) := by
      let m := pullback.fst R.toBase (yoneda.map A.ι)
      have := hR A.toScheme hA A.ι
      suffices f ⁻¹' (A : Set T) = Set.range (Points.map m) by
        rw [this]
        exact isCompact_range (pointsMap_continuous m)
      ext x
      constructor
      · revert x
        refine Points.ind fun a hx => ?_
        let q : a.S ⟶ T := R.toBase.app (op a.S) a.x
        obtain ⟨K, hK, ⟨j⟩⟩ := a.isSpecOfField
        let _ := hK.toField
        let j' : a.S ≅ Spec (CommRingCat.of K) := j
        let s : a.S := j'.inv default
        have hs : q s ∈ A := by
          change f (Points.mk a) ∈ A at hx
          change (e.symm ∘ pr ∘ g) (Points.mk a) ∈ A at hx
          exact (hfield a s) ▸ hx
        have hrange : Set.range q ⊆ Set.range A.ι := by
          rintro _ ⟨s', rfl⟩
          have hss : s' = s := by
            rw [← Scheme.hom_inv_apply j' s', ← Scheme.hom_inv_apply j' s]
            exact congrArg j'.inv (Subsingleton.elim _ _)
          rw [hss, Scheme.Opens.range_ι]
          exact hs
        let l : a.S ⟶ A.toScheme := IsOpenImmersion.lift A.ι q hrange
        have hl : l ≫ A.ι = q := IsOpenImmersion.lift_fac A.ι q hrange
        have hpb := (Types.isPullback_iff _ _ _ _).mp
          ((IsPullback.of_hasPullback R.toBase (yoneda.map A.ι)).app (op a.S))
        obtain ⟨z, hz, -⟩ := hpb.2.2 a.x l hl.symm
        refine ⟨Points.mk ⟨a.S, a.isSpecOfField, z⟩, ?_⟩
        rw [Points.map_mk]
        change Points.mk (⟨a.S, a.isSpecOfField, m.app (op a.S) z⟩ : FieldPoint R.space) = _
        rw [hz]
      · rintro ⟨x, rfl⟩
        refine Points.ind (motive := fun y => Points.map m y ∈ f ⁻¹' (A : Set T))
          (fun a => ?_) x
        obtain ⟨K, hK, ⟨j⟩⟩ := a.isSpecOfField
        let _ := hK.toField
        let j' : a.S ≅ Spec (CommRingCat.of K) := j
        let s : a.S := j'.inv default
        let b : FieldPoint R.space := ⟨a.S, a.isSpecOfField, m.app (op a.S) a.x⟩
        rw [Points.map_mk]
        change e.symm (pr (g (Points.mk b))) ∈ A
        rw [hfield b s]
        change (show a.S ⟶ T from R.toBase.app (op a.S) (m.app (op a.S) a.x)) s ∈ A
        have hpb := ConcreteCategory.congr_hom (congr_app
          (pullback.condition (f := R.toBase) (g := yoneda.map A.ι)) (op a.S)) a.x
        change R.toBase.app (op a.S) (m.app (op a.S) a.x) =
          (pullback.snd R.toBase (yoneda.map A.ι)).app (op a.S) a.x ≫ A.ι at hpb
        rw [hpb, Scheme.Hom.comp_apply]
        change _ ∈ (A : Set T)
        rw [← Scheme.Opens.range_ι A]
        exact Set.mem_range_self _
    intro U hU hc
    obtain ⟨As, hAs, hfin, hUeq⟩ :=
      T.isBasis_affineOpens.exists_finite_of_isCompact (U := ⟨U, hU⟩) hc
    have hUnion : U = ⋃ A ∈ As, (A : Set T) := by
      simpa using congrArg (fun A : T.Opens => (A : Set T)) hUeq
    rw [hUnion, Set.preimage_iUnion₂]
    exact hfin.isCompact_biUnion fun A ha => hAff A (hAs ha)
  have h := (hpre (e ⁻¹' V) (hVopen.preimage e.continuous)
    (e.isCompact_preimage.mpr hVcompact)).image hg
  convert h using 1
  ext x
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := hsurj x
    exact ⟨y, by simpa using hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy

end HodgeAtoms.Stack
