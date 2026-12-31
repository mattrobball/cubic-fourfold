module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.splitTorusOver_equalizer
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.torusFixedStage_chartClosed
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.equivariant_rigidity
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.etaleSpace_equalizer_open
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_quotient_pullback_vcomp_naturality

/-!
# Two lifts to an étale chart over a product with a split torus

A map `z` from `G ×_S U` to a separated stack `X` has at most one lift to an étale chart of `X` with a
given restriction to the unit section.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- A chase used to compare the restriction of a point with the point over a composite. -/
private theorem chase {C : Type*} [Category C] {a b b' c d e f : C} (N : a ≅ b) {α : b ⟶ b'}
    {β : a ⟶ b'} (hN : N.hom ≫ α = β) {cq : a ⟶ c} {nz : c ⟶ d} {nx : b ⟶ e} {cP : e ⟶ d}
    (hn : cq ≫ nz = (N.hom ≫ nx) ≫ cP) {ck : b' ⟶ f} {zP : c ⟶ f} (hc : β ≫ ck = cq ≫ zP)
    {nzi : d ⟶ c} (hz : nz ≫ nzi = 𝟙 _) : α ≫ ck = (nx ≫ cP ≫ nzi) ≫ zP := by
  rw [← cancel_epi N.hom, reassoc_of% hN, hc]
  have h := congrArg (· ≫ nzi ≫ zP) hn
  simp only [Category.assoc, reassoc_of% hz] at h
  simpa only [Category.assoc] using h

section Points

variable {X : StackInGroupoids.{u}} {W P : Scheme.{u}}
  (x : StackInGroupoids.Hom (schemeStack W) X) (z : StackInGroupoids.Hom (schemeStack P) X)

/-- The point of the 2-fibre product of `x` and `z` over `k : Y ⟶ P` given by a lift `w` of `z`. -/
private noncomputable def liftPoint {w : P ⟶ W}
    (c : Cell(schemeStack P, X; (ofPresheafHom (yoneda.map w)).vcomp x, z)) {Y : Scheme.{u}}
    (k : Y ⟶ P) : CategoricalPullback (x.app ⟨op Y⟩).toFunctor (z.app ⟨op Y⟩).toFunctor :=
  ⟨((ofPresheafHom (yoneda.map w)).app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk k)),
    ULift.up (Discrete.mk k),
    { hom := (c.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk k))
      inv := (c.inv.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk k))
      hom_inv_id := congrArg
        (fun m => (m.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk k))) c.hom_inv_id
      inv_hom_id := congrArg
        (fun m => (m.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk k))) c.inv_hom_id }⟩

/-- The point given by a lift over `k` is the restriction along `k` of its universal point. -/
private theorem pointOf_liftPoint {w : P ⟶ W}
    (c : Cell(schemeStack P, X; (ofPresheafHom (yoneda.map w)).vcomp x, z)) (F : SpaceRep x z)
    {Y : Scheme.{u}} (k : Y ⟶ P) :
    F.space.map k.op (F.pointOf (liftPoint x z c (𝟙 P))) = F.pointOf (liftPoint x z c k) := by
  rw [← F.pointOf_restrict k.op, F.pointOf_eq_iff]
  have hP : ((schemeStack P).toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 P))) = ULift.up (Discrete.mk k) :=
    congrArg (fun m : Y ⟶ P => ULift.up (Discrete.mk m)) (Category.comp_id k)
  have hW : ((schemeStack W).toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
      (((ofPresheafHom (yoneda.map w)).app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 P)))) =
      ((ofPresheafHom (yoneda.map w)).app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk k)) :=
    congrArg (fun m : Y ⟶ W => ULift.up (Discrete.mk m)) (by
      change k ≫ 𝟙 P ≫ w = k ≫ w
      rw [Category.id_comp])
  refine ⟨CategoricalPullback.mkIso (eqToIso hW) (eqToIso hP) ?_⟩
  let u := k.op.toLoc
  let q : (schemeStack P).toSchPseudofunctor.obj ⟨op P⟩ := ULift.up (Discrete.mk (𝟙 P))
  have hn : (c.hom.as.app ⟨op Y⟩).toNatTrans.app
        (((schemeStack P).toSchPseudofunctor.map u).toFunctor.obj q) ≫
          (z.naturality u).hom.toNatTrans.app q =
      (((ofPresheafHom (yoneda.map w)).vcomp x).naturality u).hom.toNatTrans.app q ≫
        (X.toSchPseudofunctor.map u).toFunctor.map ((c.hom.as.app ⟨op P⟩).toNatTrans.app q) :=
    NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans (c.hom.as.naturality u)) q
  have hv : (((ofPresheafHom (yoneda.map w)).vcomp x).naturality u).hom.toNatTrans.app q =
      (x.app ⟨op Y⟩).toFunctor.map
          (((ofPresheafHom (yoneda.map w)).naturality u).hom.toNatTrans.app q) ≫
        (x.naturality u).hom.toNatTrans.app
          (((ofPresheafHom (yoneda.map w)).app ⟨op P⟩).toFunctor.obj q) :=
    vcomp_naturality_hom_app (ofPresheafHom (yoneda.map w)) x u q
  have hc := (c.hom.as.app ⟨op Y⟩).toNatTrans.naturality (eqToHom hP)
  have hz : (z.naturality u).hom.toNatTrans.app q ≫ (z.naturality u).inv.toNatTrans.app q = 𝟙 _ :=
    (Cat.Hom.toNatIso (z.naturality u)).hom_inv_id_app q
  let N := (x.app ⟨op Y⟩).toFunctor.mapIso
    ((Cat.Hom.toNatIso ((ofPresheafHom (yoneda.map w)).naturality u)).app q)
  have hN : N.hom ≫ (x.app ⟨op Y⟩).toFunctor.map (eqToHom hW) =
      (((ofPresheafHom (yoneda.map w)).vcomp x).app ⟨op Y⟩).toFunctor.map (eqToHom hP) :=
    ((x.app ⟨op Y⟩).toFunctor.map_comp _ _).symm.trans
      (congrArg (x.app ⟨op Y⟩).toFunctor.map (Stack.hom_schemeFibre_eq _ _))
  exact chase N hN (hn.trans (congrArg (· ≫ _) hv)) hc hz

/-- Two lifts agree at `k` when they differ there by a morphism of points of the chart. -/
private theorem pointOf_liftPoint_eq_iff {w₁ w₂ : P ⟶ W}
    (c₁ : Cell(schemeStack P, X; (ofPresheafHom (yoneda.map w₁)).vcomp x, z))
    (c₂ : Cell(schemeStack P, X; (ofPresheafHom (yoneda.map w₂)).vcomp x, z)) (F : SpaceRep x z)
    {Y : Scheme.{u}} (k : Y ⟶ P) :
    F.pointOf (liftPoint x z c₁ k) = F.pointOf (liftPoint x z c₂ k) ↔
      ∃ d : ((ofPresheafHom (yoneda.map w₁)).app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk k)) ⟶
          ((ofPresheafHom (yoneda.map w₂)).app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk k)),
        (c₁.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk k)) =
          (x.app ⟨op Y⟩).toFunctor.map d ≫
            (c₂.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk k)) := by
  rw [F.pointOf_eq_iff]
  constructor
  · rintro ⟨e⟩
    refine ⟨e.hom.fst, ?_⟩
    have h := e.hom.w
    have h2 : (z.app ⟨op Y⟩).toFunctor.map e.hom.snd = 𝟙 _ :=
      (congrArg (z.app ⟨op Y⟩).toFunctor.map (Stack.hom_schemeFibre_eq e.hom.snd (𝟙 _))).trans
        (CategoryTheory.Functor.map_id _ _)
    exact ((h.trans (congrArg (_ ≫ ·) h2)).trans (Category.comp_id _)).symm
  · rintro ⟨d, hd⟩
    refine ⟨CategoricalPullback.mkIso (eqToIso (Stack.eq_of_hom_schemeFibre d)) (Iso.refl _) ?_⟩
    refine Eq.trans ?_ ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))
    refine Eq.trans ?_ hd.symm
    exact congrArg (fun d' => (x.app ⟨op Y⟩).toFunctor.map d' ≫ _) (Stack.hom_schemeFibre_eq _ d)

end Points

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- Let `x : W ⟶ X` be an étale chart, with `W` affine, of a separated Deligne-Mumford stack over
`S`, and let `G` be a split torus. Two lifts to `W` of a map `z` from `G ×_S U` to `X` which agree on
the unit section agree everywhere. -/
theorem chartLift_eq_of_unit {S : Scheme.{u}} {G : Grp (Over S)} (hG : IsSplitTorusOver G)
    {X : FppfSliceStack S} (hX : IsDeligneMumford (OnBase X).X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase X)) {W : Scheme.{u}} (hW : IsAffine W)
    (x : StackInGroupoids.Hom (schemeStack W) (OnBase X).X)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) (U : Over S)
    (z : StackInGroupoids.Hom (schemeStack (pullback G.X.hom U.hom)) (OnBase X).X)
    {w₁ w₂ : pullback G.X.hom U.hom ⟶ W}
    (c₁ : Cell(schemeStack (pullback G.X.hom U.hom), (OnBase X).X;
      (ofPresheafHom (yoneda.map w₁)).vcomp x, z))
    (c₂ : Cell(schemeStack (pullback G.X.hom U.hom), (OnBase X).X;
      (ofPresheafHom (yoneda.map w₂)).vcomp x, z))
    (e : U.left ⟶ pullback G.X.hom U.hom)
    (he₁ : e ≫ pullback.fst _ _ = U.hom ≫ (MonObj.one (X := G.X)).left)
    (he₂ : e ≫ pullback.snd _ _ = 𝟙 U.left)
    (hunit : ∃ d : ((ofPresheafHom (yoneda.map w₁)).app ⟨op U.left⟩).toFunctor.obj
          (ULift.up (Discrete.mk e)) ⟶
        ((ofPresheafHom (yoneda.map w₂)).app ⟨op U.left⟩).toFunctor.obj (ULift.up (Discrete.mk e)),
      (c₁.hom.as.app ⟨op U.left⟩).toNatTrans.app (ULift.up (Discrete.mk e)) =
        (x.app ⟨op U.left⟩).toFunctor.map d ≫
          (c₂.hom.as.app ⟨op U.left⟩).toNatTrans.app (ULift.up (Discrete.mk e)))
    {Y : Scheme.{u}} (k : Y ⟶ pullback G.X.hom U.hom) :
    ∃ d : ((ofPresheafHom (yoneda.map w₁)).app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk k)) ⟶
        ((ofPresheafHom (yoneda.map w₂)).app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk k)),
      (c₁.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk k)) =
        (x.app ⟨op Y⟩).toFunctor.map d ≫
          (c₂.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk k)) := by
  obtain ⟨F, hF⟩ := hx.2.2 _ z
  let s := F.pointOf (liftPoint x z c₁ (𝟙 _))
  let t := F.pointOf (liftPoint x z c₂ (𝟙 _))
  have hs : F.toBase.app (op _) s = 𝟙 _ := F.toBase_pointOf _
  have ht : F.toBase.app (op _) t = 𝟙 _ := F.toBase_pointOf _
  obtain ⟨E, i, hc, hE⟩ := torusFixedStage_chartClosed X hX
    (isSeparatedHom_isomToBase_of_isSeparatedStack _ hsep) hW x z F s t hs ht
  have hi := etaleSpace_equalizer_open F.toBase hF s t hs ht i hE
  have hst : s = t := by
    refine splitTorusOver_equalizer hG U F.space s t i hE ?_
    intro η
    have he : η = e := pullback.hom_ext ((pullback.lift_fst _ _ _).trans he₁.symm)
      ((pullback.lift_snd _ _ _).trans he₂.symm)
    rw [he]
    exact (pointOf_liftPoint x z c₁ F _).trans
      (((pointOf_liftPoint_eq_iff x z c₁ c₂ F _).mpr hunit).trans (pointOf_liftPoint x z c₂ F _).symm)
  rw [← pointOf_liftPoint_eq_iff x z c₁ c₂ F k, ← pointOf_liftPoint x z c₁ F k,
    ← pointOf_liftPoint x z c₂ F k]
  exact congrArg _ hst

end HodgeAtoms
