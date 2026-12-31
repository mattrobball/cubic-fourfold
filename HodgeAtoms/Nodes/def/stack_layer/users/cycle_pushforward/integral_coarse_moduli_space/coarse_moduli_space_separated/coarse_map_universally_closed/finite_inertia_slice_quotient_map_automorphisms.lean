module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.SpaceRepGroupoidMatch
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points

/-!
# Automorphisms at the distinguished point of the quotient presentation

Step of `finite_inertia_slice_quotient_map` (Stacks Project, Morphisms of Stacks,
Remark 101.19.5, Tag 0DTW): the morphism descended from `a'` along the quotient atlas
`a0` induces an isomorphism of automorphism group algebraic spaces at the field point
`oy` of `W0`, when the whole stabilizer fibre product of the relation `R'` over that
point lies in the open subgroupoid `P`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

private theorem sliceRepObjOf_fst {Y : StackInGroupoids.{u}} {U V : Scheme.{u}}
    {a : StackInGroupoids.Hom (schemeStack U) Y} (rep : SpaceRep a a)
    (ε : yoneda.obj V ≅ rep.space) {s : V ⟶ U}
    (hs : ε.hom ≫ rep.toSource = yoneda.map s) {T : Scheme.{u}} (g : T ⟶ V) :
    (rep.objOf (ε.hom.app (op T) g)).fst = ⟨⟨g ≫ s⟩⟩ := by
  have h1 : rep.toSource.app (op T) (ε.hom.app (op T) g) = g ≫ s := by
    have := congrFun (congrArg (fun φ => φ.app (op T)) hs) g
    simpa using this
  rw [SpaceRep.toSource_app] at h1
  apply (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
  exact h1

private theorem sliceRepObjOf_snd {Y : StackInGroupoids.{u}} {U V : Scheme.{u}}
    {a : StackInGroupoids.Hom (schemeStack U) Y} (rep : SpaceRep a a)
    (ε : yoneda.obj V ≅ rep.space) {t : V ⟶ U}
    (ht : ε.hom ≫ rep.toBase = yoneda.map t) {T : Scheme.{u}} (g : T ⟶ V) :
    (rep.objOf (ε.hom.app (op T) g)).snd = ⟨⟨g ≫ t⟩⟩ := by
  have h1 : rep.toBase.app (op T) (ε.hom.app (op T) g) = g ≫ t := by
    have := congrFun (congrArg (fun φ => φ.app (op T)) ht) g
    simpa using this
  have h2 : rep.toBase.app (op T) (ε.hom.app (op T) g) =
      Pseudofunctor.ofPresheaf.objEquiv (op T) ((rep.objOf (ε.hom.app (op T) g)).snd) := rfl
  rw [h2] at h1
  apply (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
  exact h1

-- eps app injective
private theorem sliceEpsAppInjective (P : Scheme.{u}) (S : SchemePresheaf.{u}) (ε : yoneda.obj P ≅ S)
    {T : Scheme.{u}} {p q : T ⟶ P}
    (h : ε.hom.app (op T) p = ε.hom.app (op T) q) : p = q := by
  have h2 := congrArg (ε.inv.app (op T)) h
  have key : ∀ x : (yoneda.obj P).obj (op T), ε.inv.app (op T) (ε.hom.app (op T) x) = x :=
    fun x => CategoryTheory.Iso.hom_inv_id_app_apply ε (op T) x
  rw [key p, key q] at h2
  exact h2

private theorem sliceRepClassify {Y : StackInGroupoids.{u}} {U V : Scheme.{u}}
    {a : StackInGroupoids.Hom (schemeStack U) Y} (rep : SpaceRep a a)
    (ε : yoneda.obj V ≅ rep.space) {s t : V ⟶ U}
    (hs : ε.hom ≫ rep.toSource = yoneda.map s)
    (ht : ε.hom ≫ rep.toBase = yoneda.map t)
    {T : Scheme.{u}} (m : T ⟶ U)
    (α : (a.app ⟨op T⟩).toFunctor.obj ⟨⟨m⟩⟩ ⟶ (a.app ⟨op T⟩).toFunctor.obj ⟨⟨m⟩⟩) :
    ∃! p : T ⟶ V, p ≫ s = m ∧ p ≫ t = m ∧
      ∀ (hsrc : (rep.objOf (ε.hom.app (op T) p)).fst = ⟨⟨m⟩⟩)
        (htgt : (rep.objOf (ε.hom.app (op T) p)).snd = ⟨⟨m⟩⟩),
        ((eqToIso (congrArg (a.app ⟨op T⟩).toFunctor.obj hsrc)).symm ≪≫
          (rep.objOf (ε.hom.app (op T) p)).iso ≪≫
          eqToIso (congrArg (a.app ⟨op T⟩).toFunctor.obj htgt)).hom = α := by
  set cα : CategoricalPullback (a.app ⟨op T⟩).toFunctor (a.app ⟨op T⟩).toFunctor :=
    ⟨⟨⟨m⟩⟩, ⟨⟨m⟩⟩, asIso α⟩ with hcα
  set p : T ⟶ V := ε.inv.app (op T) (rep.pointOf cα) with hp
  have hεp : ε.hom.app (op T) p = rep.pointOf cα :=
    CategoryTheory.Iso.inv_hom_id_app_apply ε (op T) _
  obtain ⟨Φ⟩ : Nonempty (rep.objOf (ε.hom.app (op T) p) ≅ cα) := by
    apply (rep.pointOf_eq_iff).mp
    rw [rep.pointOf_objOf, hεp]
  have hfsteq : (rep.objOf (ε.hom.app (op T) p)).fst = ⟨⟨m⟩⟩ := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
    exact Pseudofunctor.ofPresheaf.eq_of_hom Φ.hom.fst
  have hsdeq : (rep.objOf (ε.hom.app (op T) p)).snd = ⟨⟨m⟩⟩ := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
    exact Pseudofunctor.ofPresheaf.eq_of_hom Φ.hom.snd
  have hps : p ≫ s = m := by
    have hobj : (⟨⟨p ≫ s⟩⟩ : (schemeStack U).toSchPseudofunctor.obj (.mk (op T))) = ⟨⟨m⟩⟩ :=
      (sliceRepObjOf_fst rep ε hs p).symm.trans hfsteq
    exact congrArg (Pseudofunctor.ofPresheaf.objEquiv (op T)) hobj
  have hpt : p ≫ t = m := by
    have hobj : (⟨⟨p ≫ t⟩⟩ : (schemeStack U).toSchPseudofunctor.obj (.mk (op T))) = ⟨⟨m⟩⟩ :=
      (sliceRepObjOf_snd rep ε ht p).symm.trans hsdeq
    exact congrArg (Pseudofunctor.ofPresheaf.objEquiv (op T)) hobj
  have htrans : ∀ (hsrc : (rep.objOf (ε.hom.app (op T) p)).fst = ⟨⟨m⟩⟩)
      (htgt : (rep.objOf (ε.hom.app (op T) p)).snd = ⟨⟨m⟩⟩),
      ((eqToIso (congrArg (a.app ⟨op T⟩).toFunctor.obj hsrc)).symm ≪≫
        (rep.objOf (ε.hom.app (op T) p)).iso ≪≫
        eqToIso (congrArg (a.app ⟨op T⟩).toFunctor.obj htgt)).hom = α := by
    intro hsrc htgt
    have hw := Φ.hom.w
    have hf : Φ.hom.fst = eqToHom hfsteq :=
      ((Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj U) _).subsingleton _ _).elim _ _
    have hg : Φ.hom.snd = eqToHom hsdeq :=
      ((Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj U) _).subsingleton _ _).elim _ _
    rw [hf, hg] at hw
    simp only [eqToHom_map] at hw
    show ((eqToIso (congrArg (a.app ⟨op T⟩).toFunctor.obj hfsteq)).symm ≪≫
        (rep.objOf (ε.hom.app (op T) p)).iso ≪≫
        eqToIso (congrArg (a.app ⟨op T⟩).toFunctor.obj hsdeq)).hom = α
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
    refine (cancel_epi (eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj hfsteq))).mp ?_
    simp only [← Category.assoc, eqToHom_trans]
    rw [show (congrArg (a.app ⟨op T⟩).toFunctor.obj hfsteq).trans
        (congrArg (a.app ⟨op T⟩).toFunctor.obj hfsteq).symm = rfl from proof_irrel _ _]
    simp only [eqToHom_refl, Category.id_comp]
    exact hw.symm
  refine ⟨p, ⟨hps, hpt, htrans⟩, ?_⟩
  intro q hq
  obtain ⟨hqs, hqt, hqtrans⟩ := hq
  have hsrcq : (rep.objOf (ε.hom.app (op T) q)).fst = ⟨⟨m⟩⟩ :=
    (sliceRepObjOf_fst rep ε hs q).trans
      (congrArg (fun r : T ⟶ U => (⟨⟨r⟩⟩ :
        (schemeStack U).toSchPseudofunctor.obj (.mk (op T)))) hqs)
  have htgtq : (rep.objOf (ε.hom.app (op T) q)).snd = ⟨⟨m⟩⟩ :=
    (sliceRepObjOf_snd rep ε ht q).trans
      (congrArg (fun r : T ⟶ U => (⟨⟨r⟩⟩ :
        (schemeStack U).toSchPseudofunctor.obj (.mk (op T)))) hqt)
  have htq : eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj hsrcq).symm ≫
        (rep.objOf (ε.hom.app (op T) q)).iso.hom ≫
        eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj htgtq) = α := by
    have := hqtrans hsrcq htgtq
    simpa only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv] using this
  have htp : eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj hfsteq).symm ≫
        (rep.objOf (ε.hom.app (op T) p)).iso.hom ≫
        eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj hsdeq) = α := by
    have := htrans hfsteq hsdeq
    simpa only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv] using this
  have hΦ : rep.objOf (ε.hom.app (op T) q) ≅ rep.objOf (ε.hom.app (op T) p) :=
    CategoricalPullback.mkIso (eqToIso (hsrcq.trans hfsteq.symm))
      (eqToIso (htgtq.trans hsdeq.symm)) (by
      rw [eqToIso.hom, eqToIso.hom, eqToHom_map, eqToHom_map]
      rw [show congrArg (a.app ⟨op T⟩).toFunctor.obj (hsrcq.trans hfsteq.symm) =
          (congrArg (a.app ⟨op T⟩).toFunctor.obj hsrcq).trans
            (congrArg (a.app ⟨op T⟩).toFunctor.obj hfsteq).symm from proof_irrel _ _,
        show congrArg (a.app ⟨op T⟩).toFunctor.obj (htgtq.trans hsdeq.symm) =
          (congrArg (a.app ⟨op T⟩).toFunctor.obj htgtq).trans
            (congrArg (a.app ⟨op T⟩).toFunctor.obj hsdeq).symm from proof_irrel _ _,
        ← eqToHom_trans (congrArg (a.app ⟨op T⟩).toFunctor.obj hsrcq)
          (congrArg (a.app ⟨op T⟩).toFunctor.obj hfsteq).symm,
        ← eqToHom_trans (congrArg (a.app ⟨op T⟩).toFunctor.obj htgtq)
          (congrArg (a.app ⟨op T⟩).toFunctor.obj hsdeq).symm]
      have haux : eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj hsrcq) ≫ α =
          (rep.objOf (ε.hom.app (op T) q)).iso.hom ≫
            eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj htgtq) := by
        have hh := congrArg
          (fun φ => eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj hsrcq) ≫ φ) htq
        simp only [← Category.assoc, eqToHom_trans] at hh
        rw [show (congrArg (a.app ⟨op T⟩).toFunctor.obj hsrcq).trans
            (congrArg (a.app ⟨op T⟩).toFunctor.obj hsrcq).symm = rfl from
          proof_irrel _ _] at hh
        simpa only [eqToHom_refl, Category.id_comp] using hh.symm
      refine (cancel_mono (eqToHom (congrArg (a.app ⟨op T⟩).toFunctor.obj hsdeq))).mp ?_
      simp only [Category.assoc]
      rw [htp, haux,
        eqToHom_trans (congrArg (a.app ⟨op T⟩).toFunctor.obj hsdeq).symm
          (congrArg (a.app ⟨op T⟩).toFunctor.obj hsdeq),
        show (congrArg (a.app ⟨op T⟩).toFunctor.obj hsdeq).symm.trans
          (congrArg (a.app ⟨op T⟩).toFunctor.obj hsdeq) = rfl from proof_irrel _ _]
      simp)
  have hpt2 : rep.pointOf (rep.objOf (ε.hom.app (op T) q)) =
      rep.pointOf (rep.objOf (ε.hom.app (op T) p)) :=
    (rep.pointOf_eq_iff).mpr ⟨hΦ⟩
  rw [rep.pointOf_objOf, rep.pointOf_objOf] at hpt2
  exact sliceEpsAppInjective V rep.space ε hpt2

private theorem sliceTransportCompat {X W0 : StackInGroupoids.{u}} {U' P : Scheme.{u}}
    {GP : AffineSchemeGroupoid U' P}
    {a0 : StackInGroupoids.Hom (schemeStack U') W0}
    {R0rep : SpaceRep a0 a0} {ε : yoneda.obj P ≅ R0rep.space}
    {a' : StackInGroupoids.Hom (schemeStack U') X}
    {R'rep : SpaceRep a' a'} {R' : Scheme.{u}} {ε' : yoneda.obj R' ≅ R'rep.space}
    {ι : P ⟶ R'} {f0 : StackInGroupoids.Hom W0 X}
    {η : Pseudofunctor.StrongTrans.Modification (a0.vcomp f0) a'}
    (hηiso : ∀ (T : Scheme.{u})
      (a : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((η.app (.mk (op T))).toNatTrans.app a))
    (hcompat : ∀ {T : Scheme.{u}} (g : T ⟶ P)
      (hsrc : (R0rep.objOf (ε.hom.app (op T) g)).fst =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).fst)
      (htgt : (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).snd),
      (f0.app ⟨op T⟩).toFunctor.map (R0rep.objOf (ε.hom.app (op T) g)).iso.hom ≫
          (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).fst ≫
          (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj hsrc) ≪≫
            (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).iso ≪≫
            (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj htgt)).symm).hom)
    {T : Scheme.{u}} (g : T ⟶ P) {m : T ⟶ U'}
    (hsrc0 : (R0rep.objOf (ε.hom.app (op T) g)).fst = ⟨⟨m⟩⟩)
    (htgt0 : (R0rep.objOf (ε.hom.app (op T) g)).snd = ⟨⟨m⟩⟩)
    (hsrc' : (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).fst = ⟨⟨m⟩⟩)
    (htgt' : (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).snd = ⟨⟨m⟩⟩) :
    (f0.app ⟨op T⟩).toFunctor.map
        ((eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj hsrc0)).symm ≪≫
          (R0rep.objOf (ε.hom.app (op T) g)).iso ≪≫
          eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj htgt0)).hom ≫
        (η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩ =
      (η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩ ≫
        ((eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj hsrc')).symm ≪≫
          (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).iso ≪≫
          eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj htgt')).hom := by
  have aux : ∀ {a b c d mObj : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))}
      (i : (a0.app ⟨op T⟩).toFunctor.obj a ≅ (a0.app ⟨op T⟩).toFunctor.obj b)
      (j : (a'.app ⟨op T⟩).toFunctor.obj c ≅ (a'.app ⟨op T⟩).toFunctor.obj d)
      (ha : a = mObj) (hb : b = mObj) (hc : c = mObj) (hd : d = mObj),
      (f0.app ⟨op T⟩).toFunctor.map i.hom ≫
          (η.app (.mk (op T))).toNatTrans.app b =
        (η.app (.mk (op T))).toNatTrans.app a ≫
          (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (ha.trans hc.symm)) ≪≫ j ≪≫
            (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (hb.trans hd.symm))).symm).hom →
      (f0.app ⟨op T⟩).toFunctor.map
          ((eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj ha)).symm ≪≫ i ≪≫
            eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj hb)).hom ≫
          (η.app (.mk (op T))).toNatTrans.app mObj =
        (η.app (.mk (op T))).toNatTrans.app mObj ≫
          ((eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj hc)).symm ≪≫ j ≪≫
            eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj hd)).hom := by
    intro a b c d mObj i j ha hb hc hd h
    subst ha
    subst hb
    subst hc
    subst hd
    simpa using h
  exact aux _ _ hsrc0 htgt0 hsrc' htgt'
    (hcompat g (hsrc0.trans hsrc'.symm) (htgt0.trans htgt'.symm))

/-- Isomorphism on automorphisms at the field point: given the quotient presentation
of `W0` by `P ⇒ U'` (atlas `a0`, self 2-fibre product represented by `P` as a groupoid,
matching unit, inverse and composition), a morphism `a' : h_U' ⟶ X` whose relation is
represented by a scheme `R'` with its canonical groupoid structure, an open immersion
`ι : P ⟶ R'` that is a homomorphism of groupoids transporting source and target, a field
point `uy' : Sy ⟶ U'` whose whole stabilizer fibre product in `R'` lies in the image of
`ι` (every arrow over every base change `T ⟶ Sy` factors through `ι`), the object `oy`
of `W0` induced by `uy'` under `a0`, and a morphism `f0 : W0 ⟶ X` whose composite with
`a0` is identified with `a'` by an invertible modification `η` intertwining `f0` with
`ι` on arrows of `P` (for every `p : T ⟶ P`, `f0` of the `a0`-isomorphism classified
by `p`, followed by `η` at its target, equals `η` at its source followed by the
`a'`-isomorphism classified by `p ≫ ι`, transported along the identifications of
source and target scheme-stack objects), the induced map on
automorphisms at `oy` is bijective, and so is the induced map on automorphisms of the
pullback of `oy` along every `v : T ⟶ Sy`. -/
@[blueprint "finite_inertia_slice_quotient_map_automorphisms"]
theorem finiteInertia_sliceQuotientMapAutomorphisms (X : StackInGroupoids.{u})
    (U' P : Scheme.{u}) (GP : AffineSchemeGroupoid U' P)
    (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space)
    (hεs : ε.hom ≫ R0rep.toSource = yoneda.map GP.source)
    (hεt : ε.hom ≫ R0rep.toBase = yoneda.map GP.target)
    (hmatch0 : SpaceRepGroupoidMatch R0rep ε GP)
    (a' : StackInGroupoids.Hom (schemeStack U') X)
    (Sy : Scheme.{u}) (hSy : IsSpecOfField Sy) (uy' : Sy ⟶ U')
    (R'rep : SpaceRep a' a') (R' : Scheme.{u}) (ε' : yoneda.obj R' ≅ R'rep.space)
    (s' t' : R' ⟶ U')
    (hε's : ε'.hom ≫ R'rep.toSource = yoneda.map s')
    (hε't : ε'.hom ≫ R'rep.toBase = yoneda.map t')
    (GR' : AffineSchemeGroupoid U' R') (hGR's : GR'.source = s') (hGR't : GR'.target = t')
    (hmatch' : SpaceRepGroupoidMatch R'rep ε' GR')
    (ι : P ⟶ R') (hι : IsOpenImmersion ι)
    (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target)
    (hunit : GP.unit ≫ ι = GR'.unit)
    (hinv : GP.inverse ≫ ι = ι ≫ GR'.inverse)
    (hcomp : ∀ {T : Scheme.{u}} (p q : T ⟶ P) (h : p ≫ GP.target = q ≫ GP.source),
      pullback.lift (p ≫ ι) (q ≫ ι)
          (by simpa only [Category.assoc, hGR't, hGR's, hGPt, hGPs] using h) ≫
          GR'.composition =
        pullback.lift p q h ≫ GP.composition ≫ ι)
    (hstab : ∀ {T : Scheme.{u}} (v : T ⟶ Sy) (r : T ⟶ R'),
      r ≫ s' = v ≫ uy' → r ≫ t' = v ≫ uy' → ∃ p : T ⟶ P, p ≫ ι = r)
    (oy : W0.toSchPseudofunctor.obj ⟨op Sy⟩)
    (hoy : oy = (a0.app ⟨op Sy⟩).toFunctor.obj ⟨⟨uy'⟩⟩)
    (f0 : StackInGroupoids.Hom W0 X)
    (η : Pseudofunctor.StrongTrans.Modification (a0.vcomp f0) a')
    (hηiso : ∀ (T : Scheme.{u})
      (a : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((η.app (.mk (op T))).toNatTrans.app a))
    (hcompat : ∀ {T : Scheme.{u}} (g : T ⟶ P)
      (hsrc : (R0rep.objOf (ε.hom.app (op T) g)).fst =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).fst)
      (htgt : (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).snd),
      (f0.app ⟨op T⟩).toFunctor.map (R0rep.objOf (ε.hom.app (op T) g)).iso.hom ≫
          (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).fst ≫
          (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj hsrc) ≪≫
            (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).iso ≪≫
            (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj htgt)).symm).hom) :
    Function.Bijective
        (fun (α : oy ⟶ oy) => (f0.app ⟨op Sy⟩).toFunctor.map α) ∧
      (∀ {T : Scheme.{u}} (v : T ⟶ Sy), Function.Bijective
        (fun (α : ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj oy) ⟶
            ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj oy)) =>
          (f0.app ⟨op T⟩).toFunctor.map α)) := by
  haveI := hι
  have key : ∀ {T : Scheme.{u}} (z : W0.toSchPseudofunctor.obj ⟨op T⟩) (m : T ⟶ U')
      (e : z ≅ (a0.app ⟨op T⟩).toFunctor.obj ⟨⟨m⟩⟩)
      (hstabm : ∀ r : T ⟶ R', r ≫ s' = m → r ≫ t' = m → ∃ p : T ⟶ P, p ≫ ι = r),
      Function.Bijective (fun α : z ⟶ z => (f0.app ⟨op T⟩).toFunctor.map α) := by
    intro T z m e hstabm
    haveI : IsIso ((η.app (.mk (op T))).toNatTrans.app
        (⟨⟨m⟩⟩ : (schemeStack U').toSchPseudofunctor.obj (.mk (op T)))) := hηiso T _
    have hf0 : ∀ (p : T ⟶ P), p ≫ GP.source = m →
        (R0rep.objOf (ε.hom.app (op T) p)).fst = ⟨⟨m⟩⟩ := fun p hp =>
      (sliceRepObjOf_fst R0rep ε hεs p).trans
        (congrArg (fun q : T ⟶ U' => (⟨⟨q⟩⟩ :
          (schemeStack U').toSchPseudofunctor.obj (.mk (op T)))) hp)
    have ht0 : ∀ (p : T ⟶ P), p ≫ GP.target = m →
        (R0rep.objOf (ε.hom.app (op T) p)).snd = ⟨⟨m⟩⟩ := fun p hp =>
      (sliceRepObjOf_snd R0rep ε hεt p).trans
        (congrArg (fun q : T ⟶ U' => (⟨⟨q⟩⟩ :
          (schemeStack U').toSchPseudofunctor.obj (.mk (op T)))) hp)
    have hf' : ∀ (p : T ⟶ P), p ≫ GP.source = m →
        (R'rep.objOf (ε'.hom.app (op T) (p ≫ ι))).fst = ⟨⟨m⟩⟩ := fun p hp => by
      have hpm : (p ≫ ι) ≫ s' = m := by
        rw [Category.assoc, hGPs]; exact hp
      exact (sliceRepObjOf_fst R'rep ε' hε's (p ≫ ι)).trans
        (congrArg (fun q : T ⟶ U' => (⟨⟨q⟩⟩ :
          (schemeStack U').toSchPseudofunctor.obj (.mk (op T)))) hpm)
    have ht' : ∀ (p : T ⟶ P), p ≫ GP.target = m →
        (R'rep.objOf (ε'.hom.app (op T) (p ≫ ι))).snd = ⟨⟨m⟩⟩ := fun p hp => by
      have hpm : (p ≫ ι) ≫ t' = m := by
        rw [Category.assoc, hGPt]; exact hp
      exact (sliceRepObjOf_snd R'rep ε' hε't (p ≫ ι)).trans
        (congrArg (fun q : T ⟶ U' => (⟨⟨q⟩⟩ :
          (schemeStack U').toSchPseudofunctor.obj (.mk (op T)))) hpm)
    have htrans : ∀ (p : T ⟶ P) (hp : p ≫ GP.source = m ∧ p ≫ GP.target = m)
        (α : (a0.app ⟨op T⟩).toFunctor.obj ⟨⟨m⟩⟩ ⟶
          (a0.app ⟨op T⟩).toFunctor.obj ⟨⟨m⟩⟩),
        ((eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj (hf0 p hp.1))).symm ≪≫
            (R0rep.objOf (ε.hom.app (op T) p)).iso ≪≫
            eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj (ht0 p hp.2))).hom = α →
        (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
            (f0.app ⟨op T⟩).toFunctor.map α ≫
            ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩) =
          ((eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (hf' p hp.1))).symm ≪≫
            (R'rep.objOf (ε'.hom.app (op T) (p ≫ ι))).iso ≪≫
            eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (ht' p hp.2))).hom := by
      intro p hp α hα
      have h5 := sliceTransportCompat (GP := GP) hηiso hcompat p (hf0 p hp.1) (ht0 p hp.2)
        (hf' p hp.1) (ht' p hp.2)
      rw [hα] at h5
      calc (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
              (f0.app ⟨op T⟩).toFunctor.map α ≫
              ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)
          = (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
              ((f0.app ⟨op T⟩).toFunctor.map α ≫
                ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)) := rfl
        _ = (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
              (((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩) ≫
                ((eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (hf' p hp.1))).symm ≪≫
                  (R'rep.objOf (ε'.hom.app (op T) (p ≫ ι))).iso ≪≫
                  eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (ht' p hp.2))).hom) :=
            congrArg (fun ψ => (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫ ψ) h5
        _ = ((eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (hf' p hp.1))).symm ≪≫
              (R'rep.objOf (ε'.hom.app (op T) (p ≫ ι))).iso ≪≫
              eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (ht' p hp.2))).hom := by
            show (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
                ((asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).hom ≫ _) = _
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    constructor
    · intro α₁ α₂ hα
      obtain ⟨p₁, hp₁, -⟩ := sliceRepClassify R0rep ε hεs hεt m (e.inv ≫ α₁ ≫ e.hom)
      obtain ⟨p₂, hp₂, -⟩ := sliceRepClassify R0rep ε hεs hεt m (e.inv ≫ α₂ ≫ e.hom)
      have hβ₁ := htrans p₁ ⟨hp₁.1, hp₁.2.1⟩ (e.inv ≫ α₁ ≫ e.hom)
        (hp₁.2.2 (hf0 p₁ hp₁.1) (ht0 p₁ hp₁.2.1))
      have hβ₂ := htrans p₂ ⟨hp₂.1, hp₂.2.1⟩ (e.inv ≫ α₂ ≫ e.hom)
        (hp₂.2.2 (hf0 p₂ hp₂.1) (ht0 p₂ hp₂.2.1))
      have hβeq : ((eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (hf' p₁ hp₁.1))).symm ≪≫
            (R'rep.objOf (ε'.hom.app (op T) (p₁ ≫ ι))).iso ≪≫
            eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (ht' p₁ hp₁.2.1))).hom =
          ((eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (hf' p₂ hp₂.1))).symm ≪≫
            (R'rep.objOf (ε'.hom.app (op T) (p₂ ≫ ι))).iso ≪≫
            eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (ht' p₂ hp₂.2.1))).hom := by
        rw [← hβ₁, ← hβ₂]
        have hα' : (f0.app ⟨op T⟩).toFunctor.map (e.inv ≫ α₁ ≫ e.hom) =
            (f0.app ⟨op T⟩).toFunctor.map (e.inv ≫ α₂ ≫ e.hom) := by
          simp only [Functor.map_comp]
          exact congrArg (fun ψ => (f0.app ⟨op T⟩).toFunctor.map e.inv ≫ ψ ≫
            (f0.app ⟨op T⟩).toFunctor.map e.hom) hα
        exact congrArg (fun ψ => (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
          ψ ≫ ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)) hα'
      obtain ⟨r, hr, huniq⟩ := sliceRepClassify R'rep ε' hε's hε't m
        ((eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (hf' p₁ hp₁.1))).symm ≪≫
          (R'rep.objOf (ε'.hom.app (op T) (p₁ ≫ ι))).iso ≪≫
          eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (ht' p₁ hp₁.2.1))).hom
      have h1 : p₁ ≫ ι = r := huniq (p₁ ≫ ι) ⟨by rw [Category.assoc, hGPs]; exact hp₁.1,
        by rw [Category.assoc, hGPt]; exact hp₁.2.1, fun _ _ => rfl⟩
      have h2 : p₂ ≫ ι = r := huniq (p₂ ≫ ι) ⟨by rw [Category.assoc, hGPs]; exact hp₂.1,
        by rw [Category.assoc, hGPt]; exact hp₂.2.1, fun _ _ => hβeq.symm⟩
      have hp : p₁ = p₂ := (cancel_mono ι).mp (h1.trans h2.symm)
      have hα' : e.inv ≫ α₁ ≫ e.hom = e.inv ≫ α₂ ≫ e.hom := by
        rw [← hp₁.2.2 (hf0 p₁ hp₁.1) (ht0 p₁ hp₁.2.1),
          ← hp₂.2.2 (hf0 p₂ hp₂.1) (ht0 p₂ hp₂.2.1)]
        subst hp
        rfl
      calc α₁ = e.hom ≫ (e.inv ≫ α₁ ≫ e.hom) ≫ e.inv := by simp [Category.assoc]
        _ = e.hom ≫ (e.inv ≫ α₂ ≫ e.hom) ≫ e.inv := by rw [hα']
        _ = α₂ := by simp [Category.assoc]
    · intro β
      obtain ⟨r, hr, -⟩ := sliceRepClassify R'rep ε' hε's hε't m
        ((asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
          (f0.app ⟨op T⟩).toFunctor.map e.inv ≫ β ≫
          (f0.app ⟨op T⟩).toFunctor.map e.hom ≫
          ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩))
      obtain ⟨p, hpι⟩ := hstabm r hr.1 hr.2.1
      subst hpι
      have hps : p ≫ GP.source = m := by
        calc p ≫ GP.source = (p ≫ ι) ≫ s' := by rw [Category.assoc, hGPs]
          _ = m := hr.1
      have hpt : p ≫ GP.target = m := by
        calc p ≫ GP.target = (p ≫ ι) ≫ t' := by rw [Category.assoc, hGPt]
          _ = m := hr.2.1
      refine ⟨e.hom ≫ ((eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj (hf0 p hps))).symm ≪≫
          (R0rep.objOf (ε.hom.app (op T) p)).iso ≪≫
          eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj (ht0 p hpt))).hom ≫ e.inv, ?_⟩
      have hβ' : ((eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (hf' p hps))).symm ≪≫
            (R'rep.objOf (ε'.hom.app (op T) (p ≫ ι))).iso ≪≫
            eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (ht' p hpt))).hom =
          (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
            (f0.app ⟨op T⟩).toFunctor.map e.inv ≫ β ≫
            (f0.app ⟨op T⟩).toFunctor.map e.hom ≫
            ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩) :=
        hr.2.2 ((sliceRepObjOf_fst R'rep ε' hε's (p ≫ ι)).trans
          (congrArg (fun q : T ⟶ U' => (⟨⟨q⟩⟩ :
            (schemeStack U').toSchPseudofunctor.obj (.mk (op T)))) hr.1))
          ((sliceRepObjOf_snd R'rep ε' hε't (p ≫ ι)).trans
          (congrArg (fun q : T ⟶ U' => (⟨⟨q⟩⟩ :
            (schemeStack U').toSchPseudofunctor.obj (.mk (op T)))) hr.2.1))
      have hmain : (f0.app ⟨op T⟩).toFunctor.map
            ((eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj (hf0 p hps))).symm ≪≫
              (R0rep.objOf (ε.hom.app (op T) p)).iso ≪≫
              eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj (ht0 p hpt))).hom =
          (f0.app ⟨op T⟩).toFunctor.map e.inv ≫ β ≫ (f0.app ⟨op T⟩).toFunctor.map e.hom := by
        refine (cancel_epi
          (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv).mp ?_
        refine (cancel_mono ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).mp ?_
        calc ((asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
                (f0.app ⟨op T⟩).toFunctor.map
                  ((eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj (hf0 p hps))).symm ≪≫
                    (R0rep.objOf (ε.hom.app (op T) p)).iso ≪≫
                    eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj (ht0 p hpt))).hom) ≫
              ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)
            = (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
                (f0.app ⟨op T⟩).toFunctor.map
                  ((eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj (hf0 p hps))).symm ≪≫
                    (R0rep.objOf (ε.hom.app (op T) p)).iso ≪≫
                    eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj (ht0 p hpt))).hom ≫
                ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩) := Category.assoc _ _ _
          _ = (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
                (f0.app ⟨op T⟩).toFunctor.map e.inv ≫ β ≫
                (f0.app ⟨op T⟩).toFunctor.map e.hom ≫
                ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩) := by
              rw [htrans p ⟨hps, hpt⟩ _ rfl, hβ']
          _ = ((asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
                ((f0.app ⟨op T⟩).toFunctor.map e.inv ≫ β ≫
                  (f0.app ⟨op T⟩).toFunctor.map e.hom)) ≫
                ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩) := by
              exact calc
                (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
                    (f0.app ⟨op T⟩).toFunctor.map e.inv ≫ β ≫
                    (f0.app ⟨op T⟩).toFunctor.map e.hom ≫
                    ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)
                  = (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
                      (f0.app ⟨op T⟩).toFunctor.map e.inv ≫
                      ((β ≫ (f0.app ⟨op T⟩).toFunctor.map e.hom) ≫
                        ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)) :=
                    congrArg (fun ψ : (f0.app ⟨op T⟩).toFunctor.obj z ⟶
                        (a'.app ⟨op T⟩).toFunctor.obj ⟨⟨m⟩⟩ =>
                      (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
                        (f0.app ⟨op T⟩).toFunctor.map e.inv ≫ ψ)
                      (Category.assoc β ((f0.app ⟨op T⟩).toFunctor.map e.hom)
                        ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).symm
                _ = (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
                      (((f0.app ⟨op T⟩).toFunctor.map e.inv ≫
                        (β ≫ (f0.app ⟨op T⟩).toFunctor.map e.hom)) ≫
                        ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)) :=
                    congrArg (fun ψ : (f0.app ⟨op T⟩).toFunctor.obj
                        ((a0.app ⟨op T⟩).toFunctor.obj ⟨⟨m⟩⟩) ⟶
                        (a'.app ⟨op T⟩).toFunctor.obj ⟨⟨m⟩⟩ =>
                      (asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫ ψ)
                      (Category.assoc ((f0.app ⟨op T⟩).toFunctor.map e.inv)
                        (β ≫ (f0.app ⟨op T⟩).toFunctor.map e.hom)
                        ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).symm
                _ = ((asIso ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩)).inv ≫
                      ((f0.app ⟨op T⟩).toFunctor.map e.inv ≫ β ≫
                        (f0.app ⟨op T⟩).toFunctor.map e.hom)) ≫
                      ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m⟩⟩) :=
                    (Category.assoc _ _ _).symm
      calc (f0.app ⟨op T⟩).toFunctor.map
            (e.hom ≫ ((eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj (hf0 p hps))).symm ≪≫
              (R0rep.objOf (ε.hom.app (op T) p)).iso ≪≫
              eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj (ht0 p hpt))).hom ≫ e.inv)
          = (f0.app ⟨op T⟩).toFunctor.map e.hom ≫
              (f0.app ⟨op T⟩).toFunctor.map
                ((eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj (hf0 p hps))).symm ≪≫
                  (R0rep.objOf (ε.hom.app (op T) p)).iso ≪≫
                  eqToIso (congrArg (a0.app ⟨op T⟩).toFunctor.obj (ht0 p hpt))).hom ≫
              (f0.app ⟨op T⟩).toFunctor.map e.inv := by
            simp only [Functor.map_comp]
        _ = (f0.app ⟨op T⟩).toFunctor.map e.hom ≫
              ((f0.app ⟨op T⟩).toFunctor.map e.inv ≫ β ≫
                (f0.app ⟨op T⟩).toFunctor.map e.hom) ≫
              (f0.app ⟨op T⟩).toFunctor.map e.inv := by rw [hmain]
        _ = β := by
            simp only [← Functor.mapIso_hom, ← Functor.mapIso_inv, Category.assoc,
              Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨key oy uy' (eqToIso hoy) (fun r hs ht =>
    hstab (𝟙 Sy) r (by simpa using hs) (by simpa using ht)), fun v =>
    key _ (v ≫ uy')
      (eqToIso (congrArg ((W0.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj) hoy) ≪≫
        ((Cat.Hom.toNatIso (a0.naturality v.op.toLoc)).app ⟨⟨uy'⟩⟩).symm)
      (fun r hs ht => hstab v r hs ht)⟩


end HodgeAtoms.Stack
