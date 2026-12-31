module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points

/-!
# Faithfulness of the descended morphism on objects from the quotient atlas
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Faithfulness of `f0` on morphisms between objects in the image of the quotient
atlas `a0`: in the setup of `finite_inertia_slice_quotient_map_etale_rep` (without
the representability hypotheses on `a0` and `a'`), two arrows of `W0` between
objects coming from `a0` with the same image under `f0` are equal. Each arrow is
classified by a unique arrow of `P`; `η`-compatibility transports `f0` of the
arrow to the `a'`-arrow classified by composing with `ι`; uniqueness in `R'` and
monicness of `ι` identify the classifying arrows. -/
@[blueprint "finite_inertia_slice_quotient_map_etale_faithful_atlas"]
theorem finiteInertia_sliceQuotientMapEtaleFaithfulAtlas (X : StackInGroupoids.{u})
    (U' P : Scheme.{u}) (GP : AffineSchemeGroupoid U' P)
    (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space)
    (hεs : ε.hom ≫ R0rep.toSource = yoneda.map GP.source)
    (hεt : ε.hom ≫ R0rep.toBase = yoneda.map GP.target)
    (a' : StackInGroupoids.Hom (schemeStack U') X)
    (R'rep : SpaceRep a' a') (R' : Scheme.{u}) (ε' : yoneda.obj R' ≅ R'rep.space)
    (s' t' : R' ⟶ U')
    (hε's : ε'.hom ≫ R'rep.toSource = yoneda.map s')
    (hε't : ε'.hom ≫ R'rep.toBase = yoneda.map t')
    (ι : P ⟶ R') (hι : IsOpenImmersion ι)
    (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target)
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
    ∀ {T : Scheme.{u}} (z z' : W0.toSchPseudofunctor.obj ⟨op T⟩) (m₁ m₂ : T ⟶ U')
      (e : z ≅ (a0.app ⟨op T⟩).toFunctor.obj (⟨⟨m₁⟩⟩ :
        (schemeStack U').toSchPseudofunctor.obj (.mk (op T))))
      (e' : z' ≅ (a0.app ⟨op T⟩).toFunctor.obj (⟨⟨m₂⟩⟩ :
        (schemeStack U').toSchPseudofunctor.obj (.mk (op T)))),
      Function.Injective
        (fun α : z ⟶ z' => (f0.app ⟨op T⟩).toFunctor.map α) := by
  haveI := hι
  -- Source of the object classified by a point of the representing scheme.
  have fst_eq : ∀ {Y : StackInGroupoids.{u}} {V : Scheme.{u}}
      {a : StackInGroupoids.Hom (schemeStack U') Y} (rep : SpaceRep a a)
      (εv : yoneda.obj V ≅ rep.space) {s : V ⟶ U'}
      (hs : εv.hom ≫ rep.toSource = yoneda.map s) {T₀ : Scheme.{u}} (g : T₀ ⟶ V),
      (rep.objOf (εv.hom.app (op T₀) g)).fst = ⟨⟨g ≫ s⟩⟩ := by
    intro Y V a rep εv s hs T₀ g
    have h1 : rep.toSource.app (op T₀) (εv.hom.app (op T₀) g) = g ≫ s := by
      have := congrFun (congrArg (fun φ => φ.app (op T₀)) hs) g
      simpa using this
    rw [SpaceRep.toSource_app] at h1
    apply (Pseudofunctor.ofPresheaf.objEquiv (op T₀)).injective
    exact h1
  have snd_eq : ∀ {Y : StackInGroupoids.{u}} {V : Scheme.{u}}
      {a : StackInGroupoids.Hom (schemeStack U') Y} (rep : SpaceRep a a)
      (εv : yoneda.obj V ≅ rep.space) {t : V ⟶ U'}
      (ht : εv.hom ≫ rep.toBase = yoneda.map t) {T₀ : Scheme.{u}} (g : T₀ ⟶ V),
      (rep.objOf (εv.hom.app (op T₀) g)).snd = ⟨⟨g ≫ t⟩⟩ := by
    intro Y V a rep εv t ht T₀ g
    have h1 : rep.toBase.app (op T₀) (εv.hom.app (op T₀) g) = g ≫ t := by
      have := congrFun (congrArg (fun φ => φ.app (op T₀)) ht) g
      simpa using this
    have h2 : rep.toBase.app (op T₀) (εv.hom.app (op T₀) g) =
        Pseudofunctor.ofPresheaf.objEquiv (op T₀) ((rep.objOf (εv.hom.app (op T₀) g)).snd) := rfl
    rw [h2] at h1
    apply (Pseudofunctor.ofPresheaf.objEquiv (op T₀)).injective
    exact h1
  have hom_eq_ss : ∀ {T₀ : Scheme.{u}}
      {x y : (schemeStack U').toSchPseudofunctor.obj (.mk (op T₀))} (f g : x ⟶ y),
      f = g := by
    intro T₀ x y f g
    cases f
    cases g
    rfl
  have eps_inj : ∀ {V : Scheme.{u}} (S : SchemePresheaf.{u})
      (εv : yoneda.obj V ≅ S) {T₀ : Scheme.{u}} {p q : T₀ ⟶ V}
      (h : εv.hom.app (op T₀) p = εv.hom.app (op T₀) q), p = q := by
    intro V S εv T₀ p q h
    have h2 := congrArg (εv.inv.app (op T₀)) h
    have key : ∀ x : (yoneda.obj V).obj (op T₀),
        εv.inv.app (op T₀) (εv.hom.app (op T₀) x) = x :=
      fun x => CategoryTheory.Iso.hom_inv_id_app_apply εv (op T₀) x
    rw [key p, key q] at h2
    exact h2
  -- Classification of an arrow between atlas objects by a unique arrow of `V`.
  have classify : ∀ {Y : StackInGroupoids.{u}} {V : Scheme.{u}}
      {a : StackInGroupoids.Hom (schemeStack U') Y} (rep : SpaceRep a a)
      (εv : yoneda.obj V ≅ rep.space) {s t : V ⟶ U'}
      (hs : εv.hom ≫ rep.toSource = yoneda.map s)
      (ht : εv.hom ≫ rep.toBase = yoneda.map t)
      {T₀ : Scheme.{u}} (n₁ n₂ : T₀ ⟶ U')
      (α : (a.app ⟨op T₀⟩).toFunctor.obj (⟨⟨n₁⟩⟩ :
          (schemeStack U').toSchPseudofunctor.obj (.mk (op T₀))) ⟶
        (a.app ⟨op T₀⟩).toFunctor.obj (⟨⟨n₂⟩⟩ :
          (schemeStack U').toSchPseudofunctor.obj (.mk (op T₀)))),
      ∃! p : T₀ ⟶ V, p ≫ s = n₁ ∧ p ≫ t = n₂ ∧
        ∀ (hsrc : (rep.objOf (εv.hom.app (op T₀) p)).fst = ⟨⟨n₁⟩⟩)
          (htgt : (rep.objOf (εv.hom.app (op T₀) p)).snd = ⟨⟨n₂⟩⟩),
          ((eqToIso (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsrc)).symm ≪≫
            (rep.objOf (εv.hom.app (op T₀) p)).iso ≪≫
            eqToIso (congrArg (a.app ⟨op T₀⟩).toFunctor.obj htgt)).hom = α := by
    intro Y V a rep εv s t hs ht T₀ n₁ n₂ α
    set cα : CategoricalPullback (a.app ⟨op T₀⟩).toFunctor
        (a.app ⟨op T₀⟩).toFunctor :=
      ⟨⟨⟨n₁⟩⟩, ⟨⟨n₂⟩⟩, asIso α⟩ with hcα
    set p : T₀ ⟶ V := εv.inv.app (op T₀) (rep.pointOf cα) with hp
    have hεp : εv.hom.app (op T₀) p = rep.pointOf cα :=
      CategoryTheory.Iso.inv_hom_id_app_apply εv (op T₀) _
    obtain ⟨Φ⟩ : Nonempty (rep.objOf (εv.hom.app (op T₀) p) ≅ cα) := by
      apply (rep.pointOf_eq_iff).mp
      rw [rep.pointOf_objOf, hεp]
    have hfsteq : (rep.objOf (εv.hom.app (op T₀) p)).fst = ⟨⟨n₁⟩⟩ := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op T₀)).injective
      exact Pseudofunctor.ofPresheaf.eq_of_hom Φ.hom.fst
    have hsdeq : (rep.objOf (εv.hom.app (op T₀) p)).snd = ⟨⟨n₂⟩⟩ := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op T₀)).injective
      exact Pseudofunctor.ofPresheaf.eq_of_hom Φ.hom.snd
    have hps : p ≫ s = n₁ := by
      have hobj : (⟨⟨p ≫ s⟩⟩ : (schemeStack U').toSchPseudofunctor.obj (.mk (op T₀))) =
          ⟨⟨n₁⟩⟩ := (fst_eq rep εv hs p).symm.trans hfsteq
      exact congrArg (Pseudofunctor.ofPresheaf.objEquiv (op T₀)) hobj
    have hpt : p ≫ t = n₂ := by
      have hobj : (⟨⟨p ≫ t⟩⟩ : (schemeStack U').toSchPseudofunctor.obj (.mk (op T₀))) =
          ⟨⟨n₂⟩⟩ := (snd_eq rep εv ht p).symm.trans hsdeq
      exact congrArg (Pseudofunctor.ofPresheaf.objEquiv (op T₀)) hobj
    have htrans : ∀ (hsrc : (rep.objOf (εv.hom.app (op T₀) p)).fst = ⟨⟨n₁⟩⟩)
        (htgt : (rep.objOf (εv.hom.app (op T₀) p)).snd = ⟨⟨n₂⟩⟩),
        ((eqToIso (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsrc)).symm ≪≫
          (rep.objOf (εv.hom.app (op T₀) p)).iso ≪≫
          eqToIso (congrArg (a.app ⟨op T₀⟩).toFunctor.obj htgt)).hom = α := by
      intro hsrc htgt
      have hw := Φ.hom.w
      rw [hom_eq_ss Φ.hom.fst (eqToHom hfsteq),
        hom_eq_ss Φ.hom.snd (eqToHom hsdeq)] at hw
      simp only [eqToHom_map] at hw
      show ((eqToIso (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hfsteq)).symm ≪≫
          (rep.objOf (εv.hom.app (op T₀) p)).iso ≪≫
          eqToIso (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsdeq)).hom = α
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
      refine (cancel_epi (eqToHom (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hfsteq))).mp ?_
      simp only [← Category.assoc, eqToHom_trans]
      rw [show (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hfsteq).trans
          (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hfsteq).symm = rfl from proof_irrel _ _]
      simp only [eqToHom_refl, Category.id_comp]
      exact hw.symm
    refine ⟨p, ⟨hps, hpt, htrans⟩, ?_⟩
    intro q hq
    obtain ⟨hqs, hqt, hqtrans⟩ := hq
    have hsrcq : (rep.objOf (εv.hom.app (op T₀) q)).fst = ⟨⟨n₁⟩⟩ :=
      (fst_eq rep εv hs q).trans
        (congrArg (fun r : T₀ ⟶ U' => (⟨⟨r⟩⟩ :
          (schemeStack U').toSchPseudofunctor.obj (.mk (op T₀)))) hqs)
    have htgtq : (rep.objOf (εv.hom.app (op T₀) q)).snd = ⟨⟨n₂⟩⟩ :=
      (snd_eq rep εv ht q).trans
        (congrArg (fun r : T₀ ⟶ U' => (⟨⟨r⟩⟩ :
          (schemeStack U').toSchPseudofunctor.obj (.mk (op T₀)))) hqt)
    have htq : eqToHom (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsrcq).symm ≫
          (rep.objOf (εv.hom.app (op T₀) q)).iso.hom ≫
          eqToHom (congrArg (a.app ⟨op T₀⟩).toFunctor.obj htgtq) = α := by
      have := hqtrans hsrcq htgtq
      simpa only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv] using this
    have htp : eqToHom (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hfsteq).symm ≫
          (rep.objOf (εv.hom.app (op T₀) p)).iso.hom ≫
          eqToHom (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsdeq) = α := by
      have := htrans hfsteq hsdeq
      simpa only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv] using this
    have hΦ : rep.objOf (εv.hom.app (op T₀) q) ≅ rep.objOf (εv.hom.app (op T₀) p) :=
      CategoricalPullback.mkIso (eqToIso (hsrcq.trans hfsteq.symm))
        (eqToIso (htgtq.trans hsdeq.symm)) (by
        rw [eqToIso.hom, eqToIso.hom, eqToHom_map, eqToHom_map]
        rw [show congrArg (a.app ⟨op T₀⟩).toFunctor.obj (hsrcq.trans hfsteq.symm) =
            (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsrcq).trans
              (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hfsteq).symm from proof_irrel _ _,
          show congrArg (a.app ⟨op T₀⟩).toFunctor.obj (htgtq.trans hsdeq.symm) =
            (congrArg (a.app ⟨op T₀⟩).toFunctor.obj htgtq).trans
              (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsdeq).symm from proof_irrel _ _,
          ← eqToHom_trans (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsrcq)
            (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hfsteq).symm,
          ← eqToHom_trans (congrArg (a.app ⟨op T₀⟩).toFunctor.obj htgtq)
            (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsdeq).symm]
        have haux : eqToHom (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsrcq) ≫ α =
            (rep.objOf (εv.hom.app (op T₀) q)).iso.hom ≫
              eqToHom (congrArg (a.app ⟨op T₀⟩).toFunctor.obj htgtq) := by
          have hh := congrArg
            (fun φ => eqToHom (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsrcq) ≫ φ) htq
          simp only [← Category.assoc, eqToHom_trans] at hh
          rw [show (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsrcq).trans
              (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsrcq).symm = rfl from
            proof_irrel _ _] at hh
          simpa only [eqToHom_refl, Category.id_comp] using hh.symm
        refine (cancel_mono (eqToHom (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsdeq))).mp ?_
        simp only [Category.assoc]
        rw [htp, haux,
          eqToHom_trans (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsdeq).symm
            (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsdeq),
          show (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsdeq).symm.trans
            (congrArg (a.app ⟨op T₀⟩).toFunctor.obj hsdeq) = rfl from proof_irrel _ _]
        simp)
    have hpt2 : rep.pointOf (rep.objOf (εv.hom.app (op T₀) q)) =
        rep.pointOf (rep.objOf (εv.hom.app (op T₀) p)) :=
      (rep.pointOf_eq_iff).mpr ⟨hΦ⟩
    rw [rep.pointOf_objOf, rep.pointOf_objOf] at hpt2
    exact eps_inj rep.space εv hpt2
  -- Transport of `f0` of a classified arrow to the `a'` side, via `hcompat`.
  have transport : ∀ {T₀ : Scheme.{u}} (p : T₀ ⟶ P) {n₁ n₂ : T₀ ⟶ U'}
      (hsrc0 : (R0rep.objOf (ε.hom.app (op T₀) p)).fst = ⟨⟨n₁⟩⟩)
      (htgt0 : (R0rep.objOf (ε.hom.app (op T₀) p)).snd = ⟨⟨n₂⟩⟩)
      (hsrc' : (R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).fst = ⟨⟨n₁⟩⟩)
      (htgt' : (R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).snd = ⟨⟨n₂⟩⟩),
      (f0.app ⟨op T₀⟩).toFunctor.map
          ((eqToIso (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0)).symm ≪≫
            (R0rep.objOf (ε.hom.app (op T₀) p)).iso ≪≫
            eqToIso (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj htgt0)).hom ≫
          (η.app (.mk (op T₀))).toNatTrans.app ⟨⟨n₂⟩⟩ =
        (η.app (.mk (op T₀))).toNatTrans.app ⟨⟨n₁⟩⟩ ≫
          ((eqToIso (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc')).symm ≪≫
            (R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).iso ≪≫
            eqToIso (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt')).hom := by
    intro T₀ p n₁ n₂ hsrc0 htgt0 hsrc' htgt'
    have hsrc : (R0rep.objOf (ε.hom.app (op T₀) p)).fst =
        (R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).fst := hsrc0.trans hsrc'.symm
    have htgt : (R0rep.objOf (ε.hom.app (op T₀) p)).snd =
        (R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).snd := htgt0.trans htgt'.symm
    have hC := hcompat p hsrc htgt
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv] at hC
    have natS' : eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
          (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0)) ≫
          (η.app (.mk (op T₀))).toNatTrans.app ⟨⟨n₁⟩⟩ =
        (η.app (.mk (op T₀))).toNatTrans.app
          (R0rep.objOf (ε.hom.app (op T₀) p)).fst ≫
          eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc0) := by
      have h := ((η.app (.mk (op T₀))).toNatTrans).naturality (eqToHom hsrc0)
      rw [eqToHom_map (((a0.vcomp f0).app ⟨op T₀⟩).toFunctor) hsrc0,
        eqToHom_map ((a'.app ⟨op T₀⟩).toFunctor) hsrc0] at h
      exact h
    have natT' : eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
          (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj htgt0)) ≫
          (η.app (.mk (op T₀))).toNatTrans.app ⟨⟨n₂⟩⟩ =
        (η.app (.mk (op T₀))).toNatTrans.app
          (R0rep.objOf (ε.hom.app (op T₀) p)).snd ≫
          eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt0) := by
      have h := ((η.app (.mk (op T₀))).toNatTrans).naturality (eqToHom htgt0)
      rw [eqToHom_map (((a0.vcomp f0).app ⟨op T₀⟩).toFunctor) htgt0,
        eqToHom_map ((a'.app ⟨op T₀⟩).toFunctor) htgt0] at h
      exact h
    have eS : eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc0) ≫
          eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc').symm =
        eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc) := by
      rw [eqToHom_trans]
    have eT : eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt).symm ≫
          eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt0) =
        eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt') := by
      rw [eqToHom_trans]
    have eS2 : eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm ≫
          eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc) =
        eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc').symm := by
      rw [eqToHom_trans]
    have nat_eq_symm : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
        {F G : C ⥤ D}
        {θ : F ⟶ G} {x y : C} (e : x = y),
        eqToHom (congrArg F.obj e).symm ≫ θ.app x =
          θ.app y ≫ eqToHom (congrArg G.obj e).symm := by
      intro C D _ _ F G θ x y e
      subst e
      simp
    have hS : eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
          (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
          (η.app (.mk (op T₀))).toNatTrans.app
            (R0rep.objOf (ε.hom.app (op T₀) p)).fst =
        (η.app (.mk (op T₀))).toNatTrans.app ⟨⟨n₁⟩⟩ ≫
          eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm := by
      exact nat_eq_symm (F := ((a0.vcomp f0).app ⟨op T₀⟩).toFunctor)
        (G := (a'.app ⟨op T₀⟩).toFunctor)
        (θ := (η.app (.mk (op T₀))).toNatTrans) hsrc0
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
      Functor.map_comp, eqToHom_map]
    refine Eq.trans (b := (eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
            (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
          (η.app (.mk (op T₀))).toNatTrans.app
            (R0rep.objOf (ε.hom.app (op T₀) p)).fst) ≫
          (eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc) ≫
            (R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).iso.hom ≫
            eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt'))) ?_ ?_
    · calc
        (eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
            (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
          (f0.app ⟨op T₀⟩).toFunctor.map
            (R0rep.objOf (ε.hom.app (op T₀) p)).iso.hom ≫
          eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
            (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj htgt0))) ≫
          (η.app (.mk (op T₀))).toNatTrans.app ⟨⟨n₂⟩⟩
        = eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
            (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
          ((f0.app ⟨op T₀⟩).toFunctor.map
            (R0rep.objOf (ε.hom.app (op T₀) p)).iso.hom ≫
            (eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
              (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj htgt0)) ≫
              (η.app (.mk (op T₀))).toNatTrans.app ⟨⟨n₂⟩⟩)) := by
          rw [Category.assoc
            (eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
              (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm))
            ((f0.app ⟨op T₀⟩).toFunctor.map
                (R0rep.objOf (ε.hom.app (op T₀) p)).iso.hom ≫
              eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
                (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj htgt0)))
            ((η.app (.mk (op T₀))).toNatTrans.app ⟨⟨n₂⟩⟩),
            Category.assoc
            ((f0.app ⟨op T₀⟩).toFunctor.map
                (R0rep.objOf (ε.hom.app (op T₀) p)).iso.hom)
            (eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
              (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj htgt0)))
            ((η.app (.mk (op T₀))).toNatTrans.app ⟨⟨n₂⟩⟩)]
        _ = eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
            (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
          ((f0.app ⟨op T₀⟩).toFunctor.map
            (R0rep.objOf (ε.hom.app (op T₀) p)).iso.hom ≫
            ((η.app (.mk (op T₀))).toNatTrans.app
              (R0rep.objOf (ε.hom.app (op T₀) p)).snd ≫
              eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt0))) :=
          congrArg (fun φ => eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
            (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
            (f0.app ⟨op T₀⟩).toFunctor.map
              (R0rep.objOf (ε.hom.app (op T₀) p)).iso.hom ≫ φ) natT'
        _ = eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
            (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
          (((f0.app ⟨op T₀⟩).toFunctor.map
            (R0rep.objOf (ε.hom.app (op T₀) p)).iso.hom ≫
            (η.app (.mk (op T₀))).toNatTrans.app
              (R0rep.objOf (ε.hom.app (op T₀) p)).snd) ≫
            eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt0)) :=
          congrArg (fun φ => eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
            (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫ φ)
            (Category.assoc _ _ _).symm
        _ = eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
            (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
          (((η.app (.mk (op T₀))).toNatTrans.app
              (R0rep.objOf (ε.hom.app (op T₀) p)).fst ≫
            eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc) ≫
            (R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).iso.hom ≫
            eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt).symm) ≫
            eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt0)) :=
          congrArg (fun φ => eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
            (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫ (φ ≫
            eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt0))) hC
        _ = eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
            (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
          ((η.app (.mk (op T₀))).toNatTrans.app
              (R0rep.objOf (ε.hom.app (op T₀) p)).fst ≫
            (eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc) ≫
              ((R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).iso.hom ≫
                eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt')))) := by
          calc eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
                (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
              (((η.app (.mk (op T₀))).toNatTrans.app
                  (R0rep.objOf (ε.hom.app (op T₀) p)).fst ≫
                eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc) ≫
                (R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).iso.hom ≫
                eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt).symm) ≫
                eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt0))
            = eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
                (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
              ((η.app (.mk (op T₀))).toNatTrans.app
                  (R0rep.objOf (ε.hom.app (op T₀) p)).fst ≫
                ((eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc) ≫
                  (R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).iso.hom ≫
                  eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt).symm) ≫
                  eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt0))) :=
              congrArg (fun φ => eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
                (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫ φ)
                (Category.assoc _ _ _)
          _ = eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
                (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
              ((η.app (.mk (op T₀))).toNatTrans.app
                  (R0rep.objOf (ε.hom.app (op T₀) p)).fst ≫
                (eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc) ≫
                  (((R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).iso.hom ≫
                    eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt).symm) ≫
                    eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt0)))) :=
              congrArg (fun φ => eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
                (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
                ((η.app (.mk (op T₀))).toNatTrans.app
                  (R0rep.objOf (ε.hom.app (op T₀) p)).fst ≫ φ)) (Category.assoc _ _ _)
          _ = eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
                (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
              ((η.app (.mk (op T₀))).toNatTrans.app
                  (R0rep.objOf (ε.hom.app (op T₀) p)).fst ≫
                (eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc) ≫
                  ((R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).iso.hom ≫
                    (eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt).symm ≫
                      eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt0))))) :=
              congrArg (fun φ => eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
                (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
                ((η.app (.mk (op T₀))).toNatTrans.app
                  (R0rep.objOf (ε.hom.app (op T₀) p)).fst ≫
                  (eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc) ≫ φ)))
                (Category.assoc _ _ _)
          _ = eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
                (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
              ((η.app (.mk (op T₀))).toNatTrans.app
                  (R0rep.objOf (ε.hom.app (op T₀) p)).fst ≫
                (eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc) ≫
                  ((R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).iso.hom ≫
                    eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt')))) :=
              congrArg (fun φ => eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
                (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
                ((η.app (.mk (op T₀))).toNatTrans.app
                  (R0rep.objOf (ε.hom.app (op T₀) p)).fst ≫
                  (eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc) ≫
                    ((R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).iso.hom ≫ φ)))) eT
        _ = (eqToHom (congrArg ((f0.app ⟨op T₀⟩).toFunctor.obj)
            (congrArg (a0.app ⟨op T₀⟩).toFunctor.obj hsrc0).symm) ≫
          (η.app (.mk (op T₀))).toNatTrans.app
            (R0rep.objOf (ε.hom.app (op T₀) p)).fst) ≫
          (eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc) ≫
            (R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).iso.hom ≫
            eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt')) :=
          (Category.assoc _ _ _).symm
    · exact Eq.trans (congrArg (fun φ => φ ≫ (eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj hsrc) ≫
            (R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).iso.hom ≫
            eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt'))) hS)
            (Eq.trans (Category.assoc _ _ _)
              (congrArg (fun φ => (η.app (.mk (op T₀))).toNatTrans.app ⟨⟨n₁⟩⟩ ≫ φ)
                (Eq.trans (Category.assoc _ _ _).symm
                  (congrArg (fun ψ => ψ ≫ ((R'rep.objOf (ε'.hom.app (op T₀) (p ≫ ι))).iso.hom ≫
                    eqToHom (congrArg (a'.app ⟨op T₀⟩).toFunctor.obj htgt'))) eS2))))
  intro T z z' m₁ m₂ e e' α₁ α₂ hα
  haveI : IsIso ((η.app (.mk (op T))).toNatTrans.app
      (⟨⟨m₁⟩⟩ : (schemeStack U').toSchPseudofunctor.obj (.mk (op T)))) := hηiso T _
  have hf0 : ∀ (p : T ⟶ P), p ≫ GP.source = m₁ →
      (R0rep.objOf (ε.hom.app (op T) p)).fst = ⟨⟨m₁⟩⟩ := fun p hp =>
    (fst_eq R0rep ε hεs p).trans
      (congrArg (fun q : T ⟶ U' => (⟨⟨q⟩⟩ :
        (schemeStack U').toSchPseudofunctor.obj (.mk (op T)))) hp)
  have ht0 : ∀ (p : T ⟶ P), p ≫ GP.target = m₂ →
      (R0rep.objOf (ε.hom.app (op T) p)).snd = ⟨⟨m₂⟩⟩ := fun p hp =>
    (snd_eq R0rep ε hεt p).trans
      (congrArg (fun q : T ⟶ U' => (⟨⟨q⟩⟩ :
        (schemeStack U').toSchPseudofunctor.obj (.mk (op T)))) hp)
  have hf' : ∀ (p : T ⟶ P), p ≫ GP.source = m₁ →
      (R'rep.objOf (ε'.hom.app (op T) (p ≫ ι))).fst = ⟨⟨m₁⟩⟩ := fun p hp => by
    have hpm : (p ≫ ι) ≫ s' = m₁ := by
      rw [Category.assoc, hGPs]; exact hp
    exact (fst_eq R'rep ε' hε's (p ≫ ι)).trans
      (congrArg (fun q : T ⟶ U' => (⟨⟨q⟩⟩ :
        (schemeStack U').toSchPseudofunctor.obj (.mk (op T)))) hpm)
  have ht' : ∀ (p : T ⟶ P), p ≫ GP.target = m₂ →
      (R'rep.objOf (ε'.hom.app (op T) (p ≫ ι))).snd = ⟨⟨m₂⟩⟩ := fun p hp => by
    have hpm : (p ≫ ι) ≫ t' = m₂ := by
      rw [Category.assoc, hGPt]; exact hp
    exact (snd_eq R'rep ε' hε't (p ≫ ι)).trans
      (congrArg (fun q : T ⟶ U' => (⟨⟨q⟩⟩ :
        (schemeStack U').toSchPseudofunctor.obj (.mk (op T)))) hpm)
  obtain ⟨p₁, hp₁, -⟩ := classify R0rep ε hεs hεt m₁ m₂ (e.inv ≫ α₁ ≫ e'.hom)
  obtain ⟨p₂, hp₂, -⟩ := classify R0rep ε hεs hεt m₁ m₂ (e.inv ≫ α₂ ≫ e'.hom)
  have htr₁ := transport p₁ (hf0 p₁ hp₁.1) (ht0 p₁ hp₁.2.1) (hf' p₁ hp₁.1) (ht' p₁ hp₁.2.1)
  have htr₂ := transport p₂ (hf0 p₂ hp₂.1) (ht0 p₂ hp₂.2.1) (hf' p₂ hp₂.1) (ht' p₂ hp₂.2.1)
  rw [hp₁.2.2 (hf0 p₁ hp₁.1) (ht0 p₁ hp₁.2.1)] at htr₁
  rw [hp₂.2.2 (hf0 p₂ hp₂.1) (ht0 p₂ hp₂.2.1)] at htr₂
  have hβeq : ((eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (hf' p₁ hp₁.1))).symm ≪≫
        (R'rep.objOf (ε'.hom.app (op T) (p₁ ≫ ι))).iso ≪≫
        eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (ht' p₁ hp₁.2.1))).hom =
      ((eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (hf' p₂ hp₂.1))).symm ≪≫
        (R'rep.objOf (ε'.hom.app (op T) (p₂ ≫ ι))).iso ≪≫
        eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (ht' p₂ hp₂.2.1))).hom := by
    refine (cancel_epi ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m₁⟩⟩)).mp ?_
    rw [← htr₁, ← htr₂]
    have hα' : (f0.app ⟨op T⟩).toFunctor.map (e.inv ≫ α₁ ≫ e'.hom) =
        (f0.app ⟨op T⟩).toFunctor.map (e.inv ≫ α₂ ≫ e'.hom) := by
      simp only [Functor.map_comp]
      exact congrArg (fun ψ => (f0.app ⟨op T⟩).toFunctor.map e.inv ≫ ψ ≫
        (f0.app ⟨op T⟩).toFunctor.map e'.hom) hα
    exact congrArg (· ≫ ((η.app (.mk (op T))).toNatTrans.app ⟨⟨m₂⟩⟩)) hα'
  obtain ⟨r, hr, huniq⟩ := classify R'rep ε' hε's hε't m₁ m₂
    ((eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (hf' p₁ hp₁.1))).symm ≪≫
      (R'rep.objOf (ε'.hom.app (op T) (p₁ ≫ ι))).iso ≪≫
      eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj (ht' p₁ hp₁.2.1))).hom
  have h1 : p₁ ≫ ι = r := huniq (p₁ ≫ ι) ⟨by rw [Category.assoc, hGPs]; exact hp₁.1,
    by rw [Category.assoc, hGPt]; exact hp₁.2.1, fun _ _ => rfl⟩
  have h2 : p₂ ≫ ι = r := huniq (p₂ ≫ ι) ⟨by rw [Category.assoc, hGPs]; exact hp₂.1,
    by rw [Category.assoc, hGPt]; exact hp₂.2.1, fun _ _ => hβeq.symm⟩
  have hp : p₁ = p₂ := (cancel_mono ι).mp (h1.trans h2.symm)
  have hα' : e.inv ≫ α₁ ≫ e'.hom = e.inv ≫ α₂ ≫ e'.hom := by
    rw [← hp₁.2.2 (hf0 p₁ hp₁.1) (ht0 p₁ hp₁.2.1),
      ← hp₂.2.2 (hf0 p₂ hp₂.1) (ht0 p₂ hp₂.2.1)]
    subst hp
    rfl
  calc α₁ = e.hom ≫ (e.inv ≫ α₁ ≫ e'.hom) ≫ e'.inv := by simp [Category.assoc]
    _ = e.hom ≫ (e.inv ≫ α₂ ≫ e'.hom) ≫ e'.inv := by rw [hα']
    _ = α₂ := by simp [Category.assoc]

end HodgeAtoms.Stack
