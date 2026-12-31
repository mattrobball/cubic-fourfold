module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_restricted_space_rep_full
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_restricted_space_rep_nat

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The scheme `R` cut out of `R0` by both projections factoring through the saturated open
`o` represents the 2-fibre product `h_U ×_{a, W, a} h_U`: isomorphisms in `W` between
`a`-points are isomorphisms in `W0` between the corresponding `a0`-points (using that `ι`
is fully faithful and `a` followed by `ι` is the `o`-then-`a0` composite), and those are the
`R0`-points with both projections factoring through `o`, i.e. the `R`-points. -/
@[blueprint "finite_inertia_slice_restricted_space_rep"]
theorem finiteInertia_sliceRestrictedSpaceRep (W0 W : StackInGroupoids.{u})
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (U : Scheme.{u}) (o : U ⟶ U0)
    (R0rep : SpaceRep a0 a0) (R0 : Scheme.{u})
    (ε : yoneda.obj R0 ≅ R0rep.space) (s t : R0 ⟶ U0)
    (hs : ε.hom ≫ R0rep.toSource = yoneda.map s)
    (ht : ε.hom ≫ R0rep.toBase = yoneda.map t)
    (ι : StackInGroupoids.Hom W W0)
    (a : StackInGroupoids.Hom (schemeStack U) W)
    (haι : ∀ (T : Scheme.{u}) (w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      Nonempty (((ι.app ⟨op T⟩).toFunctor.obj
          ((a.app ⟨op T⟩).toFunctor.obj w)) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj w))
    (hff : ∀ T : Scheme.{u}, Nonempty (((ι.app ⟨op T⟩).toFunctor).FullyFaithful))
    (R : Scheme.{u}) (ρ : R ⟶ R0) (s' t' : R ⟶ U)
    (hρs : ρ ≫ s = s' ≫ o) (hρt : ρ ≫ t = t' ≫ o)
    (hR : ∀ (T : Scheme.{u}) (r : T ⟶ R0) (u₁ u₂ : T ⟶ U),
      r ≫ s = u₁ ≫ o → r ≫ t = u₂ ≫ o →
      ∃! w : T ⟶ R, w ≫ ρ = r ∧ w ≫ s' = u₁ ∧ w ≫ t' = u₂) :
    ∃ (Rrep : SpaceRep a a) (ε' : yoneda.obj R ≅ Rrep.space),
      ε'.hom ≫ Rrep.toSource = yoneda.map s' ∧
      ε'.hom ≫ Rrep.toBase = yoneda.map t' := by
  classical
  let wOf : ∀ (T : Scheme.{u}), (T ⟶ U) → (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩ :=
    fun _ u => ULift.up (Discrete.mk u)
  let wOf0 : ∀ (T : Scheme.{u}), (T ⟶ U0) → (schemeStack U0).toSchPseudofunctor.obj ⟨op T⟩ :=
    fun _ u => ULift.up (Discrete.mk u)
  let und : ∀ (T : Scheme.{u}), (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩ → (T ⟶ U) :=
    fun T w => Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op T) w
  let und0 : ∀ (T : Scheme.{u}), (schemeStack U0).toSchPseudofunctor.obj ⟨op T⟩ → (T ⟶ U0) :=
    fun T w => Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U0) (op T) w
  have und_wOf : ∀ (T : Scheme.{u}) (u : T ⟶ U), und T (wOf T u) = u := fun _ _ => rfl
  have und0_wOf0 : ∀ (T : Scheme.{u}) (u : T ⟶ U0), und0 T (wOf0 T u) = u := fun _ _ => rfl
  have wOf_und : ∀ (T : Scheme.{u}) (w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      wOf T (und T w) = w := by
    intro T w
    obtain ⟨⟨x⟩⟩ := w
    rfl
  have wOf0_und0 : ∀ (T : Scheme.{u}) (w : (schemeStack U0).toSchPseudofunctor.obj ⟨op T⟩),
      wOf0 T (und0 T w) = w := by
    intro T w
    obtain ⟨⟨x⟩⟩ := w
    rfl
  have eq_of_und_eq : ∀ {T : Scheme.{u}} {w₁ w₂ : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩},
      und T w₁ = und T w₂ → w₁ = w₂ := by
    intro T w₁ w₂ h
    rw [← wOf_und T w₁, ← wOf_und T w₂, h]
  have eq_of_und0_eq : ∀ {T : Scheme.{u}} {w₁ w₂ : (schemeStack U0).toSchPseudofunctor.obj ⟨op T⟩},
      und0 T w₁ = und0 T w₂ → w₁ = w₂ := by
    intro T w₁ w₂ h
    rw [← wOf0_und0 T w₁, ← wOf0_und0 T w₂, h]
  have und_eq_of_hom : ∀ {T : Scheme.{u}} {w₁ w₂ : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩}
      (φ : w₁ ⟶ w₂), und T w₁ = und T w₂ := by
    intro T w₁ w₂ φ
    exact Pseudofunctor.ofPresheaf.eq_of_hom φ
  have und0_eq_of_hom : ∀ {T : Scheme.{u}} {w₁ w₂ : (schemeStack U0).toSchPseudofunctor.obj ⟨op T⟩}
      (φ : w₁ ⟶ w₂), und0 T w₁ = und0 T w₂ := by
    intro T w₁ w₂ φ
    exact Pseudofunctor.ofPresheaf.eq_of_hom φ
  let F1 := a.vcomp ι
  let F2 := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0
  have evalIso : (Pseudofunctor.yonedaEvaluation.{u + 1} W0.toSchPseudofunctor U).obj F1 ≅
      (Pseudofunctor.yonedaEvaluation.{u + 1} W0.toSchPseudofunctor U).obj F2 :=
    Classical.choice (haι U (ULift.up (Discrete.mk (𝟙 U))))
  let Θ := ((Pseudofunctor.yonedaEquiv.{u + 1} W0.toSchPseudofunctor U).unitIso.app F1) ≪≫
    ((Pseudofunctor.yonedaEquiv.{u + 1} W0.toSchPseudofunctor U).inverse.mapIso evalIso) ≪≫
    ((Pseudofunctor.yonedaEquiv.{u + 1} W0.toSchPseudofunctor U).unitIso.app F2).symm
  let θ : ∀ (T : Scheme.{u}) (w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      ((ι.app ⟨op T⟩).toFunctor.obj ((a.app ⟨op T⟩).toFunctor.obj w)) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj w :=
    fun T w => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Θ ⟨op T⟩)).app w
  let ff : ∀ (T : Scheme.{u}), ((ι.app ⟨op T⟩).toFunctor).FullyFaithful :=
    fun T => Classical.choice (hff T)
  let pt0 : ∀ (T : Scheme.{u}), (T ⟶ R0) → R0rep.space.obj (op T) :=
    fun T r => ε.hom.app (op T) (show (yoneda.obj R0).obj (op T) from r)
  let c0 : ∀ (T : Scheme.{u}), (T ⟶ R0) →
      CategoricalPullback (a0.app ⟨op T⟩).toFunctor (a0.app ⟨op T⟩).toFunctor :=
    fun T r => R0rep.objOf (pt0 T r)
  have und0_fst_c0 : ∀ (T : Scheme.{u}) (r : T ⟶ R0), und0 T (c0 T r).fst = r ≫ s := by
    intro T r
    have hsrc : R0rep.toSource.app (op T) (pt0 T r) = r ≫ s := by
      have h := congrArg (fun η => η.app (op T) (show (yoneda.obj R0).obj (op T) from r)) hs
      simpa using h
    calc und0 T (c0 T r).fst = R0rep.toSource.app (op T) (pt0 T r) :=
          (SpaceRep.toSource_app R0rep (op T) (pt0 T r)).symm
      _ = r ≫ s := hsrc
  have und0_snd_c0 : ∀ (T : Scheme.{u}) (r : T ⟶ R0), und0 T (c0 T r).snd = r ≫ t := by
    intro T r
    have hsrc : R0rep.toBase.app (op T) (pt0 T r) = r ≫ t := by
      have h := congrArg (fun η => η.app (op T) (show (yoneda.obj R0).obj (op T) from r)) ht
      simpa using h
    calc und0 T (c0 T r).snd = R0rep.toBase.app (op T) (pt0 T r) :=
          (SpaceRep.toBase_app R0rep (op T) (pt0 T r)).symm
      _ = r ≫ t := hsrc
  let βOf : ∀ (T : Scheme.{u}) (x : T ⟶ R),
      (a0.app ⟨op T⟩).toFunctor.obj (wOf0 T ((x ≫ s') ≫ o)) ≅
        (a0.app ⟨op T⟩).toFunctor.obj (wOf0 T ((x ≫ t') ≫ o)) :=
    fun T x =>
      let e1 : (c0 T (x ≫ ρ)).fst = wOf0 T ((x ≫ s') ≫ o) :=
        eq_of_und0_eq (by
          rw [und0_fst_c0]
          calc (x ≫ ρ) ≫ s = x ≫ (ρ ≫ s) := Category.assoc _ _ _
            _ = x ≫ (s' ≫ o) := by rw [hρs]
            _ = (x ≫ s') ≫ o := (Category.assoc _ _ _).symm)
      let e2 : (c0 T (x ≫ ρ)).snd = wOf0 T ((x ≫ t') ≫ o) :=
        eq_of_und0_eq (by
          rw [und0_snd_c0]
          calc (x ≫ ρ) ≫ t = x ≫ (ρ ≫ t) := Category.assoc _ _ _
            _ = x ≫ (t' ≫ o) := by rw [hρt]
            _ = (x ≫ t') ≫ o := (Category.assoc _ _ _).symm)
      (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e1)).symm ≪≫
        (c0 T (x ≫ ρ)).iso ≪≫
        (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e2))
  let αOf : ∀ (T : Scheme.{u}) (x : T ⟶ R),
      (a.app ⟨op T⟩).toFunctor.obj (wOf T (x ≫ s')) ≅
        (a.app ⟨op T⟩).toFunctor.obj (wOf T (x ≫ t')) :=
    fun T x => (ff T).preimageIso
      ((θ T (wOf T (x ≫ s'))) ≪≫ (βOf T x) ≪≫ (θ T (wOf T (x ≫ t'))).symm)
  have mapIso_αOf : ∀ (T : Scheme.{u}) (x : T ⟶ R),
      ((ι.app ⟨op T⟩).toFunctor.mapIso (αOf T x)) =
        (θ T (wOf T (x ≫ s'))) ≪≫ (βOf T x) ≪≫ (θ T (wOf T (x ≫ t'))).symm := by
    intro T x
    apply Iso.ext
    simp [αOf, Functor.FullyFaithful.preimageIso_hom, (ff T).map_preimage]
  let fwdObj : ∀ (b : Scheme.{u}ᵒᵖ),
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R)).obj ⟨b⟩ →
        CategoricalPullback (a.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor :=
    fun b x =>
      let m : b.unop ⟶ R := Pseudofunctor.ofPresheaf.objEquiv b x
      ⟨wOf b.unop (m ≫ s'), wOf b.unop (m ≫ t'), αOf b.unop m⟩
  let Fwd : ∀ (b : Scheme.{u}ᵒᵖ),
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R)).obj ⟨b⟩ ⥤
        CategoricalPullback (a.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor :=
    fun b =>
      { obj := fwdObj b
        map := fun {x y} φ => eqToHom (congrArg (fwdObj b) (IsDiscrete.eq_of_hom φ))
        map_id := fun _ => by
          apply CategoricalPullback.hom_ext <;> exact Discrete.hom_eq
        map_comp := fun {_ _ _} _ _ => by
          apply CategoricalPullback.hom_ext <;> exact Discrete.hom_eq }
  have hs_pt0 : ∀ (T : Scheme.{u}) (r : T ⟶ R0),
      R0rep.toSource.app (op T) (pt0 T r) = r ≫ s := by
    intro T r
    have h := congrArg (fun η => η.app (op T) (show (yoneda.obj R0).obj (op T) from r)) hs
    simpa using h
  have ht_pt0 : ∀ (T : Scheme.{u}) (r : T ⟶ R0),
      R0rep.toBase.app (op T) (pt0 T r) = r ≫ t := by
    intro T r
    have h := congrArg (fun η => η.app (op T) (show (yoneda.obj R0).obj (op T) from r)) ht
    simpa using h
  have und0_fst_objOf_pointOf : ∀ (T : Scheme.{u})
      (c : CategoricalPullback (a0.app ⟨op T⟩).toFunctor (a0.app ⟨op T⟩).toFunctor),
      und0 T (R0rep.objOf (R0rep.pointOf c)).fst = und0 T c.fst := by
    intro T c
    obtain ⟨e⟩ := (R0rep.pointOf_eq_iff (c := R0rep.objOf (R0rep.pointOf c)) (d := c)).mp
      (R0rep.pointOf_objOf _)
    exact und0_eq_of_hom e.hom.fst
  have und0_snd_objOf_pointOf : ∀ (T : Scheme.{u})
      (c : CategoricalPullback (a0.app ⟨op T⟩).toFunctor (a0.app ⟨op T⟩).toFunctor),
      und0 T (R0rep.objOf (R0rep.pointOf c)).snd = und0 T c.snd := by
    intro T c
    obtain ⟨e⟩ := (R0rep.pointOf_eq_iff (c := R0rep.objOf (R0rep.pointOf c)) (d := c)).mp
      (R0rep.pointOf_objOf _)
    exact und0_eq_of_hom e.hom.snd
  have toSource_pointOf : ∀ (T : Scheme.{u})
      (c : CategoricalPullback (a0.app ⟨op T⟩).toFunctor (a0.app ⟨op T⟩).toFunctor),
      R0rep.toSource.app (op T) (R0rep.pointOf c) = und0 T c.fst := by
    intro T c
    rw [SpaceRep.toSource_app]
    exact und0_fst_objOf_pointOf T c
  have toBase_pointOf : ∀ (T : Scheme.{u})
      (c : CategoricalPullback (a0.app ⟨op T⟩).toFunctor (a0.app ⟨op T⟩).toFunctor),
      R0rep.toBase.app (op T) (R0rep.pointOf c) = und0 T c.snd := by
    intro T c
    rw [SpaceRep.toBase_app]
    exact und0_snd_objOf_pointOf T c
  have βOf_spec : ∀ (T : Scheme.{u}) (x : T ⟶ R)
      (e1 : (c0 T (x ≫ ρ)).fst = wOf0 T ((x ≫ s') ≫ o))
      (e2 : (c0 T (x ≫ ρ)).snd = wOf0 T ((x ≫ t') ≫ o)),
      βOf T x = (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e1)).symm ≪≫
        (c0 T (x ≫ ρ)).iso ≪≫
        (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e2)) :=
    fun _ _ _ _ => rfl
  have hFwdEssSurj : ∀ (b : Scheme.{u}ᵒᵖ), (Fwd b).EssSurj := by
    intro b
    obtain ⟨T⟩ := b
    refine ⟨fun c => ?_⟩
    let u₁ : T ⟶ U := und T c.fst
    let u₂ : T ⟶ U := und T c.snd
    let βc : (a0.app ⟨op T⟩).toFunctor.obj (wOf0 T (u₁ ≫ o)) ≅
        (a0.app ⟨op T⟩).toFunctor.obj (wOf0 T (u₂ ≫ o)) :=
      (θ T c.fst).symm ≪≫
        ((ι.app ⟨op T⟩).toFunctor.mapIso c.iso) ≪≫ (θ T c.snd)
    let c0c : CategoricalPullback (a0.app ⟨op T⟩).toFunctor
        (a0.app ⟨op T⟩).toFunctor :=
      ⟨wOf0 T (u₁ ≫ o), wOf0 T (u₂ ≫ o), βc⟩
    let pc := R0rep.pointOf c0c
    let rc : T ⟶ R0 := ε.inv.app (op T) pc
    have hpt : pt0 T rc = pc := by
      have h := congrArg (fun η => η.app (op T) pc) ε.inv_hom_id
      exact h
    have hrc_s : rc ≫ s = u₁ ≫ o := by
      calc rc ≫ s = R0rep.toSource.app (op T) pc := by
            rw [← hs_pt0 T rc, hpt]
        _ = und0 T c0c.fst := toSource_pointOf T c0c
        _ = u₁ ≫ o := rfl
    have hrc_t : rc ≫ t = u₂ ≫ o := by
      calc rc ≫ t = R0rep.toBase.app (op T) pc := by
            rw [← ht_pt0 T rc, hpt]
        _ = und0 T c0c.snd := toBase_pointOf T c0c
        _ = u₂ ≫ o := rfl
    obtain ⟨x, hxρ, hxs', hxt'⟩ := (hR T rc u₁ u₂ hrc_s hrc_t).exists
    refine ⟨ULift.up (Discrete.mk (show (yoneda.obj R).obj (op T) from x)), ⟨?_⟩⟩
    have eq1 : wOf T (x ≫ s') = c.fst :=
      eq_of_und_eq (by
        show und T (wOf T (x ≫ s')) = und T c.fst
        rw [und_wOf, hxs'])
    have eq2 : wOf T (x ≫ t') = c.snd :=
      eq_of_und_eq (by
        show und T (wOf T (x ≫ t')) = und T c.snd
        rw [und_wOf, hxt'])
    refine CategoricalPullback.mkIso (eqToIso eq1) (eqToIso eq2) ?_
    obtain ⟨e0⟩ := (R0rep.pointOf_eq_iff (c := c0c) (d := c0 T (x ≫ ρ))).mp (by
      show R0rep.pointOf c0c = R0rep.pointOf (c0 T (x ≫ ρ))
      rw [show R0rep.pointOf (c0 T (x ≫ ρ)) = pt0 T (x ≫ ρ) from
        R0rep.pointOf_objOf _]
      rw [hxρ, hpt])
    have ef : wOf0 T (u₁ ≫ o) = (c0 T (x ≫ ρ)).fst :=
      eq_of_und0_eq (und0_eq_of_hom e0.hom.fst)
    have es : wOf0 T (u₂ ≫ o) = (c0 T (x ≫ ρ)).snd :=
      eq_of_und0_eq (und0_eq_of_hom e0.hom.snd)
    have e0w := e0.hom.w
    have e0fst : e0.hom.fst = eqToHom ef := by exact Discrete.hom_eq
    have e0snd : e0.hom.snd = eqToHom es := by exact Discrete.hom_eq
    rw [e0fst, e0snd, eqToHom_map, eqToHom_map] at e0w
    have he1 : wOf0 T (u₁ ≫ o) = wOf0 T ((x ≫ s') ≫ o) :=
      congrArg (wOf0 T) (congrArg (· ≫ o) hxs').symm
    have he2 : wOf0 T (u₂ ≫ o) = wOf0 T ((x ≫ t') ≫ o) :=
      congrArg (wOf0 T) (congrArg (· ≫ o) hxt').symm
    have hβ : βOf T x =
        (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he1)).symm ≪≫
          ((eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) ef.symm)).symm ≪≫
            (c0 T (x ≫ ρ)).iso ≪≫
            (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) es.symm))) ≪≫
          (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2)) := by
      have h := βOf_spec T x (ef.symm.trans he1) (es.symm.trans he2)
      have e1 : congrArg ((a0.app ⟨op T⟩).toFunctor.obj) (ef.symm.trans he1) =
          (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) ef.symm).trans
            (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he1) := rfl
      have e2 : congrArg ((a0.app ⟨op T⟩).toFunctor.obj) (es.symm.trans he2) =
          (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) es.symm).trans
            (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2) := rfl
      rw [h, e1, e2,
        ← eqToIso_trans (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) ef.symm)
          (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he1),
        ← eqToIso_trans (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) es.symm)
          (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2)]
      apply Iso.ext
      simp [Category.assoc]
    have hθnat : ∀ {T : Scheme.{u}} {w₁ w₂ : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩}
        (φ : w₁ ⟶ w₂),
        ((a.vcomp ι).app ⟨op T⟩).toFunctor.map φ ≫ (θ T w₂).hom =
          (θ T w₁).hom ≫
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
              ⟨op T⟩).toFunctor.map φ :=
      fun φ => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Θ _)).hom.naturality φ
    have hθ1 : eqToHom (congrArg (((a.vcomp ι).app ⟨op T⟩).toFunctor.obj) eq1) ≫
        (θ T c.fst).hom =
        (θ T (wOf T (x ≫ s'))).hom ≫
          eqToHom (congrArg
            ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
              ⟨op T⟩).toFunctor.obj) eq1) :=
      (congrArg (· ≫ (θ T c.fst).hom)
        (eqToHom_map ((a.vcomp ι).app ⟨op T⟩).toFunctor eq1).symm).trans
        ((hθnat (eqToHom eq1)).trans
          (congrArg ((θ T (wOf T (x ≫ s'))).hom ≫ ·)
            (eqToHom_map
              ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
                ⟨op T⟩).toFunctor) eq1)))
    have hθ2 : eqToHom (congrArg (((a.vcomp ι).app ⟨op T⟩).toFunctor.obj) eq2) ≫
        (θ T c.snd).hom =
        (θ T (wOf T (x ≫ t'))).hom ≫
          eqToHom (congrArg
            ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
              ⟨op T⟩).toFunctor.obj) eq2) :=
      (congrArg (· ≫ (θ T c.snd).hom)
        (eqToHom_map ((a.vcomp ι).app ⟨op T⟩).toFunctor eq2).symm).trans
        ((hθnat (eqToHom eq2)).trans
          (congrArg ((θ T (wOf T (x ≫ t'))).hom ≫ ·)
            (eqToHom_map
              ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
                ⟨op T⟩).toFunctor) eq2)))
    apply (ff T).map_injective
    have hα : ((ι.app ⟨op T⟩).toFunctor.map
        ((Fwd (op T)).obj (ULift.up (Discrete.mk (show (yoneda.obj R).obj (op T) from x)))).iso.hom) =
        ((θ T (wOf T (x ≫ s'))) ≪≫ βOf T x ≪≫
          (θ T (wOf T (x ≫ t'))).symm).hom := by
      have hh := congrArg Iso.hom (mapIso_αOf T x)
      exact hh
    simp only [Functor.map_comp]
    rw [hα, hβ]
    have hmid : (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) ef.symm)).symm ≪≫
        (c0 T (x ≫ ρ)).iso ≪≫
        (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) es.symm)) = βc := by
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, Category.assoc]
      rw [← Category.assoc, e0w]
      simp [Category.assoc, eqToHom_trans]
      rfl
    rw [hmid]
    have hβciso : βc = (θ T c.fst).symm ≪≫
        ((ι.app ⟨op T⟩).toFunctor.mapIso c.iso) ≪≫ (θ T c.snd) := rfl
    rw [hβciso]
    have hcancel_gen : ∀ {X Y : (schemeStack U0).toSchPseudofunctor.obj ⟨op T⟩}
        (h : X = Y),
        eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) h) ≫
          eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) h.symm) = 𝟙 _ := by
      intro X Y h
      cases h
      simp
    have hseg : (θ T c.snd).hom ≫
        eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2) ≫
        (θ T (wOf T (x ≫ t'))).inv ≫
        eqToHom (congrArg ((ι.app ⟨op T⟩).toFunctor.obj)
          (congrArg ((a.app ⟨op T⟩).toFunctor.obj) eq2)) = 𝟙 _ := by
      have h2' : (θ T (wOf T (x ≫ t'))).inv ≫
          eqToHom (congrArg ((ι.app ⟨op T⟩).toFunctor.obj)
            (congrArg ((a.app ⟨op T⟩).toFunctor.obj) eq2)) =
          eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2).symm ≫
          (θ T c.snd).inv := by
        apply (cancel_epi ((θ T (wOf T (x ≫ t'))).hom)).mp
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]
        have h3 : eqToHom (congrArg ((ι.app ⟨op T⟩).toFunctor.obj)
              (congrArg ((a.app ⟨op T⟩).toFunctor.obj) eq2)) ≫
            (θ T c.snd).hom ≫ (θ T c.snd).inv =
          (θ T (wOf T (x ≫ t'))).hom ≫
            eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2.symm) ≫
            (θ T c.snd).inv :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (θ T c.snd).inv) hθ2).trans (Category.assoc _ _ _))
        have h3' : eqToHom (congrArg ((ι.app ⟨op T⟩).toFunctor.obj)
              (congrArg ((a.app ⟨op T⟩).toFunctor.obj) eq2)) =
            (θ T (wOf T (x ≫ t'))).hom ≫
              eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2.symm) ≫
              (θ T c.snd).inv :=
          calc eqToHom (congrArg ((ι.app ⟨op T⟩).toFunctor.obj)
                (congrArg ((a.app ⟨op T⟩).toFunctor.obj) eq2))
            = eqToHom (congrArg ((ι.app ⟨op T⟩).toFunctor.obj)
                (congrArg ((a.app ⟨op T⟩).toFunctor.obj) eq2)) ≫
                (θ T c.snd).hom ≫ (θ T c.snd).inv :=
              ((congrArg (eqToHom (congrArg ((ι.app ⟨op T⟩).toFunctor.obj)
                (congrArg ((a.app ⟨op T⟩).toFunctor.obj) eq2)) ≫ ·)
                (Iso.hom_inv_id (θ T c.snd))).trans (Category.comp_id _)).symm
          _ = _ := h3
        exact h3'
      calc (θ T c.snd).hom ≫
            eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2) ≫
            (θ T (wOf T (x ≫ t'))).inv ≫
            eqToHom (congrArg ((ι.app ⟨op T⟩).toFunctor.obj)
              (congrArg ((a.app ⟨op T⟩).toFunctor.obj) eq2))
          = (θ T c.snd).hom ≫
            eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2) ≫
            ((θ T (wOf T (x ≫ t'))).inv ≫
            eqToHom (congrArg ((ι.app ⟨op T⟩).toFunctor.obj)
              (congrArg ((a.app ⟨op T⟩).toFunctor.obj) eq2))) := rfl
        _ = (θ T c.snd).hom ≫
            eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2) ≫
            (eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2).symm ≫
            (θ T c.snd).inv) :=
          congrArg (fun f => (θ T c.snd).hom ≫
            eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2) ≫ f) h2'
        _ = (θ T c.snd).hom ≫
            (eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2) ≫
              eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2.symm)) ≫
            (θ T c.snd).inv :=
          congrArg ((θ T c.snd).hom ≫ ·) (Category.assoc _ _ _).symm
        _ = (θ T c.snd).hom ≫ (𝟙 _) ≫ (θ T c.snd).inv :=
          congrArg (fun f => (θ T c.snd).hom ≫ f ≫ (θ T c.snd).inv) (hcancel_gen he2)
        _ = 𝟙 _ :=
          (congrArg ((θ T c.snd).hom ≫ ·) (Category.id_comp _)).trans (Iso.hom_inv_id _)
    let A1' := (ι.app ⟨op T⟩).toFunctor.map ((a.app ⟨op T⟩).toFunctor.map (eqToIso eq1).hom)
    let A2' := (ι.app ⟨op T⟩).toFunctor.map ((a.app ⟨op T⟩).toFunctor.map (eqToIso eq2).hom)
    let C := (ι.app ⟨op T⟩).toFunctor.map c.iso.hom
    let F1eq1 := eqToHom (congrArg (((a.vcomp ι).app ⟨op T⟩).toFunctor.obj) eq1)
    let F2eq1 := eqToHom (congrArg
      ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
        ⟨op T⟩).toFunctor.obj) eq1)
    let θ1h := (θ T (wOf T (x ≫ s'))).hom
    let θ2i := (θ T (wOf T (x ≫ t'))).inv
    let θfsth := (θ T c.fst).hom
    let θfstinv := (θ T c.fst).inv
    let θsndh := (θ T c.snd).hom
    let he2h := (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2)).hom
    have hA1 : A1' = F1eq1 :=
      (congrArg ((ι.app ⟨op T⟩).toFunctor.map)
        (eqToHom_map ((a.app ⟨op T⟩).toFunctor) eq1)).trans
        (eqToHom_map ((ι.app ⟨op T⟩).toFunctor)
          (congrArg ((a.app ⟨op T⟩).toFunctor.obj) eq1))
    have hA2 : A2' = eqToHom (congrArg ((ι.app ⟨op T⟩).toFunctor.obj)
        (congrArg ((a.app ⟨op T⟩).toFunctor.obj) eq2)) :=
      (congrArg ((ι.app ⟨op T⟩).toFunctor.map)
        (eqToHom_map ((a.app ⟨op T⟩).toFunctor) eq2)).trans
        (eqToHom_map ((ι.app ⟨op T⟩).toFunctor)
          (congrArg ((a.app ⟨op T⟩).toFunctor.obj) eq2))
    have hseg' : θsndh ≫ he2h ≫ θ2i ≫ A2' = 𝟙 _ :=
      (congrArg (fun f => θsndh ≫
        eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2) ≫ θ2i ≫ f) hA2).trans
        hseg
    have hCseg : C = C ≫ θsndh ≫ he2h ≫ θ2i ≫ A2' :=
      ((congrArg (C ≫ ·) hseg').trans (Category.comp_id C)).symm
    have s1 : A1' ≫ C = A1' ≫ θfsth ≫ θfstinv ≫ C :=
      congrArg (A1' ≫ ·) (Iso.hom_inv_id_assoc (θ T c.fst) C).symm
    have s2 : A1' ≫ θfsth ≫ θfstinv ≫ C =
        A1' ≫ θfsth ≫ θfstinv ≫ C ≫ θsndh ≫ he2h ≫ θ2i ≫ A2' :=
      congrArg (fun f => A1' ≫ θfsth ≫ θfstinv ≫ f) hCseg
    have s3 : A1' ≫ θfsth ≫ θfstinv ≫ C ≫ θsndh ≫ he2h ≫ θ2i ≫ A2' =
        F1eq1 ≫ θfsth ≫ θfstinv ≫ C ≫ θsndh ≫ he2h ≫ θ2i ≫ A2' :=
      congrArg (fun f => f ≫ θfsth ≫ θfstinv ≫ C ≫ θsndh ≫ he2h ≫ θ2i ≫ A2') hA1
    have s4 : F1eq1 ≫ θfsth ≫ θfstinv ≫ C ≫ θsndh ≫ he2h ≫ θ2i ≫ A2' =
        θ1h ≫ F2eq1 ≫ θfstinv ≫ C ≫ θsndh ≫ he2h ≫ θ2i ≫ A2' :=
      (Category.assoc F1eq1 θfsth
        (θfstinv ≫ C ≫ θsndh ≫ he2h ≫ θ2i ≫ A2')).symm.trans
        ((congrArg (· ≫ θfstinv ≫ C ≫ θsndh ≫ he2h ≫ θ2i ≫ A2') hθ1).trans
          (Category.assoc θ1h F2eq1
            (θfstinv ≫ C ≫ θsndh ≫ he2h ≫ θ2i ≫ A2')))
    have s5 : θ1h ≫ F2eq1 ≫ θfstinv ≫ C ≫ θsndh ≫ he2h ≫ θ2i ≫ A2' =
        θ1h ≫ F2eq1 ≫ θfstinv ≫ (C ≫ θsndh) ≫ he2h ≫ θ2i ≫ A2' :=
      congrArg (fun f => θ1h ≫ F2eq1 ≫ θfstinv ≫ f) (Category.assoc _ _ _).symm
    have s6 : θ1h ≫ F2eq1 ≫ θfstinv ≫ (C ≫ θsndh) ≫ he2h ≫ θ2i ≫ A2' =
        θ1h ≫ F2eq1 ≫ ((θfstinv ≫ (C ≫ θsndh)) ≫ he2h ≫ θ2i ≫ A2') :=
      congrArg (fun f => θ1h ≫ F2eq1 ≫ f) (Category.assoc _ _ _).symm
    have s7 : θ1h ≫ F2eq1 ≫ ((θfstinv ≫ (C ≫ θsndh)) ≫ he2h ≫ θ2i ≫ A2') =
        θ1h ≫ F2eq1 ≫ (((θfstinv ≫ (C ≫ θsndh)) ≫ he2h) ≫ θ2i ≫ A2') :=
      congrArg (fun f => θ1h ≫ F2eq1 ≫ f) (Category.assoc _ _ _).symm
    have s8 : θ1h ≫ F2eq1 ≫ (((θfstinv ≫ (C ≫ θsndh)) ≫ he2h) ≫ θ2i ≫ A2') =
        θ1h ≫ F2eq1 ≫ (((θfstinv ≫ (C ≫ θsndh)) ≫ he2h) ≫ (θ2i ≫ A2')) :=
      rfl
    have s9 : θ1h ≫ F2eq1 ≫ (((θfstinv ≫ (C ≫ θsndh)) ≫ he2h) ≫ (θ2i ≫ A2')) =
        θ1h ≫ ((F2eq1 ≫ ((θfstinv ≫ (C ≫ θsndh)) ≫ he2h)) ≫ (θ2i ≫ A2')) :=
      congrArg (θ1h ≫ ·) (Category.assoc _ _ _).symm
    have s10 : θ1h ≫ ((F2eq1 ≫ ((θfstinv ≫ (C ≫ θsndh)) ≫ he2h)) ≫ (θ2i ≫ A2')) =
        (θ1h ≫ ((F2eq1 ≫ ((θfstinv ≫ (C ≫ θsndh)) ≫ he2h)) ≫ θ2i)) ≫ A2' :=
      (congrArg (θ1h ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm
    have s11 : (θ1h ≫ ((F2eq1 ≫ ((θfstinv ≫ (C ≫ θsndh)) ≫ he2h)) ≫ θ2i)) ≫ A2' =
        ((θ T (wOf T (x ≫ s'))) ≪≫
          (((eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he1)).symm ≪≫
            (((θ T c.fst).symm ≪≫
                ((ι.app ⟨op T⟩).toFunctor.mapIso c.iso) ≪≫ (θ T c.snd)) ≪≫
              (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he2)))) ≪≫
          (θ T (wOf T (x ≫ t'))).symm)).hom ≫
        (ι.app ⟨op T⟩).toFunctor.map ((a.app ⟨op T⟩).toFunctor.map (eqToIso eq2).hom) := by
      show (θ1h ≫ ((F2eq1 ≫ ((θfstinv ≫ (C ≫ θsndh)) ≫ he2h)) ≫ θ2i)) ≫ A2' =
        (θ1h ≫ ((eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he1).symm ≫
          ((θfstinv ≫ (C ≫ θsndh)) ≫ he2h)) ≫ θ2i)) ≫ A2'
      exact congrArg (fun f => (θ1h ≫ ((f ≫ ((θfstinv ≫ (C ≫ θsndh)) ≫ he2h)) ≫ θ2i)) ≫ A2')
        (congrArg eqToHom (rfl :
          congrArg ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
              ⟨op T⟩).toFunctor.obj) eq1 =
            (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) he1).symm))
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans
      (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans s11)))))))))
  have hθnat : ∀ {T : Scheme.{u}} {w₁ w₂ : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩}
      (φ : w₁ ⟶ w₂),
      ((a.vcomp ι).app ⟨op T⟩).toFunctor.map φ ≫ (θ T w₂).hom =
        (θ T w₁).hom ≫
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
            ⟨op T⟩).toFunctor.map φ :=
    fun φ => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Θ _)).hom.naturality φ
  have hβex : ∀ (T : Scheme.{u}) (x : T ⟶ R),
      ∃ (e1 : (c0 T (x ≫ ρ)).fst = wOf0 T ((x ≫ s') ≫ o))
        (e2 : (c0 T (x ≫ ρ)).snd = wOf0 T ((x ≫ t') ≫ o)),
        βOf T x = (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e1)).symm ≪≫
          (c0 T (x ≫ ρ)).iso ≪≫
          (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e2)) := by
    intro T x
    have e1 : (c0 T (x ≫ ρ)).fst = wOf0 T ((x ≫ s') ≫ o) :=
      eq_of_und0_eq (by
        rw [und0_fst_c0, und0_wOf0]
        calc (x ≫ ρ) ≫ s = x ≫ (ρ ≫ s) := Category.assoc _ _ _
          _ = x ≫ (s' ≫ o) := by rw [hρs]
          _ = (x ≫ s') ≫ o := (Category.assoc _ _ _).symm)
    have e2 : (c0 T (x ≫ ρ)).snd = wOf0 T ((x ≫ t') ≫ o) :=
      eq_of_und0_eq (by
        rw [und0_snd_c0, und0_wOf0]
        calc (x ≫ ρ) ≫ t = x ≫ (ρ ≫ t) := Category.assoc _ _ _
          _ = x ≫ (t' ≫ o) := by rw [hρt]
          _ = (x ≫ t') ≫ o := (Category.assoc _ _ _).symm)
    exact ⟨e1, e2, βOf_spec T x e1 e2⟩
  have hθrestr : ∀ {T T' : Scheme.{u}} (v : T' ⟶ T)
      (w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      (Bicategory.whiskerLeft ((schemeStack U).toSchPseudofunctor.map v.op.toLoc)
          (Θ.inv.as.app ⟨op T'⟩) ≫
        (((a.vcomp ι).naturality v.op.toLoc).hom)).toNatTrans.app w =
      ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).naturality
          v.op.toLoc).hom ≫
        Bicategory.whiskerRight (Θ.inv.as.app ⟨op T⟩)
          (W0.toSchPseudofunctor.map v.op.toLoc)).toNatTrans.app w := by
    intro T T' v w
    exact congrArg (fun η => η.toNatTrans.app w) (Θ.inv.as.naturality v.op.toLoc)
  have hFwdFull : ∀ (b : Scheme.{u}ᵒᵖ), (Fwd b).Full := by
    intro b
    obtain ⟨T⟩ := b
    refine ⟨fun {x y} φ => ?_⟩
    have hxy : x = y := by
      apply ULift.ext
      apply Discrete.ext
      exact finiteInertia_sliceRestrictedSpaceRep_full W0 W U0 a0 U o R0rep R0 ε s t
        hs ht ι a R ρ s' t' hρs hρt hR θ hθnat βOf hβex αOf mapIso_αOf T
        (Pseudofunctor.ofPresheaf.objEquiv (op T) x)
        (Pseudofunctor.ofPresheaf.objEquiv (op T) y) φ
    exact ⟨eqToHom hxy, by
      apply CategoricalPullback.hom_ext <;> exact Discrete.hom_eq⟩
  have hFwdFaithful : ∀ (b : Scheme.{u}ᵒᵖ), (Fwd b).Faithful := by
    intro b
    exact ⟨fun {x y} φ ψ _ => Discrete.hom_eq⟩
  have hFwdEquiv : ∀ (b : Scheme.{u}ᵒᵖ), (Fwd b).IsEquivalence := by
    intro b
    haveI := hFwdFaithful b
    haveI := hFwdFull b
    haveI := hFwdEssSurj b
    exact {}
  have hFwdNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj R)).map v.toLoc).toFunctor ⋙ Fwd b' ≅
        Fwd b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a a v := by
    intro b b' v
    obtain ⟨T⟩ := b
    obtain ⟨T'⟩ := b'
    refine NatIso.ofComponents (fun xdom => ?_) (fun {xdom ydom} φ => by
      apply CategoricalPullback.hom_ext <;> exact Discrete.hom_eq)
    refine CategoricalPullback.mkIso (eqToIso ?_) (eqToIso ?_) ?_
    · exact congrArg (wOf T')
        (Category.assoc v.unop (Pseudofunctor.ofPresheaf.objEquiv (op T) xdom) s').symm
    · exact congrArg (wOf T')
        (Category.assoc v.unop (Pseudofunctor.ofPresheaf.objEquiv (op T) xdom) t').symm
    · exact finiteInertia_sliceRestrictedSpaceRep_nat W0 W U0 a0 U o R0rep R0 ε s t
        hs ht ι a hff R ρ s' t' hρs hρt θ hθnat Θ (fun _ _ => rfl) hθrestr βOf hβex αOf mapIso_αOf v.unop
        (Pseudofunctor.ofPresheaf.objEquiv (op T) xdom)
  let Rrep : SpaceRep a a :=
    { space := yoneda.obj R
      isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj R
      equiv := Fwd
      isEquivalence := hFwdEquiv
      naturality := fun v => hFwdNat v }
  refine ⟨Rrep, Iso.refl _, ?_, ?_⟩
  · ext b x
    change Rrep.toSource.app b x = x ≫ s'
    rw [SpaceRep.toSource_app]
    rfl
  · ext b x
    change Rrep.toBase.app b x = x ≫ t'
    rw [SpaceRep.toBase_app]
    rfl

end HodgeAtoms.Stack
