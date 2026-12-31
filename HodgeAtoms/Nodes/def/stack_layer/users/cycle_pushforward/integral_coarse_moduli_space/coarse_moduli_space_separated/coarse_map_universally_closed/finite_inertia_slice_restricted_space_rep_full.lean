module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Fullness step for the restricted representation: given the comparison isomorphisms
`θ` between `a` followed by `ι` and `o` followed by `a0`, natural in the scheme-stack
fibre, the isomorphisms `βOf` coming from the representation `R0rep`, and the resulting
isomorphisms `αOf` in `W` whose image under `ι` is `θ ≪≫ βOf ≪≫ θ.symm`, a morphism in
the 2-fibre product of `a` with itself between the objects attached to `mx` and `my`
forces `mx = my`: its first two components give the same source and target maps to `U`,
and compatibility with the isomorphisms, transported through `ι`, `θ` and the
representation, gives the same map to `R0`, whence the universal property of `R` gives
equality. -/
@[blueprint "finite_inertia_slice_restricted_space_rep_full"]
theorem finiteInertia_sliceRestrictedSpaceRep_full (W0 W : StackInGroupoids.{u})
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (U : Scheme.{u}) (o : U ⟶ U0)
    (R0rep : SpaceRep a0 a0) (R0 : Scheme.{u})
    (ε : yoneda.obj R0 ≅ R0rep.space) (s t : R0 ⟶ U0)
    (hs : ε.hom ≫ R0rep.toSource = yoneda.map s)
    (ht : ε.hom ≫ R0rep.toBase = yoneda.map t)
    (ι : StackInGroupoids.Hom W W0)
    (a : StackInGroupoids.Hom (schemeStack U) W)
    (R : Scheme.{u}) (ρ : R ⟶ R0) (s' t' : R ⟶ U)
    (hρs : ρ ≫ s = s' ≫ o) (hρt : ρ ≫ t = t' ≫ o)
    (hR : ∀ (T : Scheme.{u}) (r : T ⟶ R0) (u₁ u₂ : T ⟶ U),
      r ≫ s = u₁ ≫ o → r ≫ t = u₂ ≫ o →
      ∃! w : T ⟶ R, w ≫ ρ = r ∧ w ≫ s' = u₁ ∧ w ≫ t' = u₂)
    (θ : ∀ (T : Scheme.{u}) (w : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      ((ι.app ⟨op T⟩).toFunctor.obj ((a.app ⟨op T⟩).toFunctor.obj w)) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj w)
    (hθnat : ∀ {T : Scheme.{u}} {w₁ w₂ : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩}
        (φ : w₁ ⟶ w₂),
        ((a.vcomp ι).app ⟨op T⟩).toFunctor.map φ ≫ (θ T w₂).hom =
          (θ T w₁).hom ≫
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
              ⟨op T⟩).toFunctor.map φ)
    (βOf : ∀ (T : Scheme.{u}) (x : T ⟶ R),
      (a0.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk ((x ≫ s') ≫ o))) ≅
        (a0.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk ((x ≫ t') ≫ o))))
    (hβ : ∀ (T : Scheme.{u}) (x : T ⟶ R),
      ∃ (e1 : (R0rep.objOf (ε.hom.app (op T)
          (show (yoneda.obj R0).obj (op T) from x ≫ ρ))).fst =
          ULift.up (Discrete.mk ((x ≫ s') ≫ o)))
        (e2 : (R0rep.objOf (ε.hom.app (op T)
          (show (yoneda.obj R0).obj (op T) from x ≫ ρ))).snd =
          ULift.up (Discrete.mk ((x ≫ t') ≫ o))),
        βOf T x =
          (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e1)).symm ≪≫
            (R0rep.objOf (ε.hom.app (op T)
              (show (yoneda.obj R0).obj (op T) from x ≫ ρ))).iso ≪≫
            (eqToIso (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e2)))
    (αOf : ∀ (T : Scheme.{u}) (x : T ⟶ R),
      (a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (x ≫ s'))) ≅
        (a.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (x ≫ t'))))
    (hα : ∀ (T : Scheme.{u}) (x : T ⟶ R),
      ((ι.app ⟨op T⟩).toFunctor.mapIso (αOf T x)) =
        (θ T (ULift.up (Discrete.mk (x ≫ s')))) ≪≫ βOf T x ≪≫
          (θ T (ULift.up (Discrete.mk (x ≫ t')))).symm) :
    ∀ (T : Scheme.{u}) (mx my : T ⟶ R),
      ((⟨ULift.up (Discrete.mk (mx ≫ s')), ULift.up (Discrete.mk (mx ≫ t')),
          αOf T mx⟩ :
        CategoricalPullback (a.app ⟨op T⟩).toFunctor (a.app ⟨op T⟩).toFunctor) ⟶
        (⟨ULift.up (Discrete.mk (my ≫ s')), ULift.up (Discrete.mk (my ≫ t')),
          αOf T my⟩ :
        CategoricalPullback (a.app ⟨op T⟩).toFunctor (a.app ⟨op T⟩).toFunctor)) →
      mx = my := by
  intro T mx my φ
  have hs' : mx ≫ s' = my ≫ s' :=
    Pseudofunctor.ofPresheaf.eq_of_hom φ.fst
  have ht' : mx ≫ t' = my ≫ t' :=
    Pseudofunctor.ofPresheaf.eq_of_hom φ.snd
  have hfst_eq : φ.fst =
      eqToHom (congrArg (fun u : T ⟶ U => ULift.up (Discrete.mk u)) hs') :=
    Discrete.hom_eq
  have hsnd_eq : φ.snd =
      eqToHom (congrArg (fun u : T ⟶ U => ULift.up (Discrete.mk u)) ht') :=
    Discrete.hom_eq
  have hF2fst : (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
        ⟨op T⟩).toFunctor.map φ.fst =
      eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj)
        (congrArg (fun u : T ⟶ U => ULift.up (Discrete.mk (u ≫ o))) hs')) := by
    rw [hfst_eq]
    exact eqToHom_map _ _
  have hF2snd : (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
        ⟨op T⟩).toFunctor.map φ.snd =
      eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj)
        (congrArg (fun u : T ⟶ U => ULift.up (Discrete.mk (u ≫ o))) ht')) := by
    rw [hsnd_eq]
    exact eqToHom_map _ _
  have hθ1 : (ι.app ⟨op T⟩).toFunctor.map ((a.app ⟨op T⟩).toFunctor.map φ.fst) ≫
        (θ T (ULift.up (Discrete.mk (my ≫ s')))).hom =
      (θ T (ULift.up (Discrete.mk (mx ≫ s')))).hom ≫
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
          ⟨op T⟩).toFunctor.map φ.fst :=
    hθnat φ.fst
  have hθ2 : (ι.app ⟨op T⟩).toFunctor.map ((a.app ⟨op T⟩).toFunctor.map φ.snd) ≫
        (θ T (ULift.up (Discrete.mk (my ≫ t')))).hom =
      (θ T (ULift.up (Discrete.mk (mx ≫ t')))).hom ≫
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
          ⟨op T⟩).toFunctor.map φ.snd :=
    hθnat φ.snd
  have hαx : (ι.app ⟨op T⟩).toFunctor.map (αOf T mx).hom =
      (θ T (ULift.up (Discrete.mk (mx ≫ s')))).hom ≫ (βOf T mx).hom ≫
        (θ T (ULift.up (Discrete.mk (mx ≫ t')))).inv :=
    congrArg Iso.hom (hα T mx)
  have hαy : (ι.app ⟨op T⟩).toFunctor.map (αOf T my).hom =
      (θ T (ULift.up (Discrete.mk (my ≫ s')))).hom ≫ (βOf T my).hom ≫
        (θ T (ULift.up (Discrete.mk (my ≫ t')))).inv :=
    congrArg Iso.hom (hα T my)
  have hιw : (ι.app ⟨op T⟩).toFunctor.map ((a.app ⟨op T⟩).toFunctor.map φ.fst) ≫
        (ι.app ⟨op T⟩).toFunctor.map (αOf T my).hom =
      (ι.app ⟨op T⟩).toFunctor.map (αOf T mx).hom ≫
        (ι.app ⟨op T⟩).toFunctor.map ((a.app ⟨op T⟩).toFunctor.map φ.snd) := by
    have h := congrArg ((ι.app ⟨op T⟩).toFunctor.map) φ.w
    simpa only [Functor.map_comp] using h
  rw [hαx, hαy] at hιw
  have hθt : (θ T (ULift.up (Discrete.mk (mx ≫ t')))).inv ≫
        (ι.app ⟨op T⟩).toFunctor.map ((a.app ⟨op T⟩).toFunctor.map φ.snd) =
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
          ⟨op T⟩).toFunctor.map φ.snd ≫
        (θ T (ULift.up (Discrete.mk (my ≫ t')))).inv := by
    apply (cancel_mono (θ T (ULift.up (Discrete.mk (my ≫ t')))).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hθ2]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hβeq : (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
          ⟨op T⟩).toFunctor.map φ.fst ≫ (βOf T my).hom =
      (βOf T mx).hom ≫
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
          ⟨op T⟩).toFunctor.map φ.snd := by
    apply (cancel_epi (θ T (ULift.up (Discrete.mk (mx ≫ s')))).hom).mp
    apply (cancel_mono (θ T (ULift.up (Discrete.mk (my ≫ t')))).inv).mp
    calc ((θ T (ULift.up (Discrete.mk (mx ≫ s')))).hom ≫
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
            ⟨op T⟩).toFunctor.map φ.fst ≫ (βOf T my).hom) ≫
          (θ T (ULift.up (Discrete.mk (my ≫ t')))).inv
        = (((θ T (ULift.up (Discrete.mk (mx ≫ s')))).hom ≫
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
            ⟨op T⟩).toFunctor.map φ.fst) ≫ (βOf T my).hom) ≫
          (θ T (ULift.up (Discrete.mk (my ≫ t')))).inv :=
          congrArg (fun f => f ≫ (θ T (ULift.up (Discrete.mk (my ≫ t')))).inv)
            (Category.assoc _ _ _).symm
      _ = (((ι.app ⟨op T⟩).toFunctor.map ((a.app ⟨op T⟩).toFunctor.map φ.fst) ≫
          (θ T (ULift.up (Discrete.mk (my ≫ s')))).hom) ≫ (βOf T my).hom) ≫
          (θ T (ULift.up (Discrete.mk (my ≫ t')))).inv :=
          congrArg (fun f => (f ≫ (βOf T my).hom) ≫
            (θ T (ULift.up (Discrete.mk (my ≫ t')))).inv) hθ1.symm
      _ = ((ι.app ⟨op T⟩).toFunctor.map ((a.app ⟨op T⟩).toFunctor.map φ.fst) ≫
          (θ T (ULift.up (Discrete.mk (my ≫ s')))).hom) ≫
          ((βOf T my).hom ≫ (θ T (ULift.up (Discrete.mk (my ≫ t')))).inv) :=
          Category.assoc _ _ _
      _ = (ι.app ⟨op T⟩).toFunctor.map ((a.app ⟨op T⟩).toFunctor.map φ.fst) ≫
          ((θ T (ULift.up (Discrete.mk (my ≫ s')))).hom ≫
          ((βOf T my).hom ≫ (θ T (ULift.up (Discrete.mk (my ≫ t')))).inv)) :=
          Category.assoc _ _ _
      _ = ((θ T (ULift.up (Discrete.mk (mx ≫ s')))).hom ≫
          ((βOf T mx).hom ≫ (θ T (ULift.up (Discrete.mk (mx ≫ t')))).inv)) ≫
          (ι.app ⟨op T⟩).toFunctor.map ((a.app ⟨op T⟩).toFunctor.map φ.snd) :=
          hιw
      _ = (θ T (ULift.up (Discrete.mk (mx ≫ s')))).hom ≫
          (((βOf T mx).hom ≫ (θ T (ULift.up (Discrete.mk (mx ≫ t')))).inv) ≫
          (ι.app ⟨op T⟩).toFunctor.map ((a.app ⟨op T⟩).toFunctor.map φ.snd)) :=
          Category.assoc _ _ _
      _ = (θ T (ULift.up (Discrete.mk (mx ≫ s')))).hom ≫
          ((βOf T mx).hom ≫
          ((θ T (ULift.up (Discrete.mk (mx ≫ t')))).inv ≫
          (ι.app ⟨op T⟩).toFunctor.map ((a.app ⟨op T⟩).toFunctor.map φ.snd))) :=
          congrArg (fun f => (θ T (ULift.up (Discrete.mk (mx ≫ s')))).hom ≫ f)
            (Category.assoc _ _ _)
      _ = (θ T (ULift.up (Discrete.mk (mx ≫ s')))).hom ≫
          ((βOf T mx).hom ≫
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
            ⟨op T⟩).toFunctor.map φ.snd ≫
          (θ T (ULift.up (Discrete.mk (my ≫ t')))).inv)) :=
          congrArg (fun f => (θ T (ULift.up (Discrete.mk (mx ≫ s')))).hom ≫
            ((βOf T mx).hom ≫ f)) hθt
      _ = (θ T (ULift.up (Discrete.mk (mx ≫ s')))).hom ≫
          (((βOf T mx).hom ≫
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
            ⟨op T⟩).toFunctor.map φ.snd) ≫
          (θ T (ULift.up (Discrete.mk (my ≫ t')))).inv) :=
          congrArg (fun f => (θ T (ULift.up (Discrete.mk (mx ≫ s')))).hom ≫ f)
            (Category.assoc _ _ _).symm
      _ = ((θ T (ULift.up (Discrete.mk (mx ≫ s')))).hom ≫ (βOf T mx).hom ≫
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp a0).app
            ⟨op T⟩).toFunctor.map φ.snd) ≫
          (θ T (ULift.up (Discrete.mk (my ≫ t')))).inv :=
          (Category.assoc _ _ _).symm
  obtain ⟨e1x, e2x, hβx⟩ := hβ T mx
  obtain ⟨e1y, e2y, hβy⟩ := hβ T my
  rw [hF2fst, hF2snd, congrArg Iso.hom hβx, congrArg Iso.hom hβy] at hβeq
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, Category.assoc] at hβeq
  have ef : (R0rep.objOf (ε.hom.app (op T)
          (show (yoneda.obj R0).obj (op T) from mx ≫ ρ))).fst =
        (R0rep.objOf (ε.hom.app (op T)
          (show (yoneda.obj R0).obj (op T) from my ≫ ρ))).fst :=
    e1x.trans ((congrArg (fun u : T ⟶ U => ULift.up (Discrete.mk (u ≫ o))) hs').trans
      e1y.symm)
  have es : (R0rep.objOf (ε.hom.app (op T)
          (show (yoneda.obj R0).obj (op T) from mx ≫ ρ))).snd =
        (R0rep.objOf (ε.hom.app (op T)
          (show (yoneda.obj R0).obj (op T) from my ≫ ρ))).snd :=
    e2x.trans ((congrArg (fun u : T ⟶ U => ULift.up (Discrete.mk (u ≫ o))) ht').trans
      e2y.symm)
  have hce1 : congrArg ((a0.app ⟨op T⟩).toFunctor.obj) ef =
      (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e1x).trans
        ((congrArg ((a0.app ⟨op T⟩).toFunctor.obj)
            (congrArg (fun u : T ⟶ U => ULift.up (Discrete.mk (u ≫ o))) hs')).trans
          (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e1y).symm) := rfl
  have hce2 : congrArg ((a0.app ⟨op T⟩).toFunctor.obj) es =
      (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e2x).trans
        ((congrArg ((a0.app ⟨op T⟩).toFunctor.obj)
            (congrArg (fun u : T ⟶ U => ULift.up (Discrete.mk (u ≫ o))) ht')).trans
          (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e2y).symm) := rfl
  have hcompat : (a0.app ⟨op T⟩).toFunctor.map (eqToIso ef).hom ≫
        (R0rep.objOf (ε.hom.app (op T)
          (show (yoneda.obj R0).obj (op T) from my ≫ ρ))).iso.hom =
      (R0rep.objOf (ε.hom.app (op T)
          (show (yoneda.obj R0).obj (op T) from mx ≫ ρ))).iso.hom ≫
        (a0.app ⟨op T⟩).toFunctor.map (eqToIso es).hom := by
    simp only [eqToIso.hom, eqToHom_map]
    set E1x := eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e1x) with hE1x
    set ES := eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj)
      (congrArg (fun u : T ⟶ U => ULift.up (Discrete.mk (u ≫ o))) hs')) with hES
    set E1yS := eqToHom ((congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e1y).symm) with hE1yS
    set E1xS := eqToHom ((congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e1x).symm) with hE1xS
    set E2x := eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e2x) with hE2x
    set ET := eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj)
      (congrArg (fun u : T ⟶ U => ULift.up (Discrete.mk (u ≫ o))) ht')) with hET
    set E2y := eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e2y) with hE2y
    set E2yS := eqToHom ((congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e2y).symm) with hE2yS
    set objYh := (R0rep.objOf (ε.hom.app (op T)
      (show (yoneda.obj R0).obj (op T) from my ≫ ρ))).iso.hom with hobjYh
    set objXh := (R0rep.objOf (ε.hom.app (op T)
      (show (yoneda.obj R0).obj (op T) from mx ≫ ρ))).iso.hom with hobjXh
    have hcc1 : E1x ≫ E1xS = 𝟙 _ :=
      (eqToHom_trans _ _).trans
        ((congrArg eqToHom
          (rfl : (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e1x).trans
            (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e1x).symm = rfl)).trans
          (eqToHom_refl _ _))
    have hcc2' : E2y ≫ E2yS = 𝟙 _ :=
      (eqToHom_trans _ _).trans
        ((congrArg eqToHom
          (rfl : (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e2y).trans
            (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) e2y).symm = rfl)).trans
          (eqToHom_refl _ _))
    calc eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) ef) ≫ objYh
        = (E1x ≫ (ES ≫ E1yS)) ≫ objYh :=
          congrArg (fun f => f ≫ objYh)
            ((eqToHom_trans _ _).symm.trans
              (congrArg (fun f => E1x ≫ f) (eqToHom_trans _ _).symm))
      _ = E1x ≫ ((ES ≫ E1yS) ≫ objYh) := Category.assoc _ _ _
      _ = E1x ≫ (ES ≫ (E1yS ≫ objYh)) :=
          congrArg (fun f => E1x ≫ f) (Category.assoc _ _ _)
      _ = E1x ≫ (ES ≫ (E1yS ≫ (objYh ≫ (E2y ≫ E2yS)))) :=
          congrArg (fun f => E1x ≫ (ES ≫ (E1yS ≫ f)))
            ((Category.comp_id _).symm.trans
              (congrArg (fun f => objYh ≫ f) hcc2'.symm))
      _ = E1x ≫ (ES ≫ (E1yS ≫ ((objYh ≫ E2y) ≫ E2yS))) :=
          congrArg (fun f => E1x ≫ (ES ≫ (E1yS ≫ f))) (Category.assoc _ _ _).symm
      _ = E1x ≫ ((ES ≫ (E1yS ≫ (objYh ≫ E2y))) ≫ E2yS) :=
          congrArg (fun f => E1x ≫ f)
            ((congrArg (fun f => ES ≫ f) (Category.assoc _ _ _).symm).trans
              (Category.assoc _ _ _).symm)
      _ = E1x ≫ (((E1xS ≫ (objXh ≫ E2x)) ≫ ET) ≫ E2yS) :=
          congrArg (fun f => E1x ≫ (f ≫ E2yS)) hβeq
      _ = E1x ≫ ((E1xS ≫ (objXh ≫ E2x)) ≫ (ET ≫ E2yS)) :=
          congrArg (fun f => E1x ≫ f) (Category.assoc _ _ _)
      _ = E1x ≫ (E1xS ≫ ((objXh ≫ E2x) ≫ (ET ≫ E2yS))) :=
          congrArg (fun f => E1x ≫ f) (Category.assoc _ _ _)
      _ = ((E1x ≫ E1xS) ≫ ((objXh ≫ E2x) ≫ (ET ≫ E2yS))) :=
          (Category.assoc _ _ _).symm
      _ = (objXh ≫ E2x) ≫ (ET ≫ E2yS) :=
          (congrArg (fun f => f ≫ ((objXh ≫ E2x) ≫ (ET ≫ E2yS))) hcc1).trans
            (Category.id_comp _)
      _ = objXh ≫ (E2x ≫ (ET ≫ E2yS)) := Category.assoc _ _ _
      _ = objXh ≫ eqToHom (congrArg ((a0.app ⟨op T⟩).toFunctor.obj) es) :=
          congrArg (fun f => objXh ≫ f)
            ((congrArg (fun f => E2x ≫ f) (eqToHom_trans _ _)).trans
              (eqToHom_trans _ _))
  have hiso : (R0rep.objOf (ε.hom.app (op T)
          (show (yoneda.obj R0).obj (op T) from mx ≫ ρ))) ≅
        (R0rep.objOf (ε.hom.app (op T)
          (show (yoneda.obj R0).obj (op T) from my ≫ ρ))) :=
    CategoricalPullback.mkIso (eqToIso ef) (eqToIso es) hcompat
  have hpt : (ε.hom.app (op T) (show (yoneda.obj R0).obj (op T) from mx ≫ ρ)) =
      (ε.hom.app (op T) (show (yoneda.obj R0).obj (op T) from my ≫ ρ)) := by
    have h := (R0rep.pointOf_eq_iff).mpr ⟨hiso⟩
    rwa [R0rep.pointOf_objOf, R0rep.pointOf_objOf] at h
  have hρeq : mx ≫ ρ = my ≫ ρ := by
    have h := congrArg (ε.inv.app (op T)) hpt
    simpa using h
  obtain ⟨w, -, huniq⟩ := hR T (mx ≫ ρ) (mx ≫ s') (mx ≫ t')
    (by calc (mx ≫ ρ) ≫ s = mx ≫ (ρ ≫ s) := Category.assoc _ _ _
          _ = mx ≫ (s' ≫ o) := by rw [hρs]
          _ = (mx ≫ s') ≫ o := (Category.assoc _ _ _).symm)
    (by calc (mx ≫ ρ) ≫ t = mx ≫ (ρ ≫ t) := Category.assoc _ _ _
          _ = mx ≫ (t' ≫ o) := by rw [hρt]
          _ = (mx ≫ t') ≫ o := (Category.assoc _ _ _).symm)
  exact (huniq mx ⟨rfl, rfl, rfl⟩).trans (huniq my ⟨hρeq.symm, hs'.symm, ht'.symm⟩).symm

end HodgeAtoms.Stack
