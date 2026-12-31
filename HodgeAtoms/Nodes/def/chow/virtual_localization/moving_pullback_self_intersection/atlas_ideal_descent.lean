module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_atlas_reduced_dimension.closed_substack_of_ideal_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_order_reflection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app

/-!
# Descending a closed substack from an ideal on an étale atlas

Given a representable étale surjective atlas `π : h_A ⟶ X` and an ideal sheaf `J` on `A`,
whose pullbacks along any two maps to `A` that become isomorphic in `X` agree, there is a
closed substack of `X` cut out by `J` on the atlas.  Membership of an object over a scheme
`S` is tested on any étale surjective lift `(p : U ⟶ S, v : U ⟶ A)`.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An ideal sheaf on an étale surjective atlas `π : h_A ⟶ X`, compatible on all pairs of maps
that become isomorphic in `X`, descends to a closed substack of `X`.  Membership of an object
`x` over a scheme `S` is tested on any étale surjective lift `(p : U ⟶ S, v : U ⟶ A)`:
`x` belongs to the closed substack iff `J.comap v` is the zero ideal. -/
theorem closedSubstack_of_atlas_ideal {X : StackInGroupoids.{u}} {A : Scheme.{u}}
    (π : StackInGroupoids.Hom (schemeStack A) X)
    (hπE : IsRepresentableWith (HoldsViaSome @Etale) π)
    (hπS : IsRepresentableWith (HoldsViaSome @Surjective) π)
    (J : A.IdealSheafData)
    (hcompat : ∀ {S : Scheme.{u}} (a b : S ⟶ A),
      Nonempty ((π.app ⟨op S⟩).toFunctor.obj (schemePt a) ≅
        (π.app ⟨op S⟩).toFunctor.obj (schemePt b)) →
      J.comap a = J.comap b) :
    ∃ W : ClosedSubstack X,
      ∀ (S : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op S⟩)
        (U : Scheme.{u}) (p : U ⟶ S) (v : U ⟶ A),
        Etale p → Surjective p →
        Nonempty (((π.app ⟨op U⟩).toFunctor.obj (schemePt v)) ≅
          (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x) →
        (W.objects.prop ⟨op S⟩ x ↔ J.comap v = ⊥) := by
  classical
  have txEq : ∀ (S : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op S⟩)
      (U : Scheme.{u}) (r : U ⟶ S),
      ((Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor S x).app ⟨op U⟩).toFunctor.obj
          (schemePt r) =
        (X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x := by
    intro S x U r
    have hrec : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op U)
        (schemePt r) = r :=
      objEquiv_schemePt r
    have h := Pseudofunctor.yonedaPullbackApp_toFunctor_obj X.toSchPseudofunctor S x ⟨op U⟩
      (schemePt r)
    simpa [Pseudofunctor.yonedaPullbackObj_app, hrec] using h
  have compIso : ∀ {S S' U : Scheme.{u}} (q : S' ⟶ S) (p : U ⟶ S')
      (x : X.toSchPseudofunctor.obj ⟨op S⟩),
      Nonempty (((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
          ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)) ≅
        (X.toSchPseudofunctor.map (p ≫ q).op.toLoc).toFunctor.obj x) := by
    intro S S' U q p x
    let f : LocallyDiscrete (Scheme.{u}ᵒᵖ) := ⟨op S⟩
    let g : LocallyDiscrete (Scheme.{u}ᵒᵖ) := ⟨op S'⟩
    let h : LocallyDiscrete (Scheme.{u}ᵒᵖ) := ⟨op U⟩
    let ef : f ⟶ g := Quiver.Hom.toLoc q.op
    let eg : g ⟶ h := Quiver.Hom.toLoc p.op
    let eh : f ⟶ h := Quiver.Hom.toLoc (p ≫ q).op
    have hcomp : ef ≫ eg = eh := rfl
    let e := X.toSchPseudofunctor.mapComp' ef eg eh hcomp
    haveI : IsGroupoid (X.toSchPseudofunctor.obj h) :=
      TauCeti.AlgebraicGeometry.StackInGroupoids.isGroupoid_obj X h
    exact ⟨asIso (e.inv.toNatTrans.app x)⟩
  let Good : ∀ (S : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op S⟩), S.IdealSheafData → Prop :=
    fun S x K => ∀ (U : Scheme.{u}) (p : U ⟶ S) (v : U ⟶ A),
      Etale p → Surjective p →
      Nonempty (((π.app ⟨op U⟩).toFunctor.obj (schemePt v)) ≅
        (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x) →
      K.comap p = J.comap v
  have liftIso : ∀ {S : Scheme.{u}} (x : X.toSchPseudofunctor.obj ⟨op S⟩)
      (R : SpaceRep π (Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor S x))
      {U : Scheme.{u}} (r : U ⟶ S) (s : yoneda.obj U ⟶ R.space),
      s ≫ R.toBase = yoneda.map r →
      ∀ (v : U ⟶ A), s ≫ R.toSource = yoneda.map v →
      Nonempty (((π.app ⟨op U⟩).toFunctor.obj (schemePt v)) ≅
        (X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) := by
    intro S x R U r s hsbase v hssrc
    let y : R.space.obj (op U) := (s.app (op U)) (𝟙 U)
    have hsrc : (ConcreteCategory.hom (R.toSource.app (op U))) y = v := by
      have h := congrArg (fun φ : yoneda.obj U ⟶ yoneda.obj A => (φ.app (op U)) (𝟙 U)) hssrc
      simpa [y] using h
    have hbase : (ConcreteCategory.hom (R.toBase.app (op U))) y = r := by
      have h := congrArg (fun φ : yoneda.obj U ⟶ yoneda.obj S => (φ.app (op U)) (𝟙 U)) hsbase
      simpa [y] using h
    have hfst : (R.objOf y).fst = schemePt v :=
      (SpaceRep.objOf_fst R (d := op U) y).trans (schemePt_ext hsrc)
    have hsnd : (R.objOf y).snd = schemePt r :=
      (SpaceRep.objOf_snd R (d := op U) y).trans (schemePt_ext hbase)
    have hiso : Nonempty
        (((π.app ⟨op U⟩).toFunctor.obj (schemePt v)) ≅
          ((Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor S x).app ⟨op U⟩).toFunctor.obj
            (schemePt r)) := by
      refine ⟨?_⟩
      rw [← hfst, ← hsnd]
      exact (R.objOf y).iso
    obtain ⟨e⟩ := hiso
    exact ⟨e.trans (eqToIso (txEq S x U r))⟩
  have liftToSpace : ∀ {S : Scheme.{u}} (x : X.toSchPseudofunctor.obj ⟨op S⟩)
      (R : SpaceRep π (Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor S x))
      {U : Scheme.{u}} (r : U ⟶ S) (a : U ⟶ A),
      Nonempty (((π.app ⟨op U⟩).toFunctor.obj (schemePt a)) ≅
        ((Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor S x).app ⟨op U⟩).toFunctor.obj
          (schemePt r)) →
      ∃ s : yoneda.obj U ⟶ R.space,
        s ≫ R.toSource = yoneda.map a ∧ s ≫ R.toBase = yoneda.map r := by
    intro S x R U r a h
    obtain ⟨e⟩ := h
    let eRaw : ((π.app ⟨op U⟩).toFunctor.obj ⟨⟨a⟩⟩) ≅
        ((Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor S x).app ⟨op U⟩).toFunctor.obj
          ⟨⟨r⟩⟩ :=
      (π.app ⟨op U⟩).toFunctor.mapIso (eqToIso (schemePt_eq_mk a).symm) ≪≫ e ≪≫
        ((Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor S x).app ⟨op U⟩).toFunctor.mapIso
          (eqToIso (schemePt_eq_mk r))
    exact R.exists_map_of_iso a r eRaw
  have cover_exists : ∀ (S : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op S⟩),
      ∃ (R : SpaceRep π (Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor S x))
        (πE : EtalePresentation R.space),
        Etale (yoneda.preimage (πE.a ≫ R.toBase)) ∧
        Surjective (yoneda.preimage (πE.a ≫ R.toBase)) := by
    intro S x
    let tx : StackInGroupoids.Hom (schemeStack S) X :=
      Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor S x
    obtain ⟨R, hREt⟩ := hπE.2.2 S tx
    obtain ⟨πE, hEt⟩ := hREt
    obtain ⟨R', hRSurj⟩ := hπS.2.2 S tx
    obtain ⟨πE', hSurj'⟩ := hRSurj
    exact ⟨R, πE, hEt,
      etalePresentation_surjective_of_spaceRep R R' πE πE' hSurj'⟩
  have existsK : ∀ (S : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op S⟩),
      ∃ K : S.IdealSheafData, Good S x K := by
    intro S x
    obtain ⟨R, πE, hpEt, hpSurj⟩ := cover_exists S x
    let p : πE.U ⟶ S := yoneda.preimage (πE.a ≫ R.toBase)
    let v : πE.U ⟶ A := yoneda.preimage (πE.a ≫ R.toSource)
    have hvbase : πE.a ≫ R.toBase = yoneda.map p := (Functor.map_preimage yoneda (πE.a ≫ R.toBase)).symm
    have hvsrc : πE.a ≫ R.toSource = yoneda.map v := (Functor.map_preimage yoneda (πE.a ≫ R.toSource)).symm
    have hl : Nonempty (((π.app ⟨op πE.U⟩).toFunctor.obj (schemePt v)) ≅
        (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x) :=
      liftIso x R p πE.a hvbase v hvsrc
    let Ja : Unit → πE.U.IdealSheafData := fun _ => J.comap v
    have hcompat_cover : ∀ a b : Unit,
        (Ja a).comap (pullback.fst p p) = (Ja b).comap (pullback.snd p p) := by
      intro _ _
      let W := pullback p p
      let q1 : W ⟶ πE.U := pullback.fst p p
      let q2 : W ⟶ πE.U := pullback.snd p p
      have heq : q1 ≫ p = q2 ≫ p := pullback.condition
      let s1 : yoneda.obj W ⟶ R.space := yoneda.map q1 ≫ πE.a
      let s2 : yoneda.obj W ⟶ R.space := yoneda.map q2 ≫ πE.a
      have hs1base : s1 ≫ R.toBase = yoneda.map (q1 ≫ p) := by
        simp only [s1, Category.assoc, hvbase, ← Functor.map_comp]
      have hs1src : s1 ≫ R.toSource = yoneda.map (q1 ≫ v) := by
        simp only [s1, Category.assoc, hvsrc, ← Functor.map_comp]
      have hs2base : s2 ≫ R.toBase = yoneda.map (q2 ≫ p) := by
        simp only [s2, Category.assoc, hvbase, ← Functor.map_comp]
      have hs2src : s2 ≫ R.toSource = yoneda.map (q2 ≫ v) := by
        simp only [s2, Category.assoc, hvsrc, ← Functor.map_comp]
      obtain ⟨e1⟩ := liftIso x R (q1 ≫ p) s1 hs1base (q1 ≫ v) hs1src
      obtain ⟨e2⟩ := liftIso x R (q2 ≫ p) s2 hs2base (q2 ≫ v) hs2src
      have hobj : (X.toSchPseudofunctor.map (q1 ≫ p).op.toLoc).toFunctor.obj x =
          (X.toSchPseudofunctor.map (q2 ≫ p).op.toLoc).toFunctor.obj x := by
        rw [heq]
      have hiso : Nonempty (((π.app ⟨op W⟩).toFunctor.obj (schemePt (q1 ≫ v))) ≅
          ((π.app ⟨op W⟩).toFunctor.obj (schemePt (q2 ≫ v)))) :=
        ⟨e1.trans (eqToIso hobj ≪≫ e2.symm)⟩
      have hJ := hcompat (q1 ≫ v) (q2 ≫ v) hiso
      simp only [Ja]
      rw [← Scheme.IdealSheafData.comap_comp J q1 v,
        ← Scheme.IdealSheafData.comap_comp J q2 v]
      exact hJ
    obtain ⟨K, hKp, hKuniq, _, hKbase, -⟩ :=
      HodgeAtoms.FppfClosedSchemeDescent.fppf_closed_scheme_descent.{u, 0, 0}
        (A := Unit) (T := S) (Ta := fun _ => πE.U) (p := fun _ => p)
        (fun t => by
          obtain ⟨u, hu⟩ := hpSurj.surj t
          exact ⟨(), u, hu⟩)
        Ja hcompat_cover
    have hKp' : K.comap p = J.comap v := hKp ()
    refine ⟨K, ?_⟩
    intro U q w hqEt hqSurj hLift
    -- Show `J.comap w = K.comap q` from the base-change characterization of `K`.
    apply Eq.symm
    apply (hKbase U q).2
    intro _
    -- Pull both sides to `W = U₀ ×_S U`.
    let W := pullback p q
    let r1 : W ⟶ πE.U := pullback.fst p q
    let r2 : W ⟶ U := pullback.snd p q
    have hcond : r1 ≫ p = r2 ≫ q := pullback.condition
    -- `J.comap w` pulled to `W`.
    rw [← Scheme.IdealSheafData.comap_comp J r2 w]
    -- `(Ja ()) = J.comap v` pulled to `W`.
    change J.comap (r2 ≫ w) = (J.comap v).comap r1
    rw [← Scheme.IdealSheafData.comap_comp J r1 v]
    -- Compare the two maps `r1 ≫ v` and `r2 ≫ w` to `A`.
    let s1 : yoneda.obj W ⟶ R.space := yoneda.map r1 ≫ πE.a
    have hs1base : s1 ≫ R.toBase = yoneda.map (r1 ≫ p) := by
      simp only [s1, Category.assoc, hvbase, ← Functor.map_comp]
    have hs1src : s1 ≫ R.toSource = yoneda.map (r1 ≫ v) := by
      simp only [s1, Category.assoc, hvsrc, ← Functor.map_comp]
    obtain ⟨e1⟩ := liftIso x R (r1 ≫ p) s1 hs1base (r1 ≫ v) hs1src
    -- Lift `w` through `R` using `hLift` and `txEq` at `q`.
    obtain ⟨hw⟩ := hLift
    have hθ : Nonempty (((π.app ⟨op U⟩).toFunctor.obj (schemePt w)) ≅
        ((Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor S x).app ⟨op U⟩).toFunctor.obj
          (schemePt q)) := by
      refine ⟨hw.trans (eqToIso (txEq S x U q).symm)⟩
    obtain ⟨sw, hswsrc, hswbase⟩ := liftToSpace x R q w hθ
    let s2 : yoneda.obj W ⟶ R.space := yoneda.map r2 ≫ sw
    have hs2base : s2 ≫ R.toBase = yoneda.map (r2 ≫ q) := by
      simp only [s2, Category.assoc, hswbase, ← Functor.map_comp]
    have hs2src : s2 ≫ R.toSource = yoneda.map (r2 ≫ w) := by
      simp only [s2, Category.assoc, hswsrc, ← Functor.map_comp]
    obtain ⟨e2⟩ := liftIso x R (r2 ≫ q) s2 hs2base (r2 ≫ w) hs2src
    have hobj : (X.toSchPseudofunctor.map (r1 ≫ p).op.toLoc).toFunctor.obj x =
        (X.toSchPseudofunctor.map (r2 ≫ q).op.toLoc).toFunctor.obj x := by
      rw [hcond]
    have hiso : Nonempty (((π.app ⟨op W⟩).toFunctor.obj (schemePt (r1 ≫ v))) ≅
        ((π.app ⟨op W⟩).toFunctor.obj (schemePt (r2 ≫ w)))) :=
      ⟨e1.trans (eqToIso hobj ≪≫ e2.symm)⟩
    exact (hcompat (r1 ≫ v) (r2 ≫ w) hiso).symm
  have uniqK : ∀ (S : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op S⟩)
      (K K' : S.IdealSheafData), Good S x K → Good S x K' → K = K' := by
    intro S x K K' hK hK'
    obtain ⟨R, πE, hpEt, hpSurj⟩ := cover_exists S x
    let p : πE.U ⟶ S := yoneda.preimage (πE.a ≫ R.toBase)
    let v : πE.U ⟶ A := yoneda.preimage (πE.a ≫ R.toSource)
    have hvbase : πE.a ≫ R.toBase = yoneda.map p := (Functor.map_preimage yoneda (πE.a ≫ R.toBase)).symm
    have hvsrc : πE.a ≫ R.toSource = yoneda.map v := (Functor.map_preimage yoneda (πE.a ≫ R.toSource)).symm
    have hl : Nonempty (((π.app ⟨op πE.U⟩).toFunctor.obj (schemePt v)) ≅
        (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x) :=
      liftIso x R p πE.a hvbase v hvsrc
    have hKp : K.comap p = J.comap v := hK πE.U p v hpEt hpSurj hl
    have hK'p : K'.comap p = J.comap v := hK' πE.U p v hpEt hpSurj hl
    have hcover : ∀ t : S, ∃ a : Unit, ∃ x : πE.U, p x = t := by
      intro t
      obtain ⟨u, hu⟩ := hpSurj.surj t
      exact ⟨(), u, hu⟩
    apply le_antisymm
    · apply HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection
        (A := Unit) (T := S) (Ta := fun _ => πE.U) (p := fun _ => p)
        hcover
      intro _
      rw [hKp, hK'p]
    · apply HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection
        (A := Unit) (T := S) (Ta := fun _ => πE.U) (p := fun _ => p)
        hcover
      intro _
      rw [hKp, hK'p]
  let J_of : ∀ (S : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op S⟩), S.IdealSheafData :=
    fun S x => Classical.choose (existsK S x)
  have hJ_of : ∀ (S : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op S⟩), Good S x (J_of S x) :=
    fun S x => Classical.choose_spec (existsK S x)
  have hJ_iso : ∀ {S : Scheme.{u}} {x x' : X.toSchPseudofunctor.obj ⟨op S⟩},
      (x ≅ x') → J_of S x = J_of S x' := by
    intro S x x' e
    apply uniqK S x' (J_of S x) (J_of S x')
    · intro U p v hpEt hpSurj hLift
      apply hJ_of S x U p v hpEt hpSurj
      obtain ⟨e0⟩ := hLift
      let eMap : (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x ≅
          (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x' :=
        (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.mapIso e
      exact ⟨e0.trans eMap.symm⟩
    · exact hJ_of S x'
  have hJ_map : ∀ {S' S : Scheme.{u}} (q : S' ⟶ S)
      (x : X.toSchPseudofunctor.obj ⟨op S⟩),
      J_of S' ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) =
        (J_of S x).comap q := by
    intro S' S q x
    apply uniqK S' ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
      (J_of S' _) ((J_of S x).comap q)
    · exact hJ_of S' _
    · intro U p v hpEt hpSurj hLift
      -- Show `((J_of S x).comap q).comap p = J.comap v` by descent from a cover of `x`.
      obtain ⟨R0, πE0, hp0Et, hp0Surj⟩ := cover_exists S x
      let p0 : πE0.U ⟶ S := yoneda.preimage (πE0.a ≫ R0.toBase)
      let v0 : πE0.U ⟶ A := yoneda.preimage (πE0.a ≫ R0.toSource)
      have hv0base : πE0.a ≫ R0.toBase = yoneda.map p0 := (Functor.map_preimage yoneda (πE0.a ≫ R0.toBase)).symm
      have hv0src : πE0.a ≫ R0.toSource = yoneda.map v0 := (Functor.map_preimage yoneda (πE0.a ≫ R0.toSource)).symm
      have hl0 : Nonempty (((π.app ⟨op πE0.U⟩).toFunctor.obj (schemePt v0)) ≅
          (X.toSchPseudofunctor.map p0.op.toLoc).toFunctor.obj x) :=
        liftIso x R0 p0 πE0.a hv0base v0 hv0src
      have hK0p0 : (J_of S x).comap p0 = J.comap v0 :=
        hJ_of S x πE0.U p0 v0 hp0Et hp0Surj hl0
      -- Replace the left side using `comap_comp`.
      rw [← Scheme.IdealSheafData.comap_comp (J_of S x) p q]
      -- The map `p ≫ q : U ⟶ S` is compared over the cover `W = U₀ ×_S U`.
      let W := pullback p0 (p ≫ q)
      let r1 : W ⟶ πE0.U := pullback.fst p0 (p ≫ q)
      let r2 : W ⟶ U := pullback.snd p0 (p ≫ q)
      have hcondW : r1 ≫ p0 = r2 ≫ (p ≫ q) := pullback.condition
      have hr2Et : Etale r2 := by
        haveI : Etale p0 := hp0Et
        exact inferInstance
      have hr2Surj : Surjective r2 := by
        haveI : Surjective p0 := hp0Surj
        exact inferInstance
      have hcoverU : ∀ t : U, ∃ a : Unit, ∃ x : W, r2 x = t := by
        intro t
        obtain ⟨u, hu⟩ := hr2Surj.surj t
        exact ⟨(), u, hu⟩
      -- Compare after the surjective flat base change `r2`.
      have hEqPull : ((J_of S x).comap (p ≫ q)).comap r2 = (J.comap v).comap r2 := by
        rw [← Scheme.IdealSheafData.comap_comp (J_of S x) r2 (p ≫ q),
          ← hcondW, Scheme.IdealSheafData.comap_comp (J_of S x) r1 p0,
          hK0p0, ← Scheme.IdealSheafData.comap_comp J r1 v0,
          ← Scheme.IdealSheafData.comap_comp J r2 v]
        -- It remains to compare `J.comap (r1 ≫ v0)` and `J.comap (r2 ≫ v)`.
        let s1 : yoneda.obj W ⟶ R0.space := yoneda.map r1 ≫ πE0.a
        have hs1base : s1 ≫ R0.toBase = yoneda.map (r1 ≫ p0) := by
          simp only [s1, Category.assoc, hv0base, ← Functor.map_comp]
        have hs1src : s1 ≫ R0.toSource = yoneda.map (r1 ≫ v0) := by
          simp only [s1, Category.assoc, hv0src, ← Functor.map_comp]
        obtain ⟨e1⟩ := liftIso x R0 (r1 ≫ p0) s1 hs1base (r1 ≫ v0) hs1src
        -- Lift `v` through `R0`: first write its isomorphism as one to the pullback along `p ≫ q`.
        obtain ⟨hv⟩ := hLift
        obtain ⟨ecomp⟩ := compIso q p x
        let hθ : Nonempty (((π.app ⟨op U⟩).toFunctor.obj (schemePt v)) ≅
            ((Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor S x).app ⟨op U⟩).toFunctor.obj
              (schemePt (p ≫ q))) :=
          ⟨hv.trans (ecomp.trans (eqToIso (txEq S x U (p ≫ q))).symm)⟩
        obtain ⟨sv, hsvsrc, hsvbase⟩ := liftToSpace x R0 (p ≫ q) v hθ
        let s2 : yoneda.obj W ⟶ R0.space := yoneda.map r2 ≫ sv
        have hs2base : s2 ≫ R0.toBase = yoneda.map (r2 ≫ (p ≫ q)) := by
          simp only [s2, Category.assoc, hsvbase, ← Functor.map_comp]
        have hs2src : s2 ≫ R0.toSource = yoneda.map (r2 ≫ v) := by
          simp only [s2, Category.assoc, hsvsrc, ← Functor.map_comp]
        obtain ⟨e2⟩ := liftIso x R0 (r2 ≫ (p ≫ q)) s2 hs2base (r2 ≫ v) hs2src
        have hobj : (X.toSchPseudofunctor.map (r1 ≫ p0).op.toLoc).toFunctor.obj x =
            (X.toSchPseudofunctor.map (r2 ≫ (p ≫ q)).op.toLoc).toFunctor.obj x := by
          rw [hcondW]
        have hiso : Nonempty (((π.app ⟨op W⟩).toFunctor.obj (schemePt (r1 ≫ v0))) ≅
            ((π.app ⟨op W⟩).toFunctor.obj (schemePt (r2 ≫ v)))) :=
          ⟨e1.trans (eqToIso hobj ≪≫ e2.symm)⟩
        exact hcompat (r1 ≫ v0) (r2 ≫ v) hiso
      apply le_antisymm
      · apply HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection
          (A := Unit) (T := U) (Ta := fun _ => W) (p := fun _ => r2) hcoverU
        intro _
        exact hEqPull.le
      · apply HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection
          (A := Unit) (T := U) (Ta := fun _ => W) (p := fun _ => r2) hcoverU
        intro _
        exact hEqPull.ge
  obtain ⟨W, hW, hWpull⟩ := closedSubstack_of_ideal_family J_of
    (fun {S} {x x'} e => hJ_iso e) (fun q x => hJ_map q x)
  refine ⟨W, ?_⟩
  intro S x U p v hpEt hpSurj hLift
  rw [hW ⟨op S⟩ x]
  have hdesc := hJ_of S x U p v hpEt hpSurj hLift
  have hcoverU : ∀ t : S, ∃ a : Unit, ∃ x : U, p x = t := by
    intro t
    obtain ⟨u, hu⟩ := hpSurj.surj t
    exact ⟨(), u, hu⟩
  constructor
  · intro hK
    rw [← hdesc, hK, Scheme.IdealSheafData.comap_bot]
  · intro hv
    have hKp : (J_of S x).comap p = ⊥ := by rw [hdesc, hv]
    have hle : J_of S x ≤ ⊥ := by
      apply HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection
        (A := Unit) (T := S) (Ta := fun _ => U) (p := fun _ => p) hcoverU
      intro _
      rw [hKp, Scheme.IdealSheafData.comap_bot]
    exact le_bot_iff.mp hle

end HodgeAtoms.Stack

