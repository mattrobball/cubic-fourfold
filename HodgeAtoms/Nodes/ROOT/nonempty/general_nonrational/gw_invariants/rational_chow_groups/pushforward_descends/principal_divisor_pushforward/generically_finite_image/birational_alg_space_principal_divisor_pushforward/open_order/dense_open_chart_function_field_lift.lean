module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import Mathlib.AlgebraicGeometry.FunctionField
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The lift half of `denseOpenChartFunctionFieldFactorization`: an object of the fibre `X(T)`
whose every point induces the stack point of `U` determined by `u` lifts, up to isomorphism, to the
open chart `T → U`, and the lifting map carries every point of `T` to `u`. -/
@[blueprint "dense_open_chart_function_field_lift"]
theorem denseOpenChartFunctionFieldLift {X : StackInGroupoids.{u}}
    {U : Scheme.{u}} (u : U)
    (i : StackInGroupoids.Hom (schemeStack U) X)
    (hi : representableOpenImmersion _ _ i) :
    let ξ := StackPoints.ofScheme i u
    ∀ (T : Scheme.{u}) (y : X.toSchPseudofunctor.obj (.mk (op T))),
      (∀ t : T, StackPoints.ofObj y t = ξ) →
      ∃ (f : T ⟶ U),
        Nonempty ((i.app (.mk (op T))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩) ≅ y) ∧
        ∀ t : T, f t = u := by
  dsimp only
  intro T y hy
  let t : StackInGroupoids.Hom (schemeStack T) X :=
    (StackInGroupoids.yonedaEquiv T X).inverse.obj y
  have hpoint : ∀ s : T,
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L)
        (a : L ⟶ Spec (T.residueField s))
        (b : L ⟶ Spec (U.residueField u)),
        Nonempty ((X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
            ((X.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj y) ≅
          (X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((X.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj
              ((i.app (.mk (op U))).toFunctor.obj
                (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from
                  ⟨⟨𝟙 U⟩⟩)))) := by
    intro s
    have hs := hy s
    rw [StackPoints.ofScheme_eq_ofObj] at hs
    simp only [StackPoints.ofObj_eq_quot_mk] at hs
    exact (stackPoints_exact).mp hs
  have hfield : ∀ s : T,
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (g : L ⟶ T) (f : L ⟶ U),
        Nonempty ((i.app (.mk (op L))).toFunctor.obj
            (show (schemeStack U).toSchPseudofunctor.obj (.mk (op L)) from ⟨⟨f⟩⟩) ≅
          (t.app (.mk (op L))).toFunctor.obj
            (show (schemeStack T).toSchPseudofunctor.obj (.mk (op L)) from ⟨⟨g⟩⟩)) ∧
        (∀ x : L, g x = s) ∧ ∀ x : L, f x = u := by
    intro s
    obtain ⟨L, hL, a, b, ⟨e⟩⟩ := hpoint s
    let kT := T.fromSpecResidueField s
    let kU := U.fromSpecResidueField u
    let g := a ≫ kT
    let f := b ≫ kU
    let ix := (i.app (.mk (op U))).toFunctor.obj
      (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩)
    have hcompT : g.op.toLoc = kT.op.toLoc ≫ a.op.toLoc := by
      simp [g, kT]
    have hcompU : f.op.toLoc = kU.op.toLoc ≫ b.op.toLoc := by
      simp [f, kU]
    have hgt : (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y =
        (X.toSchPseudofunctor.map (kT.op.toLoc ≫ a.op.toLoc)).toFunctor.obj y := by
      rw [hcompT]
    have hfu : (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ix =
        (X.toSchPseudofunctor.map (kU.op.toLoc ≫ b.op.toLoc)).toFunctor.obj ix := by
      rw [hcompU]
    have he : Nonempty ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y ≅
        (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ix) := by
      refine ⟨?_⟩
      exact eqToIso hgt ≪≫
        (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp kT.op.toLoc a.op.toLoc)).app y ≪≫
        e ≪≫
        (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp kU.op.toLoc b.op.toLoc)).symm.app ix ≪≫
        (eqToIso hfu).symm
    have hInat : (i.app (.mk (op L))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op L)) from ⟨⟨f⟩⟩) ≅
        (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ix := by
      exact (Cat.Hom.toNatIso (i.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    have ht :
        (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y =
          (t.app (.mk (op L))).toFunctor.obj
            (show (schemeStack T).toSchPseudofunctor.obj (.mk (op L)) from ⟨⟨g⟩⟩) := by
      have hobj : Pseudofunctor.ofPresheaf.objEquiv (op L)
          (ULift.up (Discrete.mk g) :
            (Pseudofunctor.ofPresheaf (yoneda.obj T)).obj (.mk (op L))) = g := by
        rfl
      have hApp := Pseudofunctor.yonedaPullbackApp_toFunctor_obj.{u + 1}
        (F := X.toSchPseudofunctor) (X := T) (x := y) (Y := .mk (op L))
        (ULift.up (Discrete.mk g) :
          (Pseudofunctor.ofPresheaf (yoneda.obj T)).obj (.mk (op L)))
      rw [hobj] at hApp
      simpa [t, StackInGroupoids.yonedaEquiv_inverse] using hApp.symm
    have hgs : ∀ x : L, g x = s := by
      intro x
      dsimp [g, kT]
      change (T.fromSpecResidueField s) (a x) = s
      exact Scheme.fromSpecResidueField_apply s (a x)
    have hfu : ∀ x : L, f x = u := by
      intro x
      dsimp [f, kU]
      change (U.fromSpecResidueField u) (b x) = u
      exact Scheme.fromSpecResidueField_apply u (b x)
    exact ⟨L, hL, g, f, ⟨hInat ≪≫ he.some.symm ≪≫ eqToIso ht.symm⟩, hgs, hfu⟩
  have hrep := (representableOpenImmersion_iff i).mp hi
  obtain ⟨_, _, hrep⟩ := hrep
  obtain ⟨R, hR⟩ := hrep T t
  obtain ⟨V, e, hV⟩ := hR
  let p : V ⟶ T := yoneda.preimage (e.inv ≫ R.toBase)
  let rSource : V ⟶ U := yoneda.preimage (e.inv ≫ R.toSource)
  have hpointRange : ∀ s : T,
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (g : L ⟶ T) (f : L ⟶ U)
        (v : L ⟶ V), v ≫ p = g ∧ (∀ x : L, g x = s) ∧
          v ≫ rSource = f ∧ ∀ x : L, f x = u := by
    intro s
    obtain ⟨L, hL, g, f, ⟨hf⟩, hgs, hfs⟩ := hfield s
    let b : Scheme.{u}ᵒᵖ := op L
    let z : CategoricalPullback (i.app (.mk b)).toFunctor (t.app (.mk b)).toFunctor :=
      ⟨ULift.up (Discrete.mk f), ULift.up (Discrete.mk g), hf⟩
    have hEquiv := R.isEquivalence b
    let r : R.space.obj b := Pseudofunctor.ofPresheaf.objEquiv b
      ((R.equiv b).asEquivalence.inverse.obj z)
    let v : L ⟶ V := e.hom.app b r
    have hLift : Nonempty ((R.equiv b).obj (ULift.up (Discrete.mk r)) ≅ z) := by
      exact ⟨(R.equiv b).asEquivalence.counitIso.app z⟩
    have hSecondObj : ((R.equiv b).obj (ULift.up (Discrete.mk r))).snd =
        ULift.up (Discrete.mk g) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) hLift.some.hom.snd
    have hSecond : Pseudofunctor.ofPresheaf.objEquiv b
        ((R.equiv b).obj (ULift.up (Discrete.mk r))).snd = g := by
      rw [hSecondObj]
      rfl
    have hBase : R.toBase.app b r = g := by
      rw [SpaceRep.toBase_app]
      exact hSecond
    have hFirstObj : ((R.equiv b).obj (ULift.up (Discrete.mk r))).fst =
        ULift.up (Discrete.mk f) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).injective
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U) hLift.some.hom.fst
    have hSource : R.toSource.app b r = f := by
      rw [SpaceRep.toSource_app, hFirstObj]
      rfl
    have hInv : e.inv.app b v = r := by
      dsimp [v]
      have h := congrArg (fun k : R.space ⟶ R.space => k.app b r) e.hom_inv_id
      simpa using h
    have hYoneda : yoneda.map p = e.inv ≫ R.toBase := by
      dsimp [p]
      exact yoneda.map_preimage _
    have hpv : v ≫ p = g := by
      calc
        v ≫ p = (yoneda.map p).app b v := by simp
        _ = (e.inv ≫ R.toBase).app b v := congrArg (fun k => k.app b v) hYoneda
        _ = R.toBase.app b (e.inv.app b v) := rfl
        _ = R.toBase.app b r := by rw [hInv]
        _ = g := hBase
    have hYonedaSource : yoneda.map rSource = e.inv ≫ R.toSource := by
      dsimp [rSource]
      exact yoneda.map_preimage _
    have hvr : v ≫ rSource = f := by
      calc
        v ≫ rSource = (yoneda.map rSource).app b v := by simp
        _ = (e.inv ≫ R.toSource).app b v := congrArg (fun k => k.app b v) hYonedaSource
        _ = R.toSource.app b (e.inv.app b v) := rfl
        _ = R.toSource.app b r := by rw [hInv]
        _ = f := hSource
    exact ⟨L, hL, g, f, v, hpv, hgs, hvr, hfs⟩
  have hspecPt : ∀ {S : Scheme.{u}} (hS : IsSpecOfField S), Nonempty S := by
    rintro S ⟨K, hK, ⟨eS⟩⟩
    obtain ⟨I, hI⟩ := @Ideal.exists_maximal K _ hK.nontrivial
    exact ⟨eS.inv.base ⟨I, hI.isPrime⟩⟩
  have hsurj : Surjective p := by
    constructor
    intro s
    obtain ⟨L, hL, g, fL, v, hpv, hgs, hvr, hfs⟩ := hpointRange s
    obtain ⟨l⟩ := hspecPt hL
    refine ⟨v l, ?_⟩
    have hEval := congrArg (fun q : L ⟶ T => q l) hpv
    calc
      p (v l) = (v ≫ p) l := rfl
      _ = g l := hEval
      _ = s := hgs l
  have hpIso : IsIso p :=
    (AlgebraicGeometry.isIso_iff_isOpenImmersion_and_surjective p).2 ⟨hV, hsurj⟩
  let q : T ⟶ V := inv p
  let f : T ⟶ U := q ≫ rSource
  let qHom : yoneda.obj T ⟶ R.space := yoneda.map q ≫ e.inv
  let q' : R.space.obj (op T) := yonedaEquiv qHom
  have hP : e.inv ≫ R.toBase = yoneda.map p :=
    (yoneda.map_preimage (e.inv ≫ R.toBase)).symm
  have hRBase : R.toBase.app (op T) q' = 𝟙 T := by
    have h1 : R.toBase.app (op T) q' = yonedaEquiv (qHom ≫ R.toBase) := by
      rw [yonedaEquiv_comp]
    rw [h1]
    have h2 : qHom ≫ R.toBase = 𝟙 (yoneda.obj T) := by
      calc
        qHom ≫ R.toBase = yoneda.map q ≫ (e.inv ≫ R.toBase) := by
          simp [qHom, Category.assoc]
        _ = yoneda.map q ≫ yoneda.map p := by rw [hP]
        _ = yoneda.map (q ≫ p) := by rw [← yoneda.map_comp]
        _ = yoneda.map (𝟙 T) := by
          congr 1
          dsimp [q]
          exact IsIso.inv_hom_id p
        _ = 𝟙 (yoneda.obj T) := by simp
    rw [h2]
    rfl
  have hRSource : R.toSource.app (op T) q' = f := by
    have h1 : R.toSource.app (op T) q' = yonedaEquiv (qHom ≫ R.toSource) := by
      rw [yonedaEquiv_comp]
    rw [h1]
    have hR : e.inv ≫ R.toSource = yoneda.map rSource :=
      (yoneda.map_preimage (e.inv ≫ R.toSource)).symm
    have h2 : qHom ≫ R.toSource = yoneda.map f := by
      calc
        qHom ≫ R.toSource = yoneda.map q ≫ (e.inv ≫ R.toSource) := by
          simp [qHom, Category.assoc]
        _ = yoneda.map q ≫ yoneda.map rSource := by rw [hR]
        _ = yoneda.map (q ≫ rSource) := by rw [← yoneda.map_comp]
        _ = yoneda.map f := by rfl
    rw [h2]
    rfl
  let z := (R.equiv (op T)).obj (ULift.up (Discrete.mk q'))
  have hzFst : z.fst = ULift.up (Discrete.mk f) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op T)).injective
    calc
      Pseudofunctor.ofPresheaf.objEquiv (op T) z.fst = R.toSource.app (op T) q' :=
        (SpaceRep.toSource_app R (op T) q').symm
      _ = f := hRSource
  have hzSnd : z.snd = ULift.up (Discrete.mk (𝟙 T)) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T)).injective
    calc
      Pseudofunctor.ofPresheaf.objEquiv (op T) z.snd = R.toBase.app (op T) q' :=
        (SpaceRep.toBase_app R (op T) q').symm
      _ = 𝟙 T := hRBase
  have hFiber :
      (i.app (.mk (op T))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩) ≅
        (t.app (.mk (op T))).toFunctor.obj
          (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩) := by
    exact (eqToIso (congrArg (fun x => (i.app (.mk (op T))).toFunctor.obj x) hzFst)).symm ≪≫
      z.iso ≪≫
      eqToIso (congrArg (fun x => (t.app (.mk (op T))).toFunctor.obj x) hzSnd)
  have hyT : (t.app (.mk (op T))).toFunctor.obj
      (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩) ≅ y := by
    have hApp := Pseudofunctor.yonedaPullbackApp_toFunctor_obj.{u + 1}
      (F := X.toSchPseudofunctor) (X := T) (x := y) (Y := .mk (op T))
      (ULift.up (Discrete.mk (𝟙 T)) :
        (Pseudofunctor.ofPresheaf (yoneda.obj T)).obj (.mk (op T)))
    have hObj : Pseudofunctor.ofPresheaf.objEquiv (op T)
        (ULift.up (Discrete.mk (𝟙 T)) :
          (Pseudofunctor.ofPresheaf (yoneda.obj T)).obj (.mk (op T))) = 𝟙 T := rfl
    rw [hObj] at hApp
    have hPull : (t.app (.mk (op T))).toFunctor.obj
        (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩) =
        (X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj y := by
      simpa [t, StackInGroupoids.yonedaEquiv_inverse] using hApp
    exact eqToIso hPull ≪≫
      (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId (.mk (op T)))).app y
  refine ⟨f, ⟨hFiber ≪≫ hyT⟩, ?_⟩
  intro s
  obtain ⟨L, hL, g, fL, v, hpv, hgs, hvr, hfs⟩ := hpointRange s
  obtain ⟨l⟩ := hspecPt hL
  have hv : v = g ≫ q := by
    calc
      v = v ≫ (p ≫ q) := by
        dsimp [q]
        rw [IsIso.hom_inv_id p]
        simp
      _ = (v ≫ p) ≫ q := by simp [Category.assoc]
      _ = g ≫ q := by rw [hpv]
  have hcomp : g ≫ f = fL := by
    calc
      g ≫ f = g ≫ (q ≫ rSource) := rfl
      _ = (g ≫ q) ≫ rSource := by simp [Category.assoc]
      _ = v ≫ rSource := by rw [← hv]
      _ = fL := hvr
  calc
    f s = f (g l) := congrArg f (hgs l).symm
    _ = (g ≫ f) l := rfl
    _ = fL l := congrArg (fun k : L ⟶ U => k l) hcomp
    _ = u := hfs l

end HodgeAtoms.Stack
