module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! # Representing data of a fine moduli scheme of framed stable maps over a base scheme -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

noncomputable section

/-- Bundled representing data for the fine moduli scheme of framed stable maps over a base
scheme `B`, into a scheme `Y` over `B` with an invertible sheaf `H` very ample on every geometric
fibre, with `n` marked points, curve degree `d` satisfying `3 ≤ 3 * d + n`, and genus-zero
stable-map polarization system `pol`: a `B`-scheme `P` locally of finite type and quasi-compact
over `B`, a universal degree-`d` `n`-marked stable map `u_univ` over `P` with universal frame
`frame_univ`, compatible pulled-back frames along every `a : S ⟶ P` over `B`, triviality of
frame-preserving automorphisms for all framed stable-map objects over any `B`-scheme `S`, and the
universal bijection identifying `Hom_B(S, P)` with isomorphism classes of framed stable-map objects
over `S`. -/
@[blueprint "def.stack_layer.users.concepts.fine_moduli_scheme_of_framed_stable_maps_data"]
structure FineModuliSchemeOfFramedStableMapsData
    {B : Scheme.{u}} (Y : Over B)
    (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hH : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H))
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (pol : StableMapPolarizationData Y H hH n d hd) where
  P : Over B
  finiteType : LocallyOfFiniteType P.hom
  quasiCompact : QuasiCompact P.hom
  u_univ : MarkedMapObject Y.hom P.hom n
  u_univ_stable : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap u_univ.of.obj
  u_univ_degree :
    ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ P.left),
      let C_s := Limits.pullback u_univ.of.obj.curve.toBase s
      let p_C : C_s ⟶ u_univ.of.obj.curve.total := Limits.pullback.fst u_univ.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd u_univ.of.obj.curve.toBase s⟩
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (p_C ≫ (u_univ.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ)
  frame_univ :
    SheafOfModules.free (R := P.left.ringCatSheaf) (ULift.{u} (Fin (3 * d + n - 1))) ≅
      (Scheme.Modules.pushforward u_univ.of.obj.curve.toBase).obj (pol.sheaf P u_univ).obj
  pullbackObj (S : Over B) (a : S ⟶ P) :
    MarkedMapObject Y.hom S.hom n
  pullbackObj_eq (S : Over B) (a : S ⟶ P) :
    pullbackObj S a =
      ((markedMapSlicePseudofunctor Y.hom n).map a.op.toLoc).toFunctor.obj u_univ
  pullback_stable (S : Over B) (a : S ⟶ P) :
    TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap (pullbackObj S a).of.obj
  pullback_degree (S : Over B) (a : S ⟶ P)
      (K : Type u) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ S.left) :
      let C_s := Limits.pullback (pullbackObj S a).of.obj.curve.toBase s
      let p_C : C_s ⟶ (pullbackObj S a).of.obj.curve.total :=
        Limits.pullback.fst (pullbackObj S a).of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd (pullbackObj S a).of.obj.curve.toBase s⟩
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (p_C ≫ ((pullbackObj S a).of.obj.map ≫ Limits.pullback.fst _ _))).obj H) =
          (d : ℤ)
  pullbackCurveHom (S : Over B) (a : S ⟶ P) :
    (pullbackObj S a).of.obj.curve.total ⟶ u_univ.of.obj.curve.total
  pullbackCurve_isPullback (S : Over B) (a : S ⟶ P) :
    CategoryTheory.IsPullback (pullbackCurveHom S a)
      (pullbackObj S a).of.obj.curve.toBase u_univ.of.obj.curve.toBase a.left
  pullbackCurve_markings (S : Over B) (a : S ⟶ P) (i : Fin n) :
    (pullbackObj S a).of.obj.curve.marking i ≫ pullbackCurveHom S a = a.left ≫ u_univ.of.obj.curve.marking i
  pullbackCurve_f (S : Over B) (a : S ⟶ P) :
    pullbackCurveHom S a ≫ (u_univ.of.obj.map ≫ Limits.pullback.fst _ _) = ((pullbackObj S a).of.obj.map ≫ Limits.pullback.fst _ _)
  pullbackFrame (S : Over B) (a : S ⟶ P) :
    SheafOfModules.free (R := S.left.ringCatSheaf) (ULift.{u} (Fin (3 * d + n - 1))) ≅
      (Scheme.Modules.pushforward (pullbackObj S a).of.obj.curve.toBase).obj
        (pol.sheaf S (pullbackObj S a)).obj
  pullbackFrame_compat (S : Over B) (a : S ⟶ P) (j : Fin (3 * d + n - 1)) :
    SheafOfModules.ιFree (ULift.up j) ≫ frame_univ.hom ≫
      (Scheme.Modules.pushforward u_univ.of.obj.curve.toBase).map
        ((Scheme.Modules.pullbackPushforwardAdjunction (pullbackCurveHom S a)).unit.app
          (pol.sheaf P u_univ).obj ≫
          (Scheme.Modules.pushforward (pullbackCurveHom S a)).map
            (pol.pullbackIso a (pullbackObj S a) u_univ (pullbackCurveHom S a)
              (pullbackCurve_isPullback S a) (pullbackCurve_markings S a)
              (pullbackCurve_f S a)).hom.hom) ≫
      (Scheme.Modules.pushforwardComp (pullbackCurveHom S a) u_univ.of.obj.curve.toBase).hom.app
        (pol.sheaf S (pullbackObj S a)).obj ≫
      (Scheme.Modules.pushforwardCongr (pullbackCurve_isPullback S a).w).hom.app
        (pol.sheaf S (pullbackObj S a)).obj ≫
      (Scheme.Modules.pushforwardComp (pullbackObj S a).of.obj.curve.toBase a.left).inv.app
        (pol.sheaf S (pullbackObj S a)).obj =
    SheafOfModules.unitToPushforwardObjUnit a.left.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward a.left).map
        (SheafOfModules.ιFree (ULift.up j) ≫ (pullbackFrame S a).hom)
  framed_aut_eq_refl (S : Over B)
      (v : MarkedMapObject Y.hom S.hom n)
      (v_stable : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap v.of.obj)
      (v_deg :
        ∀ (K : Type u) [Field K] [IsAlgClosed K]
          (s : Spec (.of K) ⟶ S.left),
          let C_s := Limits.pullback v.of.obj.curve.toBase s
          let p_C : C_s ⟶ v.of.obj.curve.total := Limits.pullback.fst v.of.obj.curve.toBase s
          letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd v.of.obj.curve.toBase s⟩
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ))
      (frame_v :
        SheafOfModules.free (R := S.left.ringCatSheaf) (ULift.{u} (Fin (3 * d + n - 1))) ≅
          (Scheme.Modules.pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)
      (iso_v : v ≅ v)
      (c_v : v.of.obj.curve.total ⟶ v.of.obj.curve.total)
      (hc_v : c_v = iso_v.inv.iso.hom.hom.curve.hom)
      (h_pb : CategoryTheory.IsPullback c_v v.of.obj.curve.toBase v.of.obj.curve.toBase (CommaMorphism.left (𝟙 S)))
      (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ c_v = CommaMorphism.left (𝟙 S) ≫ v.of.obj.curve.marking i)
      (hc_f : c_v ≫ (v.of.obj.map ≫ Limits.pullback.fst _ _) = (v.of.obj.map ≫ Limits.pullback.fst _ _))
      (hc_base : c_v ≫ v.of.obj.curve.toBase = v.of.obj.curve.toBase)
      (h_frame :
        frame_v.hom ≫
          (Scheme.Modules.pushforward v.of.obj.curve.toBase).map
            ((Scheme.Modules.pullbackPushforwardAdjunction c_v).unit.app (pol.sheaf S v).obj ≫
              (Scheme.Modules.pushforward c_v).map
                (pol.pullbackIso (𝟙 S) v v c_v h_pb h_mark hc_f).hom.hom) ≫
          (Scheme.Modules.pushforwardComp c_v v.of.obj.curve.toBase).hom.app (pol.sheaf S v).obj ≫
          (Scheme.Modules.pushforwardCongr hc_base).hom.app (pol.sheaf S v).obj =
        frame_v.hom) :
      iso_v = Iso.refl v
  universal_bijection (S : Over B)
      (v : MarkedMapObject Y.hom S.hom n)
      (v_stable : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap v.of.obj)
      (v_deg :
        ∀ (K : Type u) [Field K] [IsAlgClosed K]
          (s : Spec (.of K) ⟶ S.left),
          let C_s := Limits.pullback v.of.obj.curve.toBase s
          let p_C : C_s ⟶ v.of.obj.curve.total := Limits.pullback.fst v.of.obj.curve.toBase s
          letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd v.of.obj.curve.toBase s⟩
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ))
      (frame_v :
        SheafOfModules.free (R := S.left.ringCatSheaf) (ULift.{u} (Fin (3 * d + n - 1))) ≅
          (Scheme.Modules.pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj) :
      (∃! a : S ⟶ P,
        Nonempty { iso : pullbackObj S a ≅ v //
          ∃ (c : v.of.obj.curve.total ⟶ (pullbackObj S a).of.obj.curve.total)
            (_ : c = iso.inv.iso.hom.hom.curve.hom)
            (h_pb : CategoryTheory.IsPullback c v.of.obj.curve.toBase (pullbackObj S a).of.obj.curve.toBase (CommaMorphism.left (𝟙 S)))
            (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ c = CommaMorphism.left (𝟙 S) ≫ (pullbackObj S a).of.obj.curve.marking i)
            (hc_f : c ≫ ((pullbackObj S a).of.obj.map ≫ Limits.pullback.fst _ _) = (v.of.obj.map ≫ Limits.pullback.fst _ _))
            (hc_base : c ≫ (pullbackObj S a).of.obj.curve.toBase = v.of.obj.curve.toBase),
            (pullbackFrame S a).hom ≫
              (Scheme.Modules.pushforward (pullbackObj S a).of.obj.curve.toBase).map
                ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app
                  (pol.sheaf S (pullbackObj S a)).obj ≫
                  (Scheme.Modules.pushforward c).map
                    (pol.pullbackIso (𝟙 S) v (pullbackObj S a) c h_pb h_mark hc_f).hom.hom) ≫
              (Scheme.Modules.pushforwardComp c (pullbackObj S a).of.obj.curve.toBase).hom.app
                (pol.sheaf S v).obj ≫
              (Scheme.Modules.pushforwardCongr hc_base).hom.app (pol.sheaf S v).obj =
            frame_v.hom }) ∧
      (∀ a : S ⟶ P,
        Subsingleton { iso : pullbackObj S a ≅ v //
          ∃ (c : v.of.obj.curve.total ⟶ (pullbackObj S a).of.obj.curve.total)
            (_ : c = iso.inv.iso.hom.hom.curve.hom)
            (h_pb : CategoryTheory.IsPullback c v.of.obj.curve.toBase (pullbackObj S a).of.obj.curve.toBase (CommaMorphism.left (𝟙 S)))
            (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ c = CommaMorphism.left (𝟙 S) ≫ (pullbackObj S a).of.obj.curve.marking i)
            (hc_f : c ≫ ((pullbackObj S a).of.obj.map ≫ Limits.pullback.fst _ _) = (v.of.obj.map ≫ Limits.pullback.fst _ _))
            (hc_base : c ≫ (pullbackObj S a).of.obj.curve.toBase = v.of.obj.curve.toBase),
            (pullbackFrame S a).hom ≫
              (Scheme.Modules.pushforward (pullbackObj S a).of.obj.curve.toBase).map
                ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app
                  (pol.sheaf S (pullbackObj S a)).obj ≫
                  (Scheme.Modules.pushforward c).map
                    (pol.pullbackIso (𝟙 S) v (pullbackObj S a) c h_pb h_mark hc_f).hom.hom) ≫
              (Scheme.Modules.pushforwardComp c (pullbackObj S a).of.obj.curve.toBase).hom.app
                (pol.sheaf S v).obj ≫
              (Scheme.Modules.pushforwardCongr hc_base).hom.app (pol.sheaf S v).obj =
            frame_v.hom })

end

end HodgeAtoms.Stack
