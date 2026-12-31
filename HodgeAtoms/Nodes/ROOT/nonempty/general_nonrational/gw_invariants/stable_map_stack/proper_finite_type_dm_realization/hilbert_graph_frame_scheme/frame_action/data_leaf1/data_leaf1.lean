module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.fine_moduli_scheme_of_framed_stable_maps_data

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1

noncomputable section

/-- Frame change on the represented functor over an affine base. Its action is a
module object for the general linear group. The matrix of a point acts on the
free sheaf by its pulled-back coordinate entries. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.data_leaf1"]
structure FrameChangeTransformation
    {R : Type u} [CommRing R]
    (Y : Over (Spec (.of R)))
    (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hH : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of R)),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H))
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (pol : HodgeAtoms.Stack.StableMapPolarizationData Y H hH n d hd)
    (D : HodgeAtoms.Stack.FineModuliSchemeOfFramedStableMapsData Y H hH n d hd pol)
    where
  /-- The automorphism of the free rank `3 * d + n - 1` sheaf over `T` determined by the
  point `g` of the general linear group scheme: matrix multiplication by `g` on the
  standard generators of the free sheaf. -/
  glAut :
    ∀ (T : Over (Spec (.of R))),
      (T ⟶ (TauCeti.GeneralLinear.groupScheme R (3 * d + n - 1)).X) →
        (SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin (3 * d + n - 1))) ≅
          SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin (3 * d + n - 1))))
  /-- Pull the universal matrix back along the given point, in the standard basis. -/
  glAut_matrix (T : Over (Spec (.of R)))
      (g : T ⟶ (TauCeti.GeneralLinear.groupScheme R (3 * d + n - 1)).X) :
    let rank := 3 * d + n - 1
    let eval := (Scheme.ΓSpecIso (.of (TauCeti.GeneralLinear.coordinateHopfAlgebra R rank))).inv ≫
      (g.left ≫ eqToHom (TauCeti.GeneralLinear.groupScheme_X_left R rank)).appTop
    (glAut T g).hom = (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeMatrixHom
      (X := T.left) (fun (i j : ULift.{u} (Fin rank)) =>
        eval (TauCeti.GeneralLinear.genericMatrix R rank i.down j.down))).hom
  /-- The action `act T` is a `ModObj`-action of `TauCeti.GeneralLinear.groupScheme R (3 * d + n - 1)`
  on the representing scheme `D.P`. -/
  isModObjAction :
    CategoryTheory.ModObj (TauCeti.GeneralLinear.groupScheme R (3 * d + n - 1)).X D.P
  /-- The frame-change action: `act T g a` is the class `[(ξ, φ ∘ g⁻¹)]`. -/
  act_eq :
    ∀ (T : Over (Spec (.of R)))
      (g : T ⟶ (TauCeti.GeneralLinear.groupScheme R (3 * d + n - 1)).X)
      (a : T ⟶ D.P),
      let act := fun (T : Over (Spec (.of R)))
          (g : T ⟶ (TauCeti.GeneralLinear.groupScheme R (3 * d + n - 1)).X) (a : T ⟶ D.P) =>
        lift g a ≫ isModObjAction.smul
      Nonempty { iso : D.pullbackObj T (act T g a) ≅ D.pullbackObj T a //
        ∃ (c : (D.pullbackObj T a).of.obj.curve.total ⟶
            (D.pullbackObj T (act T g a)).of.obj.curve.total)
          (_ : c = iso.inv.iso.hom.hom.curve.hom)
          (h_pb : CategoryTheory.IsPullback c (D.pullbackObj T a).of.obj.curve.toBase
            (D.pullbackObj T (act T g a)).of.obj.curve.toBase (CommaMorphism.left (𝟙 T)))
          (h_mark : ∀ i : Fin n, (D.pullbackObj T a).of.obj.curve.marking i ≫ c =
            CommaMorphism.left (𝟙 T) ≫ (D.pullbackObj T (act T g a)).of.obj.curve.marking i)
          (hc_f : c ≫ ((D.pullbackObj T (act T g a)).of.obj.map ≫ Limits.pullback.fst _ _) =
            ((D.pullbackObj T a).of.obj.map ≫ Limits.pullback.fst _ _))
          (hc_base : c ≫ (D.pullbackObj T (act T g a)).of.obj.curve.toBase =
            (D.pullbackObj T a).of.obj.curve.toBase),
          (D.pullbackFrame T (act T g a)).hom ≫
            (Scheme.Modules.pushforward (D.pullbackObj T (act T g a)).of.obj.curve.toBase).map
              ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app
                  (pol.sheaf T (D.pullbackObj T (act T g a))).obj ≫
                (Scheme.Modules.pushforward c).map
                  (pol.pullbackIso (𝟙 T) (D.pullbackObj T a) (D.pullbackObj T (act T g a))
                    c h_pb h_mark hc_f).hom.hom) ≫
            (Scheme.Modules.pushforwardComp c
              (D.pullbackObj T (act T g a)).of.obj.curve.toBase).hom.app
                (pol.sheaf T (D.pullbackObj T a)).obj ≫
            (Scheme.Modules.pushforwardCongr hc_base).hom.app
              (pol.sheaf T (D.pullbackObj T a)).obj =
          ((glAut T g).symm.trans (D.pullbackFrame T a)).hom }

/-- Evaluation of the represented action at a test-scheme point. -/
abbrev FrameChangeTransformation.act
    {R : Type u} [CommRing R] {Y : Over (Spec (.of R))}
    {H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left} {hH} {n d : ℕ} {hd}
    {pol : HodgeAtoms.Stack.StableMapPolarizationData Y H hH n d hd} {D}
    (F : FrameChangeTransformation Y H hH n d hd pol D) (T : Over (Spec (.of R)))
    (g : T ⟶ (TauCeti.GeneralLinear.groupScheme R (3 * d + n - 1)).X) (a : T ⟶ D.P) :
    T ⟶ D.P :=
  letI := F.isModObjAction
  g • a

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1
