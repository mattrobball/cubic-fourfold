module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.module_system_frames
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_scheme

public noncomputable section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- The free module with basis `I` on `X`. -/
local notation3 "fr[" X ", " I "]" => SheafOfModules.free (R := Scheme.ringCatSheaf X) I
/-- The identification of the pullback of the free module with the free module. -/
local notation3 "pf[" f ", " I "]" =>
  SheafOfModules.pullbackObjFreeIso (Scheme.Hom.toRingCatSheafHom f) I

namespace MarkedModuleSystem
section General
variable {B : Scheme.{u}} {Y : Over B} {n : ℕ} (M : MarkedModuleSystem Y n)

/-- Pulling back a frame of a base changed module in two steps: first base change, then pullback
along `l`, is the pulled back isomorphism followed by base change along the composite. -/
theorem pushFrame_pullFrame_of_pullback {I : Type u} {T U Q : Over B} (b : U ⟶ Q) (l : T ⟶ U)
    (X : MarkedMapObject Y.hom Q.hom n) (h : IsIso (M.map (.ofPull b X)))
    (h' : IsIso (M.map (.ofPull l ((markedMapPull Y.hom n b).obj X))))
    (ψ : fr[U.left, I] ≅ (Scheme.Modules.pullback b.left).obj (M.obj Q X)) :
    (M.pushFrame ((markedMapPullComp Y.hom n b l).inv.app X)
      (M.pullFrame l _ h' (ψ ≪≫ @asIso _ _ _ _ (M.map (.ofPull b X)) h))).hom =
      (pf[l.left, I].inv ≫ (Scheme.Modules.pullback l.left).map ψ.hom ≫
        (Scheme.Modules.pullbackComp l.left b.left).hom.app (M.obj Q X)) ≫
          M.map (a := l ≫ b) (.ofPull (l ≫ b) X) := by
  refine (M.pushFrame_hom _ _).trans ?_
  refine (congrArg (fun k => k ≫ M.transport ((markedMapPullComp Y.hom n b l).inv.app X))
    (M.pullFrame_hom l _ h' _)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (fun k => pf[l.left, I].inv ≫ k) ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine (congrArg (fun k => k ≫ _)
    ((Scheme.Modules.pullback l.left).map_comp ψ.hom (M.map (.ofPull b X)))).trans ?_
  exact (Category.assoc _ _ _).trans
    (congrArg (fun k => (Scheme.Modules.pullback l.left).map ψ.hom ≫ k) (M.map_ofPull_comp b l X))

variable {P : (stableMapSlicePseudofunctor Y.hom n).ObjectProperty} [P.IsClosedUnderMapObj]
  (hM : M.IsBaseChangeOn P)

/-- The frame of the pullback of an object given by a frame of the pulled back module. -/
def frameOfPullback {I : Type u} {U Q : Over B} (b : U ⟶ Q) (X : P.fullsubcategory.obj ⟨op Q⟩)
    (ψ : fr[U.left, I] ≅ (Scheme.Modules.pullback b.left).obj (M.obj Q X.obj.obj)) :
    (M.frames hM I).Fr U ((P.fullsubcategory.map b.op.toLoc).toFunctor.obj X) :=
  (M.frameEquiv hM (X := (P.fullsubcategory.map b.op.toLoc).toFunctor.obj X)).symm
    (ψ ≪≫ @asIso _ _ _ _ (M.map (.ofPull b X.obj.obj)) (hM.isIso_map b X))

/-- The frame of the pullback is the isomorphism followed by base change. -/
theorem frameEquiv_frameOfPullback_hom {I : Type u} {U Q : Over B} (b : U ⟶ Q)
    (X : P.fullsubcategory.obj ⟨op Q⟩)
    (ψ : fr[U.left, I] ≅ (Scheme.Modules.pullback b.left).obj (M.obj Q X.obj.obj)) :
    (M.frameEquiv hM (X := (P.fullsubcategory.map b.op.toLoc).toFunctor.obj X)
      (M.frameOfPullback hM b X ψ)).hom = ψ.hom ≫ M.map (.ofPull b X.obj.obj) :=
  congrArg Iso.hom ((M.frameEquiv hM
    (X := (P.fullsubcategory.map b.op.toLoc).toFunctor.obj X)).apply_symm_apply _)

/-- Transporting the frame of a pullback along `l` gives the frame of the pulled back
isomorphism. -/
theorem push_pull_frameOfPullback {I : Type u} {T U Q : Over B} (b : U ⟶ Q) (l : T ⟶ U)
    (p : T ⟶ Q) (h : l ≫ b = p) (hl : l.left ≫ b.left = p.left)
    (X : P.fullsubcategory.obj ⟨op Q⟩)
    (ψ : fr[U.left, I] ≅ (Scheme.Modules.pullback b.left).obj (M.obj Q X.obj.obj)) :
    (M.frameEquiv hM (X := (P.fullsubcategory.map p.op.toLoc).toFunctor.obj X)
      ((M.frames hM I).push ((P.fullsubcategory.mapComp' b.op.toLoc l.op.toLoc p.op.toLoc
        (by subst h; rfl)).inv.toNatTrans.app X)
        ((M.frames hM I).pull l (M.frameOfPullback hM b X ψ)))).hom =
      (pf[l.left, I].inv ≫ (Scheme.Modules.pullback l.left).map ψ.hom ≫
        (Scheme.Modules.pullbackComp l.left b.left).hom.app (M.obj Q X.obj.obj) ≫
          (Scheme.Modules.pullbackCongr hl).hom.app (M.obj Q X.obj.obj)) ≫
        M.map (.ofPull p X.obj.obj) := by
  subst h
  have hc : (Scheme.Modules.pullbackCongr hl).hom.app (M.obj Q X.obj.obj) = 𝟙 _ := by
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom]
    rfl
  have hk : P.fullsubcategory.mapComp' b.op.toLoc l.op.toLoc (l ≫ b).op.toLoc rfl =
      P.fullsubcategory.mapComp b.op.toLoc l.op.toLoc := P.fullsubcategory.mapComp'_eq_mapComp _ _
  refine (congrArg (fun k => (M.frameEquiv hM
    (X := (P.fullsubcategory.map (l ≫ b).op.toLoc).toFunctor.obj X)
      ((M.frames hM I).push (k.inv.toNatTrans.app X)
        ((M.frames hM I).pull l (M.frameOfPullback hM b X ψ)))).hom) hk).trans ?_
  have h1 := (M.frameEquiv hM
    (X := (P.fullsubcategory.map b.op.toLoc).toFunctor.obj X)).apply_symm_apply
      (ψ ≪≫ @asIso _ _ _ _ (M.map (.ofPull b X.obj.obj)) (hM.isIso_map b X))
  refine (congrArg Iso.hom ((M.frameEquiv_push hM _ _).trans (congrArg (M.pushFrame _)
    ((M.frameEquiv_pull hM l _).trans (congrArg (M.pullFrame l _
      (hM.isIso_map l ((P.fullsubcategory.map b.op.toLoc).toFunctor.obj X))) h1))))).trans ?_
  refine (M.pushFrame_pullFrame_of_pullback b l X.obj.obj (hM.isIso_map b X)
    (hM.isIso_map l ((P.fullsubcategory.map b.op.toLoc).toFunctor.obj X)) ψ).trans ?_
  refine congrArg (fun k => (pf[l.left, I].inv ≫ (Scheme.Modules.pullback l.left).map ψ.hom ≫ k) ≫
    M.map (a := l ≫ b) (.ofPull (l ≫ b) X.obj.obj)) ?_
  exact ((congrArg (fun k => _ ≫ k) hc).trans (Category.comp_id _)).symm

end General

/-- Let `X` be a family of stable maps over `Q` in a substack on which the system of modules `M`
has base change, and suppose that the module of `X` is free of rank `r` near every point of `Q`.
Then the frames of the pullbacks of `X` are represented by a scheme `U` affine over `Q`. -/
theorem exists_affine_scheme_of_frames {R : Type u} [CommRing R]
    {Y : Over (Spec (CommRingCat.of R))} {n : ℕ} (M : MarkedModuleSystem Y n)
    {P : (stableMapSlicePseudofunctor Y.hom n).ObjectProperty} [P.IsClosedUnderMapObj]
    (hM : M.IsBaseChangeOn P) (r : ℕ) {Q : Over (Spec (CommRingCat.of R))}
    (X : P.fullsubcategory.obj ⟨op Q⟩)
    (loc : ∀ t : Q.left, ∃ W : Q.left.Opens, t ∈ W ∧
      Nonempty (fr[W.toScheme, ULift.{u} (Fin r)] ≅
        (Scheme.Modules.pullback W.ι).obj (M.obj Q X.obj.obj))) :
    ∃ (U : Over (Spec (CommRingCat.of R))) (b : U ⟶ Q) (_ : IsAffineHom b.left)
      (ψ : (M.frames hM (ULift.{u} (Fin r))).Fr U
        ((P.fullsubcategory.map b.op.toLoc).toFunctor.obj X)),
      ∀ (T : Over (Spec (CommRingCat.of R))) (p : T ⟶ Q)
        (β : (M.frames hM (ULift.{u} (Fin r))).Fr T
          ((P.fullsubcategory.map p.op.toLoc).toFunctor.obj X)),
        ∃! l : T ⟶ U, ∃ h : l ≫ b = p,
          (M.frames hM (ULift.{u} (Fin r))).push
            ((P.fullsubcategory.mapComp' b.op.toLoc l.op.toLoc p.op.toLoc
              (by subst h; rfl)).inv.toNatTrans.app X)
            ((M.frames hM (ULift.{u} (Fin r))).pull l ψ) = β := by
  obtain ⟨U, hU, ψ, hψ⟩ := exists_isAffineHom_frameScheme r Q.hom (M.obj Q X.obj.obj) loc
  let b : Over.mk (U.hom ≫ Q.hom) ⟶ Q := Over.homMk U.hom
  refine ⟨Over.mk (U.hom ≫ Q.hom), b, hU, M.frameOfPullback hM b X ψ, fun T p β => ?_⟩
  let β' := M.frameEquiv hM (X := (P.fullsubcategory.map p.op.toLoc).toFunctor.obj X) β
  let m := @asIso _ _ _ _ (M.map (.ofPull p X.obj.obj)) (hM.isIso_map p X)
  have key : ∀ (l : T ⟶ Over.mk (U.hom ≫ Q.hom)) (h : l ≫ b = p)
      (hl : l.left ≫ U.hom = p.left),
      (M.frames hM (ULift.{u} (Fin r))).push
          ((P.fullsubcategory.mapComp' b.op.toLoc l.op.toLoc p.op.toLoc
            (by subst h; rfl)).inv.toNatTrans.app X)
          ((M.frames hM (ULift.{u} (Fin r))).pull l (M.frameOfPullback hM b X ψ)) = β ↔
        pf[l.left, ULift.{u} (Fin r)].inv ≫ (Scheme.Modules.pullback l.left).map ψ.hom ≫
          (Scheme.Modules.pullbackComp l.left U.hom).hom.app (M.obj Q X.obj.obj) ≫
            (Scheme.Modules.pullbackCongr hl).hom.app (M.obj Q X.obj.obj) =
          (β' ≪≫ m.symm).hom := by
    intro l h hl
    have h1 := M.push_pull_frameOfPullback hM b l p h hl X ψ
    refine Iff.trans ?_ (Iso.eq_comp_inv m).symm
    constructor
    · intro h2
      exact h1.symm.trans (congrArg (fun k => (M.frameEquiv hM
        (X := (P.fullsubcategory.map p.op.toLoc).toFunctor.obj X) k).hom) h2)
    · intro h2
      exact (M.frameEquiv hM (X := (P.fullsubcategory.map p.op.toLoc).toFunctor.obj X)).injective
        (Iso.ext (h1.trans h2))
  obtain ⟨l, hl, hu⟩ := hψ (Over.mk p.left) (β' ≪≫ m.symm)
  have hw : l.left ≫ U.hom = p.left := Over.w l
  have hw' : l.left ≫ U.hom ≫ Q.hom = T.hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ Q.hom) hw).trans (Over.w p))
  have hb : (Over.homMk l.left hw' : T ⟶ Over.mk (U.hom ≫ Q.hom)) ≫ b = p :=
    Over.OverMorphism.ext hw
  refine ⟨Over.homMk l.left hw', ⟨hb, (key _ hb hw).mpr hl⟩, ?_⟩
  rintro k ⟨hk, hk'⟩
  have hkl : k.left ≫ U.hom = p.left := congrArg (fun a => a.left) hk
  have h3 := hu (Over.homMk k.left hkl) ((key k hk hkl).mp hk')
  exact Over.OverMorphism.ext (congrArg (fun a => a.left) h3)

end MarkedModuleSystem
end HodgeAtoms.Stack
