module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.module_system
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pair_action
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.gl_point_aut
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_pullback_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_transport

import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack

public noncomputable section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack
variable {B : Scheme.{u}} {Y : Over B} {n : ℕ}

/-- The projection from the pulled back source curve to the original one, as a cartesian map of
marked maps. -/
def MarkedCartesianMap.ofPull {S T : Over B} (a : T ⟶ S) (X : MarkedMapObject Y.hom S.hom n) :
    MarkedCartesianMap a ((markedMapPull Y.hom n a).obj X) X :=
  ⟨pullback.fst X.of.obj.curve.toBase a.left, IsPullback.of_hasPullback _ _,
    fun _ => pullback.lift_fst _ _ _, (MarkedMapPrestack.pull_map_fst a X).symm⟩

/-- The cartesian projection used to pull back frames has the first projection of the scheme pullback as its map of curves. -/
theorem MarkedCartesianMap.ofPull_hom {S T : Over B} (a : T ⟶ S) (X : MarkedMapObject Y.hom S.hom n) :
    (ofPull a X).hom = pullback.fst X.of.obj.curve.toBase a.left := (rfl)

/-- The projections commute with morphisms of marked maps. -/
theorem MarkedCartesianMap.ofPull_naturality {S T : Over B} (a : T ⟶ S)
    {X X' : MarkedMapObject Y.hom S.hom n} (f : X ⟶ X') :
    ((markedMapPull Y.hom n a).map f).iso.inv.hom.curve.hom ≫ (ofPull a X).hom =
      (ofPull a X').hom ≫ f.iso.inv.hom.curve.hom :=
  by
    have h : (markedMapPull Y.hom n a).map (Groupoid.inv f) =
        Groupoid.inv ((markedMapPull Y.hom n a).map f) := by
      simp only [Groupoid.inv_eq_inv, Functor.map_inv]
    have h2 := MarkedMapPrestack.pull_map_curve a (Groupoid.inv f)
    rw [h] at h2
    change ((markedMapPull Y.hom n a).map f).iso.inv.hom.curve.hom = _ at h2
    rw [h2, ofPull_hom, ofPull_hom]
    exact pullback.lift_fst _ _ _

/-- The projections of an iterated pullback compose to the projection of the composite. -/
theorem MarkedCartesianMap.ofPull_comp {R S T : Over B} (a : S ⟶ T) (b : R ⟶ S)
    (X : MarkedMapObject Y.hom T.hom n) :
    ((markedMapPullComp Y.hom n a b).inv.app X).iso.inv.hom.curve.hom ≫
        (ofPull b ((markedMapPull Y.hom n a).obj X)).hom ≫ (ofPull a X).hom =
      (ofPull (b ≫ a) X).hom :=
  by
    change ((markedMapPullComp Y.hom n a b).hom.app X).iso.hom.hom.curve.hom ≫ _ = _
    rw [MarkedMapPrestack.pullComp_hom_curve, ofPull_hom, ofPull_hom, ofPull_hom]
    exact pullbackLeftPullbackSndIso_inv_fst _ _ _

namespace MarkedModuleSystem
variable (M : MarkedModuleSystem Y n)

/-- The base change maps to the pulled back marked map are natural for morphisms. -/
theorem map_ofPull_naturality {S T : Over B} (a : T ⟶ S) {X X' : MarkedMapObject Y.hom S.hom n}
    (f : X ⟶ X') :
    (Scheme.Modules.pullback a.left).map (M.transport f) ≫ M.map (.ofPull a X') =
      M.map (.ofPull a X) ≫ M.transport ((markedMapPull Y.hom n a).map f) :=
  M.transport_naturality f _ _ _ (MarkedCartesianMap.ofPull_naturality a f)

/-- The base change maps to iterated pullbacks compose. -/
theorem map_ofPull_comp {R S T : Over B} (a : S ⟶ T) (b : R ⟶ S)
    (X : MarkedMapObject Y.hom T.hom n) :
    (Scheme.Modules.pullback b.left).map (M.map (.ofPull a X)) ≫
        M.map (.ofPull b ((markedMapPull Y.hom n a).obj X)) ≫
          M.transport ((markedMapPullComp Y.hom n a b).inv.app X) =
      (pullbackComp b.left a.left).hom.app (M.obj T X) ≫
        M.map (a := b ≫ a) (y := (markedMapPull Y.hom n (b ≫ a)).obj X) (x := X)
          (.ofPull (b ≫ a) X) :=
  M.map_map_transport _ _ _ _ (MarkedCartesianMap.ofPull_comp a b X)

variable (P : (stableMapSlicePseudofunctor Y.hom n).ObjectProperty) [P.IsClosedUnderMapObj]

/-- The base change maps of a system of modules are isomorphisms on the marked maps in a full
substack of the stack of stable maps. -/
def IsBaseChangeOn : Prop :=
  ∀ (S T : Over B) (a : T ⟶ S) (X : P.fullsubcategory.obj ⟨op S⟩),
    IsIso (M.map (.ofPull a X.obj.obj))

/-- If base change along every cartesian map into an object of the substack is an isomorphism, the
system has base change on the substack. -/
theorem isBaseChangeOn_of_isIso
    (h : ∀ (S T : Over B) (a : T ⟶ S) (X : P.fullsubcategory.obj ⟨op S⟩)
      (y : MarkedMapObject Y.hom T.hom n) (c : MarkedCartesianMap a y X.obj.obj),
      IsIso (M.map c)) : M.IsBaseChangeOn P :=
  fun S T a X => h S T a X _ _

variable {P}

/-- Base change to the pullback of an object of the substack is an isomorphism. -/
theorem IsBaseChangeOn.isIso_map {M : MarkedModuleSystem Y n} (hM : M.IsBaseChangeOn P)
    {S T : Over B} (a : T ⟶ S) (X : P.fullsubcategory.obj ⟨op S⟩) :
    IsIso (M.map (.ofPull a X.obj.obj)) := hM S T a X

variable (hM : M.IsBaseChangeOn P) (I : Type u)

/-- The transport of a frame along a morphism of marked maps. -/
def pushFrame {I : Type u} {T : Over B} {X X' : MarkedMapObject Y.hom T.hom n} (f : X ⟶ X')
    (φ : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ M.obj T X) :
    SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ M.obj T X' := φ ≪≫ M.transportIso f

/-- The transport of a frame is its composite with the transport of the modules. -/
theorem pushFrame_hom {I : Type u} {T : Over B} {X X' : MarkedMapObject Y.hom T.hom n}
    (f : X ⟶ X') (φ : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ M.obj T X) :
    (M.pushFrame f φ).hom = φ.hom ≫ M.transport f :=
  congrArg (fun k => φ.hom ≫ k) (M.transportIso_hom f)

/-- The pullback of a frame along a map of bases, when base change is an isomorphism. -/
def pullFrame {I : Type u} {T' T : Over B} (a : T' ⟶ T) (X : MarkedMapObject Y.hom T.hom n)
    (h : IsIso (M.map (.ofPull a X)))
    (φ : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ M.obj T X) :
    SheafOfModules.free (R := T'.left.ringCatSheaf) I ≅
      M.obj T' ((markedMapPull Y.hom n a).obj X) :=
  (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom I).symm ≪≫
    (Scheme.Modules.pullback a.left).mapIso φ ≪≫
      @asIso _ _ _ _ (M.map (.ofPull a X)) h

/-- The pullback of a frame is the pulled back isomorphism followed by base change. -/
theorem pullFrame_hom {I : Type u} {T' T : Over B} (a : T' ⟶ T)
    (X : MarkedMapObject Y.hom T.hom n) (h : IsIso (M.map (.ofPull a X)))
    (φ : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ M.obj T X) :
    (M.pullFrame a X h φ).hom =
      (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback a.left).map φ.hom ≫ M.map (.ofPull a X) := (rfl)

/-- Transport of frames along the identity is the identity. -/
theorem pushFrame_id {I : Type u} {T : Over B} {X : MarkedMapObject Y.hom T.hom n}
    (φ : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ M.obj T X) :
    M.pushFrame (𝟙 X) φ = φ :=
  Iso.ext ((M.pushFrame_hom (𝟙 X) φ).trans
    ((congrArg (fun k => φ.hom ≫ k) (M.transport_id X)).trans (Category.comp_id φ.hom)))

/-- Transport of frames respects composition. -/
theorem pushFrame_comp {I : Type u} {T : Over B} {X X' X'' : MarkedMapObject Y.hom T.hom n}
    (f : X ⟶ X') (g : X' ⟶ X'')
    (φ : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ M.obj T X) :
    M.pushFrame (f ≫ g) φ = M.pushFrame g (M.pushFrame f φ) := by
  refine Iso.ext ((M.pushFrame_hom (f ≫ g) φ).trans
    (Eq.trans ?_ (M.pushFrame_hom g (M.pushFrame f φ)).symm))
  refine (congrArg (fun k => φ.hom ≫ k) (M.transport_comp f g)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun k => k ≫ M.transport g) (M.pushFrame_hom f φ).symm)

/-- Pullback of frames commutes with transport. -/
theorem pullFrame_pushFrame {I : Type u} {T' T : Over B} (a : T' ⟶ T)
    {X X' : MarkedMapObject Y.hom T.hom n} (f : X ⟶ X') (h : IsIso (M.map (.ofPull a X)))
    (h' : IsIso (M.map (.ofPull a X')))
    (φ : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ M.obj T X) :
    M.pullFrame a X' h' (M.pushFrame f φ) =
      M.pushFrame ((markedMapPull Y.hom n a).map f) (M.pullFrame a X h φ) := by
  refine Iso.ext ((M.pullFrame_hom a X' h' (M.pushFrame f φ)).trans
    (Eq.trans ?_ (M.pushFrame_hom _ (M.pullFrame a X h φ)).symm))
  refine (congrArg (fun k => (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom I).inv ≫
    (Scheme.Modules.pullback a.left).map k ≫ M.map (.ofPull a X')) (M.pushFrame_hom f φ)).trans ?_
  exact (framePull_map a.left I (M.obj T X) (M.obj T X') _ _ φ.hom (M.transport f)
    (M.map (.ofPull a X)) (M.map (.ofPull a X')) _ (M.map_ofPull_naturality a f)).trans
      (congrArg (fun k => k ≫ M.transport ((markedMapPull Y.hom n a).map f))
        (M.pullFrame_hom a X h φ).symm)

/-- Pullback of frames along a composite is the iterated pullback. -/
theorem pullFrame_comp {I : Type u} {T'' T' T : Over B} (a : T' ⟶ T) (b : T'' ⟶ T')
    (X : MarkedMapObject Y.hom T.hom n) (h : IsIso (M.map (.ofPull a X)))
    (h' : IsIso (M.map (.ofPull b ((markedMapPull Y.hom n a).obj X))))
    (h'' : IsIso (M.map (.ofPull (b ≫ a) X)))
    (φ : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ M.obj T X) :
    M.pullFrame (b ≫ a) X h'' φ =
      M.pushFrame ((markedMapPullComp Y.hom n a b).inv.app X)
        (M.pullFrame b _ h' (M.pullFrame a X h φ)) := by
  let X₁ := (markedMapPull Y.hom n a).obj X
  refine Iso.ext ((M.pullFrame_hom (b ≫ a) X h'' φ).trans
    (Eq.trans ?_ (M.pushFrame_hom _ (M.pullFrame b X₁ h' (M.pullFrame a X h φ))).symm))
  refine (framePull_comp a.left b.left I (M.obj T X) (M.obj T' X₁) _ _ (M.map (.ofPull a X))
    (M.map (.ofPull b X₁)) _ (M.map (a := b ≫ a) (.ofPull (b ≫ a) X)) φ.hom
    (M.map_ofPull_comp a b X)).trans ?_
  refine congrArg (fun k => k ≫ M.transport ((markedMapPullComp Y.hom n a b).inv.app X)) ?_
  refine Eq.trans ?_ (M.pullFrame_hom b X₁ h' (M.pullFrame a X h φ)).symm
  exact congrArg (fun k => (SheafOfModules.pullbackObjFreeIso b.left.toRingCatSheafHom I).inv ≫
    (Scheme.Modules.pullback b.left).map k ≫ M.map (.ofPull b X₁)) (M.pullFrame_hom a X h φ).symm

/-- The frames of a system of modules, on a full substack where the modules satisfy base change:
isomorphisms from the free module with basis `I`. -/
def frames : FrameTransportSystem.{u, u} P.fullsubcategory where
  Fr T X := SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ M.obj T X.obj.obj
  push {_ _ _} f φ := M.pushFrame f.hom.hom φ
  pull {_ _} a {X} φ := M.pullFrame a X.obj.obj (hM.isIso_map a X) φ
  push_id {_ _} φ := M.pushFrame_id φ
  push_comp {_ _ _ _} f g φ := M.pushFrame_comp f.hom.hom g.hom.hom φ
  pull_push {_ _} a {X X'} f φ :=
    M.pullFrame_pushFrame a f.hom.hom (hM.isIso_map a X) (hM.isIso_map a X') φ
  pull_comp {_ _ _} a b {X} φ :=
    M.pullFrame_comp a b X.obj.obj (hM.isIso_map a X)
      (hM.isIso_map b ((P.fullsubcategory.map a.op.toLoc).toFunctor.obj X))
      (hM.isIso_map (b ≫ a) X) φ

variable {I}

/-- A frame of the system is an isomorphism from the free module. -/
def frameEquiv {T : Over B} {X : P.fullsubcategory.obj ⟨op T⟩} :
    (M.frames hM I).Fr T X ≃
      (SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ M.obj T X.obj.obj) :=
  Equiv.refl _

/-- Transport in the frame system is the transport of isomorphisms. -/
theorem frameEquiv_push {T : Over B} {X X' : P.fullsubcategory.obj ⟨op T⟩} (f : X ⟶ X')
    (v : (M.frames hM I).Fr T X) :
    M.frameEquiv hM ((M.frames hM I).push f v) = M.pushFrame f.hom.hom (M.frameEquiv hM v) :=
  (rfl)

/-- Pullback in the frame system is the pullback of isomorphisms. -/
theorem frameEquiv_pull {T' T : Over B} (a : T' ⟶ T) {X : P.fullsubcategory.obj ⟨op T⟩}
    (v : (M.frames hM I).Fr T X) :
    M.frameEquiv hM (X := (P.fullsubcategory.map a.op.toLoc).toFunctor.obj X)
        ((M.frames hM I).pull (X := X) a v) =
      M.pullFrame a X.obj.obj (hM.isIso_map a X) (M.frameEquiv hM v) := (rfl)

/-- If the pullback of the module of an object along a map of bases is free, the pullback of the
object has a frame. -/
theorem nonempty_frame_of_free {T' T : Over B} (a : T' ⟶ T)
    (X : P.fullsubcategory.obj ⟨op T⟩)
    (h : Nonempty (SheafOfModules.free (R := T'.left.ringCatSheaf) I ≅
      (Scheme.Modules.pullback a.left).obj (M.obj T X.obj.obj))) :
    Nonempty ((M.frames hM I).Fr T' ((P.fullsubcategory.map a.op.toLoc).toFunctor.obj X)) := by
  obtain ⟨e⟩ := h
  exact ⟨(M.frameEquiv hM (X := (P.fullsubcategory.map a.op.toLoc).toFunctor.obj X)).symm
    (e ≪≫ @asIso _ _ _ _ (M.map (.ofPull a X.obj.obj)) (hM.isIso_map a X))⟩

/-- If the module of an object is free near a point of the base, the object has a frame near that
point. -/
theorem exists_frame_of_free (T : Over B) (X : P.fullsubcategory.obj ⟨op T⟩) (t : T.left)
    (h : ∃ V : T.left.Opens, t ∈ V ∧
      Nonempty (SheafOfModules.free (R := V.toScheme.ringCatSheaf) I ≅
        (Scheme.Modules.pullback V.ι).obj (M.obj T X.obj.obj))) :
    ∃ V : T.left.Opens, t ∈ V ∧ Nonempty ((M.frames hM I).Fr (Over.mk (V.ι ≫ T.hom))
      ((P.fullsubcategory.map
        (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj X)) := by
  obtain ⟨V, ht, e⟩ := h
  exact ⟨V, ht, M.nonempty_frame_of_free hM (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T) X e⟩

end MarkedModuleSystem

section Action
variable {R : Type u} [CommRing R] {Y : Over (Spec (CommRingCat.of R))} {n : ℕ}
  (M : MarkedModuleSystem Y n)
  {P : (stableMapSlicePseudofunctor Y.hom n).ObjectProperty} [P.IsClosedUnderMapObj]
  (hM : M.IsBaseChangeOn P) (r : ℕ)

/-- Changing the basis of a frame commutes with transport. -/
theorem MarkedModuleSystem.pushFrame_glPointAut {T : Over (Spec (CommRingCat.of R))}
    {X X' : MarkedMapObject Y.hom T.hom n} (f : X ⟶ X')
    (g : T ⟶ (TauCeti.GeneralLinear.groupScheme R r).X)
    (φ : SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin r)) ≅ M.obj T X) :
    M.pushFrame f ((glPointAut R r g).symm ≪≫ φ) = (glPointAut R r g).symm ≪≫ M.pushFrame f φ := by
  refine Iso.ext ((M.pushFrame_hom f _).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (fun k => (glPointAut R r g).inv ≫ k) (M.pushFrame_hom f φ).symm

/-- Changing the basis of a frame commutes with pullback. -/
theorem MarkedModuleSystem.pullFrame_glPointAut {T' T : Over (Spec (CommRingCat.of R))}
    (a : T' ⟶ T) (X : MarkedMapObject Y.hom T.hom n) (h : IsIso (M.map (.ofPull a X)))
    (g : T ⟶ (TauCeti.GeneralLinear.groupScheme R r).X)
    (φ : SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin r)) ≅ M.obj T X) :
    M.pullFrame a X h ((glPointAut R r g).symm ≪≫ φ) =
      (glPointAut R r (a ≫ g)).symm ≪≫ M.pullFrame a X h φ := by
  refine Iso.ext ((M.pullFrame_hom a X h _).trans ?_)
  exact (framePull_precomp a.left (ULift.{u} (Fin r)) (M.obj T X) _ (glPointAut R r g)
    (glPointAut R r (a ≫ g)) φ.hom (M.map (.ofPull a X)) (glPointAut_pullback R r a g)).trans
      (congrArg (fun k => (glPointAut R r (a ≫ g)).inv ≫ k) (M.pullFrame_hom a X h φ).symm)

/-- The general linear group acts simply transitively on the frames of a system of modules by
changing the basis. -/
def MarkedModuleSystem.frameAction :
    FrameBasisAction (M.frames hM (ULift.{u} (Fin r)))
      (TauCeti.GeneralLinear.groupScheme R r).X where
  act {_ _} g φ := (M.frameEquiv hM).symm ((glPointAut R r g).symm ≪≫ M.frameEquiv hM φ)
  one {T X} v := by
    rw [glPointAut_one]
    exact Iso.ext (Category.id_comp _)
  mul {T X} g h v := by
    rw [glPointAut_mul]
    exact Iso.ext (Category.assoc _ _ _)
  push {T X X'} f g v := M.pushFrame_glPointAut r f.hom.hom g (M.frameEquiv hM v)
  pull {T' T X} a g v :=
    M.pullFrame_glPointAut r a X.obj.obj (hM.isIso_map a X) g (M.frameEquiv hM v)
  torsor {T X} v v' := existsUnique_symm_trans_eq (fun g => glPointAut R r g)
    (fun α => glPointAut_existsUnique R r α) (M.frameEquiv hM v) (M.frameEquiv hM v')

/-- A point of the general linear group changes a frame by the inverse of its automorphism. -/
theorem MarkedModuleSystem.frameEquiv_act {T : Over (Spec (CommRingCat.of R))}
    {X : P.fullsubcategory.obj ⟨op T⟩} (g : T ⟶ (TauCeti.GeneralLinear.groupScheme R r).X)
    (v : (M.frames hM (ULift.{u} (Fin r))).Fr T X) :
    M.frameEquiv hM ((M.frameAction hM r).act g v) =
      (glPointAut R r g).symm ≪≫ M.frameEquiv hM v := (rfl)

end Action
end HodgeAtoms.Stack
