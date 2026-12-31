module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.degree_restriction
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.total_move
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.curve_lift
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.marked_target
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.marked_res
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.module_system_frames
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.degree_restriction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
variable {B : Scheme.{0}} {Y S G : Over B} {n : ℕ} {C : PointedPrestableFamily S.left n}

/-- Maps from a fixed marked curve into the relative target are determined by their target projections. -/
theorem frameCurvePointExt (x y : FrameCurvePoint Y S C) (h : x.target = y.target) : x = y := by
  have he : x.f = y.f := pullback.hom_ext (congrArg Over.Hom.left h) (x.w.trans y.w.symm)
  cases x
  cases y
  cases he
  rfl

/-- The point on its own source curve defined by a marked map. -/
abbrev framePointOfMarked (Y S : Over B) (x : MarkedMapObject Y.hom S.hom n) :
    FrameCurvePoint Y S x.of.obj.curve := ⟨x.of.property,x.of.obj.map,x.of.obj.w⟩

/-- Postcomposition of a marked map translates its point on the source curve by the given group element. -/
theorem framePointOfMarkedMoves (T : Grp (Over B)) (Y S : Over B) [ModObj T.X Y]
    (x : MarkedMapObject Y.hom S.hom n) (g : S ⟶ T.X) :
    FrameCurvePoint.Moves g (framePointOfMarked Y S x)
      (framePointOfMarked Y S ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y) n S g).obj x)) :=
  Over.OverMorphism.ext (framePostcompositionTarget T Y S x g)

variable [GrpObj G] [ModObj G Y] {M : MarkedModuleSystem Y n} (W : FrameModuleLift G M)

/-- Transport of frames by the identity group point is the identity even with the translated endpoint supplied separately. -/
theorem frameMoveIsoUnit (x y : FrameCurvePoint Y S C) (e : FrameCurvePoint.Moves (1 : S ⟶ G) x y)
    {V : S.left.Modules} (φ : V ≅ M.obj S x.marked) :
    HEq (φ ≪≫ (W.iso 1 x y e).symm) φ := by
  have he : x = y := frameCurvePointExt _ _ (by
    unfold FrameCurvePoint.Moves at e
    rwa [MonObj.comp_one, one_smul] at e)
  subst y
  rw [W.unit, Iso.refl_symm, Iso.trans_refl]

/-- Successive translations of a module frame agree with translation by the product, independently of the chosen translated endpoints. -/
theorem frameMoveIsoMul (g h : S ⟶ G) (x y z t : FrameCurvePoint Y S C)
    (ex : FrameCurvePoint.Moves h x y) (ey : FrameCurvePoint.Moves g y z)
    (et : FrameCurvePoint.Moves (g * h) x t)
    {V : S.left.Modules} (φ : V ≅ M.obj S x.marked) :
    HEq (φ ≪≫ (W.iso (g * h) x t et).symm)
      ((φ ≪≫ (W.iso h x y ex).symm) ≪≫ (W.iso g y z ey).symm) := by
  have he : z = t := frameCurvePointExt _ _ (by
    unfold FrameCurvePoint.Moves at ex ey et
    rwa [MonObj.comp_mul, mul_smul, ex, ey] at et)
  subst t
  rw [W.mul g h x y z ex ey et, Iso.trans_symm, Iso.trans_assoc]

section
variable {R : Type} [CommRing R] {Y : Over (Spec (CommRingCat.of R))}
  {P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty} [P.IsClosedUnderMapObj]
  {Q : (stableMapSlicePseudofunctor Y.hom n).ObjectProperty} [Q.IsClosedUnderMapObj]
  (hp : ∀ S (x : P.fullsubcategory.obj ⟨op S⟩), (stableMapObjectProperty Y.hom n).prop ⟨op S⟩ x.obj)
  (hq : ∀ S (x : P.fullsubcategory.obj ⟨op S⟩), Q.prop ⟨op S⟩ ⟨x.obj,hp S x⟩)
  (T : Grp (Over (Spec (CommRingCat.of R)))) [ModObj T.X Y]
  (ha : ∀ U (g : (yonedaGrp.obj T).obj (op U)) (X : MarkedMapObject Y.hom U.hom n),
    P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y) n U g).obj X))

/-- Postcomposing a fibre arrow and adjusting the endpoint by an equality preserves its underlying map of curves. -/
theorem frameMarkedCurveCompatibility {U : Over (Spec (CommRingCat.of R))}
    {x y z : P.fullsubcategory.obj ⟨op U⟩} (f : x ⟶ y) (e : y = z) :
    HEq (f ≫ eqToHom e).hom.iso.hom.hom.curve.hom f.hom.iso.hom.hom.curve.hom := by
  subst z
  rw [eqToHom_refl, Category.comp_id]

/-- Heterogeneous equality of maps into the curves of two reindexed marked maps with common original curve implies equality of the composites to that original curve. -/
theorem frameCurveHomComp {U V : Over B} {X : Over B} {Z : Scheme}
    {D : PointedPrestableFamily V.left n} (a : U ⟶ V) (x y : FrameCurvePoint X V D)
    (f : Z ⟶ ((markedMapPull X.hom n a).obj x.marked).of.obj.curve.total)
    (j : Z ⟶ ((markedMapPull X.hom n a).obj y.marked).of.obj.curve.total)
    (e : HEq j f) : j ≫ pullback.fst D.toBase a.left = f ≫ pullback.fst D.toBase a.left :=
  congrArg (fun m : Z ⟶ pullback D.toBase a.left => m ≫ pullback.fst D.toBase a.left) (eq_of_heq e)

/-- The cartesian map of source curves attached to a total arrow is unchanged by postcomposition, including its endpoint identification. -/
theorem framePostcompCurveHom {x y : P.fullsubcategory.CoGrothendieck} (f : x ⟶ y)
    {g : (yonedaGrp.obj T).obj (op x.base)} {h : (yonedaGrp.obj T).obj (op y.base)}
    (e : (yonedaGrp.obj T).map f.base.op h = g) :
    let A := restrictMarkedMapStrictSliceAction T Y (TargetPresheafAction.ofModObj T Y) n P ha
    HEq (A.totalMap f e).fiber.hom.iso.hom.hom.curve.hom f.fiber.hom.iso.hom.hom.curve.hom := by
  intro A
  exact frameMarkedCurveCompatibility (P := P) _ _

/-- Translation of a frame by the inverse of the linearization on its module. -/
def frameMarkedMove (M : MarkedModuleSystem Y n) (hM : M.IsBaseChangeOn Q) (r : ℕ)
    (W : FrameModuleLift T.X M) :
    let A := restrictMarkedMapStrictSliceAction T Y (TargetPresheafAction.ofModObj T Y) n P ha
    let F := frameDegreeRestrict hp hq (M.frames hM (ULift.{0} (Fin r)))
    ∀ (x : P.fullsubcategory.CoGrothendieck) (g : (yonedaGrp.obj T).obj (op x.base)),
      F.Fr x.base x.fiber → F.Fr x.base (A.totalObj x g).fiber := by
  let A := restrictMarkedMapStrictSliceAction T Y (TargetPresheafAction.ofModObj T Y) n P ha
  let X (x : P.fullsubcategory.CoGrothendieck) := framePointOfMarked Y x.base x.fiber.obj
  have moves (x : P.fullsubcategory.CoGrothendieck) (g : (yonedaGrp.obj T).obj (op x.base)) :
      FrameCurvePoint.Moves (G := T.X) g (X x) (X (A.totalObj x g)) :=
    framePointOfMarkedMoves T Y x.base x.fiber.obj g
  let I := ULift.{0} (Fin r)
  let move (x : P.fullsubcategory.CoGrothendieck) (g : (yonedaGrp.obj T).obj (op x.base))
      (v : SheafOfModules.free (R := x.base.left.ringCatSheaf) I ≅ M.obj x.base x.fiber.obj) :=
    v ≪≫ (W.iso g (X x) (X (A.totalObj x g)) (moves x g)).symm
  exact move

/-- Frame translation along the strict postcomposition action is natural on the total category. -/
theorem frameMarkedNaturality (M : MarkedModuleSystem Y n) (hM : M.IsBaseChangeOn Q) (r : ℕ)
    (W : FrameModuleLift T.X M)
    (L : FrameTotalTransport (frameDegreeRestrict hp hq (M.frames hM (ULift.{0} (Fin r))))
      (frameDegreeBasis hp hq _ (M.frameAction hM r))) :
    let A := restrictMarkedMapStrictSliceAction T Y (TargetPresheafAction.ofModObj T Y) n P ha
    let m := frameMarkedMove hp hq T ha M hM r W
    ∀ {x y : P.fullsubcategory.CoGrothendieck} (f : x ⟶ y) {g : (yonedaGrp.obj T).obj (op x.base)}
      {h : (yonedaGrp.obj T).obj (op y.base)} (e : (yonedaGrp.obj T).map f.base.op h = g) v,
      m x g (L.res f v) = L.res (A.totalMap f e) (m y h v) := by
  let A := restrictMarkedMapStrictSliceAction T Y (TargetPresheafAction.ofModObj T Y) n P ha
  let X (x : P.fullsubcategory.CoGrothendieck) := framePointOfMarked Y x.base x.fiber.obj
  have moves (x : P.fullsubcategory.CoGrothendieck) (g : (yonedaGrp.obj T).obj (op x.base)) :
      FrameCurvePoint.Moves (G := T.X) g (X x) (X (A.totalObj x g)) :=
    framePointOfMarkedMoves T Y x.base x.fiber.obj g
  let I := ULift.{0} (Fin r)
  let move (x : P.fullsubcategory.CoGrothendieck) (g : (yonedaGrp.obj T).obj (op x.base))
      (v : SheafOfModules.free (R := x.base.left.ringCatSheaf) I ≅ M.obj x.base x.fiber.obj) :=
    v ≪≫ (W.iso g (X x) (X (A.totalObj x g)) (moves x g)).symm
  have spec {x y : P.fullsubcategory.CoGrothendieck} (f : x ⟶ y)
      (v : SheafOfModules.free (R := y.base.left.ringCatSheaf) I ≅ M.obj y.base (X y).marked) :
      M.pushFrame (X := (X x).marked) (X' := (markedMapPull Y.hom n f.base).obj (X y).marked)
        f.fiber.hom (L.res f v) = M.pullFrame f.base (X y).marked
          (hM.isIso_map f.base ⟨⟨y.fiber.obj,hp _ y.fiber⟩,hq _ y.fiber⟩) v :=
    L.spec f v
  intro _ _ x y f g h e v
  exact frameMarkedNatural W (a := f.base) (g := h) (h := g) e
      (x := X y) (y := X (A.totalObj y h)) (u := X x) (v := X (A.totalObj x g)) (moves y h) (moves x g)
      f.fiber.hom (A.totalMap f e).fiber.hom (frameCurveHomComp
        (Z := x.fiber.obj.of.obj.curve.total) f.base (X y) (X (A.totalObj y h))
        f.fiber.hom.iso.hom.hom.curve.hom (A.totalMap f e).fiber.hom.iso.hom.hom.curve.hom
        (framePostcompCurveHom T ha f e))
      (hM.isIso_map f.base ⟨⟨y.fiber.obj,hp _ y.fiber⟩,hq _ y.fiber⟩)
      (hM.isIso_map f.base ⟨⟨(A.totalObj y h).fiber.obj,hp _ (A.totalObj y h).fiber⟩,hq _ (A.totalObj y h).fiber⟩)
      v (L.res f v) (L.res (A.totalMap f e) (move y h v)) (spec f v) (spec (A.totalMap f e) (move y h v))

/-- A linearized module system on marked maps gives a linearization of the restricted frame system for the strict postcomposition action, commuting with the general linear group. -/
theorem frameMarkedLift (M : MarkedModuleSystem Y n) (hM : M.IsBaseChangeOn Q) (r : ℕ)
    (W : FrameModuleLift T.X M)
    (L : FrameTotalTransport (frameDegreeRestrict hp hq (M.frames hM (ULift.{0} (Fin r))))
      (frameDegreeBasis hp hq _ (M.frameAction hM r))) :
    Nonempty (FrameTotalLinearization L (restrictMarkedMapStrictSliceAction T Y
      (TargetPresheafAction.ofModObj T Y) n P ha)) := by
  let A := restrictMarkedMapStrictSliceAction T Y (TargetPresheafAction.ofModObj T Y) n P ha
  let X (x : P.fullsubcategory.CoGrothendieck) := framePointOfMarked Y x.base x.fiber.obj
  have moves (x : P.fullsubcategory.CoGrothendieck) (g : (yonedaGrp.obj T).obj (op x.base)) :
      FrameCurvePoint.Moves (G := T.X) g (X x) (X (A.totalObj x g)) :=
    framePointOfMarkedMoves T Y x.base x.fiber.obj g
  refine ⟨⟨frameMarkedMove hp hq T ha M hM r W, frameMarkedNaturality hp hq T ha M hM r W L, ?_, ?_, ?_⟩⟩
  · intro x g k v
    exact Iso.trans_assoc _ _ _
  · intro x v
    exact frameMoveIsoUnit W (X x) (X (A.totalObj x 1)) (moves x 1) v
  · intro x g h v
    exact frameMoveIsoMul W g h (X x) (X (A.totalObj x h)) (X (A.totalObj (A.totalObj x h) g))
      (X (A.totalObj x (g * h))) (moves x h) (moves (A.totalObj x h) g) (moves x (g * h)) v

end
end HodgeAtoms
