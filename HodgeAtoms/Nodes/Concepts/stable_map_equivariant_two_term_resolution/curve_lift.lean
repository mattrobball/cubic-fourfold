module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.point_laws

public noncomputable section
open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms
variable {B : Scheme.{0}} {n : ℕ} {Y S : Over B} {C : PointedPrestableFamily S.left n}

/-- A genus-zero marked map with the source curve fixed, specified by its morphism into the relative target over the base. -/
structure FrameCurvePoint (Y S : Over B) (C : PointedPrestableFamily S.left n) where
  genus : GenusZero C.toBase
  f : C.total ⟶ pullback Y.hom S.hom
  w : f ≫ pullback.snd _ _ = C.toBase

/-- The marked map obtained by forgetting that its source curve was fixed. -/
abbrev FrameCurvePoint.marked (x : FrameCurvePoint Y S C) : MarkedMapObject Y.hom S.hom n :=
  ⟨⟨⟨C,x.f,x.w⟩,x.genus⟩⟩

/-- The point of the target on the total space of the source curve. -/
abbrev FrameCurvePoint.target (x : FrameCurvePoint Y S C) : Over.mk (C.toBase ≫ S.hom) ⟶ Y :=
  Over.homMk (x.f ≫ pullback.fst _ _) (by rw [Category.assoc, pullback.condition, ← Category.assoc, x.w] ; rfl)

/-- Two maps from a fixed curve differ by translation by a group point on the base. -/
abbrev FrameCurvePoint.Moves {G : Over B} [GrpObj G] [ModObj G Y] (g : S ⟶ G)
    (x y : FrameCurvePoint Y S C) : Prop :=
  ((Over.homMk C.toBase : Over.mk (C.toBase ≫ S.hom) ⟶ S) ≫ g) • x.target = y.target

variable (G : Over B) [GrpObj G] [ModObj G Y]

/-- A linearization of a system of line bundles on the source curves of marked maps assigns isomorphisms from translates to the original objects, respecting the unit, multiplication and cartesian maps. -/
structure FrameLineLift (L : MarkedLineSystem Y n) where
  iso : ∀ {S : Over B} {C : PointedPrestableFamily S.left n} (g : S ⟶ G)
    (x y : FrameCurvePoint Y S C), FrameCurvePoint.Moves g x y → (L.sheaf S y.marked ≅ L.sheaf S x.marked)
  unit : ∀ {S : Over B} {C : PointedPrestableFamily S.left n} (x : FrameCurvePoint Y S C)
    (e : FrameCurvePoint.Moves (1 : S ⟶ G) x x), iso 1 x x e = Iso.refl _
  mul : ∀ {S : Over B} {C : PointedPrestableFamily S.left n} (g h : S ⟶ G)
    (x y z : FrameCurvePoint Y S C) (ex : FrameCurvePoint.Moves h x y)
    (ey : FrameCurvePoint.Moves g y z) (ez : FrameCurvePoint.Moves (g * h) x z),
    iso (g * h) x z ez = iso g y z ey ≪≫ iso h x y ex
  natural : ∀ {S T : Over B} {C : PointedPrestableFamily S.left n} {D : PointedPrestableFamily T.left n}
    {a : S ⟶ T} {g : T ⟶ G} {h : S ⟶ G} (_hg : a ≫ g = h)
    {x y : FrameCurvePoint Y T D} {u v : FrameCurvePoint Y S C}
    (e : FrameCurvePoint.Moves g x y) (e' : FrameCurvePoint.Moves h u v)
    (k : C.total ⟶ D.total) (sq : IsPullback k C.toBase D.toBase a.left)
    (hm : ∀ i, C.marking i ≫ k = a.left ≫ D.marking i)
    (ex : k ≫ x.target.left = u.target.left) (ey : k ≫ y.target.left = v.target.left),
    let c : MarkedCartesianMap a u.marked x.marked := ⟨k,sq,hm,ex⟩
    let d : MarkedCartesianMap a v.marked y.marked := ⟨k,sq,hm,ey⟩
    (InvertibleSheaf.pullback c.hom).mapIso (iso g x y e) ≪≫ L.iso c =
        L.iso d ≪≫ iso h u v e'

/-- A linearization of a system of modules on the bases of marked maps assigns isomorphisms from translates to the original objects, respecting the unit, multiplication and cartesian maps. -/
structure FrameModuleLift (M : MarkedModuleSystem Y n) where
  iso : ∀ {S : Over B} {C : PointedPrestableFamily S.left n} (g : S ⟶ G)
    (x y : FrameCurvePoint Y S C), FrameCurvePoint.Moves g x y → (M.obj S y.marked ≅ M.obj S x.marked)
  unit : ∀ {S : Over B} {C : PointedPrestableFamily S.left n} (x : FrameCurvePoint Y S C)
    (e : FrameCurvePoint.Moves (1 : S ⟶ G) x x), iso 1 x x e = Iso.refl _
  mul : ∀ {S : Over B} {C : PointedPrestableFamily S.left n} (g h : S ⟶ G)
    (x y z : FrameCurvePoint Y S C) (ex : FrameCurvePoint.Moves h x y)
    (ey : FrameCurvePoint.Moves g y z) (ez : FrameCurvePoint.Moves (g * h) x z),
    iso (g * h) x z ez = iso g y z ey ≪≫ iso h x y ex
  natural : ∀ {S T : Over B} {C : PointedPrestableFamily S.left n} {D : PointedPrestableFamily T.left n}
    {a : S ⟶ T} {g : T ⟶ G} {h : S ⟶ G} (_hg : a ≫ g = h)
    {x y : FrameCurvePoint Y T D} {u v : FrameCurvePoint Y S C}
    (e : FrameCurvePoint.Moves g x y) (e' : FrameCurvePoint.Moves h u v)
    (k : C.total ⟶ D.total) (sq : IsPullback k C.toBase D.toBase a.left)
    (hm : ∀ i, C.marking i ≫ k = a.left ≫ D.marking i)
    (ex : k ≫ x.target.left = u.target.left) (ey : k ≫ y.target.left = v.target.left),
    let c : MarkedCartesianMap a u.marked x.marked := ⟨k,sq,hm,ex⟩
    let d : MarkedCartesianMap a v.marked y.marked := ⟨k,sq,hm,ey⟩
    (Scheme.Modules.pullback a.left).map (iso g x y e).hom ≫ M.map c =
        M.map d ≫ (iso h u v e').hom

end HodgeAtoms
