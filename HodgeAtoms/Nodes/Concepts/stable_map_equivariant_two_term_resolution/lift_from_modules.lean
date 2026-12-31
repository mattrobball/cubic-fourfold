module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.curve_lift

public noncomputable section
open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Natural isomorphisms on the underlying modules of a curve line system for translations by arbitrary points on the total space, respecting unit and multiplication, give a linearization for translations from the base. -/
theorem frameLineLiftOfModules {B : Scheme.{0}} {n : ℕ} {Y G : Over B} [GrpObj G] [ModObj G Y]
    (L : MarkedLineSystem Y n)
    (F : ∀ {S : Over B} {C : PointedPrestableFamily S.left n} (g : Over.mk (C.toBase ≫ S.hom) ⟶ G)
      (x y : FrameCurvePoint Y S C), g • x.target = y.target →
      ((L.sheaf S y.marked).obj ≅ (L.sheaf S x.marked).obj))
    (unit : ∀ {S : Over B} {C : PointedPrestableFamily S.left n} (x : FrameCurvePoint Y S C),
      (F 1 x x (one_smul _ _)).hom = 𝟙 _)
    (mul : ∀ {S : Over B} {C : PointedPrestableFamily S.left n}
      (g h : Over.mk (C.toBase ≫ S.hom) ⟶ G) (x y z : FrameCurvePoint Y S C)
      (ex : h • x.target = y.target) (ey : g • y.target = z.target) (ez : (g * h) • x.target = z.target),
      (F (g * h) x z ez).hom = (F g y z ey).hom ≫ (F h x y ex).hom)
    (nat : ∀ {S T : Over B} {C : PointedPrestableFamily S.left n} {D : PointedPrestableFamily T.left n}
      (a : S ⟶ T) (k : Over.mk (C.toBase ≫ S.hom) ⟶ Over.mk (D.toBase ≫ T.hom))
      (sq : IsPullback k.left C.toBase D.toBase a.left)
      (hm : ∀ i, C.marking i ≫ k.left = a.left ≫ D.marking i)
      (g : Over.mk (D.toBase ≫ T.hom) ⟶ G) (x y : FrameCurvePoint Y T D) (e : g • x.target = y.target)
      (h : Over.mk (C.toBase ≫ S.hom) ⟶ G) (u v : FrameCurvePoint Y S C) (e' : h • u.target = v.target)
      (_hg : k ≫ g = h) (ex : k.left ≫ x.target.left = u.target.left) (ey : k.left ≫ y.target.left = v.target.left),
      let c : MarkedCartesianMap a u.marked x.marked := ⟨k.left,sq,hm,ex⟩
      let d : MarkedCartesianMap a v.marked y.marked := ⟨k.left,sq,hm,ey⟩
      (Scheme.Modules.pullback k.left).map (F g x y e).hom ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj k.left (L.sheaf T x.marked)).symm ≫ (L.iso c).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj k.left (L.sheaf T y.marked)).symm ≫
        (L.iso d).hom.hom ≫ (F h u v e').hom) :
    Nonempty (FrameLineLift G L) := by
  let π {S : Over B} (C : PointedPrestableFamily S.left n) : Over.mk (C.toBase ≫ S.hom) ⟶ S :=
    Over.homMk C.toBase
  refine ⟨⟨fun {S C} g x y e => ObjectProperty.isoMk _ (F (π C ≫ g) x y e), ?_, ?_, ?_⟩⟩
  · intro S C x e
    apply Iso.ext
    apply ObjectProperty.hom_ext
    change (F (π C ≫ 1) x x e).hom = 𝟙 _
    have aux (g : Over.mk (C.toBase ≫ S.hom) ⟶ G) (hg : g = 1) (ex : g • x.target = x.target) :
        (F g x x ex).hom = 𝟙 _ := by subst g; exact unit x
    exact aux _ (MonObj.comp_one (π C)) _
  · intro S C g h x y z ex ey ez
    apply Iso.ext
    apply ObjectProperty.hom_ext
    have aux (j : Over.mk (C.toBase ≫ S.hom) ⟶ G) (hj : j = (π C ≫ g) * (π C ≫ h))
        (ej : j • x.target = z.target) :
        (F j x z ej).hom = (F (π C ≫ g) y z ey).hom ≫ (F (π C ≫ h) x y ex).hom := by
      subst j
      exact mul _ _ x y z ex ey ej
    exact aux _ (MonObj.comp_mul (π C) g h) ez
  · intro S T C D a g h hg x y u v e e' k sq hm ex ey c d
    let j : Over.mk (C.toBase ≫ S.hom) ⟶ Over.mk (D.toBase ≫ T.hom) := Over.homMk k (by
      change k ≫ D.toBase ≫ T.hom = C.toBase ≫ S.hom
      rw [← Category.assoc, sq.w, Category.assoc, Over.w])
    have hj : j ≫ π D = π C ≫ a := Over.OverMorphism.ext sq.w
    have eq := nat a j sq hm (π D ≫ g) x y e (π C ≫ h) u v e'
      (by rw [← Category.assoc, hj, Category.assoc, hg]) ex ey
    apply Iso.ext
    apply ObjectProperty.hom_ext
    simp only [Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.FullSubcategory.comp_hom,
      InvertibleSheaf.pullback_map, Category.assoc]
    rw [← Iso.cancel_iso_hom_left (eqToIso (InvertibleSheaf.pullback_obj_obj k (L.sheaf T y.marked))).symm]
    simp only [Iso.symm_hom, eqToIso.inv, eqToHom_refl, Category.id_comp]
    exact eq

end HodgeAtoms
