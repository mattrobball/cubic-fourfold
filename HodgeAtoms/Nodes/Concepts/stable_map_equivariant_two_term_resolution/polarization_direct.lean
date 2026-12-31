module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.polarization_natural
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

public noncomputable section
open CategoryTheory AlgebraicGeometry Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms

/-- A comparison between pullback of direct image and direct image of pullback takes a commuting square of family maps to the corresponding square of direct images. -/
theorem framePushforwardSquare {C D E F : Type*} [Category* C] [Category* D]
    [Category* E] [Category* F] (P : C ⥤ D) (Q : E ⥤ F) (A : C ⥤ E) (B : D ⥤ F)
    (b : P ⋙ B ⟶ A ⋙ Q) {X Y : C} {X' Y' : E}
    (u : X ⟶ Y) (v : X' ⟶ Y') (x : A.obj X ⟶ X') (y : A.obj Y ⟶ Y')
    (h : A.map u ≫ y = x ≫ v) :
    B.map (P.map u) ≫ b.app Y ≫ Q.map y =
      (b.app X ≫ Q.map x) ≫ Q.map v := by
  change (P ⋙ B).map u ≫ b.app Y ≫ Q.map y = _
  rw [NatTrans.naturality_assoc, Category.assoc, Functor.comp_map, ← Q.map_comp, h, Q.map_comp]

/-- The direct image of the genus-zero stable map polarization admits postcomposition transport with the group laws, compatible with the direct image base change maps of marked families. -/
theorem framePolarizationDirectImage {S : Scheme} {G : Over S} [GrpObj G]
    {Y : Scheme} (p : Y ⟶ S) [ModObj G (Over.mk p)] (H : InvertibleSheaf Y) (n : ℕ) :
    let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
    CoherentLinearizationGeneral (G := G) p H₃.obj →
    let U := fun (B : Over S) (C : PointedPrestableFamily B.left n) => Over.mk (C.toBase ≫ B.hom)
    let D := fun (B : Over S) (C : PointedPrestableFamily B.left n) (x : U B C ⟶ Over.mk p) =>
      (pushforward C.toBase).obj (stableMapPolarization C x.left H).obj
    ∃ L : ∀ (B : Over S) (C : PointedPrestableFamily B.left n)
        (g : U B C ⟶ G) (x y : U B C ⟶ Over.mk p), g • x = y → (D B C y ≅ D B C x),
      (∀ (B : Over S) (C : PointedPrestableFamily B.left n),
        (∀ (g h : U B C ⟶ G) (x y z : U B C ⟶ Over.mk p) (hx : h • x = y) (hy : g • y = z)
          (hz : (g * h) • x = z), (L B C (g * h) x z hz).hom =
          (L B C g y z hy).hom ≫ (L B C h x y hx).hom) ∧
        ∀ x, (L B C 1 x x (one_smul _ x)).hom = 𝟙 _) ∧
      ∀ (B B' : Over S) (C : PointedPrestableFamily B.left n)
        (C' : PointedPrestableFamily B'.left n) (b : B' ⟶ B) (k : U B' C' ⟶ U B C)
        (sq : IsPullback k.left C'.toBase C.toBase b.left)
        (hm : ∀ i, C'.marking i ≫ k.left = b.left ≫ C.marking i)
        (g : U B C ⟶ G) (x y : U B C ⟶ Over.mk p) (h : g • x = y)
        (g' : U B' C' ⟶ G) (x' y' : U B' C' ⟶ Over.mk p) (h' : g' • x' = y')
        (_hg : k ≫ g = g') (ex : k.left ≫ x.left = x'.left) (ey : k.left ≫ y.left = y'.left),
        (pullback b.left).map (L B C g x y h).hom ≫
          (pushforwardBaseChange sq.toCommSq).app (stableMapPolarization C x.left H).obj ≫
          (pushforward C'.toBase).map
            (eqToHom (InvertibleSheaf.pullback_obj_obj k.left (stableMapPolarization C x.left H)).symm ≫
            (stableMapPolarizationPullbackIso C C' sq hm ex H).hom.hom) =
        ((pushforwardBaseChange sq.toCommSq).app (stableMapPolarization C y.left H).obj ≫
          (pushforward C'.toBase).map
            (eqToHom (InvertibleSheaf.pullback_obj_obj k.left (stableMapPolarization C y.left H)).symm ≫
            (stableMapPolarizationPullbackIso C C' sq hm ey H).hom.hom)) ≫
          (L B' C' g' x' y' h').hom := by
  intro H₃ lin U D
  obtain ⟨L,laws,nat⟩ := framePolarizationNatural p H n lin
  refine ⟨fun B C g x y h => (pushforward C.toBase).mapIso (L B C g x y h), ?_, ?_⟩
  · intro B C
    constructor
    · intro g h x y z hx hy hz
      simp only [Functor.mapIso_hom, (laws B C).1 g h x y z hx hy hz, Functor.map_comp]
    · intro x
      exact (congrArg (fun f => (pushforward C.toBase).map f) ((laws B C).2 x)).trans
        ((pushforward C.toBase).map_id _)
  intro B B' C C' b k sq hm g x y h g' x' y' h' hg ex ey
  exact framePushforwardSquare (pushforward C.toBase) (pushforward C'.toBase)
    (pullback k.left) (pullback b.left) (pushforwardBaseChange sq.toCommSq)
    (L B C g x y h).hom (L B' C' g' x' y' h').hom
    (eqToHom (InvertibleSheaf.pullback_obj_obj k.left (stableMapPolarization C y.left H)).symm ≫
      (stableMapPolarizationPullbackIso C C' sq hm ey H).hom.hom)
    (eqToHom (InvertibleSheaf.pullback_obj_obj k.left (stableMapPolarization C x.left H)).symm ≫
      (stableMapPolarizationPullbackIso C C' sq hm ex H).hom.hom)
    (by simpa only [Category.assoc] using nat B B' C C' b k sq hm g x y h g' x' y' h' hg ex ey)

end HodgeAtoms
