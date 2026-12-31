module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.polarization_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.polarization_base.api

public noncomputable section
open CategoryTheory AlgebraicGeometry Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms

/-- The endpoint formula for a transported hyperplane identification is equivalent in the forward direction to the commuting square with the two pullback composition comparisons. -/
theorem framePolarizationHyperplane {U V Y : Scheme} (E : Y.Modules)
    (k : V ⟶ U) (x y : U ⟶ Y) (x' y' : V ⟶ Y)
    (ex : k ≫ x = x') (ey : k ≫ y = y')
    (u : (pullback y).obj E ⟶ (pullback x).obj E)
    (v : (pullback y').obj E ⟶ (pullback x').obj E)
    (h : v = (pullbackCongr ey.symm).hom.app E ≫
      (pullbackComp k y).inv.app E ≫ (pullback k).map u ≫
      (pullbackComp k x).hom.app E ≫ (pullbackCongr ex).hom.app E) :
    (pullback k).map u ≫ ((pullbackComp k x).hom.app E ≫
        eqToHom (congrArg (fun j => (pullback j).obj E) ex)) =
      ((pullbackComp k y).hom.app E ≫ eqToHom (congrArg (fun j => (pullback j).obj E) ey)) ≫ v := by
  subst x' y'
  rw [h]
  simp only [pullbackCongr, eqToIso.hom, eqToHom_refl, NatTrans.id_app, Category.assoc,
    Category.comp_id, Category.id_comp, Iso.hom_inv_id_app_assoc]

/-- Postcomposition acts on stable map polarizations for all pointed families. The resulting isomorphisms respect multiplication and the identity and commute with the canonical polarization comparison for every marking-preserving Cartesian change of family. -/
theorem framePolarizationNatural {S : Scheme} {G : Over S} [GrpObj G]
    {Y : Scheme} (p : Y ⟶ S) [ModObj G (Over.mk p)] (H : InvertibleSheaf Y) (n : ℕ) :
    let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
    CoherentLinearizationGeneral (G := G) p H₃.obj →
    let U := fun (B : Over S) (C : PointedPrestableFamily B.left n) => Over.mk (C.toBase ≫ B.hom)
    let D := fun (B : Over S) (C : PointedPrestableFamily B.left n) (x : U B C ⟶ Over.mk p) =>
      (stableMapPolarization C x.left H).obj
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
        (pullback k.left).map (L B C g x y h).hom ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj k.left (stableMapPolarization C x.left H)).symm ≫
          (stableMapPolarizationPullbackIso C C' sq hm ex H).hom.hom =
        eqToHom (InvertibleSheaf.pullback_obj_obj k.left (stableMapPolarization C y.left H)).symm ≫
          (stableMapPolarizationPullbackIso C C' sq hm ey H).hom.hom ≫
          (L B' C' g' x' y' h').hom := by
  intro H₃ lin U D
  obtain ⟨F,nat,act⟩ := framePolarizationAction p H lin
  obtain ⟨e,he⟩ := framePolarizationBaseChange H n
  let A := fun (B : Over S) (C : PointedPrestableFamily B.left n) =>
    (act B C).2 (fun x => e C x.left)
  let L := fun (B : Over S) (C : PointedPrestableFamily B.left n) => (A B C).choose
  refine ⟨L,fun B C => (A B C).choose_spec.2,?_⟩
  intro B B' C C' b k sq hm g x y h g' x' y' h' hg ex ey
  obtain ⟨a,ha⟩ := he C C' sq hm
  have hF := framePolarizationHyperplane H₃.obj k.left x.left y.left x'.left y'.left ex ey
    (F g x y h).hom (F g' x' y' h').hom (nat k g x y h g' x' y' h' hg ex ey)
  have hs := framePolarizationSquare (pullback k.left)
    (e C y.left) (e C x.left) (e C' y'.left) (e C' x'.left) a _ _ _ _ hF
  dsimp only [L]
  rw [(A B C).choose_spec.1, (A B' C').choose_spec.1, ha _ _ ex, ha _ _ ey]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hs ⊢
  exact hs

end HodgeAtoms
