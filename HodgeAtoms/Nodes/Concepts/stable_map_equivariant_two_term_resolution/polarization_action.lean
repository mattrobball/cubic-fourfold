module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.point_laws
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback

public noncomputable section
open CategoryTheory AlgebraicGeometry Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms

/-- The stable map polarization factors into the fixed log dualizing module and the pullback of the cube of the target line, using the marking ideal identification. -/
theorem framePolarizationFactors {B Y : Scheme} {n : ℕ} (C : PointedPrestableFamily B n)
    (H : InvertibleSheaf Y) (x : C.total ⟶ Y) :
    let ω := (schemeNodalDualizingDescent (𝟙 B) C.toBase C.toBase (Category.comp_id _)).1
    let I := ∏ i, (C.marking i).ker
    let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
    Nonempty ((stableMapPolarization C x H).obj ≅
      (ω.obj ⊗ I.sheaf.dual) ⊗ (pullback x).obj H₃.obj) := by
  intro ω I H₃
  let h := C.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
  let D := InvertibleSheaf.dual h.toInvertibleSheaf
  let A := (InvertibleSheaf.pullback x).obj H₃
  exact ⟨InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.tensorProduct ω D) A ≪≫
    ((InvertibleSheaf.tensorProductObjIso ω D ≪≫
      (Iso.refl ω.obj ⊗ᵢ eqToIso ((InvertibleSheaf.dual_obj h.toInvertibleSheaf).trans
        (congrArg (fun M : C.total.Modules => M.dual) h.toInvertibleSheaf_obj)))) ⊗ᵢ
        eqToIso (InvertibleSheaf.pullback_obj_obj x H₃))⟩

/-- Conjugating a group action by fibrewise comparisons after applying a functor preserves multiplication and the unit. -/
theorem framePolarizationTensor {V W : Type*} [Category* V] [Category* W]
    {I G : Type*} [Group G] [MulAction G I] (E : I → V) (D : I → W)
    (P : V ⥤ W) (e : ∀ i, D i ≅ P.obj (E i))
    (F : ∀ (g : G) (x y : I), g • x = y → (E y ≅ E x))
    (mul : ∀ (g h : G) (x y z : I) (hx : h • x = y) (hy : g • y = z)
      (hz : (g * h) • x = z), (F (g * h) x z hz).hom = (F g y z hy).hom ≫ (F h x y hx).hom)
    (unit : ∀ x, (F 1 x x (one_smul _ x)).hom = 𝟙 _) :
    ∃ L : ∀ (g : G) (x y : I), g • x = y → (D y ≅ D x),
      (∀ g x y h, (L g x y h).hom = (e y).hom ≫ P.map (F g x y h).hom ≫ (e x).inv) ∧
      (∀ (g h : G) (x y z : I) (hx : h • x = y) (hy : g • y = z) (hz : (g * h) • x = z),
        (L (g * h) x z hz).hom = (L g y z hy).hom ≫ (L h x y hx).hom) ∧
      ∀ x, (L 1 x x (one_smul _ x)).hom = 𝟙 _ := by
  refine ⟨fun g x y h => e y ≪≫ P.mapIso (F g x y h) ≪≫ (e x).symm, ?_, ?_, ?_⟩
  · intros; rfl
  · intro g h x y z hx hy hz
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, mul g h x y z hx hy hz,
      Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  · intro x
    change (e x).hom ≫ P.map (F 1 x x (one_smul _ x)).hom ≫ (e x).inv = 𝟙 _
    rw [unit x, P.map_id, Category.id_comp, Iso.hom_inv_id]

/-- Linearizing the target cube transports stable map polarizations under postcomposition on every pointed family. Transport acts on the hyperplane factor only, with natural hyperplane maps for arbitrary base changes, and satisfies multiplication and the unit. -/
theorem framePolarizationAction {S : Scheme} {G : Over S} [GrpObj G]
    {Y : Scheme} (p : Y ⟶ S) [ModObj G (Over.mk p)] (H : InvertibleSheaf Y) :
    let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
    CoherentLinearizationGeneral (G := G) p H₃.obj →
    ∃ F : ∀ {U : Over S} (g : U ⟶ G) (x y : U ⟶ Over.mk p), g • x = y →
        ((pullback y.left).obj H₃.obj ≅ (pullback x.left).obj H₃.obj),
      (∀ {U V : Over S} (k : V ⟶ U) (g : U ⟶ G) (x y : U ⟶ Over.mk p)
        (h : g • x = y) (g' : V ⟶ G) (x' y' : V ⟶ Over.mk p) (h' : g' • x' = y')
        (_hg : k ≫ g = g') (ex : k.left ≫ x.left = x'.left) (ey : k.left ≫ y.left = y'.left),
        (F g' x' y' h').hom = (pullbackCongr ey.symm).hom.app H₃.obj ≫
          (pullbackComp k.left y.left).inv.app H₃.obj ≫ (pullback k.left).map (F g x y h).hom ≫
          (pullbackComp k.left x.left).hom.app H₃.obj ≫ (pullbackCongr ex).hom.app H₃.obj) ∧
      ∀ (B : Over S) {n : ℕ} (C : PointedPrestableFamily B.left n),
      let U := Over.mk (C.toBase ≫ B.hom)
      let ω := (schemeNodalDualizingDescent (𝟙 B.left) C.toBase C.toBase (Category.comp_id _)).1
      let I := ∏ i, (C.marking i).ker
      let P := tensorLeft (ω.obj ⊗ I.sheaf.dual)
      let D := fun x : U ⟶ Over.mk p => (stableMapPolarization C x.left H).obj
      let Factors := ∀ x : U ⟶ Over.mk p, D x ≅ P.obj ((pullback x.left).obj H₃.obj)
      Nonempty Factors ∧ ∀ e : Factors, ∃ (L : ∀ (g : U ⟶ G) (x y : U ⟶ Over.mk p), g • x = y → (D y ≅ D x)),
        (∀ g x y h, (L g x y h).hom = (e y).hom ≫ P.map (F g x y h).hom ≫ (e x).inv) ∧
        (∀ (g h : U ⟶ G) (x y z : U ⟶ Over.mk p) (hx : h • x = y) (hy : g • y = z)
          (hz : (g * h) • x = z),
          (L (g * h) x z hz).hom = (L g y z hy).hom ≫ (L h x y hx).hom) ∧
        ∀ x, (L 1 x x (one_smul _ x)).hom = 𝟙 _ := by
  intro H₃ lin
  obtain ⟨F,nat,mul,unit⟩ := frameLinearizationPoint p lin
  refine ⟨@F,nat,?_⟩
  intro B n C U ω I P D Factors
  refine ⟨⟨fun x => (framePolarizationFactors C H x.left).some⟩, fun e => ?_⟩
  exact framePolarizationTensor (fun x : U ⟶ Over.mk p => (pullback x.left).obj H₃.obj)
    D P e (F (U := U)) mul unit

end HodgeAtoms
