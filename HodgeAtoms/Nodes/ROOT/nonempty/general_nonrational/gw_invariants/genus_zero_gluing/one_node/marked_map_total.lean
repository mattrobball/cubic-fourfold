module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
universe u
set_option backward.isDefEq.respectTransparency false

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ}

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

/-- The map of source curves induced by an arrow of families of marked maps over an arrow of
bases. -/
def markedMapCurveMap {a b : Fam(sY,n)} (f : a ⟶ b) :
    a.fiber.of.obj.curve.total ⟶ b.fiber.of.obj.curve.total :=
  (show a.fiber ⟶ (markedMapPull sY n f.base).obj b.fiber from f.fiber).iso.hom.hom.curve.hom ≫
    pullback.fst b.fiber.of.obj.curve.toBase f.base.left

private theorem markedMapPullId_curve (T : Over S) (X : MarkedMapObject sY T.hom n) :
    ((markedMapPullId sY n T).hom.app X).iso.hom.hom.curve.hom =
      pullback.fst X.of.obj.curve.toBase (𝟙 T.left) := by
  simp only [markedMapPullId, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
  exact PointedPrestableFamily.pullbackIdIso_hom_hom _

private theorem markedMapPullComp_inv_curve {T T' T'' : Over S} (a : T' ⟶ T) (b : T'' ⟶ T')
    (X : MarkedMapObject sY T.hom n) :
    ((markedMapPullComp sY n a b).inv.app X).iso.hom.hom.curve.hom =
      (pullbackLeftPullbackSndIso X.of.obj.curve.toBase a.left b.left).hom := by
  have hi := congrArg (fun t => t.iso.hom.hom.curve.hom)
    ((markedMapPullComp sY n a b).inv_hom_id_app X)
  have hh := MarkedMapPrestack.pullComp_hom_curve (sY := sY) (n := n) a b X
  let I := pullbackLeftPullbackSndIso X.of.obj.curve.toBase a.left b.left
  have hj : ((markedMapPullComp sY n a b).inv.app X).iso.hom.hom.curve.hom ≫ I.inv = 𝟙 _ :=
    (congrArg (((markedMapPullComp sY n a b).inv.app X).iso.hom.hom.curve.hom ≫ ·) hh).symm.trans hi
  exact (Iso.comp_inv_eq I).mp hj |>.trans (Category.id_comp _)

/-- The identity induces the identity of the source curve. -/
theorem markedMapCurveMap_id (a : Fam(sY,n)) : markedMapCurveMap (𝟙 a) = 𝟙 _ := by
  have h := congrArg (fun t => t.iso.hom.hom.curve.hom)
    ((markedMapPullId sY n a.base).inv_hom_id_app a.fiber)
  exact (congrArg (((markedMapPullId sY n a.base).inv.app a.fiber).iso.hom.hom.curve.hom ≫ ·)
    (markedMapPullId_curve a.base a.fiber)).symm.trans h

/-- Maps of source curves compose. -/
theorem markedMapCurveMap_comp {a b c : Fam(sY,n)} (f : a ⟶ b) (g : b ⟶ c) :
    markedMapCurveMap (f ≫ g) = markedMapCurveMap f ≫ markedMapCurveMap g := by
  let φ : a.fiber ⟶ (markedMapPull sY n f.base).obj b.fiber := f.fiber
  let ψ : b.fiber ⟶ (markedMapPull sY n g.base).obj c.fiber := g.fiber
  let ψ' := (markedMapPull sY n f.base).map ψ
  let ν := (markedMapPullComp sY n g.base f.base).inv.app c.fiber
  have h1 : ψ'.iso.hom.hom.curve.hom ≫
      pullback.fst (((markedMapPull sY n g.base).obj c.fiber).of.obj.curve.toBase) f.base.left =
      pullback.fst b.fiber.of.obj.curve.toBase f.base.left ≫ ψ.iso.hom.hom.curve.hom :=
    (congrArg (· ≫ pullback.fst (((markedMapPull sY n g.base).obj c.fiber).of.obj.curve.toBase)
      f.base.left) (MarkedMapPrestack.pull_map_curve f.base ψ)).trans (pullback.lift_fst _ _ _)
  have h2 : ν.iso.hom.hom.curve.hom ≫
      pullback.fst c.fiber.of.obj.curve.toBase (f.base.left ≫ g.base.left) =
      pullback.fst (((markedMapPull sY n g.base).obj c.fiber).of.obj.curve.toBase) f.base.left ≫
        pullback.fst c.fiber.of.obj.curve.toBase g.base.left :=
    (congrArg (· ≫ pullback.fst c.fiber.of.obj.curve.toBase (f.base.left ≫ g.base.left))
      (markedMapPullComp_inv_curve g.base f.base c.fiber)).trans
        (pullbackLeftPullbackSndIso_hom_fst _ _ _)
  have go {A B C D E F : Scheme.{u}} {x : A ⟶ B} {y : B ⟶ C} {z : C ⟶ D} {w : D ⟶ E}
      {p : C ⟶ F} {q : F ⟶ E} {r : B ⟶ b.fiber.of.obj.curve.total}
      {s : b.fiber.of.obj.curve.total ⟶ F} (k1 : y ≫ p = r ≫ s) (k2 : z ≫ w = p ≫ q) :
      (x ≫ y ≫ z) ≫ w = (x ≫ r) ≫ s ≫ q := by
    simp only [Category.assoc]
    rw [k2, ← Category.assoc y, k1, Category.assoc]
  exact go (x := φ.iso.hom.hom.curve.hom) h1 h2

/-- The map of source curves is cartesian over the base and preserves marks and maps. -/
theorem markedMapCurveMap_cartesian {a b : Fam(sY,n)} (f : a ⟶ b) :
    IsPullback (markedMapCurveMap f) a.fiber.of.obj.curve.toBase
        b.fiber.of.obj.curve.toBase f.base.left ∧
      (∀ i, a.fiber.of.obj.curve.marking i ≫ markedMapCurveMap f =
        f.base.left ≫ b.fiber.of.obj.curve.marking i) ∧
      markedMapCurveMap f ≫ b.fiber.of.obj.map ≫ pullback.fst sY b.base.hom =
        a.fiber.of.obj.map ≫ pullback.fst sY a.base.hom := by
  let b' := (markedMapPull sY n f.base).obj b.fiber
  let φ : a.fiber ⟶ b' := f.fiber
  let I : a.fiber.of.obj.curve.total ≅ pullback b.fiber.of.obj.curve.toBase f.base.left :=
    { hom := φ.iso.hom.hom.curve.hom
      inv := φ.iso.inv.hom.curve.hom
      hom_inv_id := congrArg (fun t => t.hom.curve.hom) φ.iso.hom_inv_id
      inv_hom_id := congrArg (fun t => t.hom.curve.hom) φ.iso.inv_hom_id }
  have hb : I.hom ≫ pullback.snd _ _ = a.fiber.of.obj.curve.toBase :=
    φ.iso.hom.hom.curve.hom_comp_toBase
  have hm (i) : a.fiber.of.obj.curve.marking i ≫ I.hom =
      pullback.lift (f.base.left ≫ b.fiber.of.obj.curve.marking i) (𝟙 _)
        (by rw [Category.assoc, b.fiber.of.obj.curve.marking_comp_toBase, Category.comp_id,
          Category.id_comp]) := φ.iso.hom.hom.curve.marking_comp_hom i
  have hf : I.hom ≫ b'.of.obj.map = a.fiber.of.obj.map := φ.iso.hom.hom.hom_comp_map
  refine ⟨IsPullback.of_iso_pullback ⟨?_⟩ I rfl hb, fun i => ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (I.hom ≫ ·) pullback.condition).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.base.left) hb)
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) (hm i)).trans ?_)
    exact pullback.lift_fst _ _ _
  · refine (Category.assoc _ _ _).trans ((congrArg (I.hom ≫ ·)
      (MarkedMapPrestack.pull_map_fst f.base b.fiber).symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst sY a.base.hom) hf)

/-- An arrow of families is determined by its base and its map of source curves. -/
theorem markedMapCurveMap_ext {a b : Fam(sY,n)} {f g : a ⟶ b} (hb : f.base = g.base)
    (h : markedMapCurveMap f = markedMapCurveMap g) : f = g := by
  obtain ⟨t, f⟩ := f
  obtain ⟨t', g⟩ := g
  obtain rfl : t = t' := hb
  congr 1
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  refine pullback.hom_ext h ?_
  exact (f.iso.hom.hom.curve.hom_comp_toBase).trans (g.iso.hom.hom.curve.hom_comp_toBase).symm

/-- Every cartesian map of source curves that preserves marks and maps comes from an arrow. -/
theorem markedMapCurveMap_exists {a b : Fam(sY,n)} (t : a.base ⟶ b.base)
    (c : a.fiber.of.obj.curve.total ⟶ b.fiber.of.obj.curve.total)
    (hb : IsPullback c a.fiber.of.obj.curve.toBase b.fiber.of.obj.curve.toBase t.left)
    (hm : ∀ i, a.fiber.of.obj.curve.marking i ≫ c = t.left ≫ b.fiber.of.obj.curve.marking i)
    (hf : c ≫ b.fiber.of.obj.map ≫ pullback.fst sY b.base.hom =
      a.fiber.of.obj.map ≫ pullback.fst sY a.base.hom) :
    ∃ f : a ⟶ b, f.base = t ∧ markedMapCurveMap f = c := by
  let b' := (markedMapPull sY n t).obj b.fiber
  let θ : a.fiber.of.obj.curve.total ≅ b'.of.obj.curve.total := hb.isoPullback
  have h1 : θ.hom ≫ pullback.fst b.fiber.of.obj.curve.toBase t.left = c := hb.isoPullback_hom_fst
  have h2 : θ.hom ≫ b'.of.obj.curve.toBase = a.fiber.of.obj.curve.toBase := hb.isoPullback_hom_snd
  have h3 (i) : a.fiber.of.obj.curve.marking i ≫ θ.hom = b'.of.obj.curve.marking i := by
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans
        ((hm i).trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans
        ((a.fiber.of.obj.curve.marking_comp_toBase i).trans
          (b'.of.obj.curve.marking_comp_toBase i).symm))
  have h4 : θ.hom ≫ b'.of.obj.map = a.fiber.of.obj.map := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (θ.hom ≫ ·)
        (MarkedMapPrestack.pull_map_fst t b.fiber)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans hf)
    · exact (Category.assoc _ _ _).trans ((congrArg (θ.hom ≫ ·) b'.of.obj.w).trans
        (h2.trans a.fiber.of.obj.w.symm))
  let e : a.fiber.of.obj ≅ b'.of.obj := PrestableMap.isoMk (PointedPrestableFamily.isoMk θ h2 h3)
    ((congrArg (· ≫ b'.of.obj.map) (PointedPrestableFamily.isoMk_hom_hom θ h2 h3)).trans h4)
  have he : e.hom.curve.hom = θ.hom :=
    (congrArg PointedPrestableFamily.Hom.hom (PrestableMap.isoMk_hom_curve _ _)).trans
      (PointedPrestableFamily.isoMk_hom_hom θ h2 h3)
  refine ⟨⟨t, ⟨ObjectProperty.isoMk _ e⟩⟩, rfl, ?_⟩
  exact (congrArg (· ≫ pullback.fst b.fiber.of.obj.curve.toBase t.left) he).trans h1

end HodgeAtoms
