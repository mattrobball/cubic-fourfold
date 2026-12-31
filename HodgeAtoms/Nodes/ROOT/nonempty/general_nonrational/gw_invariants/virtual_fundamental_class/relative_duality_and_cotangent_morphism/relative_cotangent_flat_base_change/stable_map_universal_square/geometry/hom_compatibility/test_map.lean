module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.curve_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The map on total spaces of a composite of morphisms of marked families. -/
theorem familyHom_comp_left_hom {n : ℕ} {T : Scheme.{0}}
    {X Y Z : MarkedCurveSections.Family n T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (MarkedCurveSections.familyHom (f ≫ g)).left.hom =
      (MarkedCurveSections.familyHom f).left.hom ≫ (MarkedCurveSections.familyHom g).left.hom :=
  congrArg (fun φ => φ.hom.iso.hom.1.left.hom)
    ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T⟩)).map_comp f g)

variable {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
  (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)
  (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P)
  {T : Scheme.{0}} (X : MarkedCurveSections.Family n T)

/-- Let `X` be a marked family over `T`, let `u` be a marked map to `Y` over `W` and let `m` be a
morphism from the restriction of `X` along `a : W ⟶ T` to the curve of `u`. The map carried by `u`,
read on the pullback of the total space of `X` along `a`. -/
def testCurveMap {s : LocallyDiscrete (Over S)ᵒᵖ} (a : s.as.unop.left ⟶ T)
    (u : P.fullsubcategory.obj s)
    (m : ((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X ⟶ (p₀.app s).toFunctor.obj u) :
    pullback (yoneda.map a) (MarkedCurveSections.familyOf X).space.hom.hom ⟶ yoneda.obj Y :=
  (pullbackSymmetry (yoneda.map a) (MarkedCurveSections.familyOf X).space.hom.hom).hom ≫
    (MarkedCurveSections.familyHom (T := s.as.unop.left) m).left.hom ≫ smallCurveMap P p₀ mp u

theorem testCurveMap_def {s : LocallyDiscrete (Over S)ᵒᵖ} (a : s.as.unop.left ⟶ T)
    (u : P.fullsubcategory.obj s)
    (m : ((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X ⟶ (p₀.app s).toFunctor.obj u) :
    testCurveMap P p₀ mp X a u m =
      (pullbackSymmetry (yoneda.map a) (MarkedCurveSections.familyOf X).space.hom.hom).hom ≫
        (MarkedCurveSections.familyHom (T := s.as.unop.left) m).left.hom ≫
          smallCurveMap P p₀ mp u := by
  unfold testCurveMap
  rfl

/-- The map attached to `m` does not change when `u` and `m` are changed by a morphism of marked
maps. -/
theorem testCurveMap_comp_map {s : LocallyDiscrete (Over S)ᵒᵖ} (a : s.as.unop.left ⟶ T)
    {u u' : P.fullsubcategory.obj s} (α : u ⟶ u')
    (m : ((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X ⟶
      (p₀.app s).toFunctor.obj u) :
    testCurveMap P p₀ mp X a u' (m ≫ (p₀.app s).toFunctor.map α) =
      testCurveMap P p₀ mp X a u m := by
  rw [testCurveMap_def, testCurveMap_def]
  refine congrArg (_ ≫ ·) ?_
  refine (congrArg (· ≫ smallCurveMap P p₀ mp u')
    (familyHom_comp_left_hom (T := s.as.unop.left) m ((p₀.app s).toFunctor.map α))).trans ?_
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (familyHom_comp_smallCurveMap P p₀ mp α))

/-- The map attached to `m` lies over the base: followed by the structure map of `Y` it is the
projection to `W` followed by the structure map of `W`. -/
theorem testCurveMap_comp_structure {s : LocallyDiscrete (Over S)ᵒᵖ} (a : s.as.unop.left ⟶ T)
    (u : P.fullsubcategory.obj s)
    (m : ((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X ⟶
      (p₀.app s).toFunctor.obj u) :
    testCurveMap P p₀ mp X a u m ≫ yoneda.map sY =
      pullback.fst (yoneda.map a) (MarkedCurveSections.familyOf X).space.hom.hom ≫
        yoneda.map s.as.unop.hom := by
  have e1 : (u.obj.of.obj.map ≫ pullback.fst sY s.as.unop.hom) ≫ sY =
      u.obj.of.obj.curve.toBase ≫ s.as.unop.hom := by
    have hw : u.obj.of.obj.map ≫ pullback.snd sY s.as.unop.hom = u.obj.of.obj.curve.toBase :=
      u.obj.of.obj.w
    rw [Category.assoc, pullback.condition, ← Category.assoc, hw]
  have e2 : (((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom).1.left.hom ≫
      yoneda.map u.obj.of.obj.curve.toBase =
      (MarkedCurveSections.familyOf (T := s.as.unop.left)
        ((p₀.app s).toFunctor.obj u)).space.hom.hom :=
    congrArg (·.hom) (Over.w (((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom).1)
  have e3 : smallCurveMap P p₀ mp u ≫ yoneda.map sY =
      (MarkedCurveSections.familyOf (T := s.as.unop.left)
        ((p₀.app s).toFunctor.obj u)).space.hom.hom ≫ yoneda.map s.as.unop.hom := by
    rw [smallCurveMap_def]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map e1).trans
        (yoneda.map_comp _ _)))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ yoneda.map s.as.unop.hom) e2)
  have e4 : (MarkedCurveSections.familyHom (T := s.as.unop.left) m).left.hom ≫
      (MarkedCurveSections.familyOf (T := s.as.unop.left)
        ((p₀.app s).toFunctor.obj u)).space.hom.hom =
      pullback.snd (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map a) :=
    congrArg (·.hom) (Over.w (MarkedCurveSections.familyHom (T := s.as.unop.left) m))
  rw [testCurveMap_def]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e3).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ yoneda.map s.as.unop.hom) e4))))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ yoneda.map s.as.unop.hom)
    (pullbackSymmetry_hom_comp_snd (yoneda.map a) _))

/-- The total space of the restriction of a family along a composite maps to the total space of its
restriction along the second map, compatibly with the pullback of tests. -/
theorem restrict_family_square {W W' : Scheme.{0}} (ψ : W' ⟶ W) (a : W ⟶ T) (a' : W' ⟶ T)
    (ha : ψ ≫ a = a') (e : a.op.toLoc ≫ ψ.op.toLoc = a'.op.toLoc)
    (D : pullback (yoneda.map a') (MarkedCurveSections.familyOf X).space.hom.hom ⟶
      pullback (yoneda.map a) (MarkedCurveSections.familyOf X).space.hom.hom)
    (hD₁ : D ≫ pullback.fst _ _ = pullback.fst _ _ ≫ yoneda.map ψ)
    (hD₂ : D ≫ pullback.snd _ _ = pullback.snd _ _) :
    (pullbackSymmetry (yoneda.map a') (MarkedCurveSections.familyOf X).space.hom.hom).hom ≫
      (MarkedCurveSections.familyHom (((markedCurveStack.{0} n).mapComp' a.op.toLoc ψ.op.toLoc
        a'.op.toLoc e).hom.toNatTrans.app X)).left.hom ≫
      pullback.fst (MarkedCurveSections.familyOf
        (((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X)).space.hom.hom
        (yoneda.map ψ) =
      D ≫ (pullbackSymmetry (yoneda.map a)
        (MarkedCurveSections.familyOf X).space.hom.hom).hom := by
  generalize hκ : (MarkedCurveSections.familyHom (((markedCurveStack.{0} n).mapComp' a.op.toLoc
    ψ.op.toLoc a'.op.toLoc e).hom.toNatTrans.app X)).left.hom = κ
  have k1 := familyHom_mapCompHom_fst n a ψ a' ha e X
  have k0 : κ ≫ pullback.snd (MarkedCurveSections.familyOf
      (((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X)).space.hom.hom (yoneda.map ψ) =
      pullback.snd (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map a') := by
    rw [← hκ]
    exact congrArg (·.hom) (Over.w (MarkedCurveSections.familyHom
      (((markedCurveStack.{0} n).mapComp' a.op.toLoc ψ.op.toLoc a'.op.toLoc
        e).hom.toNatTrans.app X)))
  rw [hκ] at k1
  have c1 : pullback.fst (MarkedCurveSections.familyOf
      (((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X)).space.hom.hom (yoneda.map ψ) ≫
      pullback.snd (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map a) =
      pullback.snd (MarkedCurveSections.familyOf
        (((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X)).space.hom.hom
        (yoneda.map ψ) ≫ yoneda.map ψ := pullback.condition
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      k1)).trans ((pullbackSymmetry_hom_comp_fst _ _).trans ?_))
    exact (hD₂.symm.trans (congrArg (D ≫ ·)
      (pullbackSymmetry_hom_comp_fst (yoneda.map a) _).symm)).trans (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (κ ≫ ·) c1).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ yoneda.map ψ) k0))))).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ yoneda.map ψ) (pullbackSymmetry_hom_comp_snd _ _)).trans ?_)))
    exact (hD₁.symm.trans (congrArg (D ≫ ·)
      (pullbackSymmetry_hom_comp_snd (yoneda.map a) _).symm)).trans (Category.assoc _ _ _).symm

/-- Total-space maps of a commutative square `m' ≫ ν = μ ≫ (m restricted along ψ)`. -/
theorem familyHom_restrict_square {W W' : Scheme.{0}} (ψ : W' ⟶ W)
    {A B : MarkedCurveSections.Family n W} {A' B' : MarkedCurveSections.Family n W'} (m : A ⟶ B)
    (m' : A' ⟶ B') (μ : A' ⟶ ((markedCurveStack.{0} n).map ψ.op.toLoc).toFunctor.obj A)
    (ν : B' ⟶ ((markedCurveStack.{0} n).map ψ.op.toLoc).toFunctor.obj B)
    (h : m' ≫ ν = μ ≫ ((markedCurveStack.{0} n).map ψ.op.toLoc).toFunctor.map m) :
    (MarkedCurveSections.familyHom m').left.hom ≫ (MarkedCurveSections.familyHom ν).left.hom ≫
      pullback.fst (MarkedCurveSections.familyOf B).space.hom.hom (yoneda.map ψ) =
    (MarkedCurveSections.familyHom μ).left.hom ≫
      pullback.fst (MarkedCurveSections.familyOf A).space.hom.hom (yoneda.map ψ) ≫
        (MarkedCurveSections.familyHom m).left.hom := by
  have h1 := (familyHom_comp_left_hom m' ν).symm.trans ((congrArg
    (fun r => (MarkedCurveSections.familyHom r).left.hom) h).trans (familyHom_comp_left_hom μ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (familyHom_restrict_fst n ψ m))))

/-- The map attached to the restriction of `m` along `f` is the restriction of the map attached to
`m`. -/
theorem testCurveMap_restrict {s s' : LocallyDiscrete (Over S)ᵒᵖ} (f : s ⟶ s')
    (a : s.as.unop.left ⟶ T) (a' : s'.as.unop.left ⟶ T) (ha : f.as.unop.left ≫ a = a')
    (e : a.op.toLoc ≫ f.as.unop.left.op.toLoc = a'.op.toLoc)
    (u : P.fullsubcategory.obj s)
    (m : ((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X ⟶ (p₀.app s).toFunctor.obj u)
    (m' : ((markedCurveStack.{0} n).map a'.op.toLoc).toFunctor.obj X ⟶
      (p₀.app s').toFunctor.obj ((P.fullsubcategory.map f).toFunctor.obj u))
    (hm : m' ≫ (p₀.naturality f).hom.toNatTrans.app u =
      ((markedCurveStack.{0} n).mapComp' a.op.toLoc f.as.unop.left.op.toLoc a'.op.toLoc
        e).hom.toNatTrans.app X ≫
        ((markedCurveStack.{0} n).map f.as.unop.left.op.toLoc).toFunctor.map m)
    (D : pullback (yoneda.map a') (MarkedCurveSections.familyOf X).space.hom.hom ⟶
      pullback (yoneda.map a) (MarkedCurveSections.familyOf X).space.hom.hom)
    (hD₁ : D ≫ pullback.fst _ _ = pullback.fst _ _ ≫ yoneda.map f.as.unop.left)
    (hD₂ : D ≫ pullback.snd _ _ = pullback.snd _ _) :
    testCurveMap P p₀ mp X a' ((P.fullsubcategory.map f).toFunctor.obj u) m' =
      D ≫ testCurveMap P p₀ mp X a u m := by
  have h1 := familyHom_restrict_square (W := s.as.unop.left) (W' := s'.as.unop.left)
    f.as.unop.left m m' _ ((p₀.naturality f).hom.toNatTrans.app u) hm
  have h2 := restrict_family_square X f.as.unop.left a a' ha e D hD₁ hD₂
  rw [testCurveMap_def, testCurveMap_def, smallCurveMap_map]
  generalize smallCurveMap P p₀ mp u = σ
  have h3 : ∀ {A B C E F G : SchemePresheaf.{0}} (x₁ : A ⟶ B) (x₂ : B ⟶ C) (x₃ : C ⟶ E)
      (x₄ : E ⟶ F) (y₁ : B ⟶ G) {G' : SchemePresheaf.{0}} (y₂ : G ⟶ G') (y₃ : G' ⟶ F)
      (z₁ : A ⟶ G') {Z : SchemePresheaf.{0}} (w₁ : A ⟶ Z) (w₂ : Z ⟶ G') (r : F ⟶ yoneda.obj Y)
      (_ : x₂ ≫ x₃ ≫ x₄ = y₁ ≫ y₂ ≫ y₃) (_ : x₁ ≫ y₁ ≫ y₂ = w₁ ≫ w₂),
      x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ r = w₁ ≫ w₂ ≫ y₃ ≫ r := by
    intro A B C E F G x₁ x₂ x₃ x₄ y₁ G' y₂ y₃ z₁ Z w₁ w₂ r h h'
    rw [← Category.assoc x₃, ← Category.assoc x₂, ← Category.assoc x₂, Category.assoc x₂, h]
    simp only [Category.assoc]
    rw [← Category.assoc y₁, ← Category.assoc x₁, h', Category.assoc]
  exact h3 _ _ _ _ _ _ _ (D ≫ (pullbackSymmetry _ _).hom) _ _ _ h1 h2

end HodgeAtoms.Stack
