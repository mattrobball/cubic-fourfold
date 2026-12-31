module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Defs
public import Mathlib.CategoryTheory.Groupoid

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe v w v' w' r r'

/-- The unit, zero and multiplication comparisons of a scalar action commute with restriction
when the maps of objects naming its values do. -/
theorem comparisons_restrict_of_family
    {R : Type r} {R' : Type r'} [Monoid R] [Monoid R']
    {C : Type w} [Category.{v} C] {D : Type w'} [Category.{v'} D] [IsGroupoid D]
    (U : C ⥤ D) (φ : R → R') (h1 : φ 1 = 1) (hm : ∀ s t, φ (s * t) = φ s * φ t)
    (act : R → C ⥤ C) (act' : R' → D ⥤ D) (m : C → R → C) (m' : D → R' → D)
    (θ : ∀ (s : R) (x : C), (act s).obj x ≅ m x s)
    (θ' : ∀ (s : R') (y : D), (act' s).obj y ≅ m' y s)
    (mF : ∀ (s : R) (x y : C), (x ⟶ y) → (m x s ⟶ m y s))
    (mF' : ∀ (s : R') (x y : D), (x ⟶ y) → (m' x s ⟶ m' y s))
    (θnat : ∀ (s : R) (x y : C) (f : x ⟶ y),
      (act s).map f ≫ (θ s y).hom = (θ s x).hom ≫ mF s x y f)
    (θnat' : ∀ (s : R') (x y : D) (f : x ⟶ y),
      (act' s).map f ≫ (θ' s y).hom = (θ' s x).hom ≫ mF' s x y f)
    (pull : ∀ (s : R) (x : C), (act' (φ s)).obj (U.obj x) ⟶ U.obj ((act s).obj x))
    (mres : ∀ (s : R) (x : C), m' (U.obj x) (φ s) ⟶ U.obj (m x s))
    (θres : ∀ (s : R) (x : C),
      pull s x ≫ U.map (θ s x).hom = (θ' (φ s) (U.obj x)).hom ≫ mres s x)
    (mnat : ∀ (s : R) (x y : C) (g : x ⟶ y),
      mres s x ≫ U.map (mF s x y g) = mF' (φ s) _ _ (U.map g) ≫ mres s y) :
    (∀ (uF : ∀ x : C, x ⟶ m x 1) (uF' : ∀ y : D, y ⟶ m' y 1)
      (unit : 𝟭 C ⟶ act 1) (unit' : 𝟭 D ⟶ act' 1)
      (_ : ∀ x, unit.app x ≫ (θ 1 x).hom = uF x)
      (_ : ∀ y, unit'.app y ≫ (θ' 1 y).hom = uF' y)
      (_ : ∀ x, uF' (U.obj x) ≫ eqToHom (congrArg (m' (U.obj x)) h1.symm) ≫ mres 1 x =
        U.map (uF x))
      (x : C),
      unit'.app (U.obj x) ≫
          eqToHom (congrArg (fun c => (act' c).obj (U.obj x)) h1.symm) ≫ pull 1 x =
        U.map (unit.app x)) ∧
    (∀ (z : R) (z' : R') (hz : φ z = z') (W : C ⥤ C) (W' : D ⥤ D)
      (oF : ∀ x : C, m x z ⟶ W.obj x) (oF' : ∀ y : D, m' y z' ⟶ W'.obj y)
      (zero : act z ⟶ W) (zero' : act' z' ⟶ W')
      (_ : ∀ x, zero.app x = (θ z x).hom ≫ oF x)
      (_ : ∀ y, zero'.app y = (θ' z' y).hom ≫ oF' y)
      (ν : ∀ x : C, W'.obj (U.obj x) ⟶ U.obj (W.obj x))
      (_ : ∀ x, mres z x ≫ U.map (oF x) =
        eqToHom (congrArg (m' (U.obj x)) hz) ≫ oF' (U.obj x) ≫ ν x)
      (x : C),
      eqToHom (congrArg (fun c => (act' c).obj (U.obj x)) hz.symm) ≫ pull z x ≫
          U.map (zero.app x) = zero'.app (U.obj x) ≫ ν x) ∧
    (∀ (μF : ∀ (s t : R) (x : C), m x (s * t) ⟶ m (m x t) s)
      (μF' : ∀ (s t : R') (y : D), m' y (s * t) ⟶ m' (m' y t) s)
      (assoc : ∀ s t : R, act (s * t) ⟶ act t ⋙ act s)
      (assoc' : ∀ s t : R', act' (s * t) ⟶ act' t ⋙ act' s)
      (_ : ∀ s t x, (assoc s t).app x ≫ (act s).map (θ t x).hom ≫ (θ s (m x t)).hom =
        (θ (s * t) x).hom ≫ μF s t x)
      (_ : ∀ s t y, (assoc' s t).app y ≫ (act' s).map (θ' t y).hom ≫ (θ' s (m' y t)).hom =
        (θ' (s * t) y).hom ≫ μF' s t y)
      (_ : ∀ s t x, mres (s * t) x ≫ U.map (μF s t x) =
        eqToHom (congrArg (m' (U.obj x)) (hm s t)) ≫ μF' (φ s) (φ t) (U.obj x) ≫
          mF' (φ s) _ _ (mres t x) ≫ mres s (m x t))
      [IsGroupoid C] (s t : R) (x : C),
      (assoc' (φ s) (φ t)).app (U.obj x) ≫ (act' (φ s)).map (pull t x) ≫
          pull s ((act t).obj x) =
        eqToHom (congrArg (fun c => (act' c).obj (U.obj x)) (hm s t).symm) ≫ pull (s * t) x ≫
          U.map ((assoc s t).app x)) := by
  have θcast : ∀ (a b : R') (e : a = b) (y : D),
      eqToHom (congrArg (fun c => (act' c).obj y) e) ≫ (θ' b y).hom =
        (θ' a y).hom ≫ eqToHom (congrArg (m' y) e) := by
    intro a b e y
    subst e
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro uF uF' unit unit' hu hu' hr x
    rw [← cancel_mono (U.map (θ 1 x).hom), Category.assoc, Category.assoc, θres,
      ← U.map_comp, hu]
    refine Eq.trans ?_ (hr x)
    rw [← Category.assoc (eqToHom _), θcast _ _ h1.symm, Category.assoc,
      ← Category.assoc (unit'.app (U.obj x))]
    exact congrArg (fun q => q ≫ _) (hu' (U.obj x))
  · intro z z' hz W W' oF oF' zero zero' hu hu' ν hr x
    rw [hu, hu', U.map_comp, ← Category.assoc (pull z x), θres, Category.assoc, hr,
      ← Category.assoc (eqToHom _), θcast _ _ hz.symm, Category.assoc,
      ← Category.assoc (eqToHom (congrArg (m' (U.obj x)) hz.symm)), eqToHom_trans,
      eqToHom_refl, Category.id_comp, Category.assoc]
  · intro μF μF' assoc assoc' hu hu' hr _ s t x
    rw [← cancel_mono (U.map ((act s).map (θ t x).hom ≫ (θ s (m x t)).hom))]
    have a : pull s ((act t).obj x) ≫ U.map ((act s).map (θ t x).hom ≫ (θ s (m x t)).hom) =
        (act' (φ s)).map (U.map (θ t x).hom) ≫ (θ' (φ s) (U.obj (m x t))).hom ≫
          mres s (m x t) := by
      rw [θnat, U.map_comp, ← Category.assoc, θres, Category.assoc, mnat, ← Category.assoc,
        ← θnat', Category.assoc]
    have L : ((assoc' (φ s) (φ t)).app (U.obj x) ≫ (act' (φ s)).map (pull t x) ≫
          pull s ((act t).obj x)) ≫ U.map ((act s).map (θ t x).hom ≫ (θ s (m x t)).hom) =
        (θ' (φ s * φ t) (U.obj x)).hom ≫ μF' (φ s) (φ t) (U.obj x) ≫
          mF' (φ s) _ _ (mres t x) ≫ mres s (m x t) := by
      rw [Category.assoc, Category.assoc, a,
        ← Category.assoc ((act' (φ s)).map (pull t x)), ← Functor.map_comp, θres,
        Functor.map_comp, Category.assoc,
        ← Category.assoc ((act' (φ s)).map (mres t x)), θnat', Category.assoc,
        ← Category.assoc ((act' (φ s)).map (θ' (φ t) (U.obj x)).hom),
        ← Category.assoc ((assoc' (φ s) (φ t)).app (U.obj x)), hu', Category.assoc]
    have Rr : (eqToHom (congrArg (fun c => (act' c).obj (U.obj x)) (hm s t).symm) ≫
          pull (s * t) x ≫ U.map ((assoc s t).app x)) ≫
          U.map ((act s).map (θ t x).hom ≫ (θ s (m x t)).hom) =
        (θ' (φ s * φ t) (U.obj x)).hom ≫ μF' (φ s) (φ t) (U.obj x) ≫
          mF' (φ s) _ _ (mres t x) ≫ mres s (m x t) := by
      rw [Category.assoc, Category.assoc, ← U.map_comp, hu, U.map_comp,
        ← Category.assoc (pull (s * t) x), θres, Category.assoc, hr,
        ← Category.assoc (eqToHom _), θcast _ _ (hm s t).symm, Category.assoc,
        ← Category.assoc (eqToHom (congrArg (m' (U.obj x)) (hm s t).symm)), eqToHom_trans,
        eqToHom_refl, Category.id_comp]
    exact L.trans Rr.symm

end HodgeAtoms.Stack
