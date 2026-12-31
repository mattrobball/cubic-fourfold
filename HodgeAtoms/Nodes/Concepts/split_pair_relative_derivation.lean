module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf

public noncomputable section

open CategoryTheory PresheafOfModulesOfCommRing

namespace HodgeAtoms.Stack

/-- Pull back a derivation relative to one section of a split pair along the
other section, with coefficients acting through its retraction. -/
@[blueprint "split_pair_relative_derivation"]
def splitPairRelativeDerivation
    {C : Type*} [Category* C] {A B R : Cᵒᵖ ⥤ CommRingCat}
    (a : A ⟶ B) (i j : B ⟶ R) (r : R ⟶ B)
    (hj : j ≫ r = 𝟙 B) (ha : a ≫ i = a ≫ j)
    {M : PresheafOfModulesOfCommRing B}
    (d : Derivation' (M.restrictScalarsObj (Functor.whiskerRight r (forget₂ CommRingCat RingCat))) i) :
    Derivation' M a where
  d {T} := d.d.comp (j.app T).hom.toAddMonoidHom
  d_mul {T} x y := by
    have hEval (z : B.obj T) : r.app T (j.app T z) = z :=
      congrArg (fun k : B ⟶ B => k.app T z) hj
    change d.d (j.app T (x * y)) =
      x • (show M.obj T from d.d (j.app T y)) + y • (show M.obj T from d.d (j.app T x))
    rw [map_mul, d.d_mul]
    change r.app T (j.app T x) • (show M.obj T from d.d (j.app T y)) +
      r.app T (j.app T y) • (show M.obj T from d.d (j.app T x)) = _
    rw [hEval, hEval]
  d_map {T U} f x := by
    have hNat : j.app U (B.map f x) = R.map f (j.app T x) :=
      congrArg (fun k : B.obj T ⟶ R.obj U => k x) (j.naturality f)
    change d.d (j.app U (B.map f x)) = M.map f (d.d (j.app T x))
    rw [hNat]
    exact d.d_map f (j.app T x)
  d_app {T} x := by
    have hEval : i.app T (a.app T x) = j.app T (a.app T x) :=
      congrArg (fun k : A ⟶ R => k.app T x) ha
    change d.d (j.app T (a.app T x)) = 0
    rw [← hEval]
    exact d.d_app (a.app T x)

end HodgeAtoms.Stack
