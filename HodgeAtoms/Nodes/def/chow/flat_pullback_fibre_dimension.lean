module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm.fibre
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fibre_height
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fibre_residue_trdeg

/-!
# Dimension of the generic points of the fibres of a morphism of pure relative dimension

A step of Stacks 02RE (the dimension part): over a field `k`, for `f : X ⟶ Y` of pure relative
dimension `r` between schemes locally of finite type over `k`, a point `x` that is maximal for
generization inside its fibre `f⁻¹{f x}` has dimension `dim (f x) + r`. Proved from the two
steps `flat_pullback_fibre_height` (the fibre point has height `r`) and
`flat_pullback_fibre_residue_trdeg` (the two residue fields have the same transcendence degree
over `κ(f x)`), with `dim x = trdeg_k κ(x) = trdeg_k κ(f x) + trdeg_{κ(f x)} κ(x)`.
Statement after AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/FlatPullback/InverseImageDeltaDimension.lean, Apache-2.0.
-/

@[expose] public section

open AlgebraicGeometry Order CategoryTheory

universe u

namespace HodgeAtoms.Chow

/-- Over a field `k`, let `f : X ⟶ Y` be a morphism over `k` of pure relative dimension `r` between
schemes locally of finite type over `k`. If `x` is a generic point of an irreducible component of
its fibre `f⁻¹{f x}` (no other point of the fibre generizes to `x`), then the closure of `x` has
dimension `dim closure {f x} + r`: `height x = height (f x) + r`. -/
@[blueprint "def.chow.flat_pullback_fibre_dimension"]
theorem height_eq_height_add_of_maximal_in_fiber (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (r : ℕ)
    [TauCeti.AlgebraicGeometry.PureRelativeDimension r f] (x : X)
    (hx : ∀ x' : X, f x' = f x → x' ⤳ x → x' = x) :
    height x = height (f x) + r := by
  letI : Algebra (Y.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  have hXt : Order.height x = (Algebra.trdeg k (X.residueField x)).toNat :=
    TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField k x
  have hYt : Order.height (f x) = (Algebra.trdeg k (Y.residueField (f x))).toNat :=
    TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField k (f x)
  haveI : IsScalarTower k (Y.residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.residueFieldMap_algebraMap k x c).symm
  have htower : Algebra.trdeg k (X.residueField x)
      = Algebra.trdeg k (Y.residueField (f x))
        + Algebra.trdeg (Y.residueField (f x)) (X.residueField x) :=
    (trdeg_add_eq k (Y.residueField (f x)) (A := X.residueField x)).symm
  have hcomp : LocallyOfFiniteType (f ≫ (Y ↘ Spec (.of k))) := by
    rw [comp_over (f := f) (S := Spec (.of k))]
    exact inferInstance
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f (Y ↘ Spec (.of k))
  have hLFT : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (Y.fromSpecResidueField (f x))))
  letI : (f.fiber (f x)).Over (Spec (Y.residueField (f x))) :=
    f.fiberOverSpecResidueField (f x)
  haveI : LocallyOfFiniteType ((f.fiber (f x)) ↘ Spec (Y.residueField (f x))) := hLFT
  have hFT : Order.height (f.asFiber x)
      = (Algebra.trdeg (Y.residueField (f x))
          ((f.fiber (f x)).residueField (f.asFiber x))).toNat :=
    TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField
      (Y.residueField (f x)) (f.asFiber x)
  have hC1 : Order.height (f.asFiber x) = (r : ℕ∞) :=
    height_asFiber_eq_of_maximal f r x hx
  have htoNatF : (Algebra.trdeg (Y.residueField (f x))
      ((f.fiber (f x)).residueField (f.asFiber x))).toNat = r := by
    have h := hFT.symm.trans hC1
    exact_mod_cast h
  have hfinF : Algebra.trdeg (Y.residueField (f x))
      ((f.fiber (f x)).residueField (f.asFiber x)) < Cardinal.aleph0 :=
    HodgeAtoms.AlgebraicCycle.NormPushforward.trdeg_residueField_lt_aleph0
      (Y.residueField (f x)) (f.asFiber x)
  have htrdegF : Algebra.trdeg (Y.residueField (f x))
      ((f.fiber (f x)).residueField (f.asFiber x)) = (r : Cardinal) :=
    (Cardinal.toNat_eq_iff_of_lt_aleph0 r hfinF).mp htoNatF
  have hC2 : Algebra.trdeg (Y.residueField (f x))
      ((f.fiber (f x)).residueField (f.asFiber x))
        = Algebra.trdeg (Y.residueField (f x)) (X.residueField x) :=
    trdeg_residueField_fiber_eq f x
  have hfibre : Algebra.trdeg (Y.residueField (f x)) (X.residueField x) = (r : Cardinal) :=
    hC2.symm.trans htrdegF
  have hfinY : Algebra.trdeg k (Y.residueField (f x)) < Cardinal.aleph0 :=
    HodgeAtoms.AlgebraicCycle.NormPushforward.trdeg_residueField_lt_aleph0 k (f x)
  have htoNat : (Algebra.trdeg k (X.residueField x)).toNat
      = (Algebra.trdeg k (Y.residueField (f x))).toNat + r := by
    rw [htower, hfibre, Cardinal.toNat_add hfinY Cardinal.natCast_lt_aleph0,
      Cardinal.toNat_natCast]
  rw [hXt, hYt, htoNat]
  norm_cast

end HodgeAtoms.Chow
