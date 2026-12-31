module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import TauCeti.RingTheory.NovikovSeries.Basic
import HodgeAtoms.Blueprint.Attr

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- Right partial derivative, with respect to `β`, of a series in the
common coefficient ring `TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries
parity (AlgHom.id (LaurentSeries k) (LaurentSeries k))) D energy` of the
finite slice (here `k` is any commutative ring; the finite slice itself
uses `k = ℂ`). At each Novikov exponent `d` it is
`TauCeti.SuperMvPowerSeries.pderiv parity (AlgHom.id ...) β` applied to
the coefficient there: the right derivative in the supercommutative
variables, which removes `p_β` from the right end of each normal-ordered
monomial, with coefficient `(∂f/∂p_β)_n = (n β + 1) • (-1)^ε • f_(n + e_β)`,
`ε` the Koszul exponent. Novikov exponents and Laurent exponents are
unchanged (Laurent coefficients are untouched except for that scalar
factor). This is the `∂/∂τ̃_β` of the pulled-back quantum connections in
this encoding. -/
@[blueprint "finite_slice_series_derivative"]
def finiteSliceSeriesDeriv
    {K D k : Type} [LinearOrder K] [AddCommMonoid D] [CommRing k]
    (parity : K → ZMod 2) (energy : D →+ ℝ) (β : K)
    (f : TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries k) (LaurentSeries k))) D energy) :
    TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries k) (LaurentSeries k))) D energy :=
  ⟨fun d => TauCeti.SuperMvPowerSeries.pderiv parity
      (AlgHom.id (LaurentSeries k) (LaurentSeries k)) β (f.coeff d),
    fun C => (f.finite_lt C).subset fun d hd =>
      ⟨fun h0 => hd.1 (by rw [h0]; exact map_zero _), hd.2⟩⟩

/-- Constant series in the common coefficient ring (any commutative ring
`k`; the finite slice uses `k = ℂ`): its coefficient at the triple
(Novikov exponent `0`, zero super multi-index, Laurent exponent `0`) is
the scalar `c`, and its coefficient at every other such triple is `0`. -/
@[blueprint "finite_slice_const_series"]
def finiteSliceConstSeries
    {K D k : Type} [LinearOrder K] [AddCommMonoid D] [Zero D] [CommRing k]
    (parity : K → ZMod 2) (energy : D →+ ℝ) (c : k) :
    TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries k) (LaurentSeries k))) D energy :=
  TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C parity (AlgHom.id (LaurentSeries k) (LaurentSeries k))
      (HahnSeries.C c : LaurentSeries k))

/-- The source Poincaré pairing matrix of the finite slice. With
`Xt = smoothCenterBlowupVariety X I r hr codimension` (the blowup of `X`
along the center `I`, as a smooth projective complex variety) and
`bXt` a basis of its ordinary cohomology ring
`OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ`, indexed by
`(Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)`, the `(u, v)` entry is
`tauCetiPoincarePairing (dim Xt) Xt.over (bXt u) (bXt v)`. -/
@[blueprint "finite_slice_source_pairing"]
def finiteSliceSourcePairing
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {ιX ιZ : ℕ → Type}
    (bXt : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℂ
      (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) →
      ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ℂ :=
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left) Xt.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left) Xt.over.hom)
  letI : IsIntegral Xt.over.left := Xt.isIntegral
  fun u v => tauCetiPoincarePairing (TopologicalSpace.dim Xt.over.left) Xt.over
    (bXt u) (bXt v)

/-- The target Poincaré pairing matrix of the finite slice, on the index
type `(Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)` (left summand: base
indices; right summand: center indices with a branch `ℓ ∈ Fin (r - 1)`).
Base-base block: `tauCetiPoincarePairing` of the `bX` classes on `X`.
Center-center block in the same branch `ℓ`: `tauCetiPoincarePairing` on
the center variety from `masterCenterNormalData X I r hr codimension` of
the `bZ` classes transported along its identification with the center
subscheme. Center-center entries in different branches are `0`, and all
mixed base-center entries are `0`. -/
@[blueprint "finite_slice_target_pairing"]
def finiteSliceTargetPairing
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q)) :
    ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) →
      ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ℂ :=
  let data := masterCenterNormalData X I r hr codimension
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim data.1.over.left) data.1.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim data.1.over.left) data.1.over.hom)
  letI : IsIntegral data.1.over.left := data.1.isIntegral
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom)
  letI : IsIntegral X.over.left := X.isIntegral
  fun a a' => match a, a' with
    | Sum.inl i, Sum.inl i' =>
        tauCetiPoincarePairing (TopologicalSpace.dim X.over.left) X.over
          (DirectSum.of _ i.1 (bX i.1 i.2)) (DirectSum.of _ i'.1 (bX i'.1 i'.2))
    | Sum.inr e, Sum.inr e' =>
        if e.2.1 = e'.2.1 then
          tauCetiPoincarePairing (TopologicalSpace.dim data.1.over.left) data.1.over
            (DirectSum.of _ e.1
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ)
                (TopCat.ofHom (Point.continuousMap data.2.1.inv)) e.1).hom
                (bZ e.1 e.2.2)))
            (DirectSum.of _ e'.1
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ)
                (TopCat.ofHom (Point.continuousMap data.2.1.inv)) e'.1).hom
                (bZ e'.1 e'.2.2)))
        else 0
    | _, _ => 0

end HodgeAtoms
