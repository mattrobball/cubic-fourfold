module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The composed mirror maps `τ(τ̃) = t(V(τ̃))` and `ς_j(τ̃) = η_j(V(τ̃))` are
homogeneous of degree two, for every actual blowup datum of `master_data` with
`r ≥ 2` and every `0 ≤ j ≤ r − 2`.

The maps `t` and `η_j` are the actual normalized base and center components of
`finiteSliceNormalizedSeries` at a geometric parameter family `P` (with
`GeometricFourierUnitFactorization … P`), read coefficientwise at Novikov
exponent `d`, slice exponent `n` and common-root exponent `k`. The integer
degree of such a monomial is the `master_data` curve-monomial grading of `d`,
plus `-2k` (the root `w = 𝔮^(-1/(r-1))` has degree `-2`, since
`deg 𝔮 = 2(r-1)`), plus `Σ_α n_α (2 - d_α)`, where `d_α` is the degree of the
slice class `c_α` (`q` for a base class in degree `q`, and `q + 2ℓ + 2` for the
exceptional class indexed by `ℓ` and a center class in degree `q`), so the
dual slice coordinate `ϑ^α` has degree `2 - d_α`. Homogeneous of degree two
means: the component series for an output basis class of degree `q` vanishes
at every monomial of degree different from `2 - q` (the degree of the output
coordinate `τ^i` resp. `σ^i`), i.e. the composed map value `Σ_i τ^i(τ̃) φ_i`
has total degree two. `V` is the unique formal inverse of
`formal_inverse`: substituting `V` into every component of `T` (`maps.1`)
gives the coordinate series `X α`, and substituting `T` into every component
of `V(τ̃)` gives `X α` (`NovikovSuperSubstitution` with output
`NovikovSeries.single 0 (SuperMvPowerSeries.X parity _ α)`), and every
component `V α` is homogeneous of degree `2 - d_α`. For that actual `V`,
`t(V(τ̃))` and `η_j(V(τ̃))` are admissible substitutions and homogeneous of
degree two.

Here `bXt` is the Kirwan image basis `κ_X̃(c_α)` (`finiteSliceKirwanClasses`), so the coordinates of
`T` are the coordinates dual to the finite slice. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.composed_mirror_maps.child3"]
theorem iritaniFiniteSliceComposedMirrorMapsHomogeneous
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))] :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    (b : Module.Basis (Fin N) A H) → (one : Fin N) → (degree : Fin N → ℕ) →
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)) →
      (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
      let K := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
      (bXt : Module.Basis K ℂ (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) →
      (∀ α, bXt α = finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ α) →
      (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp) →
      let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
      let D := lattice.2.1.1
      let energy : D →+ ℝ := masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
      let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
      let R := TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy
      let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hUnitX hUnitZ N
        b one degree hb1 hbdeg P hP bXt ω
      let grading := lattice.1.2.2.2
      let sliceDeg : K → ℤ := Sum.elim (fun i => (i.1 : ℤ))
        (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
      let monomialDeg (d : D) (n : K →₀ ℕ) (k : ℤ) : ℤ :=
        grading d.val - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α))
      (∀ (i : Σ q, ιX q) (d : D) (n : K →₀ ℕ) (k : ℤ),
        monomialDeg d n k ≠ 2 - (i.1 : ℤ) →
          (((maps.2.1 i).coeff d).coeff n).coeff k = 0) ∧
      (∀ (j : Fin (r - 1)) (i : Σ q, ιZ q) (d : D) (n : K →₀ ℕ) (k : ℤ),
        monomialDeg d n k ≠ 2 - (i.1 : ℤ) →
          (((maps.2.2 j i).coeff d).coeff n).coeff k = 0) ∧
      ∃! V : K → R,
        (∀ α, NovikovSuperSubstitution parity energy V (maps.1 α)
            (TauCeti.NovikovSeries.single (0 : D)
              (TauCeti.SuperMvPowerSeries.X parity
                (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) α)) ∧
          NovikovSuperSubstitution parity energy maps.1 (V α)
            (TauCeti.NovikovSeries.single (0 : D)
              (TauCeti.SuperMvPowerSeries.X parity
                (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) α))) ∧
        (∀ (α : K) (d : D) (n : K →₀ ℕ) (k : ℤ),
          monomialDeg d n k ≠ 2 - sliceDeg α →
            (((V α).coeff d).coeff n).coeff k = 0) ∧
        (∀ i, ∃ out : R,
          NovikovSuperSubstitution parity energy V (maps.2.1 i) out ∧
            ∀ (d : D) (n : K →₀ ℕ) (k : ℤ),
              monomialDeg d n k ≠ 2 - (i.1 : ℤ) →
                (((out).coeff d).coeff n).coeff k = 0) ∧
        (∀ (j : Fin (r - 1)) (i : Σ q, ιZ q), ∃ out : R,
          NovikovSuperSubstitution parity energy V (maps.2.2 j i) out ∧
            ∀ (d : D) (n : K →₀ ℕ) (k : ℤ),
              monomialDeg d n k ≠ 2 - (i.1 : ℤ) →
                (((out).coeff d).coeff n).coeff k = 0) := by
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
      (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F A H J bulk b one degree hb1 hbdeg P hP K bXt hbXt ω lattice D energy parity R maps
    grading sliceDeg monomialDeg
  obtain ⟨-, hbase, hcenter⟩ := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h
    bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt hbXt ω
  obtain ⟨-, V, hV, huniq, -, hex, hdeg, hsub⟩ := finiteSliceNormalizedSeries_blowup_inverse X I r hr codimension g h bX bZ
    hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt hbXt ω
  refine ⟨hbase, hcenter, V, ⟨hV, hdeg, fun i => ?_, fun j i => ?_⟩,
    fun V' hV' => huniq V' fun α => (hV'.1 α).2⟩
  · obtain ⟨out, hout⟩ := hex (maps.2.1 i)
    exact ⟨out, hout, hsub _ _ out (hbase i) hout⟩
  · obtain ⟨out, hout⟩ := hex (maps.2.2 j i)
    exact ⟨out, hout, hsub _ _ out (hcenter j i) hout⟩

end HodgeAtoms
