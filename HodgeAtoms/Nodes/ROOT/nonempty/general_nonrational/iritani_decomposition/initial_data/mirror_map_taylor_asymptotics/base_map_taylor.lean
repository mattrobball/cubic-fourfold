module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_initial_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.gysin_orientation_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.base_map_taylor_spec_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.is_base_map_taylor_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.cohomology_basis_index_finite
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.Order.Sum.Lattice
public import Hironaka.Algebra.Local.PowerSeriesRegular

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj TensorProduct Classical
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- Taylor asymptotics of the base mirror map (Iritani, `asymptotics_mirrormaps`,
second line): `t(ϑ)|_{Q_W=0} ∈ κ_X(ϑ) + 𝔮⁻¹[Z] + (𝔮⁻¹ϑ, 𝔮⁻²)·H*(X)[𝔮⁻¹][[ϑ]]`.

For the actual data of `master_data` and `finite_slice_basis`, every
homogeneous equivariant frame datum `(b, one, degree)`, every
`MasterFourierParameterSpace` `P` with a `GeometricFourierUnitFactorization`,
and the actual center class `zClass = ι_*1` pinned by
`IritaniBlowupInitialClasses` (there `zClass` is the complex-oriented
`bettiOrientedGysinPushforward` of the unit along `ι : Z ↪ X`), the actual
normalized base mirror map `t = P.source.primary` has a unique coefficientwise
specialization `t₀(ϑ) = t(ϑ)|_{Q_W=0}` retaining `𝔮`, in
`H*(X; ℂ) ⊗_ℂ TauCeti.SuperMvPowerSeries par (Polynomial ℂ)`, where `par α`
is the parity (mod 2) of the finite-slice weight `wSlice α` of the coordinate
`ϑ^α` and `Polynomial.X` is `𝔮⁻¹`.  The specialization is characterized by its
`(𝔮⁻ᵏ, monomial ν)` coefficients: the `∑ᶠ m` finite-slice restriction sums of
`P.source.primary (-(k:ℤ) • qExponent _) m` against the coefficient of the
substituted finite-slice monomials (via `finiteSliceBasis`, `bulkGenerator`
and the monomial basis of `BulkSuperPolynomialAlgebra`).  Its additional
content is exactly the ideal membership above, read coefficientwise: the
`𝔮⁰` coefficient at every monomial `ν` is `linearCoeff ν`, the coefficient
of `κ_X(ϑ)`, where `κ_X` is assembled degreewise from `kirwanMapX g` applied
to the finite-slice classes `slice.1 α`; and the `𝔮⁻¹ϑ⁰` coefficient is
`zClass`.  Hence `t₀ - κ_X(ϑ) - 𝔮⁻¹[Z]` has vanishing `𝔮⁰` coefficients and
vanishing `𝔮⁻¹ϑ⁰` coefficient, i.e. lies in `(𝔮⁻¹ϑ^α ∀α, 𝔮⁻²)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor"]
theorem baseMapTaylor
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
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ) :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := masterTarget_continuousSMul g
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ
    let Index := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let wSlice : Index → ℤ := fun α => (slice.2.2.2 α).1
    let par : Index → ZMod 2 := fun α => (wSlice α : ZMod 2)
    letI : LinearOrder Index := linearOrderOfSTO WellOrderingRel
    letI : DecidableEq Index := Classical.decEq _
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let SuperR := TauCeti.SuperMvPowerSeries par
      (AlgHom.id ℂ (Polynomial ℂ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ)
    let EvenIdx := {α : Index // Even (wSlice α)}
    let OddIdx := {α : Index // Odd (wSlice α)}
    let Monomial := (EvenIdx →₀ ℕ) × Finset OddIdx
    let bulkBasis := (MvPolynomial.basisMonomials EvenIdx ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) («ι» := OddIdx)).ExteriorAlgebra
    let kappaTotal : H →ₗ[ℂ] HX :=
      DirectSum.toModule ℂ ℕ _ fun k =>
        (DirectSum.lof ℂ ℕ _ k).comp (kirwanMapX g k).hom
    let kappaAlpha : Index → HX := fun α => kappaTotal (slice.1 α).1
    let linearCoeff (ν : Monomial) : HX :=
      ∑ᶠ a : Index, bulkBasis.repr (bulkGenerator ℂ wSlice a) ν • kappaAlpha a
    let q := qExponent N₁[X.over]
    ∀ (zClass : HX), IritaniBlowupInitialClasses X I r hr codimension g h bX bZ
        hUnitX hUnitZ zClass →
      ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
        b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
        ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
          GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
          let substituted (a : J) : BulkSuperPolynomialAlgebra ℂ wSlice :=
            ∑ᶠ α : Index, (((b.repr (slice.1 α).val) a.1).coeff a.2) •
              bulkGenerator ℂ wSlice α
          let scalarCoeff (m : J →₀ ℕ) (ν : Monomial) : ℂ :=
            bulkBasis.repr (((m.toMultiset.sort (· ≤ ·)).map substituted).prod) ν
          let expo (ν : Monomial) : Index →₀ ℕ :=
            (ν.1.sum fun α n => Finsupp.single α.val n) +
              (ν.2.sum fun β => Finsupp.single β.val 1)
          let superCoeff (ν : Monomial) : SuperR →ₗ[ℂ] Polynomial ℂ :=
            { toFun := fun s => s.coeff (expo ν)
              map_add' := fun s t => TauCeti.SuperMvPowerSeries.coeff_add s t _
              map_smul' := fun c s => TauCeti.SuperMvPowerSeries.coeff_smul c s _ }
          let coeffSuper (k : ℕ) (ν : Monomial) : SuperR →ₗ[ℂ] ℂ :=
            (Polynomial.lcoeff ℂ k).comp (superCoeff ν)
          let coeffMap (k : ℕ) (ν : Monomial) : HX ⊗[ℂ] SuperR →ₗ[ℂ] HX :=
            (TensorProduct.rid ℂ HX).toLinearMap.comp
              (LinearMap.lTensor HX (coeffSuper k ν))
          ∃! t₀ : HX ⊗[ℂ] SuperR,
            (∀ (k : ℕ) (ν : Monomial), coeffMap k ν t₀ =
              ∑ᶠ m, scalarCoeff m ν • P.source.primary (-(k : ℤ) • q) m) ∧
            (∀ ν, coeffMap 0 ν t₀ = linearCoeff ν) ∧
            coeffMap 1 (0, ∅) t₀ = zClass := by
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) := masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := masterTarget_continuousSMul g
  intro F A H
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  intro J bulk slice Index wSlice par
  letI : LinearOrder Index := linearOrderOfSTO WellOrderingRel
  letI : DecidableEq Index := Classical.decEq _
  intro HX SuperR EvenIdx OddIdx Monomial
    bulkBasis kappaTotal kappaAlpha linearCoeff q zClass hz b one degree hb hdeg P hP
    substituted scalarCoeff expo superCoeff coeffSuper coeffMap
  -- finiteness of the slice labels and of the cohomology of `X`
  haveI : AlgebraicGeometry.IsIntegral Z[X.over,I].left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral I.subscheme)
  haveI : ConnectedSpace Z[X.over,I].left := inferInstanceAs (ConnectedSpace I.subscheme)
  haveI : Smooth Z[X.over,I].hom := inferInstanceAs (Smooth (I.subschemeι ≫ X.over.hom))
  haveI : IsProjective X.over.hom := X.projective
  haveI : IsProjective Z[X.over,I].hom := by
    obtain ⟨Pf⟩ := X.projective.nonempty_presentation
    have : IsClosedImmersion Pf.immersion := Pf.isClosedImmersion
    exact ⟨⟨{
      ambientDimension := Pf.ambientDimension
      immersion := I.subschemeι ≫ Pf.immersion
      isClosedImmersion := inferInstance
      immersion_toBase := by
        change (I.subschemeι ≫ Pf.immersion) ≫ _ = I.subschemeι ≫ X.over.hom
        rw [Category.assoc, Pf.immersion_toBase]
        rfl }⟩⟩
  haveI : ConnectedSpace X.over.left := inferInstance
  haveI hfinX : Finite (Σ q, ιX q) := cohomologyBasisIndexFinite X.over bX
  haveI hfinZ : Finite (Σ q, ιZ q) := cohomologyBasisIndexFinite Z[X.over,I] bZ
  haveI : Finite (Σ q, Fin (r - 1) × ιZ q) :=
    Finite.of_equiv (Fin (r - 1) × Σ q, ιZ q)
      { toFun := fun p => ⟨p.2.1, (p.1, p.2.2)⟩
        invFun := fun p => (p.2.1, ⟨p.1, p.2.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  haveI : Finite Index := inferInstanceAs (Finite ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)))
  let bHX : Module.Basis (Σ q, ιX q) ℂ HX := DFinsupp.basis bX
  haveI : Module.Finite ℂ HX := Module.Finite.of_basis bHX
  -- the frame and the unit classes in the form used by the children
  let frame : MasterEquivariantFrame X I g N :=
    { basis := b, degree := degree, homogeneous := hdeg }
  have hUX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)) :=
    hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _).symm
  have hUZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])) :=
    hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _).symm
  obtain ⟨-, hfin, hfink, t₀, ⟨hspec, hzero⟩, -⟩ :=
    baseMapTaylor_child2 X I r hr codimension g h bX bZ hUX hUZ N frame one hb P hP
  have hone : TensorProduct.rid ℂ HX
      ((ExteriorAlgebra.algebraMapInv (R := ℂ) (M := OddIdx →₀ ℂ)).toLinearMap.lTensor HX
        (superPolySeriesCoeffMap ℂ HX wSlice 1 0 t₀)) = zClass := by
    obtain ⟨hDivisor, hSmoothX, chartsX, chartsZ, chartsE, chartsT, oX, oZ, oE, oT,
      hoX, hoZ, -, -, hzc, -⟩ := hz.classes
    let cn := masterCenterNormalData X I r hr codimension
    let nZ := cn.2.2.1
    let nX := nZ + r
    haveI : SmoothOfRelativeDimension nX X.over.hom := hSmoothX
    haveI : SmoothOfRelativeDimension nZ (Z[X.over,I]).hom := cn.2.2.2.1
    haveI : T2Space (ComplexPoint X.over) := IsProjective.complexPoint_t2Space (X := X.over)
    haveI : CompactSpace (ComplexPoint X.over) :=
      IsProjective.complexPoint_compactSpace (X := X.over)
    haveI : T2Space (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
    haveI : CompactSpace (ComplexPoint Z[X.over,I]) :=
      IsProjective.complexPoint_compactSpace (X := Z[X.over,I])
    refine (baseMapTaylor_child3 X I r hr codimension g h bX bZ hUX hUZ nZ nX rfl N frame one
      hb P hP t₀ hspec).trans (Eq.trans ?_ hzc.symm)
    refine congrArg (DirectSum.of
      (fun q : ℕ => Hℂ (TopCat.of (ComplexPoint X.over)) q) (2 * r)) ?_
    refine (bettiOrientedGysinPushforward_eq_of_chartLocalClass nZ nX _ _ _ _ chartsZ _ chartsX
      _ oZ _ oX (complexChartTauOrientation nZ (ComplexPoint Z[X.over,I])).choose_spec.choose_spec
      hoZ (complexChartTauOrientation nX (ComplexPoint X.over)).choose_spec.choose_spec hoX
      (2 * r) _ _).trans ?_
    exact congrArg _ (TopCat.singularCohomologyZeroOne_def _)
  have hcoord : (Finsupp.basisSingleOne (R := ℂ) («ι» := OddIdx)).ExteriorAlgebra.coord ∅ =
      (ExteriorAlgebra.algebraMapInv (R := ℂ) (M := OddIdx →₀ ℂ)).toLinearMap :=
    LinearMap.ext fun y => exteriorAlgebra_basis_repr_empty _ y
  exact superMvPowerSeries_of_evenSeries wSlice
    (Finsupp.basisSingleOne (R := ℂ) («ι» := OddIdx)).ExteriorAlgebra
    expo (fun _ => rfl) coeffSuper (fun _ _ _ => rfl)
    (fun m : J →₀ ℕ => ((m.toMultiset.sort (· ≤ ·)).map substituted).prod)
    (fun k m => P.source.primary (-(k : ℤ) • q) m) kappaAlpha zClass
    (baseMapTaylorSpecTerm X I r hr codimension g h bX bZ hUX hUZ N frame P)
    (baseMapTaylorSpecTerm_apply X I r hr codimension g h bX bZ hUX hUZ N frame P)
    hfin hfink t₀
    ((isBaseMapTaylorSpecialization_iff X I r hr codimension g h bX bZ hUX hUZ N frame P t₀).mp
      hspec)
    hzero (hcoord ▸ hone)

end HodgeAtoms
