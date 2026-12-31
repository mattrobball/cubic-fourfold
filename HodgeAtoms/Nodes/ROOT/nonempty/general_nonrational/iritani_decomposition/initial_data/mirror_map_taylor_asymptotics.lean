module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_initial_classes
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import TauCeti.AlgebraicGeometry.Stack.Basic
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.api
import HodgeAtoms.Nodes.change.«8622b0007de7b5b1f8b68e75».api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.assembly.finite_sets
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.assembly.low_order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.assembly.blowup_negative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.frame_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.cohomology_basis_index_finite

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- Iritani's mirror-map Taylor asymptotics (`asymptotics_mirrormaps`) for the
actual normalized mirror maps of `fourier_construction`: at `Q_W = 0`
retaining `𝔮`, the blowup map `T = P.blowup.primary` lies in
`κ_X̃(ϑ) + (ϑ)²H*(X̃)[𝔮][[ϑ]]`, the base map `t = P.source.primary` lies in
`κ_X(ϑ) + 𝔮⁻¹[Z] + (𝔮⁻¹ϑ, 𝔮⁻²)H*(X)[𝔮⁻¹][[ϑ]]`, and the center derivatives
`∂_{ϑ^α}η_j` at `Q_W = ϑ = 0` are `ι*φ_X,i + O(𝔮^(-1/(r-1)))` when
`c_α = c_i` and `(-1)^l λ_j^(l+1)(φ_Z,m + O(𝔮^(-1/(r-1))))` when
`c_α = c_{l,m}`; here `[Z] = ι_*1` is the `zClass` pinned by
`IritaniBlowupInitialClasses`, `(ϑ)²` is bulk order at least two and the
`O`-terms have exceptional exponent at most the indicated bound after
removing any displayed prefactor. At zero bulk the shifted center map is
`h_j - (r-1)λ_j·1 + O(𝔮^(-1/(r-1)))`. Consequently
`T(0)|_{Q_W=0} = 0` and `dT|_{Q_W=ϑ=0} = κ_X̃|_H`: the constant and linear
(`bulkOrder < 2`) coefficients of `T₀` at `𝔮⁰` are those of `κ_X̃`, whose
constant term is `0` and whose linear term is `κ_X̃|_H`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics"]
theorem mirrorMapTaylorAsymptotics
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let weight (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let Hslice := (actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ).2.2
    ∃ zClass : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ,
      IritaniBlowupInitialClasses X I r hr codimension g h bX bZ hUnitX hUnitZ zClass ∧
      ∀ (frame : MasterEquivariantFrame X I g N) (one : Fin N),
        frame.basis one = 1 →
        ∀ (P : MasterFourierParameterSpace X I r hr codimension g (weight frame.degree)),
          GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one
              frame.degree P →
          (let q := qExponent N₁[X.over]
           let Xt := smoothCenterBlowupVariety X I r hr codimension
           let cn := masterCenterNormalData X I r hr codimension
           let Z := Z[X.over,I]
           let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
           let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
           let HZ := OrdinaryCohomologyRing (ComplexPoint Z) ℂ
           let HCenter := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
           letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
           letI : ConnectedSpace X.over.left := inferInstance
           letI : Smooth X.over.hom := X.smooth
           letI : MulAction ℂˣ (ComplexPoint Z) :=
             Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
           letI : ContinuousSMul ℂˣ (ComplexPoint Z) := trivialTorusAction_continuousSMul (ComplexPoint Z)
           let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
             g h bX bZ hUnitX hUnitZ
           let cX (i : Σ d, ιX d) : H := DirectSum.of _ i.1 (c.1 i.1 i.2)
           let cZ (i : Σ d, Fin (r - 1) × ιZ d) : H :=
             DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2)
           let φX (i : Σ d, ιX d) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
           let φZ (i : Σ d, ιZ d) : HZ := DirectSum.of _ i.1 (bZ i.1 i.2)
           let inclZ : Z ⟶ X.over := Over.homMk I.subschemeι rfl
           let restrictZ : HX →ₐ[ℂ] HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap inclZ)
           let toCenter : HZ →ₐ[ℂ] HCenter :=
             ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
           let κT : H →ₗ[ℂ] HT := masterKirwanMapTotal X.over I g h
           let κX : H →ₗ[ℂ] HX := DirectSum.toModule ℂ ℕ _ fun d =>
             (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom
           let Index := (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)
           let cSlice : Index → H := Sum.elim cX cZ
           let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
             g h bX bZ hUnitX hUnitZ
           let sliceWeight (a : Index) := (slice.2.2.2 a).1
           let EvenIdx := {a : Index // Even (sliceWeight a)}
           let OddIdx := {a : Index // Odd (sliceWeight a)}
           let Monomial := (EvenIdx →₀ ℕ) × Finset OddIdx
           letI : LinearOrder Index := linearOrderOfSTO WellOrderingRel
           let bulkBasis := (MvPolynomial.basisMonomials EvenIdx ℂ).tensorProduct
             (Finsupp.basisSingleOne (R := ℂ) («ι» := OddIdx)).ExteriorAlgebra
           let linearCoeff {V : Type} [AddCommGroup V] [Module ℂ V]
               (κ : H →ₗ[ℂ] V) (ν : Monomial) : V :=
             ∑ᶠ a : Index, bulkBasis.repr (bulkGenerator ℂ sliceWeight a) ν • κ (cSlice a)
           let bulkOrder (ν : Monomial) : ℕ := ν.1.sum (fun _ n => n) + ν.2.card
           let finitePowers {V : Type} [Zero V] (f : ℤ → Monomial → V) : Prop :=
             ∀ ν, (Function.support (fun k => f k ν)).Finite
           let b := frame.basis
           let substituted (a : J) : BulkSuperPolynomialAlgebra ℂ sliceWeight :=
             ∑ᶠ α : Index, ((b.repr (cSlice α) a.1).coeff a.2) • bulkGenerator ℂ sliceWeight α
           let scalarCoeff (m : J →₀ ℕ) (ν : Monomial) : ℂ :=
             bulkBasis.repr (((m.toMultiset.sort (· ≤ ·)).map substituted).prod) ν
           let specialize {V : Type} [AddCommGroup V] [Module ℂ V]
               {L : Type} (f : L → (J →₀ ℕ) → V) (l : L) (ν : Monomial) : V :=
             ∑ᶠ m, scalarCoeff m ν • f l m
           let T₀ (k : ℤ) := specialize P.blowup.primary (k • q)
           let t₀ (k : ℤ) := specialize P.source.primary ((-k) • q)
           (∀ ν, (Function.support (fun m => scalarCoeff m ν)).Finite) ∧
           finitePowers T₀ ∧ finitePowers t₀ ∧
           (∀ k ν, k < 0 → T₀ k ν = 0 ∧ t₀ k ν = 0) ∧
           (∀ k ν, bulkOrder ν < 2 →
             T₀ k ν = if k = 0 then linearCoeff κT ν else 0) ∧
           (∀ ν, t₀ 0 ν = linearCoeff κX ν) ∧ t₀ 1 (0, ∅) = zClass ∧
           let hBranch (j : Fin (r - 1)) :=
             toCenter (masterCenterBranchShift X I r hr codimension j)
           let lambda (j : Fin (r - 1)) := lambdaPhase r j.val
           let etaOrigin (j : Fin (r - 1)) (k : ℤ) :=
             (P.center j).primary (0, k) 0 +
               (if k = 0 then hBranch j else 0) -
               (if k = -1 then (((r : ℂ) - 1) * lambda j) • (1 : HCenter) else 0)
           let dEta (j : Fin (r - 1)) (v : H) (k : ℤ) :=
             (b.repr v).sum fun i f =>
               f.sum fun a x =>
                 x • (P.center j).primary (0, k) (Finsupp.single (toLex (i, a)) 1)
           (∀ j k, k ≤ 0 →
             etaOrigin j k =
               (if k = 0 then hBranch j else 0) -
               (if k = -1 then (((r : ℂ) - 1) * lambda j) • (1 : HCenter) else 0)) ∧
           (∀ j i k, k ≤ 0 →
             dEta j (cX i) k = if k = 0 then toCenter (restrictZ (φX i)) else 0) ∧
           (∀ j i k,
             let l := i.2.1.val
             k ≤ -((l + 1 : ℕ) : ℤ) →
             dEta j (cZ i) k = if k = -((l + 1 : ℕ) : ℤ) then
               ((-1 : ℂ) ^ l * lambda j ^ (l + 1)) • toCenter (φZ ⟨i.1, i.2.2⟩)
             else 0)) ∧
            (∀ (k : ℤ), P.blowup.primary (k • qExponent _) 0 = 0) ∧
            ∀ (v : Hslice) (k : ℤ),
              ((frame.basis.repr v.1).sum fun i p =>
                p.sum fun m a =>
                  a • P.blowup.primary (k • qExponent _)
                    (Finsupp.single (toLex (i, m)) 1)) =
                if k = 0 then masterKirwanMapTotal X.over I g h v.1 else 0 := by
  classical
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  intro F H
  letI : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  intro J weight Hslice
  obtain ⟨zClass, hz⟩ := iritaniBlowupInitialClasses_exists X I r hr codimension g h bX bZ
    hUnitX hUnitZ
  refine ⟨zClass, hz, ?_⟩
  intro frame one hone P hP
  have hUX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)) :=
    hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _).symm
  have hUZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])) :=
    hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _).symm
  have hbl := blowupMapTaylor X I r hr codimension g h bX bZ hUX hUZ N
    frame.basis one frame.degree hone frame.homogeneous P hP
  have hcj := centerMapJacobian X I r hr codimension g h bX bZ hUX hUZ N
    frame.basis one frame.degree hone frame.homogeneous P hP
  have hbneg := blowupPrimary_eq_zero_of_neg X I r hr codimension g h bX bZ hUX hUZ N
    frame.degree P
  obtain ⟨Tser, hTser⟩ := blowupMapTaylor_child1 X I r hr codimension g h bX bZ hUX hUZ N
    frame.basis one frame.degree hone frame.homogeneous P hP
  refine ⟨?_, hbl.1, hbl.2.2⟩
  intro q Xt cn Z HX HT HZ HCenter
    c cX cZ φX φZ inclZ restrictZ toCenter κT κX Index cSlice slice sliceWeight EvenIdx OddIdx
    Monomial bulkBasis linearCoeff bulkOrder finitePowers b substituted scalarCoeff specialize T₀ t₀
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
  have hcs (α : Index) : (slice.1 α).val = cSlice α :=
    (finiteSliceBasis_val X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ α).trans (by cases α <;> rfl)
  obtain ⟨t', ⟨hsum, hlin, hone'⟩, -⟩ := baseMapTaylor X I r hr codimension g h bX bZ hUnitX hUnitZ N
    zClass hz b one frame.degree hone frame.homogeneous P hP
  have htneg (k : ℤ) (hk : k < 0) (m : J →₀ ℕ) : P.source.primary ((-k) • q) m = 0 := by
    refine (baseMapTaylor_child2 X I r hr codimension g h bX bZ hUX hUZ N
      frame one hone P hP).1 _ _ ?_ ?_
    · rw [map_zsmul]
      have h1 : (blowupSubstitutionCoordinates N₁[X.over] 1).1 (qExponent N₁[X.over]) = 0 :=
        Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
      exact (congrArg _ h1).trans (smul_zero _)
    · rw [map_zsmul]
      show (-k) * ((1 : ℕ) * (-1 : ℤ)) < 0
      push_cast
      linarith
  have hsub : (fun a : J => ∑ᶠ α : Index, (((b.repr (slice.1 α).val) a.1).coeff a.2) •
      bulkGenerator ℂ sliceWeight α) = substituted :=
    funext fun a => finsum_congr fun α => by rw [hcs]
  letI instIndex : LinearOrder Index := linearOrderOfSTO WellOrderingRel
  let cc : J → Index → ℂ := fun a α => (b.repr (cSlice α) a.1).coeff a.2
  have hcfin : {a : J | ∃ α : Index, cc a α ≠ 0}.Finite :=
    polynomialFrame_coeff_support_finite fun α i => b.repr (cSlice α) i
  have hTfin (m : J →₀ ℕ) :
      (Function.support fun k : ℕ => P.blowup.primary ((k : ℤ) • q) m).Finite :=
    (Finset.finite_toSet (MvPowerSeries.coeff m Tser).support).subset fun k hk =>
      Finset.mem_coe.mpr (Polynomial.mem_support_iff.mpr fun h0 => hk ((hTser m k).symm.trans h0))
  have A1 (ν : Monomial) : (Function.support (fun m => scalarCoeff m ν)).Finite :=
    bulkSubstitution_support_finite sliceWeight cc hcfin ν
  have A4T (k : ℤ) (ν : Monomial) (hk : k < 0) : T₀ k ν = 0 :=
    (finsum_congr fun m => (congrArg (scalarCoeff m ν • ·) (hbneg k hk m)).trans
      (smul_zero _)).trans finsum_zero
  have A4t (k : ℤ) (ν : Monomial) (hk : k < 0) : t₀ k ν = 0 :=
    (finsum_congr fun m => (congrArg (scalarCoeff m ν • ·) (htneg k hk m)).trans
      (smul_zero _)).trans finsum_zero
  have A2 : finitePowers T₀ := fun ν =>
    int_support_finite_of_nat (fun k => T₀ k ν) (fun k hk => A4T k ν hk)
      (polynomial_combination_support_finite (fun m => scalarCoeff m ν) (A1 ν)
        (fun m k => P.blowup.primary ((k : ℤ) • q) m) (hTfin))
  have ht' (k : ℕ) (ν : Monomial) : _ = t₀ k ν := (hsum k ν).trans
    (finsum_congr fun m => congrArg (fun s : J → BulkSuperPolynomialAlgebra ℂ sliceWeight =>
      bulkBasis.repr (((m.toMultiset.sort (· ≤ ·)).map s).prod) ν •
        P.source.primary (-(k : ℤ) • q) m) hsub)
  have hlinX (ν : Monomial) : (∑ᶠ a : Index, bulkBasis.repr (bulkGenerator ℂ sliceWeight a) ν •
      κX (slice.1 a).1) = linearCoeff κX ν := finsum_congr fun a => by rw [hcs]
  have A6 (ν : Monomial) : t₀ 0 ν = linearCoeff κX ν :=
    ((ht' 0 ν).symm.trans (hlin ν)).trans (hlinX ν)
  have A7 : t₀ 1 (0, ∅) = zClass := (ht' 1 (0, ∅)).symm.trans hone'
  have A3 : finitePowers t₀ := by
    refine fun ν => int_support_finite_of_nat (fun k => t₀ k ν) (fun k hk => A4t k ν hk) ?_
    refine (Set.Finite.subset (tensorFunctional_support_finite _ (fun s => ?_) t')
      fun k hk h0 => hk ((ht' k ν).symm.trans h0))
    refine (Finset.finite_toSet (Polynomial.support _)).subset fun k hk =>
      Finset.mem_coe.mpr (Polynomial.mem_support_iff.mpr hk)
  have A5 (k : ℤ) (ν : Monomial) (hν : bulkOrder ν < 2) :
      T₀ k ν = if k = 0 then linearCoeff κT ν else 0 := by
    rcases Nat.lt_or_ge (bulkOrder ν) 1 with h0 | h0
    · obtain rfl : ν = (0, ∅) := superExponent_eq_of_order_lt_one ν h0
      have h3 : linearCoeff κT (0, ∅) = 0 := bulkGenerator_linear_origin sliceWeight _
      have h4 : T₀ k (0, ∅) = 0 := (bulkSubstitution_origin sliceWeight cc _).trans (hbl.1 k)
      rw [h3, h4]
      split_ifs <;> rfl
    · have h1 : bulkOrder ν = 1 := by omega
      obtain ⟨β, hβ1, hβ2⟩ := bulkSubstitution_of_order_one sliceWeight ν h1
      have h2 : T₀ k ν = _ := hβ1 cc _
      have h3 : linearCoeff κT ν = κT (cSlice β) := hβ2 _
      rw [h3]
      refine h2.trans ((finsum_polynomialFrame (b.repr (cSlice β))
        fun a : J => P.blowup.primary (k • q) (Finsupp.single a 1)).trans ?_)
      have h4 := hbl.2.2 (slice.1 β) k
      rw [hcs] at h4
      exact h4
  have hcenter (x : HZ) : toCenter x = x := masterCenterNormalData_pullback_apply X I r hr codimension x
  refine ⟨A1, A2, A3, fun k ν hk => ⟨A4T k ν hk, A4t k ν hk⟩, A5, A6, A7, ?_⟩
  intro hBranch lambda etaOrigin dEta
  have hd (j : Fin (r - 1)) (α : Index) (k : ℤ) :
      centerMapTaylorDerivative X I r hr codimension g h bX bZ hUX hUZ N
        frame.basis one frame.degree hone frame.homogeneous P hP j α k = dEta j (cSlice α) k := by
    rw [centerMapTaylorDerivative_def, ← hcs]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j k hk
    have hz0 := GeometricFourierUnitFactorization.center_primary_eq_zero_of_nonpos
      X I r hr codimension g frame one P hP j k hk
    dsimp only [etaOrigin]
    rw [hz0, zero_add]
  · intro j i k hk
    obtain ⟨h1, h2⟩ := (hcj j (Sum.inl i)).2.1 i rfl
    refine (hd j (Sum.inl i) k).symm.trans ?_
    by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_left rfl, hcenter]
      exact h2.trans (ordinaryCohomologyPullback_of _ _ _).symm
    · rw [ite_eq_right hk0]
      exact h1 k (by omega)
  · intro j i k l hk
    obtain ⟨h1, h2⟩ := (hcj j (Sum.inr i)).2.2 i.1 i.2.1 i.2.2 rfl
    refine (hd j (Sum.inr i) k).symm.trans ?_
    by_cases hk0 : k = -((l + 1 : ℕ) : ℤ)
    · rw [ite_eq_left hk0, hcenter]
      have hk1 : k = -((i.2.1.val : ℤ) + 1) := by rw [hk0]; push_cast; rfl
      rw [hk1]
      exact h2
    · rw [ite_eq_right hk0]
      exact h1 k (by push_cast at hk hk0; omega)

end HodgeAtoms
