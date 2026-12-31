module

public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
import all HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj Classical

namespace HodgeAtoms

set_option quotPrecheck false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The translated center parameter `σ_j - h_j` has zero coefficient at every
nonpositive power of `t = 𝔮^(-1/(r-1))` at zero master degree and bulk. -/
theorem GeometricFourierUnitFactorization.center_primary_eq_zero_of_nonpos
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    (j : Fin (r - 1)) (k : ℤ) (hk : k ≤ 0) :
    (P.center j).primary (0, k) 0 = 0 := by
  obtain ⟨_, _, _, _, _, origin⟩ := hP.2.2.1 j
  exact (origin k hk).1

/-- Blowup-chamber normalization from `GeometricFourierUnitFactorization`. The center
`V(I)` is integral and smooth over `C` via `I.subschemeι ≫ X.over.hom` (not via
smoothness of the closed immersion into `X`). In the equivariant curve lattice
`L = N₁(X) × (Fin 3 → ℤ)`, elements are `(d, ![k, l, m])` with `k, l, m` the exponents of
`x, y, S`. Here `QW = lat.2.1.1` is the image of the effective numerical monoid of `W`
under the coordinate map `N₁(W) → L`, and
`Ct = lat.2.1.2.2 = QW + ℕ(0,0,1,-1) + ℕ(0,0,0,1)`. The shift `q` is `qExponent`, the
exponent `(0, ![0, 1, -1]) = (0,0,1,-1)` of `𝔮 = y S⁻¹`, and the primary chamber exponent
`lead = (0, ![0, 0, 1]) = (0,0,0,1)` is the pure `S` exponent. At any surviving exponent
`l` of `Ct` (`l ∈ Ct`, `l - q ∉ Ct`, `l - d ∉ Ct` for nonzero `d ∈ QW`),
`P.blowup.primary l 0 = if l = lead then 1 else 0` and
`P.blowup.regular l 0 = if l = 0 then 1 else 0`. -/
theorem geometricFourierUnitFactorization_blowup_norm
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P) :
    let lat := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
      ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let Ct := lat.2.1.2.2
    let q := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.qExponent _
    let lead := (0, ![0, 0, 1])
    ∀ l, (l ∈ Ct ∧ l - q ∉ Ct ∧ ∀ d ∈ QW, d ≠ 0 → l - d ∉ Ct) →
      P.blowup.primary l 0 = (if l = lead then 1 else 0) ∧
      P.blowup.regular l 0 = (if l = 0 then 1 else 0) := by
  intro lat QW Ct q lead l hl
  obtain ⟨hlCt, hlq, hlQW⟩ := hl
  have hq : q = (0, ![0, 1, -1]) := by
    show HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.qExponent _ = _
    ext
    · rfl
    · rename_i i
      fin_cases i <;> rfl
  rw [hq] at hlq
  exact hP.2.1 l ⟨hlCt, hlq, hlQW⟩

/-- Source-chamber normalization from `GeometricFourierUnitFactorization`. Here
`CX = lat.2.1.2.1 = QW + ℕ(0,1,0,-1) + ℕ(0,0,-1,1)`, the shift is `(0, ![0, -1, 1])`, and
the primary chamber exponent `lead = (0, ![1, 0, -1])`. At any surviving exponent `l` of
`CX`, `P.source.primary l 0 = if l = lead then 1 else 0` and
`P.source.regular l 0 = if l = 0 then 1 else 0`. -/
theorem geometricFourierUnitFactorization_source_norm
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P) :
    let lat := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
      ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let q := (0, ![0, -1, 1])
    let lead := (0, ![1, 0, -1])
    ∀ l, (l ∈ CX ∧ l - q ∉ CX ∧ ∀ d ∈ QW, d ≠ 0 → l - d ∉ CX) →
      P.source.primary l 0 = (if l = lead then 1 else 0) ∧
      P.source.regular l 0 = (if l = 0 then 1 else 0) := by
  intro lat QW CX q lead l hl
  exact hP.1 l hl

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants in
/-- The Fourier-image clause of `GeometricFourierUnitFactorization`: there are a dressed
series `f` of the unit input (the frame vector `one` at degree `0`, bulk `0`, polynomial
power `0`), its two chamber images `bx`, `bt` and its center images `cz` such that `f`
is the dressed series, the three are its Fourier images, and the primary and regular
factors of `P` in the source, blowup and each center ruling satisfy the matching ordinary
Fourier solution value. -/
theorem geometricFourierUnitFactorization_images
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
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
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ)
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
      GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
      ∃ f bx bt cz,
        MasterFourierDressedSeries X I g N b degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f ∧
        MasterFourierImages X I r hr codimension g (J →₀ ℕ) f bx bt cz ∧
        OrdinaryFourierSolutionValue X (bulk degree) ex.1 (fun _ => 1)
          P.source.primary P.source.regular bx ∧
        OrdinaryFourierSolutionValue Xt (bulk degree) ex.2.1 (fun _ => 1)
          P.blowup.primary P.blowup.regular bt ∧
        ∀ j, OrdinaryFourierSolutionValue Z (bulk degree) ex.2.2
          (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
          (P.center j).primary (P.center j).regular (cz j) := by
  intros
  rename_i hP
  exact hP.2.2.2

/-- Constructor for `GeometricFourierUnitFactorization` from its four components:
the source and blowup normalizations, the branchwise superadditive pole bounds at
the center, and the dressed series with its three Fourier images satisfying the
ordinary Fourier solution values. -/
theorem geometricFourierUnitFactorization_intro
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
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
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let Ct := lat.2.1.2.2
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ)
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
      (∀ l : Λ, (l ∈ CX ∧ l - (0, ![0, -1, 1]) ∉ CX ∧
          ∀ d ∈ QW, d ≠ 0 → l - d ∉ CX) →
        P.source.primary l 0 = (if l = (0, ![1, 0, -1]) then 1 else 0) ∧
        P.source.regular l 0 = (if l = 0 then 1 else 0)) →
      (∀ l : Λ, (l ∈ Ct ∧ l - (0, ![0, 1, -1]) ∉ Ct ∧
          ∀ d ∈ QW, d ≠ 0 → l - d ∉ Ct) →
        P.blowup.primary l 0 = (if l = (0, ![0, 0, 1]) then 1 else 0) ∧
        P.blowup.regular l 0 = (if l = 0 then 1 else 0)) →
      (∀ j, ∃ bound : Λ → (J →₀ ℕ) → ℕ,
        bound 0 0 = 0 ∧
        (∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m', bound l m + bound l' m' ≤ bound (l + l') (m + m')) ∧
        (∀ l m k, k < -(bound l m : ℤ) →
          (P.center j).primary (l, k) m = 0 ∧ (P.center j).regular (l, k) m = 0) ∧
        (∀ d, -(bound (ex.2.2 d).1 0 : ℤ) ≤ (ex.2.2 d).2) ∧
        (∀ k : ℤ, k ≤ 0 → (P.center j).primary (0, k) 0 = 0 ∧
          (P.center j).regular (0, k) 0 = if k = 0 then 1 else 0)) →
      (∃ f bx bt cz,
        MasterFourierDressedSeries X I g N b degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f ∧
        MasterFourierImages X I r hr codimension g (J →₀ ℕ) f bx bt cz ∧
        OrdinaryFourierSolutionValue X (bulk degree) ex.1 (fun _ => 1)
          P.source.primary P.source.regular bx ∧
        OrdinaryFourierSolutionValue Xt (bulk degree) ex.2.1 (fun _ => 1)
          P.blowup.primary P.blowup.regular bt ∧
        ∀ j, OrdinaryFourierSolutionValue Z (bulk degree) ex.2.2
          (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ)))
          (P.center j).primary (P.center j).regular (cz j)) →
      GeometricFourierUnitFactorization X I r hr codimension g N b one degree P := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ b one degree P h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Center pole bound and origin values from `GeometricFourierUnitFactorization`, for a
general frame basis: a superadditive bound in the effective cone and bulk monomial, whose
negative bounds the ramified exponent where the center primary and regular factors vanish,
with the stated values at the origin exponents. -/
theorem geometricFourierUnitFactorization_center
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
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
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ)
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
      GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
      ∀ j : Fin (r - 1), ∃ bound : Λ → (J →₀ ℕ) → ℕ,
        bound 0 0 = 0 ∧
        (∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m', bound l m + bound l' m' ≤ bound (l + l') (m + m')) ∧
        (∀ l m k, k < -(bound l m : ℤ) →
          (P.center j).primary (l, k) m = 0 ∧ (P.center j).regular (l, k) m = 0) ∧
        (∀ k : ℤ, k ≤ 0 → (P.center j).primary (0, k) 0 = 0 ∧
          (P.center j).regular (0, k) 0 = if k = 0 then 1 else 0) := by
  intro _ _ _ _ _ _ _ _ b one degree P hP j
  obtain ⟨bound, h0, hsuper, hpole, -, horigin⟩ := hP.2.2.1 j
  exact ⟨bound, h0, hsuper, hpole, horigin⟩

/-- Blowup-chamber normalization from `GeometricFourierUnitFactorization`, for a general
frame basis. At a surviving exponent of the blowup cone `Ct` (shift
`q = (0, ![0, 1, -1])`), the primary blowup factor at bulk `0` is `1` at the lead exponent
`(0, ![0, 0, 1])` and `0` elsewhere, and the regular blowup factor is `1` at `0` and `0`
elsewhere. -/
theorem geometricFourierUnitFactorization_blowup_norm_general
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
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
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let Ct := lat.2.1.2.2
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ)
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
      GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
      ∀ l : Λ, (l ∈ Ct ∧ l - (0, ![0, 1, -1]) ∉ Ct ∧
          ∀ d ∈ QW, d ≠ 0 → l - d ∉ Ct) →
        P.blowup.primary l 0 = (if l = (0, ![0, 0, 1]) then 1 else 0) ∧
        P.blowup.regular l 0 = (if l = 0 then 1 else 0) := by
  intro _ _ _ _ _ _ _ _ _ b one degree P hP l hl
  exact hP.2.1 l hl

/-- Source-chamber normalization from `GeometricFourierUnitFactorization`, for a general
frame basis. At a surviving exponent of the source cone `CX` (shift
`q = (0, ![0, -1, 1])`), the primary source factor at bulk `0` is `1` at the lead exponent
`(0, ![1, 0, -1])` and `0` elsewhere, and the regular source factor is `1` at `0` and `0`
elsewhere. -/
theorem geometricFourierUnitFactorization_source_norm_general
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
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
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ)
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
      GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
      ∀ l : Λ, (l ∈ CX ∧ l - (0, ![0, -1, 1]) ∉ CX ∧
          ∀ d ∈ QW, d ≠ 0 → l - d ∉ CX) →
        P.source.primary l 0 = (if l = (0, ![1, 0, -1]) then 1 else 0) ∧
        P.source.regular l 0 = (if l = 0 then 1 else 0) := by
  intro _ _ _ _ _ _ _ _ _ b one degree P hP l hl
  exact hP.1 l hl

end HodgeAtoms
