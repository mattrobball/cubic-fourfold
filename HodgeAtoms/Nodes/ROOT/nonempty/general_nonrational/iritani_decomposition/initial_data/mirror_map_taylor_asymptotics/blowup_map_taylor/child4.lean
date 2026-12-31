module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import Mathlib.Algebra.MonoidAlgebra.Grading

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child4_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.primary_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.slice_vectors

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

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
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- At `Q_W = 0` (retaining `𝔮`) and `ϑ = 0`, the differential of the actual normalized blowup
mirror map `P.blowup.primary` restricted to the finite-slice subspace `H` equals the Kirwan
restriction `κ_X̃|_H` (supported at `𝔮^0` and vanishing at every `𝔮^k` with `k ≠ 0`). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child4"]
theorem blowupMapTaylor_child4
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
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
    (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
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
    let Hslice := (actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))).2.2
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
        ∀ (v : Hslice) (k : ℤ),
          ((b.repr v.1).sum fun i p =>
            p.sum fun m a =>
              a • P.blowup.primary (k • qExponent _) (Finsupp.single (toLex (i, m)) 1)) =
            if k = 0 then masterKirwanMapTotal X.over I g h v.1 else 0 := by
  intro F A H J bulk Hslice b one degree hb1 hbdeg P hP v k
  classical
  let fsb := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
    (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  have hpt : ∀ (c : ℂ) (x : H), c • x = (Polynomial.C c) • x := by
    intro c x
    rw [← IsScalarTower.algebraMap_smul (A := H) (M := H) c x]
    have h1 : (algebraMap ℂ H c : H) = Polynomial.aeval (borelLambda F ℂ) (Polynomial.C c) :=
      (Polynomial.aeval_C (borelLambda F ℂ) c).symm
    rw [h1]
    rfl
  haveI : IsScalarTower ℂ (Polynomial ℂ) H :=
    IsScalarTower.of_algebraMap_smul (A := Polynomial ℂ) (fun c x => by
      rw [Polynomial.algebraMap_eq]
      exact (hpt c x).symm)
  let gfun : Fin N → ℕ → OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ :=
    fun i m => P.blowup.primary (k • qExponent _) (Finsupp.single (toLex (i, m)) 1)
  have hlin := blowupMapTaylor_child4_linear (b := b) (g := gfun)
  have hbasis : ∀ α : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q),
      ((b.repr (fsb.1 α).val).sum fun i p => p.sum fun m a => a • gfun i m) =
        if k = 0 then masterKirwanMapTotal X.over I g h (fsb.1 α).val else 0 := by
    intro α
    have hb : ((b.repr (fsb.1 α).val).sum fun i p => p.sum fun m a =>
          a • P.blowup.primary (k • qExponent _) (Finsupp.single (toLex (i, m)) 1)) =
        if k = 0 then masterKirwanMapTotal X.over I g h (fsb.1 α).val else 0 := by
      obtain ⟨d, w, hw, hdeg⟩ := finiteSliceBasis_center_degree_le X I r hr codimension g h bX bZ
        hUnitX hUnitZ α
      exact blowupPrimary_firstOrder_exceptional_ray X I r hr codimension g h bX bZ hUnitX hUnitZ
        ⟨b, degree, hbdeg⟩ one hb1 P hP _ d w hw hdeg k
    simpa [fsb, gfun] using hb
  have hspan : v ∈ Submodule.span ℂ (Set.range fsb.1) := by
    rw [Module.Basis.span_eq]
    exact Submodule.mem_top
  have key :
      ((b.repr v.1).sum fun i p => p.sum fun m a => a • gfun i m) =
        if k = 0 then masterKirwanMapTotal X.over I g h v.1 else 0 := by
    refine Submodule.span_induction (M := Hslice) (s := Set.range fsb.1)
      (p := fun (w : Hslice) _ =>
        ((b.repr w.val).sum fun i p => p.sum fun m a => a • gfun i m) =
          if k = 0 then masterKirwanMapTotal X.over I g h w.val else 0) ?_ ?_ ?_ ?_ hspan
    · rintro w ⟨α, rfl⟩
      exact hbasis α
    · rw [Submodule.coe_zero, map_zero, Finsupp.sum_zero_index]
      split_ifs with hk
      · exact (masterKirwanMapTotal X.over I g h).map_zero.symm
      · rfl
    · intro x y hx hy hpx hpy
      rw [show (x + y).val = x.val + y.val from rfl, hlin.1, hpx, hpy]
      split_ifs with hk
      · exact (masterKirwanMapTotal X.over I g h).map_add x.val y.val |>.symm
      · exact zero_add 0
    · intro c x hx hpx
      rw [show (c • x).val = c • x.val from rfl, hlin.2, hpx]
      split_ifs with hk
      · exact (masterKirwanMapTotal X.over I g h).map_smul c x.val |>.symm
      · exact (smul_zero c :
          c • (0 : OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ) = 0)
  exact key

end HodgeAtoms
