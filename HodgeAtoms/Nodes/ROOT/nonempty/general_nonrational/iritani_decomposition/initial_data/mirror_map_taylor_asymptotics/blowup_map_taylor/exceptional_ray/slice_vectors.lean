module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.slice_restrictions
import Mathlib.Algebra.Polynomial.Degree.Lemmas

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- Every vector of the finite slice basis is homogeneous, and its center restriction, read as a
polynomial in `λ`, has degree at most `r - 1`. -/
@[blueprint "finite_slice_basis_center_degree"]
theorem finiteSliceBasis_center_degree_le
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
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I]))) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    let F := ComplexPoint W[X.over,I]
    ∀ α : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q),
      let c := ((finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
        (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
        (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))).1 α).val
      ∃ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
        c = DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) d v ∧
        ∀ eZ : Polynomial (OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) ≃+*
            BorelCohomologyRing (ComplexPoint Z[X.over,I]) ℂ,
          eZ Polynomial.X = borelLambda (ComplexPoint Z[X.over,I]) ℂ →
          (∀ a, eZ (Polynomial.C a) =
            ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) a) →
          (eZ.symm (masterBorelRestriction (R := ℂ) X.over I g c).2.1).natDegree ≤ r - 1 := by
  classical
  dsimp only
  have : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  intro α
  obtain ⟨eZ', heZX', heZC', hAmb, hExc⟩ :=
    iritaniColumns_slice_restrictions X I r hr codimension g h bX bZ hUnitX hUnitZ
  have heZ : ∀ eZ : Polynomial (OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) ≃+*
      BorelCohomologyRing (ComplexPoint Z[X.over,I]) ℂ,
      eZ Polynomial.X = borelLambda (ComplexPoint Z[X.over,I]) ℂ →
      (∀ a, eZ (Polynomial.C a) =
        ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) a) → eZ = eZ' := by
    intro eZ hX hC
    apply RingEquiv.toRingHom_injective
    apply Polynomial.ringHom_ext
    · intro a
      exact (hC a).trans (heZC' a).symm
    · exact hX.trans heZX'.symm
  have hval := finiteSliceBasis_val X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
    (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _)) α
  obtain i | i := α
  · refine ⟨_, _, hval, fun eZ hX hC => ?_⟩
    obtain rfl := heZ eZ hX hC
    have h1 := (congrArg (fun y => (masterBorelRestriction (R := ℂ) X.over I g y).2.1) hval).trans
      (hAmb i).2
    refine (congrArg (fun y => (eZ.symm y).natDegree) h1).trans_le ?_
    dsimp only
    rw [RingEquiv.symm_apply_apply, Polynomial.natDegree_C]
    exact Nat.zero_le _
  · refine ⟨_, _, hval, fun eZ hX hC => ?_⟩
    obtain rfl := heZ eZ hX hC
    have h1 := (congrArg (fun y => (masterBorelRestriction (R := ℂ) X.over I g y).2.1) hval).trans
      (hExc i).2
    refine (congrArg (fun y => (eZ.symm y).natDegree) h1).trans_le ?_
    dsimp only
    rw [RingEquiv.symm_apply_apply]
    refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_)
    exact i.2.1.isLt

end HodgeAtoms
