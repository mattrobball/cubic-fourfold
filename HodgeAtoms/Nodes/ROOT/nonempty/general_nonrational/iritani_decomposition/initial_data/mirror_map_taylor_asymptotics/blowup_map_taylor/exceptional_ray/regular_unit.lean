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
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.homogeneous_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.cone_properties
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.unique
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.blowup_linear
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.series_support
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading_exponent

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The regular factor of the blowup unit image is the unit on the exceptional ray: at the trivial
bulk monomial its coefficient at `k • q` is `1` for `k = 0` and `0` for every other `k`. -/
@[blueprint "blowup_regular_factor_exceptional_ray"]
theorem blowupRegular_exceptional_ray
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
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one
      frame.degree P) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    ∀ k : ℤ, P.blowup.regular (k • qExponent N₁[X.over]) 0 = if k = 0 then 1 else 0 := by
  classical
  have : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  have hrest : (masterBorelRestriction (R := ℂ) X.over I g 1).2.1 = 1 :=
    congrArg (fun x => x.2.1) (map_one (masterBorelRestriction (R := ℂ) X.over I g))
  have hκ1 : masterKirwanMapTotal X.over I g h 1 = 1 := by
    have : IsProjective X.over.hom := X.projective
    obtain ⟨hD, eXt, _, _, heval⟩ := masterBorelKirwanEvaluation X.over I r hr codimension g h
    rw [heval 1]
    have h1 : (masterBorelRestriction (R := ℂ) X.over I g 1).2.2 = 1 :=
      congrArg (fun x => x.2.2) (map_one (masterBorelRestriction (R := ℂ) X.over I g))
    rw [h1, map_one, map_one]
  obtain ⟨f, bx, bt, cz, hD, hI, -, hT, -⟩ := geometricFourierUnitFactorization_images X I r hr
    codimension g N frame.basis one frame.degree P hP
  obtain ⟨f', bx', bt', cz', hD', hI', hval⟩ := blowupFourierImage_homogeneous_class X I r hr
    codimension g h bX bZ hUnitX hUnitZ frame one hOne P hP 1 0 _ rfl
    (fun eZ _ _ => by rw [hrest, map_one, Polynomial.natDegree_one]; exact Nat.zero_le _)
  have hrepr : Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (frame.basis.repr 1) =
      Finsupp.single (one, 0) 1 := by
    rw [← hOne, Module.Basis.repr_self, Finsupp.mapDomain_single]
  have hff : f = f' := by
    refine masterFourierDressedSeries_unique X I g N frame.basis frame.degree _ f f' hD ?_
    convert hD' using 4
    rw [hrepr]
  have hbt : ∀ l z, bt l 0 z = bt' l 0 z := by
    intro l z
    have hlin := masterFourierImages_blowup_linear X I r hr codimension g _ _
      ({()} : Finset Unit) (fun _ => 1) (fun _ => f') (fun _ => bx') (fun _ => bt')
      (fun _ => cz') f bx bt cz (fun _ => hI') hI 0 0
      (fun d => by rw [hff, Finset.sum_singleton, one_smul]) l z
    rw [hlin, Finset.sum_singleton, one_smul]
  obtain ⟨ampleW⟩ := (masterBlowup_exists_ample X.over I).2
  have hsupp := ordinaryFourierSolutionValue_support _
    (masterFourierNovikovExponents_blowup_mem_ct X I r hr codimension g).1
    (fun l m hl => (P.blowup.support l m (Or.inl hl)).1)
    (fun l m hl => (P.blowup.support l m hl).2) hT
  have hCone := (iritaniColumns_cone_properties X I r hr codimension g ampleW).2.2.2 _
    P.blowup.primary P.blowup.regular bt 1
    (fun l m hl => (P.blowup.support l m (Or.inl hl)).1) hsupp hT (fun j z => by
      rw [hbt, natCast_zsmul, hval j z, hκ1]
      split_ifs <;> rfl)
  intro k
  refine (hCone k).trans ?_
  rw [Polynomial.C_1]

end HodgeAtoms
