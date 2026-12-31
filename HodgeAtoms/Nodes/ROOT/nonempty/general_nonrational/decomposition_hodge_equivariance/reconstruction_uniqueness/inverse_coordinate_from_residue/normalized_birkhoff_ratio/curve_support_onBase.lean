module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.actual_effective_monoid_and_cones
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.actual_effective_monoid_and_cones.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
public import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward_public.properNumericalCurvePushforward

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj Classical AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing X.hom L).ker)

/-- An effective class of the master blowup whose first two auxiliary coordinates vanish is the
pushforward of an effective class of the base: the auxiliary coordinates measure the
intersection with the centre and the third one is identically zero, so vanishing of the first
two leaves a class in the image of the base pushforward. -/
theorem onBase_of_aux_vanish
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (d : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1)
    (h0 : d.val.2 0 = 0) (h1 : d.val.2 1 = 0) :
    ∃ d' : effectiveNumericalCurveClasses X.structureMap, d.val = (d'.val, 0) := by
  let XP1 : Over S := X.over ⊗ Pline
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X.over Pline)]
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S) ≫ X.over.hom)
    infer_instance
  let pr1 := (fst X.over Pline).left
  have hpr1 : IsProper pr1 := by
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  let phiHat := C[X.over,I].blowUpπ
  have hphiHat : IsProper phiHat := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := phiHat ≫ XP1.hom
  have hw : IsProper w := inferInstance
  let NX := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  let NW := oneCycleGroup (C[X.over,I].blowUp) ⧸
    (⨅ L : InvertibleSheaf (C[X.over,I].blowUp), (oneCyclePairing w L).ker)
  let c := (blowupCurveCoordinateHomomorphism (K := ℂ) ℂ X.over I r hr codimension
    (⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ :
      Σ T : Grp (Over S), ModObj T.X Pline) g).1
  let MW : AddSubmonoid NW := @effectiveNumericalCurveClasses ℂ _ _ w hw
  let MX := effectiveNumericalCurveClasses X.over.hom
  have h2 (δ : NW) : (c δ).2 2 = 0 := rfl
  have hfst (δ : NW) : (c δ).1 =
      properNumericalCurvePushforward pr1 (Over.w (fst X.over Pline))
        (properNumericalCurvePushforward phiHat rfl δ) := rfl
  have heff (δ : NW) (hδ : δ ∈ MW) : (c δ).1 ∈ MX := by
    letI := hpr1
    letI := hphiHat
    rw [hfst δ]
    apply SourceMapInjective.properPushforward_mem_effective
    exact SourceMapInjective.properPushforward_mem_effective phiHat rfl hδ
  have hWdeg : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 =
      MW.map c := actualEffectiveMonoidAndCones_fst _ MW
  have hd : d.val ∈ MW.map c := hWdeg ▸ d.property
  rw [AddSubmonoid.mem_map] at hd
  obtain ⟨δ, hδ, hdEq⟩ := hd
  refine ⟨⟨(c δ).1, heff δ hδ⟩, ?_⟩
  rw [← hdEq]
  refine Prod.ext rfl (funext fun k => ?_)
  fin_cases k
  · have hc0 : (c δ).2 0 = 0 := by rw [hdEq]; exact h0
    exact hc0
  · have hc1 : (c δ).2 1 = 0 := by rw [hdEq]; exact h1
    exact hc1
  · exact h2 δ

end HodgeAtoms
