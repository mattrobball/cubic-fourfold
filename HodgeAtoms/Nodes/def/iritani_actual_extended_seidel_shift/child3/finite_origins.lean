module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass

import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.invariant_limit
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.relative_class
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.invariant_sum_with_projection.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.origins_closure
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.three_origins
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child2_public.seidelAmbientInverseTransport

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- For the master Seidel variety of β there is a finite set of equivariant
curve classes of cocharacter −β̄ such that every class of the form
−β + ord(q) − ord(δ) − ord(t) represented by a section is the sum of a class
in the set and an ordinary effective homology class. -/
theorem masterSeidel_finite_origins
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (E : letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I)) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃ B : Finset (EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over),
      (∀ σ ∈ B, masterCocharacterHom X I r hr hcodim g σ =
        masterSeidelCocharacter X I r hr hcodim g β) ∧
      ∀ (q δ t : ↥(projectiveEffectiveCurveHomology
            (masterEquivariantTarget X I).over))
          (ε : effectiveNumericalCurveClasses E.variety.structureMap),
          E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
            masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t) →
            ∃ σ ∈ B, ∃ d : ↥(projectiveEffectiveCurveHomology
                (masterEquivariantTarget X I).over),
              -β + masterOrdinaryCurveClass X I g q -
                masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t =
              σ + masterOrdinaryCurveClass X I g d := by
  classical
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let k := masterSeidelCocharacter X I r hr hcodim g β
  let W := (masterEquivariantTarget X I).over
  let coords : EquivariantNumericalCurveGroup W ≃+ MasterCurveCoordinate _ :=
    masterCurveCoordinates X.over I r hr hcodim g
  let χ := masterCocharacterHom X I r hr hcodim g
  let ord := masterOrdinaryCurveClass X I g
  let B : Finset (EquivariantNumericalCurveGroup W) :=
    {coords.symm (MasterCurveCoordinate.mk 0 (-k) 0 k),
     coords.symm (MasterCurveCoordinate.mk 0 0 (-k) k),
     coords.symm (MasterCurveCoordinate.mk 0 0 0 k)}
  obtain ⟨hord,hB,hB0⟩ := masterSeidel_three_origins X I r hr hcodim g k
  refine ⟨B,hB,?_⟩
  intro q δ t ε hε
  let sec := -β + ord q - ord δ - ord t
  have hsec : χ sec = k := by
    dsimp only [sec,χ,ord,k]
    rw [map_sub, map_sub, map_add, map_neg, hord, hord, hord, add_zero, sub_zero,
      sub_zero, masterSeidelCocharacter_eq, masterCocharacterHom_apply]
  refine seidel_origins_of_closure χ ord k B hord hB hB0 sec ?_ hsec
  obtain ⟨φ,hφ,c,hc,hb,heq,hproj⟩ := seidelSection_invariant_sum_with_projection
    (seidelRationalCurve_invariantLimit E) hε
  let G := borelGeneratedCurveSubgroup W
  let Q := QuotientAddGroup.mk' (equivariantDivisorPairingKernel (ComplexPoint W) G)
  let L := AlgebraicTopology.Singular.homologyMap ℤ 2 (E.toBorel φ hφ)
  let H := IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2
  let M := AddSubmonoid.closure (Set.range ord ∪ (B : Set (EquivariantNumericalCurveGroup W)))
  have hsum : ∃ b : G, b.val = L (H c) ∧ Q b ∈ M := by
    suffices hall : ∀ z ∈ AddSubmonoid.closure {a | ∃ f : Over.mk
        (ProjectiveSpace.toBase (Fin 2) S) ⟶ E.variety.over,
        (letI := E.pointsAction
         ∀ (t : Bool → ℂˣ) (x : ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin 2) S))),
           ∃ y, Point.continuousMap f y = t • Point.continuousMap f x) ∧
        a = stableMapHomologyClass E.variety.over Unit (fun _ => Point.continuousMap f)},
        ∃ b : G, b.val = L (H z) ∧ Q b ∈ M from hall c hc
    intro z hz
    induction hz using AddSubmonoid.closure_induction with
    | zero =>
      exact ⟨0, by rw [map_zero, map_zero, AddSubgroup.coe_zero], by rw [map_zero]; exact M.zero_mem⟩
    | add x y _ _ ix iy =>
      obtain ⟨bx,hx,hbx⟩ := ix
      obtain ⟨by',hy,hby⟩ := iy
      refine ⟨bx + by', ?_, ?_⟩
      · rw [AddSubgroup.coe_add, hx, hy, map_add H, map_add L]
      · rw [map_add Q]
        exact M.add_mem hbx hby
    | mem x hx =>
      obtain ⟨f,hf,rfl⟩ := hx
      obtain ⟨b,hval,htype⟩ := masterInvariantRational_relativeClass X I r hr hcodim g k E φ hφ f hf
        ⟨_,hb⟩ ((congrArg χ heq).trans hsec) (hproj f)
      refine ⟨b,hval,?_⟩
      rcases htype with ⟨_,d,hd⟩ | ⟨n,a,ha,hn⟩
      · exact AddSubmonoid.subset_closure (Or.inl ⟨d,hd.symm⟩)
      · have hqa : Q b = n • coords.symm a := by
          apply coords.injective
          rw [map_nsmul, AddEquiv.apply_symm_apply]
          exact hn
        rw [hqa]
        apply M.nsmul_mem
        apply AddSubmonoid.subset_closure
        right
        change coords.symm a ∈ B
        rcases ha with rfl | rfl | rfl <;> simp [B]
  obtain ⟨b,hb',hm⟩ := hsum
  have hq : Q b = sec := (congrArg Q (show b = ⟨_,hb⟩ from Subtype.ext hb')).trans heq
  rw [← hq]
  exact hm

end HodgeAtoms
