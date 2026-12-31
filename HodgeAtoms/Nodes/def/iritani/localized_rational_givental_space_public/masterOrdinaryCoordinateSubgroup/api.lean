module

public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
import all HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.api
import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The coefficients of `intoAmbientLocalizedGiventalSpace f` agree with
`localizedRationalGiventalToSeries f` on the effective curve monoid `QW` and vanish outside `QW`. -/
theorem intoAmbientLocalizedGiventalSpace_coeff
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp)
    (f : localizedRationalGiventalSpace X I r hr hcodim g ω)
    (d : masterOrdinaryCoordinateSubgroup N₁[X]) :
    let QW := (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1
    (intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω f).coeff d =
      if h : d.val ∈ QW then
        (localizedRationalGiventalToSeries X I r hr hcodim g ω f).coeff ⟨d.val, h⟩
      else 0 := by
  dsimp only
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let hcoord := masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g
  let lat := equivariantCurveLattice ℂ X I r hr hcodim _ g
  let energy := masterEffectiveEnergy X I r hr hcodim g hcoord ω
  let ambientEnergy := masterOrdinaryEnergy X I r hr hcodim g hcoord ω
  let R := LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ
  let φ := masterEffectiveToOrdinary X I r hr hcodim g
  have hφ_val : ∀ x : lat.2.1.1, (φ x).val = x.val := fun _ => rfl
  have hφ_inj : Function.Injective φ := fun a b hab =>
    Subtype.ext ((hφ_val a).symm.trans ((congrArg Subtype.val hab).trans (hφ_val b)))
  have hmap : intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω f =
      TauCeti.NovikovSeries.map (RingHom.id R).toAddMonoidHom φ
        ⟨1, one_pos, fun _ => by rw [one_mul]; rfl⟩
        (localizedRationalGiventalToSeries X I r hr hcodim g ω f) := by
    unfold intoAmbientLocalizedGiventalSpace localizedRationalGiventalToSeries
    dsimp only
    exact (totalDegreeNovikovCompletion.restrict_apply _ _).trans
      (TauCeti.NovikovSeries.mapRingHom_apply _ _ _ _)
  rw [hmap]
  split_ifs with hd
  · let q : lat.2.1.1 := ⟨d.val, hd⟩
    have hq : φ q = d := Subtype.ext rfl
    rw [TauCeti.NovikovSeries.coeff_map_eq_sum _ _ _ _ ({q} : Finset lat.2.1.1)]
    · simp [q]
    · intro x hx
      have hx' : φ x = d := hx.2
      exact Finset.mem_coe.mpr (Finset.mem_singleton.mpr (hφ_inj (hx'.trans hq.symm)))
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact hq
  · apply TauCeti.NovikovSeries.coeff_map_eq_zero_of_notMem_range
    rintro ⟨q, hq⟩
    have : d.val = q.val := (congrArg Subtype.val hq).symm
    rw [this] at hd
    exact hd q.property

/-- The master effective energy is strictly positive on nonzero exponents and
has finite strict sublevel sets: it is the ample energy of the unique
numerical curve class over `W` with the given lattice coordinates. -/
theorem masterEffectiveEnergy_pos_and_finite
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ G : Grp (Over S), ModObj G.X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp) :
    (∀ β : (equivariantCurveLattice ℂ X I r hr hcodim model g).2.1.1, β ≠ 0 →
      0 < masterEffectiveEnergy X I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X I r hr hcodim model g) ω β) ∧
    (∀ B : ℝ, {β : (equivariantCurveLattice ℂ X I r hr hcodim model g).2.1.1 |
      masterEffectiveEnergy X I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X I r hr hcodim model g) ω β < B}.Finite) := by
  classical
  have hcoord_surj := masterOrdinaryCurveCoord_surjective X I r hr hcodim model g
  let XP1 : Over S := X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  let phiHat := (masterBlowupCentre X I).blowUpπ
  let w := phiHat ≫ XP1.hom
  haveI : IsProper w := by
    haveI : IsProper X.hom := inferInstance
    haveI : IsProper (fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))).left := by
      show IsProper (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
      haveI : CategoryTheory.MorphismProperty.IsStableUnderBaseChangeAlong
          (@AlgebraicGeometry.IsProper) X.hom :=
        CategoryTheory.MorphismProperty.instIsStableUnderBaseChangeAlongOfIsStableUnderBaseChange (@AlgebraicGeometry.IsProper) X.hom
      exact CategoryTheory.MorphismProperty.pullback_fst X.hom _
        (ProjectiveSpace.toBaseProper (Fin 2) S)
    haveI hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))]
      infer_instance
    haveI hphi : IsProper phiHat := by
      haveI : LocallyOfFiniteType XP1.hom := by
        haveI : LocallyOfFiniteType (fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))).left := by
          show LocallyOfFiniteType (pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
          haveI : SmoothOfRelativeDimension 1 (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom :=
            projective_space_smooth_relative_dimension 1
          haveI : Smooth (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom :=
            SmoothOfRelativeDimension.smooth 1 _
          exact AlgebraicGeometry.instLocallyOfFiniteTypeFstScheme X.hom _
        rw [← Over.w (fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))]
        infer_instance
      haveI : IsLocallyNoetherian XP1.left :=
        LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    infer_instance
  let NW := oneCycleGroup (masterBlowupCentre X I).blowUp ⧸
    (⨅ L : InvertibleSheaf (masterBlowupCentre X I).blowUp, (oneCyclePairing w L).ker)
  let MW : AddSubmonoid NW :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses w
  let coordR : NW →+ N₁[X] × (Fin 3 → ℤ) :=
    (equivariantCurveLattice (K := ℂ) ℝ X I r hr hcodim model g).1.2.1
  have hinj : Function.Injective coordR :=
    HodgeAtoms.BlowupCoefficientRings.blowupCurveCoordinate_injective (K := ℂ) ℝ X I r hr hcodim model g
  have hcoord_eq : coordR =
      (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).1.2.1 := rfl
  let e : NW ≃+ masterOrdinaryCoordinateSubgroup N₁[X] :=
    AddEquiv.ofBijective (coordR.codRestrict (masterOrdinaryCoordinateSubgroup N₁[X])
      (fun δ => rfl)) (by
      refine ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun ⟨v, hv⟩ => ?_⟩
      obtain ⟨δ, hδ⟩ := hcoord_surj v hv
      exact ⟨δ, Subtype.ext hδ⟩)
  let φ := masterEffectiveToOrdinary X I r hr hcodim g
  have hφval : ∀ β, (φ β).val = β.val := fun β => rfl
  have henergy : ∀ β, masterEffectiveEnergy X I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X I r hr hcodim model g) ω β =
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ampleCurveEnergy w ω (e.symm (φ β)) := fun β => rfl
  let δof : (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.1 → NW :=
    fun β => e.symm (φ β)
  have hcoordδ : ∀ β, coordR (δof β) = β.val := by
    intro β
    have h1 : e (δof β) = φ β := e.apply_symm_apply _
    have h2 : (e (δof β)).val = coordR (δof β) := rfl
    rw [← h2, h1, hφval]
  have hδmem : ∀ β, δof β ∈ MW := by
    intro β
    obtain ⟨δ', hδ'mem, hδ'eq⟩ := AddSubmonoid.mem_map.mp β.2
    have heq : δof β = δ' := hinj (by rw [hcoordδ, ← hδ'eq, hcoord_eq]; rfl)
    rw [heq]
    exact hδ'mem
  have hposfin := HodgeAtoms.BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite w ω
  refine ⟨fun β hβ => ?_, fun B => ?_⟩
  · rw [henergy]
    refine hposfin.1 ⟨δof β, hδmem β⟩ fun h => hβ ?_
    apply Subtype.ext
    have h0 : δof β = 0 := congrArg Subtype.val h
    rw [← hcoordδ β, h0, map_zero]
    rfl
  · refine Set.Finite.of_injOn
      (f := fun β => (⟨δof β, hδmem β⟩ : MW))
      (t := {m : MW | HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ampleCurveEnergy w ω m.1 < B}) ?_ ?_ (hposfin.2 B)
    · intro β hβ
      have hβ' : masterEffectiveEnergy X I r hr hcodim g
          (masterOrdinaryCurveCoord_surjective X I r hr hcodim model g) ω β < B := hβ
      rw [henergy] at hβ'
      exact hβ'
    · intro b hb c hc h
      apply Subtype.ext
      have h0 : δof b = δof c := congrArg Subtype.val h
      rw [← hcoordδ b, ← hcoordδ c, h0]

/-- The effective-to-ordinary inclusion preserves the underlying lattice element. -/
theorem masterEffectiveToOrdinary_val_eq
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ G : Grp (Over S), ModObj G.X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))
    (g : degenerationGeometry X I model)
    (β : (equivariantCurveLattice ℂ X I r hr hcodim model g).2.1.1) :
    (masterEffectiveToOrdinary X I r hr hcodim g β).val = β.val := by rfl

/-- The master effective energy is the ordinary energy of the effective-to-ordinary
inclusion. -/
theorem masterEffectiveEnergy_apply
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ G : Grp (Over S), ModObj G.X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)))
    (g : degenerationGeometry X I model)
    (hcoord : let lat := equivariantCurveLattice (K := ℂ) ℝ X I r hr hcodim model g
      ∀ v : N₁[X] × (Fin 3 → ℤ), v.2 2 = 0 → ∃ δ, lat.1.2.1 δ = v)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp)
    (β : (equivariantCurveLattice ℂ X I r hr hcodim model g).2.1.1) :
    masterEffectiveEnergy X I r hr hcodim g hcoord ω β =
      masterOrdinaryEnergy X I r hr hcodim g hcoord ω
        (masterEffectiveToOrdinary X I r hr hcodim g β) := by rfl

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

/-- The ordinary energy of an ordinary lattice coordinate is the ample energy of any
numerical curve class mapping to it under the coordinate homomorphism. -/
theorem masterOrdinaryEnergy_apply {K : Type} [Field K]
    (X : Over (Spec (CommRingCat.of K))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over (Spec (CommRingCat.of K))), ModObj G.X (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K))))}
    (g : degenerationGeometry X I model)
    (hcoord_surj : let lat := equivariantCurveLattice (K := K) ℝ X I r hr hcodim model g
      ∀ v : N₁[X] × (Fin 3 → ℤ), v.2 2 = 0 → ∃ δ, lat.1.2.1 δ = v)
    [hW : IsProper ((masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom)]
    (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp)
    (y : masterOrdinaryCoordinateSubgroup N₁[X]) :
    ∀ δ, (equivariantCurveLattice (K := K) ℝ X I r hr hcodim model g).1.2.1 δ = y.val →
      masterOrdinaryEnergy X I r hr hcodim g hcoord_surj ω y =
        ampleCurveEnergy ((masterBlowupCentre X I).blowUpπ ≫
          (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)))).hom) ω δ := by
  intro δ hy
  unfold masterOrdinaryEnergy
  dsimp only
  rw [AddMonoidHom.comp_apply]
  congr 1
  change (AddEquiv.ofBijective _ _).symm y = δ
  rw [AddEquiv.symm_apply_eq]
  apply Subtype.ext
  exact hy.symm


/-- The ordinary energy of an effective ordinary coordinate is the effective
energy of the corresponding element of `Q_W`. -/
theorem masterOrdinaryEnergy_eq_masterEffectiveEnergy_of_mem
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp)
    (d : masterOrdinaryCoordinateSubgroup N₁[X])
    (hd : d.val ∈ (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1) :
    masterOrdinaryEnergy X I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g) ω d =
      masterEffectiveEnergy X I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g) ω ⟨d.val, hd⟩ := by
  have hφ : masterEffectiveToOrdinary X I r hr hcodim g ⟨d.val, hd⟩ = d := Subtype.ext rfl
  have h2 : masterEffectiveEnergy X I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g) ω ⟨d.val, hd⟩ =
      masterOrdinaryEnergy X I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g) ω d := by
    show masterOrdinaryEnergy X I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g) ω
        (masterEffectiveToOrdinary X I r hr hcodim g ⟨d.val, hd⟩) = _
    rw [hφ]
  exact h2.symm

/-- The ordinary energy of a nonzero effective ordinary coordinate is positive. -/
theorem masterOrdinaryEnergy_pos_of_mem_qw
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp)
    (d : masterOrdinaryCoordinateSubgroup N₁[X])
    (hd : d.val ∈ (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1) (hd0 : d ≠ 0) :
    0 < masterOrdinaryEnergy X I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g) ω d := by
  rw [masterOrdinaryEnergy_eq_masterEffectiveEnergy_of_mem X I r hr hcodim g ω d hd]
  exact (masterEffectiveEnergy_pos_and_finite X I r hr hcodim _ g ω).1 ⟨d.val, hd⟩
    (fun h => hd0 (Subtype.ext (show d.val = (0 : masterOrdinaryCoordinateSubgroup N₁[X]).val from
      congrArg (fun β : (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1 => β.val) h)))

/-- The negative of a nonzero effective ordinary coordinate is not effective. -/
theorem masterOrdinaryCoordinateSubgroup_neg_val_notMem_qw
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp)
    (d : masterOrdinaryCoordinateSubgroup N₁[X])
    (hd : d.val ∈ (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1) (hd0 : d ≠ 0) :
    (-d).val ∉ (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1 := by
  intro hneg
  have hpos := masterOrdinaryEnergy_pos_of_mem_qw X I r hr hcodim g ω d hd hd0
  have hnn : 0 ≤ masterOrdinaryEnergy X I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g) ω (-d) := by
    rw [masterOrdinaryEnergy_eq_masterEffectiveEnergy_of_mem X I r hr hcodim g ω (-d) hneg]
    by_cases h0 : (⟨(-d).val, hneg⟩ :
        (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1) = 0
    · rw [h0, map_zero]
    · exact le_of_lt ((masterEffectiveEnergy_pos_and_finite X I r hr hcodim _ g ω).1 _ h0)
  rw [map_neg] at hnn
  linarith

/-- Ambient coefficients at the negative of a nonzero effective ordinary
coordinate vanish. -/
theorem intoAmbientLocalizedGiventalSpace_coeff_neg_eq_zero
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X I).blowUp)
    (f : localizedRationalGiventalSpace X I r hr hcodim g ω)
    (d : masterOrdinaryCoordinateSubgroup N₁[X])
    (hd : d.val ∈ (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1) (hd0 : d ≠ 0) :
    (intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω f).coeff (-d) = 0 := by
  rw [intoAmbientLocalizedGiventalSpace_coeff]
  exact dif_neg (masterOrdinaryCoordinateSubgroup_neg_val_notMem_qw X I r hr hcodim g ω d hd hd0)

end HodgeAtoms
