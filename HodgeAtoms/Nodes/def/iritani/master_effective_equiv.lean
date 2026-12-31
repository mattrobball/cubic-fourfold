module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.BlowupCoefficientRings
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "Pline" =>
  Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))

/-- The additive equivalence between the effective numerical curve classes of the
master blowup and the effective monoid of the equivariant curve lattice, induced by
the blowup curve equivalence and the lattice coordinate homomorphism. -/
def masterEffectiveEquiv [hW : IsProper (masterBlowup X.over I).hom] :
    D[X, I] ≃+ (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1 := by
  haveI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  have h2 : (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1 =
      (effectiveNumericalCurveClasses ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Pline).hom)).map
        (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1 :=
    (equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim _ g).2
  refine AddEquiv.ofBijective
    (((equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1.comp
      ((masterBlowupCurveEquiv X.over I).toAddMonoidHom.comp (D[X, I]).subtype)).codRestrict
        (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1 (fun q => ?_)) ⟨?_, ?_⟩
  · rw [h2]
    exact ⟨masterBlowupCurveEquiv X.over I q.val,
      masterBlowupCurveEquiv_mem_effective X.over I q.property, rfl⟩
  · intro a b hab
    have hval : (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
        (masterBlowupCurveEquiv X.over I a.val) =
        (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
          (masterBlowupCurveEquiv X.over I b.val) := congrArg Subtype.val hab
    have hinj : Function.Injective (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1 :=
      blowupCurveCoordinate_injective ℂ X.over I r hr hcodim _ g
    have h1 := (masterBlowupCurveEquiv X.over I).injective (hinj hval)
    exact Subtype.ext h1
  · intro x
    have hx : x.val ∈ (effectiveNumericalCurveClasses ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Pline).hom)).map
        (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1 := by
      rw [← h2]
      exact x.property
    obtain ⟨δ, hδmem, hδeq⟩ := AddSubmonoid.mem_map.mp hx
    refine ⟨⟨(masterBlowupCurveEquiv X.over I).symm δ,
      masterBlowupCurveEquiv_symm_mem_effective X.over I hδmem⟩, ?_⟩
    apply Subtype.ext
    show (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
        (masterBlowupCurveEquiv X.over I ((masterBlowupCurveEquiv X.over I).symm δ)) = x.val
    rw [AddEquiv.apply_symm_apply]
    exact hδeq

/-- The ordinary lattice coordinate of the image of an effective numerical curve class
under the master effective equivalence is its ordinary coordinate on the master blowup. -/
theorem masterEffectiveEquiv_toOrdinary [hW : IsProper (masterBlowup X.over I).hom]
    (q : D[X, I]) :
    masterEffectiveToOrdinary X.over I r hr hcodim g (masterEffectiveEquiv X I r hr hcodim g q) =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q := by
  apply Subtype.ext
  rw [masterEffectiveToOrdinary_val]
  exact (masterEffectiveOrdinaryCoordinate_val X I r hr hcodim g q).symm

/-- The master effective energy of the image of an effective numerical curve class under
the master effective equivalence is its ample energy on the master blowup, for the
transported ample class. -/
theorem masterEffectiveEquiv_energy [hW : IsProper (masterBlowup X.over I).hom]
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (ωBl : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    (hω : ωBl = masterBlowup_left X.over I ▸ ω) (q : D[X, I]) :
    masterEffectiveEnergy X.over I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g) ωBl
        (masterEffectiveEquiv X I r hr hcodim g q) =
      ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω q.val := by
  haveI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  have hLHS : masterOrdinaryEnergy X.over I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g) ωBl
        (masterEffectiveToOrdinary X.over I r hr hcodim g
          (masterEffectiveEquiv X I r hr hcodim g q)) =
      ampleCurveEnergy ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) ωBl
        (masterBlowupCurveEquiv X.over I q.val) := by
    rw [masterEffectiveEquiv_toOrdinary]
    exact masterOrdinaryEnergy_apply X.over I r hr hcodim g
      (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g) ωBl _
        (masterBlowupCurveEquiv X.over I q.val)
      (masterEffectiveOrdinaryCoordinate_val X I r hr hcodim g q).symm
  have hcomp : masterEffectiveEnergy X.over I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g) ωBl
        (masterEffectiveEquiv X I r hr hcodim g q) =
      masterOrdinaryEnergy X.over I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g) ωBl
        (masterEffectiveToOrdinary X.over I r hr hcodim g
          (masterEffectiveEquiv X I r hr hcodim g q)) :=
    masterEffectiveEnergy_eq_masterOrdinaryEnergy X.over I r hr hcodim g
      (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g) ωBl _
  have hBl : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  have hPair : (⟨(masterBlowup X.over I).left, (masterBlowup X.over I).hom, ⟨hW⟩⟩ :
        Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of ℂ)), PLift (IsProper f)) =
      ⟨(masterBlowupCentre X.over I).blowUp,
        (masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom, ⟨hBl⟩⟩ := by
    have haux : ∀ {A B : Scheme} (hL : A = B)
        (fA : A ⟶ Spec (CommRingCat.of ℂ)) (fB : B ⟶ Spec (CommRingCat.of ℂ))
        (hA : IsProper fA) (hB : IsProper fB)
        (hH : fA = eqToHom hL ≫ fB),
        (⟨A, fA, ⟨hA⟩⟩ : Σ (C : Scheme) (f : C ⟶ Spec (CommRingCat.of ℂ)), PLift (IsProper f)) =
          ⟨B, fB, ⟨hB⟩⟩ := by
      rintro A _ rfl fA fB hA hB hH
      rw [eqToHom_refl, Category.id_comp] at hH
      subst hH
      rfl
    exact haux (masterBlowup_left X.over I) _ _ hW hBl
      (by rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc])
  have htrans : ∀ (Y : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of ℂ)), PLift (IsProper f))
      (hY : (⟨(masterBlowup X.over I).left, (masterBlowup X.over I).hom, ⟨hW⟩⟩ :
        Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of ℂ)), PLift (IsProper f)) = Y)
      (ω' : AmpleRealDivisorClass Y.1)
      (δ' : oneCycleGroup Y.1 ⧸
        (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.1,
          (@oneCyclePairing ℂ _ Y.1 Y.2.1 Y.2.2.down L).ker)),
      @ampleCurveEnergy ℂ _ Y.1 Y.2.1 Y.2.2.down ω' δ' =
        ampleCurveEnergy (masterBlowup X.over I).hom
          (Eq.ndrec (motive := fun (Y : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of ℂ)),
            PLift (IsProper f)) => AmpleRealDivisorClass Y.1) ω' hY.symm)
          (Eq.ndrec (motive := fun (Y : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of ℂ)),
            PLift (IsProper f)) => oneCycleGroup Y.1 ⧸
              (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.1,
                (@oneCyclePairing ℂ _ Y.1 Y.2.1 Y.2.2.down L).ker)) δ' hY.symm) := by
    rintro Y rfl ω' δ'
    rfl
  have hcastωgen : ∀ (Y : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of ℂ)), PLift (IsProper f))
      (h : (⟨(masterBlowup X.over I).left, (masterBlowup X.over I).hom, ⟨hW⟩⟩ :
        Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of ℂ)), PLift (IsProper f)) = Y),
      Eq.ndrec (motive := fun (Y : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of ℂ)),
          PLift (IsProper f)) => AmpleRealDivisorClass Y.1)
        ((congrArg Sigma.fst h) ▸ ω) h.symm = ω := by
    rintro Y rfl
    rfl
  have hcastω : Eq.ndrec (motive := fun (Y : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of ℂ)),
        PLift (IsProper f)) => AmpleRealDivisorClass Y.1) ωBl hPair.symm = ω := by
    rw [hω]
    exact hcastωgen _ hPair
  have hcastδ : Eq.ndrec (motive := (fun (Y : Σ (A : Scheme) (f : A ⟶ Spec (CommRingCat.of ℂ)), PLift (IsProper f)) =>
            oneCycleGroup Y.1 ⧸
              (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.1,
                (@oneCyclePairing ℂ _ Y.1 Y.2.1 Y.2.2.down L).ker)))
        (masterBlowupCurveEquiv X.over I q.val) hPair.symm = q.val :=
    masterBlowupCurveEquiv_ndrec_symm X.over I hBl q.val hPair
  show masterEffectiveEnergy X.over I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ g) ωBl
        (masterEffectiveEquiv X I r hr hcodim g q) =
      ampleCurveEnergy (masterBlowup X.over I).hom ω q.val
  rw [hcomp, hLHS,
    htrans _ hPair ωBl (masterBlowupCurveEquiv X.over I q.val), hcastω, hcastδ]

end HodgeAtoms
