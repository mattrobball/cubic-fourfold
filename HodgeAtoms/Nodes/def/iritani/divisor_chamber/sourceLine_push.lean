module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_solution
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open AlgebraicTopology QRR

open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open HodgeAtoms.BlowupCoefficientRings

/-- The master curve equivalence carries a fixed-component inclusion to the
pushforward along the same inclusion on the blowup model. -/
theorem fixedLine_push_coord (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (Y : SmoothProjectiveComplexVariety)
    (i : Y.over ⟶ (masterEquivariantTarget X I).over) [hcl : IsClosedImmersion i.left]
    (d : effectiveNumericalCurveClasses Y.structureMap) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    let w := C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom
    letI : IsProper w := masterBlowup_blowUpπ_comp_hom_isProper X.over I
    let j := (show Y.scheme ⟶ (W[X.over,I]).left from i.left) ≫ eqToHom (masterBlowup_left X.over I)
    letI : IsProper j := by
      letI : IsProper i.left := (IsClosedImmersion.iff_isProper_and_mono i.left).mp hcl |>.1
      exact CategoryTheory.MorphismProperty.comp_mem (@AlgebraicGeometry.IsProper) _ _ (inferInstance : IsProper i.left) (inferInstance : IsProper (eqToHom (masterBlowup_left X.over I)))
    let hj : j ≫ w = Y.structureMap := by
      dsimp only [j,w]
      erw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
        ← masterBlowup_hom]
      exact Over.w i
    masterBlowupCurveEquiv X.over I
      (@numericalInclusionPushforward Y (masterEquivariantTarget X I) i.left hcl (Over.w i) d).val =
      properNumericalCurvePushforward j hj d.val := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  intro w
  letI hBl : IsProper w := masterBlowup_blowUpπ_comp_hom_isProper X.over I
  intro j
  letI : IsProper i.left := (IsClosedImmersion.iff_isProper_and_mono i.left).mp hcl |>.1
  letI : IsProper j := CategoryTheory.MorphismProperty.comp_mem (@AlgebraicGeometry.IsProper) _ _ (inferInstance : IsProper i.left) (inferInstance : IsProper (eqToHom (masterBlowup_left X.over I)))
  intro hj
  haveI hW : IsProper (W[X.over,I]).hom := inferInstance
  have hSeg : ∀ {A B : Scheme.{0}} (hL : A = B) (fA : A ⟶ S) (fB : B ⟶ S)
      (hA : IsProper fA) (hB : IsProper fB) (_ : fA = eqToHom hL ≫ fB),
      (⟨A, fA, ⟨hA⟩⟩ : Σ (C : Scheme.{0}) (f : C ⟶ S), PLift (IsProper f)) =
        ⟨B, fB, ⟨hB⟩⟩ := by
    rintro A _ rfl fA fB hA hB hH
    rw [eqToHom_refl, Category.id_comp] at hH
    subst hH
    rfl
  have hPair : (⟨(W[X.over,I]).left, (W[X.over,I]).hom, ⟨hW⟩⟩ :
        Σ (C : Scheme.{0}) (f : C ⟶ S), PLift (IsProper f)) =
      ⟨C[X.over,I].blowUp,
        C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom, ⟨hBl⟩⟩ :=
    hSeg (masterBlowup_left X.over I) _ _ hW hBl
      (by rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc])
  let q := @numericalInclusionPushforward Y (masterEquivariantTarget X I) i.left hcl (Over.w i) d
  have haux : ∀ (Z : Σ (C : Scheme.{0}) (f : C ⟶ S), PLift (IsProper f))
      (hZ : (⟨(W[X.over,I]).left, (W[X.over,I]).hom, ⟨hW⟩⟩ :
        Σ (C : Scheme.{0}) (f : C ⟶ S), PLift (IsProper f)) = Z)
      (k : Y.scheme ⟶ Z.1) (hk : IsProper k) (hku : k ≫ Z.2.1 = Y.structureMap)
      (_ : k = i.left ≫ eqToHom (congrArg Sigma.fst hZ))
      (c : oneCycleGroup Z.1 ⧸ (⨅ L : InvertibleSheaf Z.1,
        (@oneCyclePairing ℂ _ Z.1 Z.2.1 Z.2.2.down L).ker)),
      Eq.ndrec (motive := fun (Z : Σ (A : Scheme.{0}) (f : A ⟶ S), PLift (IsProper f)) =>
        oneCycleGroup Z.1 ⧸ (⨅ L : InvertibleSheaf Z.1,
          (@oneCyclePairing ℂ _ Z.1 Z.2.1 Z.2.2.down L).ker)) c hZ.symm = q.val →
      c = @properNumericalCurvePushforward ℂ _ Y.scheme Z.1 Y.structureMap Z.2.1
        (inferInstance : IsProper Y.structureMap) Z.2.2.down k hk hku d.val := by
    rintro Z rfl k hk hku hki c hc
    obtain rfl : k = i.left := hki.trans (Category.comp_id _)
    exact hc.trans (numericalInclusionPushforward_coe i.left (Over.w i) d)
  exact haux _ hPair j inferInstance hj rfl _ (masterBlowupCurveEquiv_ndrec_symm X.over I hBl q.val hPair)

/-- The infinity inclusion has zero base and exceptional coordinates. -/
theorem sourceLine_push
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    [hcl : IsClosedImmersion g.infinityComponent.left] :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    ∀ d : effectiveNumericalCurveClasses X.structureMap,
      lat.1.2.1 (masterBlowupCurveEquiv X.over I
        (@numericalInclusionPushforward X (masterEquivariantTarget X I)
          g.infinityComponent.left hcl (Over.w g.infinityComponent) d).val) =
        (d.val, (0 : Fin 3 → ℤ)) := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  intro lat d
  have h := @fixedLine_push_coord X I _ _ X g.infinityComponent hcl d
  rw [h]
  exact (kirwanFixedComponentCoordinates X.over I r hr codimension _ g).1 d.val

end HodgeAtoms
