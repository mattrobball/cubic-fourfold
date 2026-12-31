module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.numerical_degree_tensor_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_infinity_divisor_eq_comap_snd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_operator_one.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import TauCeti.AlgebraicGeometry.Modules.Biprod
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
import TauCeti.AlgebraicGeometry.LineBundle.Class

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The lattice coordinate of the image in the master space of an effective curve class of the center is
the first component of its Novikov exponent. -/
theorem master_coordinate_numericalInclusionPushforward
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    [IsClosedImmersion ((masterCenterNormalData X I r hr codimension).2.1.hom ≫
      g.centerComponent).left]
    (d : effectiveNumericalCurveClasses
      (masterCenterNormalData X I r hr codimension).1.structureMap) :
    letI : IsProjective (masterBlowup X.over I).hom := (masterBlowupStableMapTarget X I).2.2
    let iZ : (masterCenterNormalData X I r hr codimension).1.over ⟶
        (masterEquivariantTarget X I).over :=
      (masterCenterNormalData X I r hr codimension).2.1.hom ≫ g.centerComponent
    haveI : IsClosedImmersion iZ.left :=
      ‹IsClosedImmersion ((masterCenterNormalData X I r hr codimension).2.1.hom ≫
        g.centerComponent).left›
    (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
        (masterBlowupCurveEquiv X.over I
          (numericalInclusionPushforward (Y := masterEquivariantTarget X I) iZ.left
            (Over.w iZ) d).val) =
      ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1 := by
  letI : IsProjective (masterBlowup X.over I).hom := (masterBlowupStableMapTarget X I).2.2
  haveI hW : IsProper (masterBlowup X.over I).hom := inferInstance
  let data := masterCenterNormalData X I r hr codimension
  let Z := data.1
  let iZ : Z.over ⟶ (masterEquivariantTarget X I).over :=
    data.2.1.hom ≫ g.centerComponent
  haveI hClosed : IsClosedImmersion iZ.left := by
    change IsClosedImmersion ((masterCenterNormalData X I r hr codimension).2.1.hom ≫
      g.centerComponent).left
    infer_instance
  haveI hiZProp : IsProper iZ.left :=
    ((_root_.AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono iZ.left).mp hClosed).1
  letI : IsProper iZ.left := hiZProp
  let pr1 : (X.over ⊗ Pline).left ⟶ X.scheme := (fst X.over Pline).left
  let phiHat := C[X.over,I].blowUpπ
  let w : C[X.over,I].blowUp ⟶ S := phiHat ≫ (X.over ⊗ Pline).hom
  let model : Σ G : Grp (Over S), ModObj G.X Pline :=
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩
  have hpr1 : IsProper pr1 := by
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  haveI hpr1I : IsProper pr1 := hpr1
  haveI hXproper : IsProper X.over.hom := inferInstance
  have hXP1 : IsProper (X.over ⊗ Pline).hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  haveI hXP1I : IsProper (X.over ⊗ Pline).hom := hXP1
  have hphiHat : IsProper phiHat := by
    let := LocallyOfFiniteType.isLocallyNoetherian (X.over ⊗ Pline).hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  haveI hphiHatI : IsProper phiHat := hphiHat
  have hBl : IsProper w := masterBlowup_blowUpπ_comp_hom_isProper X.over I
  haveI hBlI : IsProper w := hBl
  let q : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap :=
    numericalInclusionPushforward (Y := masterEquivariantTarget X I) iZ.left (Over.w iZ) d
  let δ := masterBlowupCurveEquiv X.over I q.val
  let incl : Z.scheme ⟶ X.scheme := data.2.1.hom.left ≫ I.subschemeι
  haveI hIncl : IsClosedImmersion incl := by dsimp only [incl]; infer_instance
  haveI hInclProp : IsProper incl :=
    ((_root_.AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono incl).mp hIncl).1
  letI : IsProper incl := hInclProp
  have commutes : incl ≫ X.structureMap = Z.structureMap := by
    rw [Category.assoc]
    exact Over.w data.2.1.hom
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
  have degree_blowup_equiv : ∀ M : InvertibleSheaf C[X.over,I].blowUp,
      degreeOnNumericalQuotient w M δ =
        degreeOnNumericalQuotient (W[X.over,I]).hom
          ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M) q.val := by
    intro M
    have haux : ∀ (Y : Σ (C : Scheme.{0}) (f : C ⟶ S), PLift (IsProper f))
        (hY : (⟨(W[X.over,I]).left, (W[X.over,I]).hom, ⟨hW⟩⟩ :
          Σ (C : Scheme.{0}) (f : C ⟶ S), PLift (IsProper f)) = Y)
        (L : InvertibleSheaf Y.1)
        (c : oneCycleGroup Y.1 ⧸
          (⨅ L : InvertibleSheaf Y.1, (@oneCyclePairing ℂ _ Y.1 Y.2.1 Y.2.2.down L).ker)),
        degreeOnNumericalQuotient (W[X.over,I]).hom
            ((InvertibleSheaf.pullback
              (eqToHom (congrArg Sigma.fst hY.symm).symm)).obj L)
            (Eq.ndrec (motive := fun (Z : Σ (A : Scheme.{0}) (f : A ⟶ S), PLift (IsProper f)) =>
              oneCycleGroup Z.1 ⧸ (⨅ L : InvertibleSheaf Z.1,
                (@oneCyclePairing ℂ _ Z.1 Z.2.1 Z.2.2.down L).ker)) c hY.symm) =
          letI : IsProper Y.2.1 := Y.2.2.down
          degreeOnNumericalQuotient Y.2.1 L c := by
      rintro Y rfl L c
      simp only [eqToHom_refl]
      exact (numericalDegreeTensorAdditive (W[X.over,I]).hom).2.1 _ L
        ⟨(InvertibleSheaf.pullbackId (W[X.over,I]).left).app L⟩ c
    have hsymm := masterBlowupCurveEquiv_ndrec_symm X.over I hBl q.val hPair
    have h1 := haux _ hPair M (masterBlowupCurveEquiv X.over I q.val)
    have h2 := congrArg (fun z => degreeOnNumericalQuotient (W[X.over,I]).hom
        ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M) z) hsymm
    exact h1.symm.trans h2
  let f : (W[X.over,I]).left ⟶ X.scheme :=
    (masterBlowupBlowdown X.over I).left ≫ pr1
  let f' : C[X.over,I].blowUp ⟶ X.scheme := phiHat ≫ pr1
  have hbdProp : IsProper (masterBlowupBlowdown X.over I).left := by
    rw [masterBlowupBlowdown_left]
    infer_instance
  haveI hbdPropI : IsProper (masterBlowupBlowdown X.over I).left := hbdProp
  haveI hfProp : IsProper f := by dsimp only [f]; infer_instance
  haveI hf'Prop : IsProper f' := by dsimp only [f', phiHat]; infer_instance
  have hf : f ≫ X.over.hom = (W[X.over,I]).hom := by
    dsimp only [f]
    rw [Category.assoc, Over.w (fst X.over Pline)]
    exact Over.w (masterBlowupBlowdown X.over I)
  have hf' : f' ≫ X.over.hom = C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom := by
    dsimp only [f', phiHat]
    rw [Category.assoc, Over.w (fst X.over Pline)]
  have hff' : f = eqToHom (masterBlowup_left X.over I) ≫ f' := by
    dsimp only [f, f', phiHat]
    rw [masterBlowupBlowdown_left, Category.assoc]
  have hpush_master :
      properNumericalCurvePushforward (v := (W[X.over,I]).hom) (w := X.over.hom) f hf q.val =
        properNumericalCurvePushforward
          (v := C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom) (w := X.over.hom)
          f' hf' (masterBlowupCurveEquiv X.over I q.val) := by
    have haux : ∀ (Y : Σ (C : Scheme.{0}) (f : C ⟶ S), PLift (IsProper f))
        (hY : (⟨(W[X.over,I]).left, (W[X.over,I]).hom, ⟨hW⟩⟩ :
          Σ (C : Scheme.{0}) (f : C ⟶ S), PLift (IsProper f)) = Y)
        (k : Y.1 ⟶ X.scheme) (hk : IsProper k) (hku : k ≫ X.over.hom = Y.2.1)
        (_ : f = eqToHom (congrArg Sigma.fst hY) ≫ k)
        (c : oneCycleGroup Y.1 ⧸ (⨅ L : InvertibleSheaf Y.1,
          (@oneCyclePairing ℂ _ Y.1 Y.2.1 Y.2.2.down L).ker)),
        properNumericalCurvePushforward (v := (W[X.over,I]).hom) (w := X.over.hom) f hf
            (Eq.ndrec (motive := fun (Y : Σ (A : Scheme.{0}) (f : A ⟶ S), PLift (IsProper f)) =>
              oneCycleGroup Y.1 ⧸ (⨅ L : InvertibleSheaf Y.1,
                (@oneCyclePairing ℂ _ Y.1 Y.2.1 Y.2.2.down L).ker)) c hY.symm) =
          @properNumericalCurvePushforward ℂ _ Y.1 X.scheme Y.2.1 X.over.hom Y.2.2.down
            (inferInstance : IsProper X.over.hom) k hk hku c := by
      rintro Y rfl k hk hku hfk c
      obtain rfl : f = k := hfk.trans (Category.id_comp k)
      rfl
    have h1 := haux _ hPair f' hf'Prop hf' hff' (masterBlowupCurveEquiv X.over I q.val)
    exact (congrArg (properNumericalCurvePushforward (v := (W[X.over,I]).hom) (w := X.over.hom) f hf)
      (masterBlowupCurveEquiv_ndrec_symm X.over I hBl q.val hPair).symm).trans h1
  have hfirst :
      properNumericalCurvePushforward (v := (X.over ⊗ Pline).hom) (w := X.over.hom)
          pr1 (Over.w (fst X.over Pline))
          (properNumericalCurvePushforward (v := w) (w := (X.over ⊗ Pline).hom)
            phiHat rfl δ) =
        properNumericalCurvePushforward incl commutes d.val := by
    have hslice_fst : (CartesianMonoidalCategory.lift (𝟙 X.over)
        (toUnit X.over ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left ≫ pr1 = 𝟙 X.scheme := by
      rw [← Over.comp_left, lift_fst, Over.id_left]
      rfl
    have hcenter_comp : g.centerComponent.left ≫
        (masterBlowupBlowdown X.over I).left ≫ pr1 = I.subschemeι := by
      rw [← Category.assoc, g.center_over, Category.assoc, hslice_fst]
      exact Category.comp_id I.subschemeι
    have hmap : iZ.left ≫ f = incl := by
      dsimp only [iZ, f, incl]
      change Over.Hom.left data.snd.fst.hom ≫
        (Over.Hom.left g.centerComponent ≫
          Over.Hom.left (masterBlowupBlowdown X.over I) ≫ pr1) =
        Over.Hom.left data.snd.fst.hom ≫ I.subschemeι
      rw [hcenter_comp]
    have hcomp1 := properNumericalCurvePushforward_comp_apply (K := ℂ)
      (V := C[X.over,I].blowUp) (W := (X.over ⊗ Pline).left) (U := X.scheme)
      (v := w) (w := (X.over ⊗ Pline).hom) (u := X.over.hom)
      phiHat rfl pr1 (Over.w (fst X.over Pline)) δ
    have hstep1 :
        properNumericalCurvePushforward (v := (X.over ⊗ Pline).hom) (w := X.over.hom)
            pr1 (Over.w (fst X.over Pline))
            (properNumericalCurvePushforward (v := w) (w := (X.over ⊗ Pline).hom)
              phiHat rfl δ) =
          properNumericalCurvePushforward (v := w) (w := X.over.hom) f' hf' δ := by
      simpa only [f'] using hcomp1
    have hstep2 :
        properNumericalCurvePushforward (v := w) (w := X.over.hom) f' hf' δ =
          properNumericalCurvePushforward (v := (W[X.over,I]).hom) (w := X.over.hom) f hf q.val :=
      hpush_master.symm
    have hstep3 :
        properNumericalCurvePushforward (v := (W[X.over,I]).hom) (w := X.over.hom) f hf q.val =
          properNumericalCurvePushforward (v := (W[X.over,I]).hom) (w := X.over.hom) f hf
            (properNumericalCurvePushforward iZ.left (Over.w iZ) d.val) := by
      rw [numericalInclusionPushforward_coe iZ.left (Over.w iZ) d]
    have hstep4 :
        properNumericalCurvePushforward (v := (W[X.over,I]).hom) (w := X.over.hom) f hf
            (properNumericalCurvePushforward iZ.left (Over.w iZ) d.val) =
          properNumericalCurvePushforward incl commutes d.val := by
      have hcompProper : IsProper (iZ.left ≫ f) :=
        _root_.CategoryTheory.MorphismProperty.comp_mem
          (@_root_.AlgebraicGeometry.IsProper) iZ.left f hiZProp hfProp
      have hZproper : IsProper Z.structureMap := by infer_instance
      have hmbase : (iZ.left ≫ f) ≫ X.over.hom = Z.structureMap :=
        (Category.assoc iZ.left f X.over.hom).trans
          ((congrArg (fun h => iZ.left ≫ h) hf).trans (Over.w iZ))
      have hcomp2 :=
        @properNumericalCurvePushforward_comp_apply ℂ _
          Z.scheme (W[X.over,I]).left X.scheme
          Z.structureMap (W[X.over,I]).hom X.over.hom
          hZproper hW hXproper
          iZ.left hiZProp (Over.w iZ)
          f hfProp hf d.val
      have helim : ∀ (m : Z.scheme ⟶ X.scheme) (hmProper : IsProper m) (hm : m = incl)
          (hmb : m ≫ X.over.hom = Z.structureMap),
          @properNumericalCurvePushforward ℂ _ Z.scheme X.scheme
              Z.structureMap X.over.hom hZproper hXproper m hmProper hmb d.val =
            @properNumericalCurvePushforward ℂ _ Z.scheme X.scheme
              Z.structureMap X.over.hom hZproper hXproper incl hInclProp commutes d.val := by
        intro m hmProper hm hmb
        subst hm
        rfl
      exact hcomp2.trans (helim (iZ.left ≫ f) hcompProper hmap hmbase)
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
  let M_exc : InvertibleSheaf C[X.over,I].blowUp := g.deformationCartier.toInvertibleSheaf
  let M_inf : InvertibleSheaf C[X.over,I].blowUp :=
    (degenerationInfinityDivisorEffectiveCartier X.over I model g).toInvertibleSheaf
  let fcenter : I.subscheme ⟶ C[X.over,I].blowUp :=
    g.centerComponent.left ≫ eqToHom (masterBlowup_left X.over I)
  have hcenter_exc : Nonempty ((InvertibleSheaf.pullback fcenter).obj M_exc ≅
      InvertibleSheaf.trivial I.subscheme) := by
    have hfc : fcenter = g.zeroSection ≫ C[X.over,I].exceptionalDivisor.subschemeι := by
      dsimp only [fcenter]
      exact g.center_eq
    let Q : QuasicoherentSheaf I.subscheme := ⟨_, g.sumQC⟩
    let DO : QuasicoherentSheaf I.subscheme := ⟨_, g.unitQC⟩
    haveI hQq : Q.obj.IsQuasicoherent := Q.property
    haveI hDOq : DO.obj.IsQuasicoherent := DO.property
    haveI hBB1 : @CategoryTheory.Limits.HasBinaryBiproducts I.subscheme.Modules
        (@AlgebraicGeometry.Scheme.Modules.instCategory I.subscheme)
        (@CategoryTheory.Preadditive.preadditiveHasZeroMorphisms I.subscheme.Modules
          (@AlgebraicGeometry.Scheme.Modules.instCategory I.subscheme)
          (@CategoryTheory.Abelian.toPreadditive I.subscheme.Modules
            (@AlgebraicGeometry.Scheme.Modules.instCategory I.subscheme)
            (@AlgebraicGeometry.Scheme.Modules.instAbelian I.subscheme))) :=
      @CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts
        I.subscheme.Modules
        (@AlgebraicGeometry.Scheme.Modules.instCategory I.subscheme)
        (@CategoryTheory.Preadditive.preadditiveHasZeroMorphisms I.subscheme.Modules
          (@AlgebraicGeometry.Scheme.Modules.instCategory I.subscheme)
          (@CategoryTheory.Abelian.toPreadditive I.subscheme.Modules
            (@AlgebraicGeometry.Scheme.Modules.instCategory I.subscheme)
            (@AlgebraicGeometry.Scheme.Modules.instAbelian I.subscheme)))
        (@AlgebraicGeometry.Scheme.Modules.hasFiniteBiproducts I.subscheme)
    haveI hPairExact : @CategoryTheory.Limits.HasBinaryBiproduct I.subscheme.Modules
        (@AlgebraicGeometry.Scheme.Modules.instCategory I.subscheme)
        (@CategoryTheory.Preadditive.preadditiveHasZeroMorphisms I.subscheme.Modules
          (@AlgebraicGeometry.Scheme.Modules.instCategory I.subscheme)
          (@CategoryTheory.Abelian.toPreadditive I.subscheme.Modules
            (@AlgebraicGeometry.Scheme.Modules.instCategory I.subscheme)
            (@AlgebraicGeometry.Scheme.Modules.instAbelian I.subscheme)))
        ((Scheme.Hom.conormal I.subschemeι).obj) (𝟙_ I.subscheme.Modules) :=
      hBB1.has_binary_biproduct _ _
    let qF : (Scheme.Modules.pullback (𝟙 I.subscheme)).obj Q.obj ⟶ DO.obj :=
      (Scheme.Modules.pullbackId I.subscheme).hom.app Q.obj ≫ biprod.snd
    haveI hqF : Epi qF := by
      dsimp only [qF]
      haveI h1 : Epi ((Scheme.Modules.pullbackId I.subscheme).hom.app Q.obj) := by
        infer_instance
      haveI h2 : Epi (biprod.snd :
          (Scheme.Hom.conormal I.subschemeι).obj ⊞ 𝟙_ I.subscheme.Modules ⟶
            𝟙_ I.subscheme.Modules) := by
        infer_instance
      exact CategoryTheory.epi_comp' h1 h2
    let projO :
        @AlgebraicGeometry.Scheme.Modules.projectiveBundle I.subscheme DO.obj g.unitQC ⟶
        I.subscheme :=
      @Scheme.Modules.projectiveBundleπ I.subscheme DO.obj g.unitQC
    haveI hprojO : IsIso projO := g.unitProjectiveBundle
    let projO_inv : I.subscheme ⟶
        @AlgebraicGeometry.Scheme.Modules.projectiveBundle I.subscheme DO.obj g.unitQC := inv projO
    have hzsec : g.zeroSection ≫ g.deformationExceptional.hom =
        projO_inv ≫ Scheme.Modules.projectiveBundleMap (𝟙 I.subscheme) Q.obj DO.obj qF := by
      simpa [projO_inv, projO, Q, DO, qF] using g.zeroSection_trivial_summand
    have e_taut :
        (InvertibleSheaf.pullback
          (Scheme.Modules.projectiveBundleMap (𝟙 I.subscheme) Q.obj DO.obj qF)).obj
          (HodgeAtoms.Stack.schemeTautologicalO1 Q) ≅
        HodgeAtoms.Stack.schemeTautologicalO1 DO :=
      HodgeAtoms.Stack.schemeTautologicalO1_id_epi Q DO qF
    have hD_inv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible I.subscheme DO.obj := by
      dsimp only [DO]
      infer_instance
    let DOI : InvertibleSheaf I.subscheme := ⟨DO.obj, hD_inv⟩
    have hpRel_iso : IsIso ((gradedSymmetricAlgebra I.subscheme).obj DO).obj.relativeProjToBase := by
      have heq := HodgeAtoms.Stack.projectiveBundleIsoRelativeProj_toBase DO
      have hcomp_iso : IsIso ((HodgeAtoms.Stack.projectiveBundleIsoRelativeProj DO).hom ≫
          ((gradedSymmetricAlgebra I.subscheme).obj DO).obj.relativeProjToBase) := by
        rw [heq]
        exact (inferInstance : IsIso projO)
      exact IsIso.of_isIso_comp_left (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj DO).hom _
    obtain ⟨eO⟩ := ChernOpOne.pullback_O1_iso_of_invertible I.subscheme DO hD_inv hpRel_iso
    let eO_inv : (InvertibleSheaf.pullback projO).obj DOI ≅
        HodgeAtoms.Stack.schemeTautologicalO1 DO :=
      CategoryTheory.ObjectProperty.isoMk
        (P := TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
          (@AlgebraicGeometry.Scheme.Modules.projectiveBundle I.subscheme DO.obj g.unitQC))
        (X := (InvertibleSheaf.pullback projO).obj DOI)
        (Y := HodgeAtoms.Stack.schemeTautologicalO1 DO) eO
    have eDOI_triv : DOI ≅ InvertibleSheaf.trivial I.subscheme :=
      CategoryTheory.ObjectProperty.isoMk
        (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible I.subscheme)
        (InvertibleSheaf.trivialObjIsoUnit I.subscheme).symm
    have e_triv_taut : (InvertibleSheaf.pullback projO_inv).obj
        (HodgeAtoms.Stack.schemeTautologicalO1 DO) ≅ InvertibleSheaf.trivial I.subscheme :=
      ((InvertibleSheaf.pullback projO_inv).mapIso eO_inv).symm ≪≫
        (InvertibleSheaf.pullbackComp projO_inv projO).app DOI ≪≫
        eqToIso (congrArg (fun h => (InvertibleSheaf.pullback h).obj DOI)
          (IsIso.inv_hom_id projO)) ≪≫
        (InvertibleSheaf.pullbackId I.subscheme).app DOI ≪≫
        eDOI_triv
    have e0 : (InvertibleSheaf.pullback fcenter).obj M_exc ≅
        (InvertibleSheaf.pullback
          (g.zeroSection ≫ C[X.over,I].exceptionalDivisor.subschemeι)).obj M_exc :=
      eqToIso (congrArg (fun h => (InvertibleSheaf.pullback h).obj M_exc) hfc)
    have e1 : (InvertibleSheaf.pullback
          (g.zeroSection ≫ C[X.over,I].exceptionalDivisor.subschemeι)).obj M_exc ≅
        (InvertibleSheaf.pullback g.zeroSection).obj
          ((InvertibleSheaf.pullback C[X.over,I].exceptionalDivisor.subschemeι).obj M_exc) :=
      ((InvertibleSheaf.pullbackComp g.zeroSection
        C[X.over,I].exceptionalDivisor.subschemeι).app M_exc).symm
    have e2 : (InvertibleSheaf.pullback C[X.over,I].exceptionalDivisor.subschemeι).obj M_exc ≅
        (InvertibleSheaf.pullback g.deformationExceptional.hom).obj
          (HodgeAtoms.Stack.schemeTautologicalO1 Q) :=
      g.deformationTautologicalIso.symm
    have e3 : (InvertibleSheaf.pullback g.zeroSection).obj
          ((InvertibleSheaf.pullback C[X.over,I].exceptionalDivisor.subschemeι).obj M_exc) ≅
        (InvertibleSheaf.pullback g.zeroSection).obj
          ((InvertibleSheaf.pullback g.deformationExceptional.hom).obj
            (HodgeAtoms.Stack.schemeTautologicalO1 Q)) :=
      (InvertibleSheaf.pullback g.zeroSection).mapIso e2
    have e4 : (InvertibleSheaf.pullback g.zeroSection).obj
          ((InvertibleSheaf.pullback g.deformationExceptional.hom).obj
            (HodgeAtoms.Stack.schemeTautologicalO1 Q)) ≅
        (InvertibleSheaf.pullback (g.zeroSection ≫ g.deformationExceptional.hom)).obj
          (HodgeAtoms.Stack.schemeTautologicalO1 Q) :=
      (InvertibleSheaf.pullbackComp g.zeroSection g.deformationExceptional.hom).app
        (HodgeAtoms.Stack.schemeTautologicalO1 Q)
    have e5 : (InvertibleSheaf.pullback (g.zeroSection ≫ g.deformationExceptional.hom)).obj
          (HodgeAtoms.Stack.schemeTautologicalO1 Q) ≅
        (InvertibleSheaf.pullback (projO_inv ≫
          Scheme.Modules.projectiveBundleMap (𝟙 I.subscheme) Q.obj DO.obj qF)).obj
          (HodgeAtoms.Stack.schemeTautologicalO1 Q) :=
      eqToIso (congrArg (fun h => (InvertibleSheaf.pullback h).obj
        (HodgeAtoms.Stack.schemeTautologicalO1 Q)) hzsec)
    have e6 : (InvertibleSheaf.pullback (projO_inv ≫
          Scheme.Modules.projectiveBundleMap (𝟙 I.subscheme) Q.obj DO.obj qF)).obj
          (HodgeAtoms.Stack.schemeTautologicalO1 Q) ≅
        (InvertibleSheaf.pullback projO_inv).obj
          ((InvertibleSheaf.pullback
            (Scheme.Modules.projectiveBundleMap (𝟙 I.subscheme) Q.obj DO.obj qF)).obj
            (HodgeAtoms.Stack.schemeTautologicalO1 Q)) :=
      ((InvertibleSheaf.pullbackComp projO_inv
        (Scheme.Modules.projectiveBundleMap (𝟙 I.subscheme) Q.obj DO.obj qF)).app
        (HodgeAtoms.Stack.schemeTautologicalO1 Q)).symm
    have e7 := (InvertibleSheaf.pullback projO_inv).mapIso e_taut
    exact ⟨e0 ≪≫ e1 ≪≫ e3 ≪≫ e4 ≪≫ e5 ≪≫ e6 ≪≫ e7 ≪≫ e_triv_taut⟩
  have hcenter_inf : Nonempty ((InvertibleSheaf.pullback fcenter).obj M_inf ≅
      InvertibleSheaf.trivial I.subscheme) := by
    let hI := degenerationInfinityDivisorEffectiveCartier X.over I model g
    let p : C[X.over,I].blowUp ⟶ (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left :=
      C[X.over,I].blowUpπ ≫ (snd X.over Pline).left
    have hSec1 : (scalingActionEndpoint (B := S) (1 : Fin 2)).left ≫
        ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
      Over.w (scalingActionEndpoint (B := S) (1 : Fin 2))
    haveI hSepProj : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) :=
      (inferInstance : IsProper (ProjectiveSpace.toBase (Fin 2) S)).1
    haveI hSec1Closed : IsClosedImmersion
        (scalingActionEndpoint (B := S) (1 : Fin 2)).left :=
      _root_.AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id _
        hSec1
    haveI hSmoothProj : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S) :=
      HodgeAtoms.projective_space_smooth_relative_dimension 1
    haveI hSmoothTop : SmoothOfRelativeDimension 1
        ((⊤ : (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.Opens).ι ≫
          ProjectiveSpace.toBase (Fin 2) S) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
        ((⊤ : (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.Opens).ι ≫
          ProjectiveSpace.toBase (Fin 2) S))
    have hKer1 : ((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).IsEffectiveCartier :=
      _root_.AlgebraicGeometry.Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id _
        hSec1 ⊤ (Set.subset_univ _)
    have hEq' := HodgeAtoms.blowupInfinityDivisor_eq_comap_snd X.over I model g
    have hI' : (((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).comap
        p).IsEffectiveCartier := by
      dsimp only [p]
      rw [← hEq']
      exact hI
    have hqmk : LineBundleClass.pullback p (LineBundleClass.mk hKer1.toInvertibleSheaf) =
        LineBundleClass.mk M_inf := by
      calc
        LineBundleClass.pullback p (LineBundleClass.mk hKer1.toInvertibleSheaf)
            = LineBundleClass.mk hI'.toInvertibleSheaf :=
              AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf
                hKer1 hI'
        _ = LineBundleClass.mk hI.toInvertibleSheaf :=
              LineBundleClass.mk_toInvertibleSheaf_congr hI' hI hEq'.symm
    have hslice_snd : (CartesianMonoidalCategory.lift (𝟙 X.over)
        (toUnit X.over ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left ≫
        (snd X.over Pline).left = X.over.hom ≫
          (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
      rw [← Over.comp_left, lift_snd]
      change Over.Hom.left (toUnit X.over) ≫
        Over.Hom.left (scalingActionEndpoint (B := S) (0 : Fin 2)) =
        X.over.hom ≫ Over.Hom.left (scalingActionEndpoint (B := S) (0 : Fin 2))
      rw [Over.toUnit_left]
    have hcenter_p : fcenter ≫ p = Z.structureMap ≫
        (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
      dsimp only [fcenter, p]
      rw [Category.assoc, ← Category.assoc (eqToHom (masterBlowup_left X.over I))
        C[X.over,I].blowUpπ (snd X.over Pline).left]
      rw [show eqToHom (masterBlowup_left X.over I) ≫ C[X.over,I].blowUpπ =
        (masterBlowupBlowdown X.over I).left from (masterBlowupBlowdown_left X.over I).symm]
      rw [← Category.assoc g.centerComponent.left (masterBlowupBlowdown X.over I).left
        (snd X.over Pline).left]
      rw [g.center_over, Category.assoc, hslice_snd]
      change I.subschemeι ≫ (X.over.hom ≫
        (scalingActionEndpoint (B := S) (0 : Fin 2)).left) =
        (I.subschemeι ≫ X.over.hom) ≫
          (scalingActionEndpoint (B := S) (0 : Fin 2)).left
      rw [Category.assoc]
    haveI hsub : Subsingleton (LineBundleClass (𝟙_ (Over S)).left) :=
      inferInstanceAs (Subsingleton (LineBundleClass (Spec (CommRingCat.of ℂ))))
    have hone : LineBundleClass.pullback
        (scalingActionEndpoint (B := S) (0 : Fin 2)).left
        (LineBundleClass.mk hKer1.toInvertibleSheaf) = 1 :=
      Subsingleton.elim _ _
    have hclass : LineBundleClass.mk ((InvertibleSheaf.pullback fcenter).obj M_inf) = 1 := by
      have h0 : LineBundleClass.mk ((InvertibleSheaf.pullback fcenter).obj M_inf) =
          LineBundleClass.pullback fcenter (LineBundleClass.mk M_inf) :=
        (LineBundleClass.pullback_mk fcenter M_inf).symm
      have h1 : LineBundleClass.pullback fcenter (LineBundleClass.mk M_inf) =
          LineBundleClass.pullback fcenter
            (LineBundleClass.pullback p (LineBundleClass.mk hKer1.toInvertibleSheaf)) :=
        congrArg (LineBundleClass.pullback fcenter) hqmk.symm
      have h2 : LineBundleClass.pullback fcenter
            (LineBundleClass.pullback p (LineBundleClass.mk hKer1.toInvertibleSheaf)) =
          LineBundleClass.pullback (fcenter ≫ p)
            (LineBundleClass.mk hKer1.toInvertibleSheaf) :=
        LineBundleClass.pullback_comp fcenter p
          (LineBundleClass.mk hKer1.toInvertibleSheaf)
      have h3 : LineBundleClass.pullback (fcenter ≫ p)
            (LineBundleClass.mk hKer1.toInvertibleSheaf) =
          LineBundleClass.pullback (Z.structureMap ≫
            (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
            (LineBundleClass.mk hKer1.toInvertibleSheaf) :=
        congrArg (fun q => LineBundleClass.pullback q
          (LineBundleClass.mk hKer1.toInvertibleSheaf)) hcenter_p
      have h4 : LineBundleClass.pullback (Z.structureMap ≫
            (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
            (LineBundleClass.mk hKer1.toInvertibleSheaf) =
          LineBundleClass.pullback Z.structureMap
            (LineBundleClass.pullback (scalingActionEndpoint (B := S) (0 : Fin 2)).left
              (LineBundleClass.mk hKer1.toInvertibleSheaf)) :=
        (LineBundleClass.pullback_comp Z.structureMap
          (scalingActionEndpoint (B := S) (0 : Fin 2)).left
          (LineBundleClass.mk hKer1.toInvertibleSheaf)).symm
      have h5 : LineBundleClass.pullback Z.structureMap
            (LineBundleClass.pullback (scalingActionEndpoint (B := S) (0 : Fin 2)).left
              (LineBundleClass.mk hKer1.toInvertibleSheaf)) = 1 :=
        (congrArg (fun a => LineBundleClass.pullback Z.structureMap a) hone).trans
          (LineBundleClass.pullback_one Z.structureMap)
      exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans h5))))
    obtain ⟨eIso⟩ := (LineBundleClass.mk_eq_one_iff (L :=
      (InvertibleSheaf.pullback fcenter).obj M_inf)).mp hclass
    exact ⟨CategoryTheory.ObjectProperty.isoMk
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible I.subscheme)
      (eIso ≪≫ (InvertibleSheaf.trivialObjIsoUnit I.subscheme).symm)⟩
  have pullback_iZ_trivial : ∀ (M : InvertibleSheaf C[X.over,I].blowUp),
      Nonempty ((InvertibleSheaf.pullback fcenter).obj M ≅ InvertibleSheaf.trivial I.subscheme) →
      Nonempty ((InvertibleSheaf.pullback iZ.left).obj
        ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M) ≅
        InvertibleSheaf.trivial data.1.scheme) := by
    intro M hM
    obtain ⟨eM⟩ := hM
    let eZleft : data.1.scheme ⟶ I.subscheme := data.2.1.hom.left
    have hmap : iZ.left ≫ eqToHom (masterBlowup_left X.over I) = eZleft ≫ fcenter := by
      dsimp only [iZ, fcenter, eZleft]
      change Over.Hom.left data.snd.fst.hom ≫ Over.Hom.left g.centerComponent ≫
          eqToHom (masterBlowup_left X.over I) =
        Over.Hom.left data.snd.fst.hom ≫ Over.Hom.left g.centerComponent ≫
          eqToHom (masterBlowup_left X.over I)
      rfl
    refine ⟨?_⟩
    have e1 : (InvertibleSheaf.pullback iZ.left).obj
          ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M) ≅
        (InvertibleSheaf.pullback (iZ.left ≫ eqToHom (masterBlowup_left X.over I))).obj M :=
      (InvertibleSheaf.pullbackComp iZ.left (eqToHom (masterBlowup_left X.over I))).app M
    have e2 : (InvertibleSheaf.pullback (iZ.left ≫ eqToHom (masterBlowup_left X.over I))).obj M ≅
        (InvertibleSheaf.pullback (eZleft ≫ fcenter)).obj M :=
      eqToIso (congrArg (fun h => (InvertibleSheaf.pullback h).obj M) hmap)
    have e3 : (InvertibleSheaf.pullback (eZleft ≫ fcenter)).obj M ≅
        (InvertibleSheaf.pullback eZleft).obj ((InvertibleSheaf.pullback fcenter).obj M) :=
      ((InvertibleSheaf.pullbackComp eZleft fcenter).app M).symm
    have e4 := (InvertibleSheaf.pullback eZleft).mapIso eM
    have e5 := InvertibleSheaf.pullbackTrivialIso eZleft
    exact e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5
  have degree_zero_of_trivial : ∀ (M : InvertibleSheaf C[X.over,I].blowUp),
      Nonempty ((InvertibleSheaf.pullback iZ.left).obj
        ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M) ≅
        InvertibleSheaf.trivial data.1.scheme) →
      degreeOnNumericalQuotient data.1.structureMap
        ((InvertibleSheaf.pullback iZ.left).obj
          ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M.dual)) d.val = 0 := by
    intro M hM
    obtain ⟨eM⟩ := hM
    have eDual1 : (InvertibleSheaf.pullback iZ.left).obj
          ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M.dual) ≅
        InvertibleSheaf.dual ((InvertibleSheaf.pullback iZ.left).obj
          ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M)) :=
      (InvertibleSheaf.pullback iZ.left).mapIso
          (InvertibleSheaf.pullbackDualIso (eqToHom (masterBlowup_left X.over I)) M) ≪≫
        InvertibleSheaf.pullbackDualIso iZ.left
          ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M)
    have hdegDual : degreeOnNumericalQuotient data.1.structureMap
        (InvertibleSheaf.dual ((InvertibleSheaf.pullback iZ.left).obj
          ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M))) d.val =
        - degreeOnNumericalQuotient data.1.structureMap
          ((InvertibleSheaf.pullback iZ.left).obj
            ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M)) d.val :=
      (numericalDegreeTensorAdditive data.1.structureMap).2.2.1 _ d.val
    have hdegM : degreeOnNumericalQuotient data.1.structureMap
        ((InvertibleSheaf.pullback iZ.left).obj
          ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M)) d.val = 0 := by
      calc
        degreeOnNumericalQuotient data.1.structureMap
            ((InvertibleSheaf.pullback iZ.left).obj
              ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M)) d.val
            = degreeOnNumericalQuotient data.1.structureMap
                (InvertibleSheaf.trivial data.1.scheme) d.val :=
              (numericalDegreeTensorAdditive data.1.structureMap).2.1 _ _
                ⟨eM⟩ d.val
        _ = 0 := (numericalDegreeTensorAdditive data.1.structureMap).2.2.2.2 d.val
    calc
      degreeOnNumericalQuotient data.1.structureMap
          ((InvertibleSheaf.pullback iZ.left).obj
            ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M.dual)) d.val
          = degreeOnNumericalQuotient data.1.structureMap
              (InvertibleSheaf.dual ((InvertibleSheaf.pullback iZ.left).obj
                ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M))) d.val :=
            (numericalDegreeTensorAdditive data.1.structureMap).2.1 _ _ ⟨eDual1⟩ d.val
      _ = - degreeOnNumericalQuotient data.1.structureMap
              ((InvertibleSheaf.pullback iZ.left).obj
                ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M)) d.val := hdegDual
      _ = 0 := by rw [hdegM]; simp
  have proj_formula : ∀ (M : InvertibleSheaf C[X.over,I].blowUp),
      degreeOnNumericalQuotient data.1.structureMap
        ((InvertibleSheaf.pullback iZ.left).obj
          ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M)) d.val =
      degreeOnNumericalQuotient (W[X.over,I]).hom
        ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M) q.val := by
    intro M
    rw [show q.val = properNumericalCurvePushforward iZ.left (Over.w iZ) d.val from
      numericalInclusionPushforward_coe iZ.left (Over.w iZ) d]
    exact quotientProjectionFormula (K := ℂ) iZ.left (Over.w iZ)
      ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M) d.val
  have htriv_exc := pullback_iZ_trivial M_exc hcenter_exc
  have htriv_inf := pullback_iZ_trivial M_inf hcenter_inf
  have hexc : degreeOnNumericalQuotient w M_exc.dual δ = 0 := by
    calc
      degreeOnNumericalQuotient w M_exc.dual δ
          = degreeOnNumericalQuotient (W[X.over,I]).hom
              ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M_exc.dual) q.val :=
            degree_blowup_equiv M_exc.dual
      _ = degreeOnNumericalQuotient data.1.structureMap
            ((InvertibleSheaf.pullback iZ.left).obj
              ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M_exc.dual)) d.val :=
            (proj_formula M_exc.dual).symm
      _ = 0 := degree_zero_of_trivial M_exc htriv_exc
  have hinf : degreeOnNumericalQuotient w M_inf.dual δ = 0 := by
    calc
      degreeOnNumericalQuotient w M_inf.dual δ
          = degreeOnNumericalQuotient (W[X.over,I]).hom
              ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M_inf.dual) q.val :=
            degree_blowup_equiv M_inf.dual
      _ = degreeOnNumericalQuotient data.1.structureMap
            ((InvertibleSheaf.pullback iZ.left).obj
              ((InvertibleSheaf.pullback (eqToHom (masterBlowup_left X.over I))).obj M_inf.dual)) d.val :=
            (proj_formula M_inf.dual).symm
      _ = 0 := degree_zero_of_trivial M_inf htriv_inf
  have hsecond : (![degreeOnNumericalQuotient w M_inf.dual δ,
      -degreeOnNumericalQuotient w M_exc.dual δ, 0] : Fin 3 → ℤ) = 0 := by
    funext i
    fin_cases i <;> simp [hinf, hexc]
  have happly := blowupCurveCoordinateHomomorphism_apply (K := ℂ) (R := ℂ)
    X.over I r hr codimension model g δ
  have hpair :
      (blowupCurveCoordinateHomomorphism ℂ X.over I r hr codimension model g).1 δ =
        ((numericalInclusionPushforward incl commutes d).val, (0 : Fin 3 → ℤ)) := by
    rw [happly]
    apply Prod.ext
    · exact hfirst
    · exact hsecond
  have hcoord : (equivariantCurveLattice ℂ X.over I r hr codimension model g).1.2.1 =
      (blowupCurveCoordinateHomomorphism ℂ X.over I r hr codimension model g).1 :=
    (equivariantCurveLattice_coordinates (K := ℂ) (R := ℂ) (model := model)
      X.over I r hr codimension g).1
  have hrhs := masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d
  calc
    (equivariantCurveLattice ℂ X.over I r hr codimension model g).1.2.1 δ
        = (blowupCurveCoordinateHomomorphism ℂ X.over I r hr codimension model g).1 δ := by
          rw [hcoord]
    _ = ((numericalInclusionPushforward incl commutes d).val, (0 : Fin 3 → ℤ)) := hpair
    _ = ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1 := hrhs.symm
end HodgeAtoms
