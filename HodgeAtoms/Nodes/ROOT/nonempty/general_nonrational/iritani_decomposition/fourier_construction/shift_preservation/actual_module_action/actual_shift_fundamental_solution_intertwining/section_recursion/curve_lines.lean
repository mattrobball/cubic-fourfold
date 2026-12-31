module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.exceptional_fiber_line_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_general_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.RationalPoint.IdealSheaf
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.line_first_chern_of_iso.api
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.complex_chern_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_line_singular_pullback_of_fiberwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicTopology.Cohomology.Point
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.master_infinity_restriction_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.master_infinity_restriction_kernel.chern_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.master_infinity_restriction_kernel.line_degree

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import SymplecticGeometry.AlgebraicTopology.Singular.Nullhomotopic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.master_infinity_restriction_kernel.blowup_points
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
public noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
open AlgebraicTopology.Singular
set_option quotPrecheck false in
local notation "c₁[" Y ", " N "]" =>
  integralLineFirstChernClass (ComplexPoint Y) ℂ (generalAnalyticLineBundle Y N).Fiber
    (Module.finrank_self ℂ)
local notation "pull₂(" f ")" => TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
  (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom f) 2

/-- Evaluate an analytic line class on the complex-oriented projective line. -/
theorem seidelLineChernEvaluation
    [SmoothOfRelativeDimension 1 (Pline).hom] [IsProjective (Pline).hom]
    [ConnectedSpace (Pline).left] :
    letI : (Pline).left.Over Base := ⟨(Pline).hom⟩
    let X := TopCat.of (ComplexPoint Pline)
    let u := Classical.choose (integral_complex_fundamental_class 1 Pline)
    ∀ (Y : Over Base) [Smooth Y.hom] [IsProper Y.hom] (f : Pline ⟶ Y)
        (N : InvertibleSheaf Y.left),
        (X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ 2
          (pull₂(Point.continuousMap f) c₁[Y, N])).hom u =
          -((InvertibleSheaf.pullback f.left).obj N).eulerDegree ℂ := by
  let : (Pline).left.Over Base := ⟨(Pline).hom⟩
  have : Smooth (Pline).hom := SmoothOfRelativeDimension.smooth 1 _
  let : SecondCountableTopology (ComplexPoint Pline) := generalAnalyticLineBundle_finite_type_second_countable Pline
  intro X u Y _ _ f N
  have hu : u = Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class 1 Pline)) :=
    (Classical.choose_spec (integral_complex_fundamental_class 1 Pline)).2 _
      (Classical.choose_spec (ExistsUnique.exists (integral_complex_fundamental_class 1 Pline))) |>.symm
  rw [hu]
  let u' := Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class 1 Pline))
  let ψ : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 →+ ℤ :=
    { toFun := fun y => (X.singularKronecker ℤ 2 y).hom u'
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun a b => by rw [map_add]; rfl }
  have h2 := algebraicLineBundleFirstChernClass_pullback_eq_neg_integralLine Y Pline f N
  have h4 : c₁[Pline, (InvertibleSheaf.pullback f.left).obj N] =
      -(cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass Pline 1
        ((InvertibleSheaf.pullback f.left).obj N)) :=
    (neg_neg _).symm.trans (congrArg Neg.neg h2.symm)
  refine (congrArg ψ ((analyticChern_pullback f N).trans h4)).trans ?_
  exact (map_neg ψ _).trans
    (congrArg Neg.neg (normalizedCurveDegree Pline ((InvertibleSheaf.pullback f.left).obj N)))

theorem seidelTransverseLines (X : Over Base) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (I : X.left.IdealSheafData) [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : (Pline).left.Over Base := ⟨(Pline).hom⟩
    let B := Over.mk ((masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom)
    let q : B ⟶ X ⊗ Pline := Over.homMk (masterBlowupCentre X I).blowUpπ rfl
    ∃ (u v : ComplexPoint X) (l f : Pline ⟶ B),
      l ≫ q ≫ fst X Pline = toUnit _ ≫ u ∧
      f ≫ q ≫ fst X Pline = toUnit _ ≫ v ∧
      l ≫ q ≫ snd X Pline = 𝟙 _ ∧
      f ≫ q ≫ snd X Pline = toUnit _ ≫ scalingActionEndpoint (B := Base) (0 : Fin 2) ∧
      ((InvertibleSheaf.pullback f.left).obj
        g.deformationCartier.toInvertibleSheaf).eulerDegree ℂ = 1 := by
  let : (Pline).left.Over Base := ⟨(Pline).hom⟩
  let C := masterBlowupCentre X I
  let w := C.blowUpπ ≫ (X ⊗ Pline).hom
  have : IsProjective w := (masterBlowup_exists_ample X I).1
  have : IsProper w := IsProjective.isProper
  obtain ⟨z, f, -, -, -, hfst, hsnd, hdeg⟩ :=
    BlowupCoefficientRings.exceptionalFiberLineGeometry (K := ℂ) X I r (by omega) hcodim
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  have hf : f ≫ w = (Pline).hom := by
    have hM : (snd X Pline).left ≫ (Pline).hom = (X ⊗ Pline).hom := Over.w (snd X Pline)
    have h0 : (scalingActionEndpoint (B := Base) (0 : Fin 2)).left ≫ (Pline).hom = 𝟙 Base :=
      Over.w (scalingActionEndpoint (B := Base) (0 : Fin 2))
    calc f ≫ w = (f ≫ C.blowUpπ ≫ (snd X Pline).left) ≫ (Pline).hom := by
          simp only [w, ← hM, Category.assoc]
      _ = (Pline).hom ≫ (scalingActionEndpoint (B := Base) (0 : Fin 2)).left ≫
            (Pline).hom := by rw [hsnd, Category.assoc]; rfl
      _ = (Pline).hom := by rw [h0]; exact Category.comp_id _

  let B := Over.mk w
  let q : B ⟶ X ⊗ Pline := Over.homMk C.blowUpπ rfl
  let t : ComplexPoint Pline := scalingActionEndpoint (B := Base) (0 : Fin 2)
  have vert (a : Pline ⟶ B) (z : Base ⟶ I.subscheme)
      (h : a.left ≫ C.blowUpπ ≫ (fst X Pline).left =
        (Pline).hom ≫ z ≫ I.subschemeι) :
      a ≫ q ≫ fst X Pline = toUnit _ ≫ (t ≫ a ≫ q ≫ fst X Pline) := by
    apply Over.OverMorphism.ext
    have ht : t.left ≫ (Pline).hom = 𝟙 Base := Over.w t
    change a.left ≫ C.blowUpπ ≫ (fst X Pline).left =
      (Pline).hom ≫ t.left ≫ a.left ≫ C.blowUpπ ≫ (fst X Pline).left
    rw [h, ← Category.assoc t.left, ht]
    exact congrArg ((Pline).hom ≫ ·) (Category.id_comp (z ≫ I.subschemeι)).symm
  obtain ⟨x, l, hl, hp⟩ := BlowupCoefficientRings.blowupStrictFiberLift (K := ℂ) ℤ
    X I r hr hcodim ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  have hlw : l ≫ w = (Pline).hom := by
    have hM : (snd X Pline).left ≫ (Pline).hom = (X ⊗ Pline).hom := Over.w (snd X Pline)
    calc l ≫ w = (l ≫ C.blowUpπ ≫ (snd X Pline).left) ≫ (Pline).hom := by
           simp only [w, ← hM, Category.assoc]
         _ = _ := by rw [hp]; exact Category.id_comp _
  refine ⟨_, _, Over.homMk l hlw, Over.homMk f hf,
    vert (Over.homMk l hlw) x hl, vert (Over.homMk f hf) z hfst,
    Over.OverMorphism.ext hp, Over.OverMorphism.ext hsnd, ?_⟩
  change ((InvertibleSheaf.pullback f).obj
    g.deformationCartier.toInvertibleSheaf).eulerDegree ℂ = 1
  let : C.blowUp.Over Base := ⟨w⟩
  have : (Pline).left.IsCurveOver ℂ :=
    BlowupCoefficientRings.blowupStrictFiberProjectiveLineIsCurve (K := ℂ)
  have : IsNoetherian (Pline).left :=
    Scheme.Hom.isNoetherian_of_field (ProjectiveSpace.toBase (Fin 2) Base)
  have : IsProper (C.blowUp ↘ Base) := inferInstanceAs (IsProper w)
  have hPair := BlowupCoefficientRings.properCyclePairing_generalImageCyclePairing (k := ℂ)
    (C := (Pline).left) (Y := C.blowUp) f hf g.deformationCartier.toInvertibleSheaf.dual
  rw [Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap_mk,
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient_mk]
    at hdeg
  have h := hPair.symm.trans hdeg
  have : SmoothOfRelativeDimension 1 (Pline).hom := by
    simpa using projective_space_smooth_relative_dimension 1
  have : SmoothOfRelativeDimension 1 ((Pline).left ↘ Base) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Pline).hom)
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
    ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
    LineBundleClass.eulerDegree_inv_of_isIntegral, LineBundleClass.pullback_mk,
    LineBundleClass.eulerDegree_mk] at h
  omega


set_option quotPrecheck false
local notation "pb(" f ")" => TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
  (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom (Point.continuousMap f)) 2
local notation "H(" X ")" => ((TopCat.of (ComplexPoint X)).singularCohomology
  (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 : Type)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Two curves over points of X evaluate triangularly on classes generating
the kernel of restriction to infinity. -/
theorem seidelTransverseDegrees (X : Over Base) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (I : X.left.IdealSheafData) [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    [SmoothOfRelativeDimension 1 (Pline).hom] [IsProjective (Pline).hom]
    [ConnectedSpace (Pline).left] :
    let p := masterBlowupBlowdown X I ≫ fst X Pline
    let u := Classical.choose (integral_complex_fundamental_class 1 Pline)
    let D := fun (v : H(Pline)) => ((TopCat.of (ComplexPoint Pline)).singularKronecker
      (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ 2 v).hom u
    ∃ (x y : ComplexPoint X) (f e : Pline ⟶ W[X,I]) (a b : H(W[X,I])),
      f ≫ p = toUnit _ ≫ x ∧ e ≫ p = toUnit _ ≫ y ∧
      D (pb(f) a) = 1 ∧ D (pb(e) a) = 0 ∧ D (pb(e) b) = -1 ∧
      ∀ v : H(W[X,I]), pb(g.infinityComponent) v = 0 → ∃ m n : ℤ, v = m • a + n • b := by
  intro p u D
  let : (Pline).left.Over Base := ⟨(Pline).hom⟩
  have : Smooth (Pline).hom := SmoothOfRelativeDimension.smooth 1 _
  have : IsProper (Pline).hom := IsProjective.isProper
  let i := scalingActionEndpoint (B := Base) 1
  have hi : i.left ≫ (Pline).hom = 𝟙 Base := Over.w i
  have hclosed : IsClosedImmersion i.left := Scheme.Hom.isClosedImmersion_of_comp_eq_id _ hi
  have htop : SmoothOfRelativeDimension 1 ((⊤ : (Pline).left.Opens).ι ≫ (Pline).hom) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) ((⊤ : (Pline).left.Opens).ι ≫ (Pline).hom))
  have hInf := Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id _ hi ⊤ (Set.subset_univ _)
  let C := masterBlowupCentre X I
  let Bl := Over.mk (C.blowUpπ ≫ (X ⊗ Pline).hom)
  let q : Bl ⟶ X ⊗ Pline := Over.homMk C.blowUpπ rfl
  let iso := masterBlowupIso X I
  obtain ⟨n, _, _, _, _, _, hB, _⟩ := masterBlowupCentre_geometry X I r hr hcodim
  have : SmoothOfRelativeDimension (n+1) Bl.hom := hB
  have : Smooth Bl.hom := SmoothOfRelativeDimension.smooth (n+1) _
  have : IsProjective Bl.hom := (masterBlowup_exists_ample X I).1
  have : IsProper Bl.hom := IsProjective.isProper
  let L := hInf.toInvertibleSheaf
  let J := g.deformationCartier.toInvertibleSheaf
  let d := masterBlowupBlowdown X I ≫ snd X Pline
  let a := pb(d) c₁[Pline,L]
  let b := pb(iso.hom) c₁[Bl,J]
  obtain ⟨x,y,f,e,hf,he,h1,h2,h3⟩ := seidelTransverseLines X I r hr hcodim g
  have hq : iso.inv ≫ masterBlowupBlowdown X I = q := by
    rw [← masterBlowupIso_hom_comp_blowdown]
    exact iso.inv_hom_id_assoc _
  have hq' (l : Pline ⟶ Bl) (A : Over Base) (v : X ⊗ Pline ⟶ A) :
      (l ≫ iso.inv) ≫ masterBlowupBlowdown X I ≫ v = l ≫ q ≫ v := by
    rw [Category.assoc, ← Category.assoc iso.inv, hq]
  -- functoriality
  have hcomp : ∀ {S T U : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
      (f : C(S, T)) (g : C(T, U)) (w), pull₂(g.comp f) w = pull₂(f) (pull₂(g) w) := by
    intro S T U _ _ _ f g w
    rw [TopCat.ofHom_comp]
    exact TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℤ ℤ) (k := ℤ)
      (M := ModuleCat.of ℤ ℤ) _ _ 2 w
  have hpt : ∀ {A₁ A₂ A₃ : Over Base} (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) (w),
      pb(f ≫ g) w = pb(f) (pb(g) w) := by
    intro A₁ A₂ A₃ f g' w
    have h : Point.continuousMap (f ≫ g') =
        (Point.continuousMap g').comp (Point.continuousMap f) := by
      ext z : 1
      exact (Category.assoc z f g').symm
    rw [h]
    exact hcomp _ _ w

  refine ⟨x,y,f ≫ iso.inv,e ≫ iso.inv,a,b,(hq' _ _ _).trans hf,(hq' _ _ _).trans he,?_,?_,?_,?_⟩
  · dsimp only [a,d]
    rw [← hpt, hq', h1]
    exact (seidelLineChernEvaluation Pline (𝟙 _) L).trans ((congrArg Neg.neg (endpointIdeal_eulerDegree hInf)).trans (neg_neg _))
  · dsimp only [a,d]
    rw [← hpt, hq', h2]
    let t : ComplexPoint Pline := scalingActionEndpoint (B := Base) 0
    have ht : TopCat.ofHom (Point.continuousMap (toUnit Pline ≫ t)) =
        TopCat.const (X := TopCat.of (ComplexPoint Pline)) (Y := TopCat.of (ComplexPoint Pline)) t := by
      apply TopCat.ext
      intro z
      change z ≫ toUnit _ ≫ t = t
      rw [← Category.assoc, show z ≫ toUnit _ = 𝟙 _ from Subsingleton.elim _ _, Category.id_comp]
    rw [ht, TopCat.singularCohomologyMap_const_eq_zero (X := TopCat.of (ComplexPoint Pline)) (Y := TopCat.of (ComplexPoint Pline)) t (show 2 ≠ 0 by decide)]
    change ((TopCat.of (ComplexPoint Pline)).singularKronecker
      (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ 2 0).hom u = 0
    rw [map_zero]; rfl
  · dsimp only [b]
    rw [← hpt, Category.assoc, iso.inv_hom_id, Category.comp_id]
    exact (seidelLineChernEvaluation Bl e J).trans (congrArg Neg.neg h3)
  · intro v hv
    obtain ⟨m,n,hmn⟩ := masterInfinityRestrictionKernel X I r hr hcodim g hInf v hv
    refine ⟨m,n,?_⟩
    dsimp only [a,b,L,J,d,iso]
    rw [generalAnalyticLineBundle_eq, generalAnalyticLineBundle_eq]
    exact hmn

end HodgeAtoms
