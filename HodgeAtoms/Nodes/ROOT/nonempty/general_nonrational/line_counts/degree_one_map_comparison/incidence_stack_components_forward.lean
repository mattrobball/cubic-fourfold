module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.MvPolynomial.Invertible
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Category.Cat.Terminal
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Sigma.Interval
public import Mathlib.Data.Sum.Interval
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_degree_one_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_degree_one_descended
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.local_line_construction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.local_line_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.local_line_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.yoneda_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.evaluation_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property.api
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-! Forward joining-line family for the degree-one incidence components. -/

@[blueprint "degree_one_line_incidence_stack_components_forward"]
theorem degreeOneLineIncidenceStackComponentsForward
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let Y := («def.cubic_fourfold» F hF hhom hSmooth).2.1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (cubicHypersurface_isIntegral F hF hhom hSmooth).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left
        isIntegral := inferInstanceAs (AlgebraicGeometry.IsIntegral Y.left)
        structureMap := Y.hom
        smooth := inferInstanceAs (AlgebraicGeometry.Smooth Y.hom)
        projective := inferInstanceAs (IsProjective Y.hom) }
    letI : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
    letI : IsProjective V.over.hom := V.projective
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 V.over.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    let i : Y ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : AlgebraicGeometry.IsClosedImmersion i.left :=
      cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let Ttop := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let HQ : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    let HC : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
    letI : ∀ k, Module ℚ (HC k) := fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let P : HC 2 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (HodgeAtoms.singularCochainULiftIso ℚ Ttop).1).inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) Ttop).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (HodgeAtoms.singularCochainULiftIso ℂ Ttop).1).hom).hom
        (hyperplaneClass Y i : HQ 2)
    let degOne (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        Prop :=
      (Ttop.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 P).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β)) = 1
    let P5 : Scheme.{0} := _root_.ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let diagP5 : P5 ⟶ Prod := pullback.diagonal toBaseP5
    let UopenP5 : Prod.Opens := ⟨(Set.range diagP5)ᶜ,
      isOpen_compl_iff.mpr diagP5.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := UopenP5.toScheme
    let openImmP5 : Inc ⟶ Prod := UopenP5.ι
    let structureInc : Inc ⟶ Spec (CommRingCat.of ℂ) :=
      openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun k =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)
        F).coeff k
    let iP5 : V.over.left ⟶ P5 := i.left ≫ (standardProjectiveComparison 5).hom
    let hcmp : (standardProjectiveComparison 5).hom ≫ toBaseP5 =
        (standardProjectiveO1 5).1.hom := by
        have h1 : (standardProjectiveComparison 5).hom ≫ toBaseP5 =
            Proj.projToSpec (Fin 6) ℂ := IsPullback.isoPullback_hom_fst _
        have hProj : (standardProjectiveO1 5).1.hom = Proj.projToSpec (Fin 6) ℂ := by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]
          rfl
        exact h1.trans hProj.symm
    let hiP5 : iP5 ≫ toBaseP5 = V.over.hom :=
      (Category.assoc i.left (standardProjectiveComparison 5).hom toBaseP5).trans
        ((congrArg (i.left ≫ ·) hcmp).trans (Over.w i))
    let X2 : Over (Spec (CommRingCat.of ℂ)) := schemePower V.over 2
    let i2 : X2.left ⟶ Prod :=
      pullback.lift
        (WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ iP5)
        (WidePullback.π (fun _ : Fin 2 => V.over.hom) 1 ≫ iP5)
        ((Category.assoc (WidePullback.π (fun _ : Fin 2 => V.over.hom) 0) iP5 toBaseP5).trans
          ((congrArg (WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ ·) hiP5).trans
            ((WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 0).trans
              ((WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 1).symm.trans
                ((congrArg (WidePullback.π (fun _ : Fin 2 => V.over.hom) 1 ≫ ·) hiP5.symm).trans
                  (Category.assoc (WidePullback.π (fun _ : Fin 2 => V.over.hom) 1) iP5
                    toBaseP5).symm)))))
    let hi2 : i2 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 = X2.hom :=
      (Category.assoc i2 (pullback.fst toBaseP5 toBaseP5) toBaseP5).symm.trans
        ((congrArg (· ≫ toBaseP5) (pullback.lift_fst _ _ _)).trans
          ((Category.assoc (WidePullback.π (fun _ : Fin 2 => V.over.hom) 0) iP5 toBaseP5).trans
            ((congrArg (WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ ·) hiP5).trans
              (WidePullback.π_arrow (fun _ : Fin 2 => V.over.hom) 0))))
    let UXX : X2.left.Opens := i2 ⁻¹ᵁ UopenP5
    let X2Stack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack X2.left, schemeStackMap X2.hom⟩
    let ProdStack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack Prod, schemeStackMap (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)⟩
    let UXXStack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩
    let openMapXX : StackOver.Hom UXXStack X2Stack :=
      StackOver.Hom.mk' (schemeStackMap UXX.ι) (fun T a =>
        Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom)
    let i2Stack : StackOver.Hom X2Stack ProdStack :=
      StackOver.Hom.mk' (schemeStackMap i2) (fun T a =>
        (Category.assoc (pt (yoneda.obj X2.left) a) i2
            (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)).trans
          (congrArg (pt (yoneda.obj X2.left) a ≫ ·) hi2))
    let M (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        StackOver (Spec (CommRingCat.of ℂ)) :=
      stableMapDMRealization V 2 β
    let ev (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        StackOver.Hom (M β) X2Stack :=
      evaluationProductMorphism V 2 β
    let U (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        StackOver (Spec (CommRingCat.of ℂ)) :=
      StackOver.twoFibreProduct (ev β) openMapXX
    let j (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        StackOver.Hom (U β) (M β) :=
      StackOver.twoFibreProductFst (ev β) openMapXX
    ∀ (I : Inc.IdealSheafData),
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
        (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
        (g : Spec (CommRingCat.of A) ⟶ Inc),
        g ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) x hx →
        g ≫ openImmP5 ≫ pullback.snd toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) y hy →
        ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0)) →
      ∀ (T : Scheme.{0}) (t : T ⟶ I.subscheme),
        ∃ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
          (hβ : degOne β),
          ∃ Φ : StackOver.Hom
              ⟨schemeStack T, schemeStackMap (t ≫ I.subschemeι ≫ structureInc)⟩
              (U β),
            (((Φ : StackOver.toOver
                  ⟨schemeStack T, schemeStackMap (t ≫ I.subschemeι ≫ structureInc)⟩ ⟶
                StackOver.toOver (U β)) ≫
                (j β : StackOver.toOver (U β) ⟶ StackOver.toOver (M β)) ≫
                (ev β : StackOver.toOver (M β) ⟶ StackOver.toOver X2Stack) ≫
                (i2Stack : StackOver.toOver X2Stack ⟶ StackOver.toOver ProdStack)) :
              StackOver.toOver
                  ⟨schemeStack T, schemeStackMap (t ≫ I.subschemeι ≫ structureInc)⟩ ⟶
                StackOver.toOver ProdStack) =
              StackOver.Hom.mk' (𝒳 := ⟨schemeStack T,
                  schemeStackMap (t ≫ I.subschemeι ≫ structureInc)⟩) (𝒴 := ProdStack)
                (schemeStackMap (t ≫ I.subschemeι ≫ openImmP5))
                (fun S a =>
                  let p : S ⟶ T := pt (yoneda.obj T) a
                  (Category.assoc p (t ≫ I.subschemeι ≫ openImmP5)
                      (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)).trans
                    (congrArg (p ≫ ·)
                      ((Category.assoc t (I.subschemeι ≫ openImmP5)
                          (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)).trans
                        (congrArg (t ≫ ·)
                          (Category.assoc I.subschemeι openImmP5
                            (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5))))))
    := by
  let _ : ∀ {J : HodgeAtoms.Inc.IdealSheafData} (Q : IncidencePatchData J), CommRing Q.A :=
    fun Q => Q.commRing
  let _ : ∀ {J : HodgeAtoms.Inc.IdealSheafData} (Q : IncidencePatchData J), Algebra ℂ Q.A :=
    fun Q => Q.algebraC
  intro Y V i Ttop HQ HC P degOne P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5
    structureInc coeff iP5 hcmp hiP5 X2 i2 hi2 UXX X2Stack ProdStack UXXStack
    openMapXX i2Stack M ev U j I hI T t
  obtain ⟨β, hβ⟩ := exists_degOne_class F hF hhom hSmooth
  refine ⟨β, hβ, ?_⟩
  obtain ⟨Λ, Q, hcov⟩ := incidence_normalized_affine_cover I
  let D (a : Λ) : LocalLineFamilyData V.scheme iP5 (Q a).A (Q a).x (Q a).y
      (Q a).i (Q a).j (Q a).d := localLineFamilyData F hF hhom I hI (Q a)
  have hb (a : Λ) : (D a).lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of (Q a).A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Q a).A)) :=
    (congrArg ((D a).lV ≫ ·) hiP5.symm).trans (D a).hlV_base
  have hx (a : Λ) : (degreeStableMapProperty V 2 β).prop
      ⟨op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Q a).A))))⟩
      (p1LineMarkedMap V (D a).lV (hb a) ((Q a).x (Q a).j) ((Q a).y (Q a).i)
        ((Q a).y (Q a).j) (Q a).d (Q a).hd) := by
    have hft := incidence_patch_locallyOfFiniteType I (Q a)
    rw [(Q a).overC] at hft
    refine markedStableMapDegreeObjectProperty_prop_iff.mpr
      ⟨?_, localLineFamilyData_isStable V iP5 hiP5 I (Q a) (D a)⟩
    exact p1LineMarkedMap_descendedDegreeOpen_eq_top F hF hhom hSmooth β hβ
      (D a).a (D a).b (Q a).i (Q a).j (D a).hai (D a).haj (D a).hbi (D a).hbj
      ((Q a).x (Q a).j) ((Q a).y (Q a).i) ((Q a).y (Q a).j) (Q a).d (Q a).hd
      (D a).lV (hb a) (fun B _ _ _ _ => (D a).hlV_pt B)
  let _ : AlgebraicGeometry.IsClosedImmersion i.left :=
    cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  let _ : Mono iP5 := mono_comp i.left (standardProjectiveComparison 5).hom
  obtain ⟨y, h₀, h₁⟩ := incidenceLineDescent V iP5 β I Q hcov D hb hx
  let _ := degreeStableMapProperty_isClosed V 2 β
  let K := (degreeStableMapProperty V 2 β).fullsubcategory
  let u : (M β).X.toSchPseudofunctor.obj ⟨op I.subscheme⟩ :=
    HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk
      (F := K) (I.subschemeι ≫ structureInc) y
  let e : I.subscheme ⟶ X2.left :=
    pt (yoneda.obj X2.left) (((ev β).left.app ⟨op I.subscheme⟩).toFunctor.obj u)
  have coord (k : Fin 2) : e ≫ WidePullback.π (fun _ : Fin 2 => V.over.hom) k =
      (markedMapMark 2 k y.obj).left :=
    (stableMapEvaluation_coordinate V 2 β I.subscheme u k).trans
      ((Category.id_comp _).trans (markedMapMark_left 2 k y.obj).symm)
  have he : e ≫ i2 = I.subschemeι ≫ openImmP5 := by
    apply pullback.hom_ext
    · have h : i2 ≫ pullback.fst toBaseP5 toBaseP5 =
          WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ iP5 :=
        pullback.lift_fst _ _ _
      exact (Category.assoc e i2 _).trans ((congrArg (e ≫ ·) h).trans
        ((Category.assoc e (WidePullback.π (fun _ : Fin 2 => V.over.hom) 0) iP5).symm.trans
          ((congrArg (· ≫ iP5) (coord 0)).trans
            (h₀.trans (Category.assoc I.subschemeι openImmP5 _).symm))))
    · have h : i2 ≫ pullback.snd toBaseP5 toBaseP5 =
          WidePullback.π (fun _ : Fin 2 => V.over.hom) 1 ≫ iP5 :=
        pullback.lift_snd _ _ _
      exact (Category.assoc e i2 _).trans ((congrArg (e ≫ ·) h).trans
        ((Category.assoc e (WidePullback.π (fun _ : Fin 2 => V.over.hom) 1) iP5).symm.trans
          ((congrArg (· ≫ iP5) (coord 1)).trans
            (h₁.trans (Category.assoc I.subschemeι openImmP5 _).symm))))
  have hr : Set.range e ⊆ Set.range UXX.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change (e ≫ i2) z ∈ UopenP5
    rw [he]
    exact (I.subschemeι z).property
  let w := IsOpenImmersion.lift UXX.ι e hr
  have hw : w ≫ UXX.ι = e := IsOpenImmersion.lift_fac UXX.ι e hr
  let v : UXXStack.X.toSchPseudofunctor.obj ⟨op I.subscheme⟩ := ⟨⟨w⟩⟩
  have iso : ((ev β).left.app ⟨op I.subscheme⟩).toFunctor.obj u ≅
      (openMapXX.left.app ⟨op I.subscheme⟩).toFunctor.obj v := by
    apply eqToIso
    exact congrArg (fun l : I.subscheme ⟶ X2.left =>
      (⟨⟨l⟩⟩ : X2Stack.X.toSchPseudofunctor.obj ⟨op I.subscheme⟩)) hw.symm
  let z : (U β).X.toSchPseudofunctor.obj ⟨op I.subscheme⟩ := ⟨u, v, iso⟩
  let f : (U β).toOver ⟶ ProdStack.toOver :=
    (j β : (U β).toOver ⟶ (M β).toOver) ≫
    (ev β : (M β).toOver ⟶ X2Stack.toOver) ≫
    (i2Stack : X2Stack.toOver ⟶ ProdStack.toOver)
  exact exists_stackOver_lift_of_object (X := U β)
    (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5) (t ≫ I.subschemeι ≫ structureInc)
    t (I.subschemeι ≫ openImmP5) f z he
    (fun S a => by
      change (pt (yoneda.obj T) a ≫ t ≫ I.subschemeι ≫ openImmP5) ≫
        pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 = _
      simp only [Category.assoc, structureInc])

end HodgeAtoms
