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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.power_two_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.good_line_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.family_incidence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.family_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.end_of_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.stack_curve_iso
import Mathlib.Tactic.FinCases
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

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-! Equivalence for the forward joining-line family of the incidence components. -/

@[blueprint "degree_one_line_incidence_stack_components_equivalence"]
theorem degreeOneLineIncidenceStackComponentsEquivalence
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
    let evalMap (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
        (T : Scheme.{0}) (y : (U β).X.toSchPseudofunctor.obj ⟨op T⟩) : T ⟶ Prod :=
      ((i2Stack.left.app ⟨op T⟩).toFunctor.obj
        (((ev β).left.app ⟨op T⟩).toFunctor.obj y.fst)).down.as
    ∀ (I : Inc.IdealSheafData),
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
        (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
        (g : Spec (CommRingCat.of A) ⟶ Inc),
        g ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) x hx →
        g ≫ openImmP5 ≫ pullback.snd toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) y hy →
        ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0)) →
      ∀ (T : Scheme.{0})
        (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
        (hβ : degOne β) (y : (U β).X.toSchPseudofunctor.obj ⟨op T⟩),
        (∃ t : T ⟶ I.subscheme,
          t ≫ I.subschemeι ≫ openImmP5 = evalMap β T y) ∧
        (∀ (y' : (U β).X.toSchPseudofunctor.obj ⟨op T⟩),
          evalMap β T y' = evalMap β T y →
          ∃ e : y ≅ y', ∀ e' : y ≅ y', e' = e) := by
  intro Y V i Ttop HQ HC P degOne P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5
    structureInc coeff iP5 hcmp hiP5 X2 i2 hi2 UXX X2Stack ProdStack UXXStack
    openMapXX i2Stack M ev U j evalMap I hI T β hβ y
  have h₀ : i2 ≫ pullback.fst toBaseP5 toBaseP5 =
      WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ iP5 := pullback.lift_fst _ _ _
  have h₁ : i2 ≫ pullback.snd toBaseP5 toBaseP5 =
      WidePullback.π (fun _ : Fin 2 => V.over.hom) 1 ≫ iP5 := pullback.lift_snd _ _ _
  letI : IsClosedImmersion i.left :=
    cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have postMono {A B C : Scheme.{0}} (m : A ⟶ B) [Mono m] (e : B ≅ C) :
      Mono (m ≫ e.hom) := by
    constructor
    intro Z r t h
    apply (cancel_mono m).mp
    apply (cancel_mono e.hom).mp
    exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
  letI : Mono iP5 := postMono i.left (standardProjectiveComparison 5)
  letI : Mono i2 := schemePowerTwo_mono V.over toBaseP5 iP5 i2 h₀ h₁
  let a (u : (U β).X.toSchPseudofunctor.obj ⟨op T⟩) := pt (yoneda.obj UXX.toScheme) u.snd
  have eval (u : (U β).X.toSchPseudofunctor.obj ⟨op T⟩) :
      evalMap β T u = a u ≫ UXX.ι ≫ i2 := by
    have he : pt (yoneda.obj X2.left)
        (((ev β).left.app ⟨op T⟩).toFunctor.obj u.fst) = a u ≫ UXX.ι :=
      HodgeAtoms.Stack.hom_eq (yoneda.obj X2.left) u.iso.hom
    exact (congrArg (· ≫ i2) he).trans (Category.assoc _ _ _)
  have data := stableMap_goodLineData V i hiP5 i2 h₀ h₁ β hβ T
  obtain ⟨hp, hfl, hl, hf, hσ, ⟨w, hw, hs, hw₀, hw₁⟩, hfib⟩ := data y
  let f := y.fst.1.fiber.obj.of.obj
  let s := eqToHom y.fst.2.symm ≫ y.fst.1.base.hom
  let G : GoodLineFamily T s :=
    ⟨_, _, hp, hfl, hl, _, hf, hfib, _, _, hσ 0, hσ 1, w, hw₀, hw₁⟩
  have hwEval : w ≫ openImmP5 = evalMap β T y := hw.trans (eval y).symm
  constructor
  · obtain ⟨t, ht⟩ := G.incidence F hF hhom hs
      (f.map ≫ pullback.fst V.structureMap y.fst.1.base.hom)
      (Category.assoc _ _ _) I hI
    exact ⟨t, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ openImmP5) ht).trans hwEval)⟩
  intro y' he
  obtain ⟨hp', hfl', hl', hf', hσ', ⟨w', hw', hs', hw₀', hw₁'⟩, hfib'⟩ := data y'
  have ww : w = w' := (cancel_mono openImmP5).mp
    (hwEval.trans (he.symm.trans ((eval y').trans hw'.symm)))
  have ss : s = eqToHom y'.fst.2.symm ≫ y'.fst.1.base.hom :=
    hs.symm.trans ((congrArg (· ≫ structureInc) ww).trans hs')
  let G' : GoodLineFamily T s :=
    ⟨_, _, hp', hfl', hl', _, hf'.trans (congrArg ((y'.fst.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom y'.fst.2) ≫ ·) ss.symm), hfib',
      _, _, hσ' 0, hσ' 1, w', hw₀', hw₁'⟩
  obtain ⟨φ, hπ, hmap, hmark₀, hmark₁⟩ := G.iso_of_same_eval G' ww
  have ha : a y = a y' := by
    apply (cancel_mono UXX.ι).mp
    apply (cancel_mono i2).mp
    exact (Category.assoc _ _ _).trans ((eval y).symm.trans
      (he.symm.trans ((eval y').trans (Category.assoc _ _ _).symm)))
  obtain ⟨e⟩ := stackObj_iso_of_curveIso V i β y y' ha ss φ hπ
    (by
      apply (cancel_mono iP5).mp
      have push {A B C : Scheme.{0}} (r : A ⟶ B) (s : B ⟶ C) (t : C ⟶ V.over.left) :
          (r ≫ s ≫ t) ≫ iP5 = r ≫ s ≫ t ≫ iP5 := by
        simp only [Category.assoc]
      exact (push φ.hom y'.fst.1.fiber.obj.of.obj.map
        (pullback.fst V.structureMap y'.fst.1.base.hom)).trans
        (hmap.trans (Category.assoc f.map (pullback.fst V.structureMap y.fst.1.base.hom) iP5).symm))
    (by
      intro k
      fin_cases k
      · exact (Category.assoc _ _ _).symm.trans hmark₀
      · exact (Category.assoc _ _ _).symm.trans hmark₁)
  have hm : Mono f.map := by
    constructor
    intro Z r t h
    apply G.cancel r t
    · have comm (z : Z ⟶ f.curve.total) :
          (z ≫ f.map) ≫ pullback.snd V.structureMap y.fst.1.base.hom = z ≫ f.curve.toBase :=
        (Category.assoc _ _ _).trans (congrArg (z ≫ ·) f.w)
      have hbase := (comm r).symm.trans
        ((congrArg (· ≫ pullback.snd V.structureMap y.fst.1.base.hom) h).trans (comm t))
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ eqToHom y.fst.2) hbase).trans (Category.assoc _ _ _))
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.fst V.structureMap y.fst.1.base.hom ≫ iP5) h).trans
          (Category.assoc _ _ _))
  have hEnd := (stableMapOpenEnd_of_mono V UXX β T y hm).1
  refine ⟨e, fun e' => Iso.ext ((cancel_mono e.inv).mp ?_)⟩
  exact hEnd.allEq _ _

end HodgeAtoms
