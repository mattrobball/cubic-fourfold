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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.degree_one_class_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import Mathlib.CategoryTheory.Groupoid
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
import TauCeti.AlgebraicGeometry.Stack.OfSheaf
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.schemeStackObj

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-! Degree-one stable-map components represented by the two-pointed line incidence subscheme. -/

@[blueprint "degree_one_line_incidence_stack_components"]
theorem degreeOneLineIncidenceStackComponents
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
      (∃ (Iβ : ∀ β, degOne β → I.subscheme.Opens)
        (Φ : ∀ β (hβ : degOne β),
          StackOver.Hom
            ⟨schemeStack (Iβ β hβ).toScheme,
              schemeStackMap ((Iβ β hβ).ι ≫ I.subschemeι ≫ structureInc)⟩
            (U β)),
        ((∀ β (hβ : degOne β),
            let IβStack : StackOver (Spec (CommRingCat.of ℂ)) :=
              ⟨schemeStack (Iβ β hβ).toScheme,
                schemeStackMap ((Iβ β hβ).ι ≫ I.subschemeι ≫ structureInc)⟩
            IsClosed ((Iβ β hβ : I.subscheme.Opens) : Set I.subscheme) ∧
            (∀ T : Scheme.{0}, ((Φ β hβ).left.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
            (((Φ β hβ : StackOver.toOver IβStack ⟶ StackOver.toOver (U β)) ≫
                (j β : StackOver.toOver (U β) ⟶ StackOver.toOver (M β)) ≫
                (ev β : StackOver.toOver (M β) ⟶ StackOver.toOver X2Stack) ≫
                (i2Stack : StackOver.toOver X2Stack ⟶ StackOver.toOver ProdStack)) :
              StackOver.toOver IβStack ⟶ StackOver.toOver ProdStack) =
              StackOver.Hom.mk' (𝒳 := IβStack) (𝒴 := ProdStack)
                (schemeStackMap ((Iβ β hβ).ι ≫ I.subschemeι ≫ openImmP5))
                (fun T a =>
                  let p : T ⟶ (Iβ β hβ).toScheme := pt (yoneda.obj (Iβ β hβ).toScheme) a
                  (Category.assoc p ((Iβ β hβ).ι ≫ I.subschemeι ≫ openImmP5)
                      (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)).trans
                    (congrArg (p ≫ ·)
                      ((Category.assoc (Iβ β hβ).ι (I.subschemeι ≫ openImmP5)
                          (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)).trans
                        (congrArg ((Iβ β hβ).ι ≫ ·)
                          (Category.assoc I.subschemeι openImmP5
                            (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5))))))) ∧
          (∀ β₁ (h₁ : degOne β₁) β₂ (h₂ : degOne β₂), β₁ ≠ β₂ →
            Disjoint ((Iβ β₁ h₁ : I.subscheme.Opens) : Set I.subscheme)
              ((Iβ β₂ h₂ : I.subscheme.Opens) : Set I.subscheme)) ∧
    (⋃ β : {β // degOne β},
      ((Iβ β.1 β.2 : I.subscheme.Opens) : Set I.subscheme)) = Set.univ)) := by
  intro Y V i Ttop HQ HC P degOne P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5
    structureInc coeff iP5 hcmp hiP5 X2 i2 hi2 UXX X2Stack ProdStack UXXStack
    openMapXX i2Stack M ev U j I hI
  classical
  obtain ⟨β0, hβ0, Φ0, hcompat0⟩ :=
    degreeOneLineIncidenceStackComponentsForward F hF hhom hSmooth I hI
      (⊤ : I.subscheme.Opens).toScheme (⊤ : I.subscheme.Opens).ι
  have homuniq : ∀ {Y : Scheme.{0}} (hY : Limits.IsInitial Y) {Z : Scheme.{0}}
      (f g : Y ⟶ Z), f = g := by
    intro Y hY Z f g
    let e : (⊥_ Scheme.{0}) ≅ Y := Limits.initialIsInitial.uniqueUpToIso hY
    calc f = e.inv ≫ (e.hom ≫ f) := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = e.inv ≫ (e.hom ≫ g) := by rw [Subsingleton.elim (e.hom ≫ f) (e.hom ≫ g)]
      _ = g := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hinj : ∀ {W : Scheme.{0}} {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
      (a b : (schemeStack W).toSchPseudofunctor.obj V),
      schemeStackObj a = schemeStackObj b → a = b := by
    intro W V a b h
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    congr 1
    exact congrArg Discrete.mk h
  have emptyΦ : ∀ β (hβ : degOne β),
      StackOver.Hom
        ⟨schemeStack (⊥ : I.subscheme.Opens).toScheme,
          schemeStackMap ((⊥ : I.subscheme.Opens).ι ≫ I.subschemeι ≫ structureInc)⟩
        (U β) := by
    intro β hβ
    haveI : IsEmpty ↥(⊥ : I.subscheme.Opens).toScheme :=
      inferInstanceAs (IsEmpty ↥(⊥ : I.subscheme.Opens))
    have hInit : Limits.IsInitial (⊥ : I.subscheme.Opens).toScheme :=
      Classical.choice (AlgebraicGeometry.isInitial_iff_isEmpty.mpr inferInstance)
    haveI := hInit
    have hym : Nonempty ((M β).X.toSchPseudofunctor.obj
        (.mk (op (⊥ : I.subscheme.Opens).toScheme))) := by
      have hcov : Sieve.ofArrows (fun _ : Empty => (⊥ : I.subscheme.Opens).toScheme)
          (fun i : Empty => i.elim) ∈
          Scheme.fppfTopology (⊥ : I.subscheme.Opens).toScheme := by
        show Sieve.generate (Presieve.ofArrows _ _) ∈ _
        rw [Presieve.ofArrows_of_isEmpty, Sieve.generate_bot]
        exact Scheme.bot_mem_grothendieckTopology _
      have heq := Pseudofunctor.isEquivalence_toDescentData
        (F := (M β).X.toSchPseudofunctor) (S := (⊥ : I.subscheme.Opens).toScheme)
        (X := fun _ : Empty => (⊥ : I.subscheme.Opens).toScheme)
        (f := fun i : Empty => i.elim) hcov
      haveI := heq
      let D0 : @CategoryTheory.Pseudofunctor.DescentData _ _ (M β).X.toSchPseudofunctor Empty
          (⊥ : I.subscheme.Opens).toScheme
          (fun _ : Empty => (⊥ : I.subscheme.Opens).toScheme) (fun i : Empty => i.elim) := {
        obj := fun i => i.elim
        hom := by intros Y' q i₁ i₂ f₁ f₂ _ _; exact i₁.elim
        pullHom_hom := by
          intros Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂; exact i₁.elim
        hom_self := by intros Y q i g _; exact i.elim
        hom_comp := by intros Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃; exact i₁.elim }
      exact ⟨Functor.objPreimage (Pseudofunctor.toDescentData (M β).X.toSchPseudofunctor (fun i : Empty => i.elim)) D0⟩
    let yM := Classical.choice hym
    have hyU : Nonempty ((schemeStack UXX.toScheme).toSchPseudofunctor.obj
        (.mk (op (⊥ : I.subscheme.Opens).toScheme))) := by
      rw [HodgeAtoms.Stack.schemeStack_toSchPseudofunctor]
      exact ⟨⟨⟨hInit.to _⟩⟩⟩
    let yU := Classical.choice hyU
    have hiso : ((ev β).left.app (.mk (op (⊥ : I.subscheme.Opens).toScheme))).toFunctor.obj yM ≅
        ((openMapXX).left.app (.mk (op (⊥ : I.subscheme.Opens).toScheme))).toFunctor.obj yU := by
      apply eqToIso
      apply hinj
      exact homuniq hInit _ _
    let y0 : (U β).X.toSchPseudofunctor.obj (.mk (op (⊥ : I.subscheme.Opens).toScheme)) :=
      ⟨yM, yU, hiso⟩
    refine StackOver.Hom.mk'
      ((TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv _ _).inverse.obj y0)
      (fun T x => ?_)
    have hx : T ⟶ (⊥ : I.subscheme.Opens).toScheme :=
      @HodgeAtoms.Stack.schemeStackObj (⊥ : I.subscheme.Opens).toScheme ⟨op T⟩ x
    have hInitT : Limits.IsInitial T := Classical.choice
      (AlgebraicGeometry.isInitial_iff_isEmpty.mpr
        ⟨fun t => (inferInstance : IsEmpty ↥(⊥ : I.subscheme.Opens).toScheme).false (hx t)⟩)
    haveI := hInitT
    obtain ⟨a⟩ := ((U β).str
      ((((TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv
          (⊥ : I.subscheme.Opens).toScheme (U β).X).inverse.obj y0).app ⟨op T⟩).toFunctor.obj x))
    obtain ⟨b⟩ := ((⟨schemeStack (⊥ : I.subscheme.Opens).toScheme,
      schemeStackMap ((⊥ : I.subscheme.Opens).ι ≫ I.subschemeι ≫ structureInc)⟩ :
      StackOver (Spec (CommRingCat.of ℂ))).str x)
    congr 1
    exact congrArg Scheme.Hom.toLRSHom (homuniq hInitT
      (⟨a⟩ : T ⟶ Spec (CommRingCat.of ℂ)) (⟨b⟩ : T ⟶ Spec (CommRingCat.of ℂ)))
  have hcompatEmpty : ∀ β (hβ : degOne β),
      (((emptyΦ β hβ : StackOver.toOver
            ⟨schemeStack (⊥ : I.subscheme.Opens).toScheme,
              schemeStackMap ((⊥ : I.subscheme.Opens).ι ≫ I.subschemeι ≫ structureInc)⟩ ⟶
            StackOver.toOver (U β)) ≫
          (j β : StackOver.toOver (U β) ⟶ StackOver.toOver (M β)) ≫
          (ev β : StackOver.toOver (M β) ⟶ StackOver.toOver X2Stack) ≫
          (i2Stack : StackOver.toOver X2Stack ⟶ StackOver.toOver ProdStack)) :
        StackOver.toOver
            ⟨schemeStack (⊥ : I.subscheme.Opens).toScheme,
              schemeStackMap ((⊥ : I.subscheme.Opens).ι ≫ I.subschemeι ≫ structureInc)⟩ ⟶
          StackOver.toOver ProdStack) =
      StackOver.Hom.mk' (𝒳 := ⟨schemeStack (⊥ : I.subscheme.Opens).toScheme,
            schemeStackMap ((⊥ : I.subscheme.Opens).ι ≫ I.subschemeι ≫ structureInc)⟩)
          (𝒴 := ProdStack)
        (schemeStackMap ((⊥ : I.subscheme.Opens).ι ≫ I.subschemeι ≫ openImmP5))
        (fun S a =>
          let p : S ⟶ (⊥ : I.subscheme.Opens).toScheme :=
            pt (yoneda.obj (⊥ : I.subscheme.Opens).toScheme) a
          (Category.assoc p ((⊥ : I.subscheme.Opens).ι ≫ I.subschemeι ≫ openImmP5)
              (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)).trans
            (congrArg (p ≫ ·)
              ((Category.assoc (⊥ : I.subscheme.Opens).ι (I.subschemeι ≫ openImmP5)
                  (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)).trans
                (congrArg ((⊥ : I.subscheme.Opens).ι ≫ ·)
                  (Category.assoc I.subschemeι openImmP5
                    (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)))))) := by
    intro β hβ
    haveI : IsEmpty ↥(⊥ : I.subscheme.Opens).toScheme :=
      inferInstanceAs (IsEmpty ↥(⊥ : I.subscheme.Opens))
    ext
    apply strongTrans_eq_of_pt
    intro T x
    have hx : T ⟶ (⊥ : I.subscheme.Opens).toScheme :=
      @HodgeAtoms.Stack.schemeStackObj (⊥ : I.subscheme.Opens).toScheme ⟨op T⟩ x
    have hInitT : Limits.IsInitial T := Classical.choice
      (AlgebraicGeometry.isInitial_iff_isEmpty.mpr
        ⟨fun t => (inferInstance : IsEmpty ↥(⊥ : I.subscheme.Opens).toScheme).false (hx t)⟩)
    haveI := hInitT
    exact homuniq hInitT _ _
  let Iβfun : ∀ β, degOne β → I.subscheme.Opens :=
    fun β _ => if β = β0 then ⊤ else ⊥
  have hIβfun : ∀ (β) (hβ : degOne β), β = β0 → Iβfun β hβ = ⊤ :=
    fun β hβ h => if_pos h
  have hIβfun_ne : ∀ (β) (hβ : degOne β), β ≠ β0 → Iβfun β hβ = ⊥ :=
    fun β hβ h => if_neg h
  let Φfun : ∀ β (hβ : degOne β),
      StackOver.Hom
        ⟨schemeStack (Iβfun β hβ).toScheme,
          schemeStackMap ((Iβfun β hβ).ι ≫ I.subschemeι ≫ structureInc)⟩
        (U β) :=
    fun β hβ => if h : β = β0 then cast (by rw [hIβfun β hβ h, h]) Φ0
      else cast (by rw [hIβfun_ne β hβ h]) (emptyΦ β hβ)
  obtain ⟨Iβ, Φ, hClosedCompat, hDisjoint, hCover⟩ : (∃ (Iβ : ∀ β, degOne β → I.subscheme.Opens)
        (Φ : ∀ β (hβ : degOne β),
          StackOver.Hom
            ⟨schemeStack (Iβ β hβ).toScheme,
              schemeStackMap ((Iβ β hβ).ι ≫ I.subschemeι ≫ structureInc)⟩
            (U β)),
        ((∀ β (hβ : degOne β),
            let IβStack : StackOver (Spec (CommRingCat.of ℂ)) :=
              ⟨schemeStack (Iβ β hβ).toScheme,
                schemeStackMap ((Iβ β hβ).ι ≫ I.subschemeι ≫ structureInc)⟩
            IsClosed ((Iβ β hβ : I.subscheme.Opens) : Set I.subscheme) ∧
            (((Φ β hβ : StackOver.toOver IβStack ⟶ StackOver.toOver (U β)) ≫
                (j β : StackOver.toOver (U β) ⟶ StackOver.toOver (M β)) ≫
                (ev β : StackOver.toOver (M β) ⟶ StackOver.toOver X2Stack) ≫
                (i2Stack : StackOver.toOver X2Stack ⟶ StackOver.toOver ProdStack)) :
              StackOver.toOver IβStack ⟶ StackOver.toOver ProdStack) =
              StackOver.Hom.mk' (𝒳 := IβStack) (𝒴 := ProdStack)
                (schemeStackMap ((Iβ β hβ).ι ≫ I.subschemeι ≫ openImmP5))
                (fun T a =>
                  let p : T ⟶ (Iβ β hβ).toScheme := pt (yoneda.obj (Iβ β hβ).toScheme) a
                  (Category.assoc p ((Iβ β hβ).ι ≫ I.subschemeι ≫ openImmP5)
                      (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)).trans
                    (congrArg (p ≫ ·)
                      ((Category.assoc (Iβ β hβ).ι (I.subschemeι ≫ openImmP5)
                          (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)).trans
                        (congrArg ((Iβ β hβ).ι ≫ ·)
                          (Category.assoc I.subschemeι openImmP5
                            (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5))))))) ∧
          (∀ β₁ (h₁ : degOne β₁) β₂ (h₂ : degOne β₂), β₁ ≠ β₂ →
            Disjoint ((Iβ β₁ h₁ : I.subscheme.Opens) : Set I.subscheme)
              ((Iβ β₂ h₂ : I.subscheme.Opens) : Set I.subscheme)) ∧
    (⋃ β : {β // degOne β},
      ((Iβ β.1 β.2 : I.subscheme.Opens) : Set I.subscheme)) = Set.univ)) := by
    refine ⟨Iβfun, Φfun, ⟨?_, ?_, ?_⟩⟩
    · intro β hβ
      by_cases h : β = β0
      · refine ⟨?_, ?_⟩
        · rw [hIβfun β hβ h]; simp
        · subst h
          convert hcompat0 using 1
          · rw [hIβfun β hβ rfl]
          · have hΦfun : Φfun β hβ = dite (β = β)
                (fun h => cast (by rw [hIβfun β hβ h, h]) Φ0)
                (fun h => cast (by rw [hIβfun_ne β hβ h]) (emptyΦ β hβ)) := rfl
            rw [hΦfun, dif_pos rfl]
            exact CategoryTheory.heq_comp (congrArg StackOver.toOver
              (show (⟨schemeStack (Iβfun β hβ).toScheme,
                  schemeStackMap ((Iβfun β hβ).ι ≫ I.subschemeι ≫ structureInc)⟩ :
                  StackOver (Spec (CommRingCat.of ℂ))) =
                ⟨schemeStack (⊤ : I.subscheme.Opens).toScheme,
                  schemeStackMap ((⊤ : I.subscheme.Opens).ι ≫ I.subschemeι ≫ structureInc)⟩ by
                rw [hIβfun β hβ rfl])) rfl rfl (cast_heq _ _) HEq.rfl
          · rw [hIβfun β hβ rfl]
      · refine ⟨?_, ?_⟩
        · rw [hIβfun_ne β hβ h]; simp
        · convert hcompatEmpty β hβ using 1
          · rw [hIβfun_ne β hβ h]
          · have hΦfun : Φfun β hβ = dite (β = β0)
                (fun h => cast (by rw [hIβfun β hβ h, h]) Φ0)
                (fun h => cast (by rw [hIβfun_ne β hβ h]) (emptyΦ β hβ)) := rfl
            rw [hΦfun, dif_neg h]
            exact CategoryTheory.heq_comp (congrArg StackOver.toOver
              (show (⟨schemeStack (Iβfun β hβ).toScheme,
                  schemeStackMap ((Iβfun β hβ).ι ≫ I.subschemeι ≫ structureInc)⟩ :
                  StackOver (Spec (CommRingCat.of ℂ))) =
                ⟨schemeStack (⊥ : I.subscheme.Opens).toScheme,
                  schemeStackMap ((⊥ : I.subscheme.Opens).ι ≫ I.subschemeι ≫ structureInc)⟩ by
                rw [hIβfun_ne β hβ h])) rfl rfl (cast_heq _ _) HEq.rfl
          · rw [hIβfun_ne β hβ h]
    · intro β₁ h₁ β₂ h₂ hne
      by_cases h1 : β₁ = β0 <;> by_cases h2 : β₂ = β0
      · exact (hne (h1.trans h2.symm)).elim
      · rw [hIβfun β₁ h₁ h1, hIβfun_ne β₂ h₂ h2]; simp
      · rw [hIβfun_ne β₁ h₁ h1, hIβfun β₂ h₂ h2]; simp
      · rw [hIβfun_ne β₁ h₁ h1, hIβfun_ne β₂ h₂ h2]; simp
    · apply Set.eq_univ_iff_forall.mpr
      intro x
      simp only [Set.mem_iUnion]
      exact ⟨⟨β0, hβ0⟩, by rw [hIβfun β0 hβ0 rfl]; simp⟩
  have hIβtop_of : ∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
      (hβ : degOne β), Iβ β hβ = ⊤ := by
    intro β hβ
    have huniq := degreeOneLineClassUnique F hF hhom hSmooth
    ext x
    constructor
    · intro _; trivial
    · intro _
      have hxmem : x ∈ (⋃ γ : {γ // degOne γ},
          ((Iβ γ.1 γ.2 : I.subscheme.Opens) : Set I.subscheme)) := by
        rw [hCover]
        exact Set.mem_univ x
      simp only [Set.mem_iUnion] at hxmem
      obtain ⟨⟨γ, hγ⟩, hx⟩ := hxmem
      have hγβ : γ = β := huniq γ β hγ hβ
      subst hγβ
      have hopen : Iβ γ hγ = Iβ γ hβ := by
        exact congrArg (fun p => Iβ γ p) (Subsingleton.elim _ _)
      rwa [hopen] at hx
  have hEquiv : ∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
      (hβ : degOne β) (T : Scheme.{0}),
      ((Φ β hβ).left.app ⟨op T⟩).toFunctor.IsEquivalence := by
    intro β hβ T
    have hβeq : β = β0 := degreeOneLineClassUnique F hF hhom hSmooth β β0 hβ hβ0
    subst β
    have hNarrow := degreeOneLineIncidenceStackComponentsEquivalence F hF hhom hSmooth I hI
    let G := ((Φ β0 hβ).left.app ⟨op T⟩).toFunctor
    change G.IsEquivalence
    have hcompat := (hClosedCompat β0 hβ).2
    let fIncl : (Iβ β0 hβ).toScheme ⟶ Prod :=
      (Iβ β0 hβ).ι ≫ I.subschemeι ≫ openImmP5
    have hIβtop : Iβ β0 hβ = ⊤ := hIβtop_of β0 hβ
    let evalU := fun (y : (U β0).X.toSchPseudofunctor.obj ⟨op T⟩) =>
      ((i2Stack.left.app ⟨op T⟩).toFunctor.obj
        (((ev β0).left.app ⟨op T⟩).toFunctor.obj y.fst)).down.as
    have hEval : ∀ x : (schemeStack (Iβ β0 hβ).toScheme).toSchPseudofunctor.obj ⟨op T⟩,
        evalU (G.obj x) = schemeStackObj x ≫ fIncl := by
      intro x
      let IβStack : StackOver (Spec (CommRingCat.of ℂ)) :=
        ⟨schemeStack (Iβ β0 hβ).toScheme,
          schemeStackMap ((Iβ β0 hβ).ι ≫ I.subschemeι ≫ structureInc)⟩
      have hEq := congrArg
        (fun α : StackOver.toOver IβStack ⟶ StackOver.toOver ProdStack =>
          ((α.left.app ⟨op T⟩).toFunctor.obj x)) hcompat
      have hEq2 := congrArg
        (fun z : (schemeStack Prod).toSchPseudofunctor.obj ⟨op T⟩ => schemeStackObj z) hEq
      exact hEq2
    have hsub : ∀ (x y : (schemeStack (Iβ β0 hβ).toScheme).toSchPseudofunctor.obj ⟨op T⟩)
        (f g : x ⟶ y), f = g := by
      intro x y f g
      exact Discrete.hom_eq
    have hfull : ∀ {x y : (schemeStack (Iβ β0 hβ).toScheme).toSchPseudofunctor.obj ⟨op T⟩}
        (f : G.obj x ⟶ G.obj y), ∃ k : x ⟶ y, G.map k = f := by
      intro x y f
      haveI hgrp : IsGroupoid ((U β0).X.toSchPseudofunctor.obj ⟨op T⟩) :=
        (U β0).X.isGroupoid T
      haveI hfIso : IsIso f := hgrp.all_isIso f
      let FtoProd :=
        (((j β0 : StackOver.toOver (U β0) ⟶ StackOver.toOver (M β0)) ≫
          (ev β0 : StackOver.toOver (M β0) ⟶ StackOver.toOver X2Stack) ≫
          (i2Stack : StackOver.toOver X2Stack ⟶ StackOver.toOver ProdStack)) :
            StackOver.toOver (U β0) ⟶ StackOver.toOver ProdStack).left
      have hPoint := HodgeAtoms.Stack.schemeStack_point_eq_of_iso FtoProd (asIso f)
      have hyeval : evalU (G.obj x) = evalU (G.obj y) := hPoint
      have hcancel : schemeStackObj x = schemeStackObj y := by
        have h1 := hEval x
        have h2 := hEval y
        have h3 : schemeStackObj x ≫ fIncl = schemeStackObj y ≫ fIncl := by
          rw [← h1, ← h2]
          exact hyeval
        exact (cancel_mono fIncl).mp h3
      have hxy : x = y := by
        obtain ⟨x⟩ := x
        obtain ⟨y⟩ := y
        congr 1
        exact congrArg Discrete.mk hcancel
      cases hxy
      obtain ⟨e, he⟩ := (hNarrow T β0 hβ (G.obj x)).2 (G.obj x) rfl
      have hfid : f = 𝟙 (G.obj x) := by
        haveI hgrp2 : IsGroupoid ((U β0).X.toSchPseudofunctor.obj ⟨op T⟩) :=
          (U β0).X.isGroupoid T
        haveI hfIso2 : IsIso f := hgrp2.all_isIso f
        let eF : G.obj x ≅ G.obj x := asIso f
        have hfiso : eF = Iso.refl (G.obj x) := by
          have h1 := he eF
          have h2 := he (Iso.refl (G.obj x))
          exact h1.trans h2.symm
        have := congrArg Iso.hom hfiso
        simpa [eF] using this
      refine ⟨𝟙 x, ?_⟩
      exact (G.map_id x).trans hfid.symm
    have hess : ∀ y : (U β0).X.toSchPseudofunctor.obj ⟨op T⟩,
        ∃ x : (schemeStack (Iβ β0 hβ).toScheme).toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty (G.obj x ≅ y) := by
      intro y
      obtain ⟨tI, htI⟩ := (hNarrow T β0 hβ y).1
      have htI' : tI ≫ I.subschemeι ≫ openImmP5 = evalU y := htI
      have hlift : ∀ (U' : I.subscheme.Opens), U' = ⊤ → ∀ (t : T ⟶ I.subscheme),
          ∃ tU : T ⟶ U'.toScheme, tU ≫ U'.ι = t := by
        intro U' hU t
        have hIsoTop : IsIso (⊤ : I.subscheme.Opens).ι := by
          apply AlgebraicGeometry.isIso_of_isOpenImmersion_of_opensRange_eq_top
          rw [Scheme.Opens.opensRange_ι]
        let eTop := asIso (⊤ : I.subscheme.Opens).ι
        refine ⟨(t ≫ eTop.inv) ≫
          eqToHom (congrArg Scheme.Opens.toScheme hU).symm, ?_⟩
        subst hU
        simp [eTop]
      obtain ⟨tβ, htβ⟩ := hlift (Iβ β0 hβ) hIβtop tI
      let x0 : (schemeStack (Iβ β0 hβ).toScheme).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨tβ⟩⟩
      refine ⟨x0, ?_⟩
      have hEvalx : evalU (G.obj x0) = schemeStackObj x0 ≫ fIncl := hEval x0
      have hschemeObj : schemeStackObj x0 = tβ := rfl
      have hEvalEq : evalU (G.obj x0) = evalU y := by
        rw [hEvalx, hschemeObj, ← htI']
        dsimp [fIncl]
        rw [← Category.assoc, htβ]
      obtain ⟨e, he⟩ := (hNarrow T β0 hβ y).2 (G.obj x0) hEvalEq
      exact ⟨e.symm⟩
    refine
      { faithful := ⟨fun {x y f g} _ => hsub x y f g⟩
        full := ⟨fun {x y} f => hfull (x := x) (y := y) f⟩
        essSurj := ⟨fun y => hess y⟩ }
  refine ⟨Iβ, Φ, ⟨fun β hβ => ⟨(hClosedCompat β hβ).1, hEquiv β hβ,
    (hClosedCompat β hβ).2⟩, hDisjoint, hCover⟩⟩
end HodgeAtoms
