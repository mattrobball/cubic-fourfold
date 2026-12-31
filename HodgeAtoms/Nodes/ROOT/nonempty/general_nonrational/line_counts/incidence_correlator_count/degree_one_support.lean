module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.hyperplane_kronecker_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Category.Cat.Terminal
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Sigma.Interval
import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Topology.Algebra.Module.Compact
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.ResidueField

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Characterization of the homology-class support of degree-one stable maps on a smooth cubic
fourfold: every class in the represented stable-map support of `e⁻¹(1)` pairs to `1` against the
complex hyperplane class `P`, and every degree-one class whose incidence component `I_β` is
nonempty belongs to that support. -/
@[blueprint "incidence_correlator_count_degree_one_support"]
theorem incidence_correlator_count_degree_one_support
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
    let UXX : X2.left.Opens := i2 ⁻¹ᵁ UopenP5
    let X2Stack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack X2.left, schemeStackMap X2.hom⟩
    let UXXStack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩
    let openMapXX : StackOver.Hom UXXStack X2Stack :=
      StackOver.Hom.mk' (schemeStackMap UXX.ι) (fun T a =>
        Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom)
    let M (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        StackOver (Spec (CommRingCat.of ℂ)) :=
      stableMapDMRealization V 2 β
    let ev (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        StackOver.Hom (M β) X2Stack :=
      evaluationProductMorphism V 2 β
    let U (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        StackOver (Spec (CommRingCat.of ℂ)) :=
      StackOver.twoFibreProduct (ev β) openMapXX
    ∀ (e : effectiveNumericalCurveClasses Y.hom ≃+ ℕ),
      let S := (representedStableMapHomologyClasses_finite V (e.symm 1)).toFinset
      (∀ β ∈ S, degOne β) ∧
      (∀ (I : Inc.IdealSheafData)
        (Iβ : ∀ β, degOne β → I.subscheme.Opens)
        (Φ : ∀ β (hβ : degOne β),
          StackOver.Hom
            ⟨schemeStack (Iβ β hβ).toScheme,
              schemeStackMap ((Iβ β hβ).ι ≫ I.subschemeι ≫ structureInc)⟩
            (U β)),
        ∀ β (hβ : degOne β), Nonempty (Iβ β hβ).toScheme → β ∈ S) := by
  classical
  intro Y V i Ttop HQ HC P degOne P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5 structureInc
    iP5 hcmp hiP5 X2 i2 UXX X2Stack UXXStack openMapXX M ev U e S
  have : Smooth Y.hom := hSmooth
  have : SmoothOfRelativeDimension 4 Y.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  have : IsProjective Y.hom :=
    cubicHypersurface_isProjective F hF hhom hSmooth
  have : IsProper Y.hom := IsProjective.isProper (f := Y.hom)
  have : IsProper V.over.hom := ‹IsProper Y.hom›
  have : AlgebraicGeometry.IsIntegral Y.left :=
    (cubicHypersurface_isIntegral F hF hhom hSmooth).1
  have : AlgebraicGeometry.IsClosedImmersion i.left :=
    cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have : T2Space (ComplexPoint Y) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Y (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.hom))) z w)
  have : SecondCountableTopology (ComplexPoint Y) :=
    generalAnalyticLineBundle_finite_type_second_countable Y
  -- Every `AddEquiv` `ℕ ≃+ ℕ` fixes `1`, so `e.symm 1 = e₀.symm 1` for `e₀` from `curve_classes`.
  obtain ⟨_, hNumEq, e₀, he₀, _⟩ := curve_classes F hF hhom hSmooth
  have he_one : e₀ (e.symm 1) = 1 := by
    let g : ℕ ≃+ ℕ := e.symm.trans e₀
    have hgmul : ∀ k : ℕ, g k = k * g 1 := fun k => by
      have h := map_nsmul g k 1
      simpa [smul_eq_mul] using h
    have h1 : g (g.symm 1) = 1 := g.apply_symm_apply 1
    rw [hgmul (g.symm 1)] at h1
    exact Nat.eq_one_of_mul_eq_one_left h1
  let OX : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left :=
    ⟨HodgeAtoms.restrictedSerreBundle F hF hhom hSmooth,
      by
        dsimp [HodgeAtoms.restrictedSerreBundle]
        let hAmbient : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
            (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) :=
          HodgeAtoms.restrictedSerreBundle_ambientTwist_isInvertible
        exact @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
          _ _ (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom)
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) hAmbient⟩
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 5).2
  have hOX_eq_L : OX = L :=
    ObjectProperty.FullSubcategory.ext
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj i.left (standardProjectiveO1 5).2).symm
  have : LocallyOfFiniteType (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ))))
  constructor
  · -- Part 1: Every `β ∈ S` satisfies `degOne β`.
    intro β hβS
    have hmem : β ∈ representedStableMapHomologyClasses V.over (e.symm 1) :=
      (Set.Finite.mem_toFinset (representedStableMapHomologyClasses_finite V (e.symm 1))).mp hβS
    obtain ⟨n, G, hG⟩ := hmem
    change QuotientAddGroup.mk (markedMapPointImageCycle Y.hom G.toStableMap.obj) = (e.symm 1).1 at hG
    have hpair1 : oneCyclePairing Y.hom OX
        (markedMapPointImageCycle Y.hom G.toStableMap.obj) = 1 := by
      have hsub := he₀ (markedMapPointImageCycle Y.hom G.toStableMap.obj)
        (by rw [hG]; exact (e.symm 1).property)
      have hmk : (⟨QuotientAddGroup.mk (markedMapPointImageCycle Y.hom G.toStableMap.obj),
          by rw [hG]; exact (e.symm 1).property⟩ :
            effectiveNumericalCurveClasses Y.hom) = e.symm 1 := Subtype.ext hG
      rw [hmk, he_one] at hsub
      exact hsub.symm
    have hpair2 := stableMapPointImageCycle_pairing Y 4 OX G
    have hkronecker := hyperplaneClass_kronecker_eq_chern_pairing Y 4 i β
    dsimp only [degOne]
    have hL : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
        (standardProjectiveO1 5).2 = OX := hOX_eq_L.symm
    rw [hkronecker, hL, ← hpair2, hpair1]
    norm_num
  · -- Part 2: If `Iβ β hβ` is nonempty, then `β ∈ S`.
    intro I Iβ Φ β hβ hne
    rw [Set.Finite.mem_toFinset]
    let Z : Scheme.{0} := (Iβ β hβ).toScheme
    let fZ : Z ⟶ Spec (CommRingCat.of ℂ) := (Iβ β hβ).ι ≫ I.subschemeι ≫ structureInc
    have : LocallyOfFiniteType toBaseP5 := by
      change LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
      infer_instance
    have : LocallyOfFiniteType (pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5) := inferInstance
    have : LocallyOfFiniteType structureInc := by
      change LocallyOfFiniteType (openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)
      infer_instance
    have : LocallyOfFiniteType fZ := by
      change LocallyOfFiniteType ((Iβ β hβ).ι ≫ I.subschemeι ≫ structureInc)
      infer_instance
    -- Extract a `ℂ`-point `s : Spec ℂ ⟶ Z` over `Spec ℂ` from an affine chart of `Z`.
    obtain ⟨x₀⟩ := hne
    let k := Z.affineCover.idx x₀
    let W : Scheme.{0} := Z.affineCover.X k
    let g : W ⟶ Z := Z.affineCover.f k
    have hWne : Nonempty W := ⟨(Z.affineCover.covers x₀).choose⟩
    have : Nontrivial Γ(W, ⊤) := by
      obtain ⟨w⟩ := hWne
      let p : PrimeSpectrum Γ(W, ⊤) := W.isoSpec.hom w
      exact nontrivial_of_ne 0 1 (fun h => p.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem p.asIdeal (h ▸ p.asIdeal.zero_mem) isUnit_one))
    obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(W, ⊤)
    let p₀ : Spec Γ(W, ⊤) := ⟨m, hm.isPrime⟩
    have hp₀_closed : IsClosed ({p₀} : Set (Spec Γ(W, ⊤))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal p₀).mpr hm
    let w₀ : W := W.isoSpec.inv p₀
    have hw₀_closed : IsClosed ({w₀} : Set W) := by
      have hImg : (W.isoSpec.inv '' ({p₀} : Set (Spec Γ(W, ⊤)))) = {w₀} := Set.image_singleton
      rw [← hImg]
      exact (Scheme.homeoOfIso W.isoSpec.symm).isClosedEmbedding.isClosed_iff_image_isClosed.mp
        hp₀_closed
    let : W.Over (Spec (CommRingCat.of ℂ)) := ⟨g ≫ fZ⟩
    have : LocallyOfFiniteType (W ↘ Spec (CommRingCat.of ℂ)) := by
      change LocallyOfFiniteType (g ≫ fZ)
      infer_instance
    let eRes := AlgebraicGeometry.residueFieldIsoBase (W ↘ Spec (CommRingCat.of ℂ)) w₀ hw₀_closed
    let s : Spec (CommRingCat.of ℂ) ⟶ Z :=
      Spec.map eRes.hom ≫ W.fromSpecResidueField w₀ ≫ g
    have hs : s ≫ fZ = 𝟙 (Spec (CommRingCat.of ℂ)) := by
      calc s ≫ fZ
          = Spec.map eRes.hom ≫ (W.fromSpecResidueField w₀ ≫ (W ↘ Spec (CommRingCat.of ℂ))) := by
              change (Spec.map eRes.hom ≫ W.fromSpecResidueField w₀ ≫ g) ≫ fZ =
                Spec.map eRes.hom ≫ (W.fromSpecResidueField w₀ ≫ (g ≫ fZ))
              simp only [Category.assoc]
        _ = Spec.map eRes.hom ≫ Spec.map eRes.inv := by
              rw [AlgebraicGeometry.SpecMap_residueFieldIsoBase_inv]
        _ = Spec.map (eRes.inv ≫ eRes.hom) := by rw [← Spec.map_comp]
        _ = 𝟙 _ := by simp
    -- Push the `ℂ`-point `s` along `Φ β hβ ≫ j β` to `M β`.
    let IβStack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack Z, schemeStackMap fZ⟩
    let jβ : StackOver.Hom (U β) (M β) := StackOver.twoFibreProductFst (ev β) openMapXX
    let a : IβStack.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of ℂ))⟩ := ⟨⟨s⟩⟩
    let uPt := ((Φ β hβ).left.app ⟨op (Spec (CommRingCat.of ℂ))⟩).toFunctor.obj a
    let mPt := (jβ.left.app ⟨op (Spec (CommRingCat.of ℂ))⟩).toFunctor.obj uPt
    -- Extract the structure-map equality `SliceExtension.g mPt = 𝟙 (Spec ℂ)`.
    have hmStr : HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g mPt =
        𝟙 (Spec (CommRingCat.of ℂ)) := by
      have h1 : (M β).str mPt = (U β).str uPt :=
        congrArg (fun φ : StackInGroupoids.Hom (U β).X (schemeStack (Spec (CommRingCat.of ℂ))) =>
          pt (yoneda.obj (Spec (CommRingCat.of ℂ)))
            ((φ.app ⟨op (Spec (CommRingCat.of ℂ))⟩).toFunctor.obj uPt)) (Over.w jβ)
      have h2 : (U β).str uPt = IβStack.str a :=
        congrArg (fun φ : StackInGroupoids.Hom IβStack.X (schemeStack (Spec (CommRingCat.of ℂ))) =>
          pt (yoneda.obj (Spec (CommRingCat.of ℂ)))
            ((φ.app ⟨op (Spec (CommRingCat.of ℂ))⟩).toFunctor.obj a)) (Over.w (Φ β hβ))
      have h3 : IβStack.str a = s ≫ fZ := rfl
      exact h1.trans (h2.trans (h3.trans hs))
    -- Pull `mPt.1.fiber` back from `mPt.1.base` to `Over.mk (𝟙 (Spec ℂ))`.
    let ptBase : Over (Spec (CommRingCat.of ℂ)) := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
    have : QuasiCompact ptBase.hom :=
      inferInstanceAs (QuasiCompact (𝟙 (Spec (CommRingCat.of ℂ))))
    have hmEq : eqToHom mPt.2.symm ≫ mPt.1.base.hom = ptBase.hom := by
      rcases mPt with ⟨⟨⟨L, ⟨⟨⟩⟩, hom⟩, fib⟩, hB⟩
      change L = Spec (CommRingCat.of ℂ) at hB
      subst hB
      exact (Category.id_comp hom).trans hmStr
    let isoPt : ptBase ⟶ mPt.1.base :=
      Over.homMk (eqToHom mPt.2.symm) hmEq
    have := ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} V 2).1 β).choose_spec.2.2
    let Fslice := markedMapSlicePseudofunctor V.structureMap 2
    let degree := markedMapDegreeObjectProperty V.structureMap 2 β
    let stable := stableMapObjectProperty V.structureMap 2
    let both : Fslice.ObjectProperty := markedStableMapDegreeObjectProperty V.structureMap 2 β
    have : both.IsClosedUnderMapObj :=
      ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} V 2).1 β).choose_spec.2.2
    let fib₀ : both.fullsubcategory.obj ⟨op ptBase⟩ :=
      (both.fullsubcategory.map isoPt.op.toLoc).toFunctor.obj mPt.1.fiber
    have hDegProp : degree.prop ⟨op ptBase⟩ fib₀.obj := fib₀.property.degree
    have hEqOpen := congrFun
      ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} V 2).2.1 ptBase β) fib₀.obj
    have hOpenTop : finiteTypeHomologicalDegreeOpen V.scheme V.structureMap 2 ptBase fib₀.obj β = ⊤ :=
      Eq.mp hEqOpen hDegProp
    have hLocusUniv : markedMapDegreeLocus V.scheme V.structureMap 2 ptBase inferInstance fib₀.obj β =
        Set.univ := by
      have h := congrArg SetLike.coe hOpenTop
      exact h
    let G : GenusZeroStableMap V.over 2 β ptBase :=
      { toStableMap := ⟨fib₀.obj, fib₀.property.stable⟩
        fiber_class := hLocusUniv }
    -- Show the numerical class of `G` equals `(e.symm 1).1`.
    refine ⟨2, G, ?_⟩
    have hpair2 := stableMapPointImageCycle_pairing Y 4 OX G
    have hkronecker := hyperplaneClass_kronecker_eq_chern_pairing Y 4 i β
    have hdeg1 : (oneCyclePairing Y.hom OX
        (markedMapPointImageCycle Y.hom G.toStableMap.obj) : ℂ) = 1 := by
      rw [hpair2, hOX_eq_L, ← hkronecker]
      exact hβ
    have hdeg1Z : oneCyclePairing Y.hom OX
        (markedMapPointImageCycle Y.hom G.toStableMap.obj) = 1 := by
      exact_mod_cast hdeg1
    obtain ⟨z₁, hz₁⟩ := QuotientAddGroup.mk_surjective (e.symm 1).1
    have hz₁deg : oneCyclePairing Y.hom OX z₁ = 1 := by
      have hsub := he₀ z₁ (by rw [hz₁]; exact (e.symm 1).property)
      have hmk : (⟨QuotientAddGroup.mk z₁, by rw [hz₁]; exact (e.symm 1).property⟩ :
          effectiveNumericalCurveClasses Y.hom) = e.symm 1 := Subtype.ext hz₁
      rw [hmk, he_one] at hsub
      exact hsub.symm
    rw [← hz₁, QuotientAddGroup.eq]
    simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker, map_add, map_neg]
    intro N
    have hSame := (hNumEq (markedMapPointImageCycle Y.hom G.toStableMap.obj) z₁).mpr
      (hdeg1Z.trans hz₁deg.symm) N
    change -(oneCyclePairing Y.hom N (markedMapPointImageCycle Y.hom G.toStableMap.obj)) +
        oneCyclePairing Y.hom N z₁ = 0
    rw [hSame, neg_add_cancel]

end HodgeAtoms
