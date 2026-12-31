module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.tangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.diagonal
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».ordinary_fundamental_class_of_smooth_dm_stack_in_rational_chow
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
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Comparison of degree-one two-pointed genus-zero stable maps on a smooth cubic fourfold `X`
with the scheme `I` of lines in `X` carrying two ordered distinct points. For each homology class
`β ∈ H₂(X(ℂ), ℤ)` of numerical degree one (`P · β = 1`), let `U_β` be the open substack of
`M_{0,2}(X, β)` where the two evaluation maps differ (the 2-fibre product of `M_{0,2}(X, β)`
with `(X × X) ∖ Δ` over `X × X`). Then:
(a) every field-valued stable map in `U_β` has irreducible domain isomorphic to `ℙ¹` mapped
isomorphically onto a line of `X`, and trivial automorphism group;
(b) `U_β` is represented by an open and closed subscheme `I_β` of `I` with `ev` corresponding to
the inclusion `I → ℙ⁵ × ℙ⁵`, and `I` is the disjoint union of the `I_β` over the numerical
degree-one classes `β`;
(c) `U_β` is smooth of the expected dimension `dim X + c₁(T_X) · β + 2 - 3 = 4 + 3 + 2 - 3 = 6`,
so that by `smooth_virtual_class` the virtual class of `M_{0,2}(X, β)` restricts on `U_β` (and on
`I_β`) to the fundamental class of `I_β`;
(d) the complement of `U_β` in `M_{0,2}(X, β)` maps under `ev` into the diagonal of `X × X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison"]
theorem degree_one_map_comparison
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
    let diagX : V.scheme ⟶ X2.left := (schemePowerLift V.over 2 (fun _ => 𝟙 V.over)).left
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
      ∃ (Iβ : ∀ β, degOne β → I.subscheme.Opens)
        (Φ : ∀ β (hβ : degOne β),
          StackOver.Hom
            ⟨schemeStack (Iβ β hβ).toScheme,
              schemeStackMap ((Iβ β hβ).ι ≫ I.subschemeι ≫ structureInc)⟩
            (U β)),
        -- (a) every stable map in U_β has irreducible domain P^1 mapped isomorphically onto a line
        -- of X, and trivial automorphism group
        (∀ β (_ : degOne β) (K : Type) [Field K]
          (u : (U β).X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
          let f := u.fst.1.fiber.obj.of.obj
          IrreducibleSpace f.curve.total ∧
          (∃ e : f.curve.total ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
            e.hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
              Spec.map (CommRingCat.ofHom
                (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))) =
              f.curve.toBase ≫ eqToHom u.fst.2 ∧
            AlgebraicGeometry.IsClosedImmersion f.map ∧
            Nonempty
              ((Scheme.Modules.pullback
                  (e.inv ≫ f.map ≫ pullback.fst V.structureMap u.fst.1.base.hom ≫ i.left)).obj
                (standardProjectiveO1 5).2.obj ≅
                Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1)) ∧
          Subsingleton (Aut u) ∧ Subsingleton (Aut u.fst)) ∧
        -- (b) U_β is represented by an open and closed subscheme I_β of I, with ev corresponding
        -- to the inclusion I → P^5 × P^5, and I is the disjoint union of the I_β over degOne β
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
            ((Iβ β.1 β.2 : I.subscheme.Opens) : Set I.subscheme)) = Set.univ) ∧
        -- (c) U_β is smooth of expected dimension 4 + c_1(T_X) · β + 2 - 3 = 6, so that by
        -- smooth_virtual_class the virtual class of M_{0,2}(X, β) restricts on U_β (and I_β)
        -- to the fundamental class of I_β
        (∀ β (hβ : degOne β),
          let D : ℤ := (4 : ℤ) + (HodgeAtoms.tangentFirstChernClass V.over 4).2.2 β + (2 : ℤ) - 3
          let IβStack : StackOver (Spec (CommRingCat.of ℂ)) :=
            ⟨schemeStack (Iβ β hβ).toScheme,
              schemeStackMap ((Iβ β hβ).ι ≫ I.subschemeι ≫ structureInc)⟩
          let jIβ : StackOver.toOver IβStack ⟶ StackOver.toOver (M β) :=
            (Φ β hβ : StackOver.toOver IβStack ⟶ StackOver.toOver (U β)) ≫
              (j β : StackOver.toOver (U β) ⟶ StackOver.toOver (M β))
          (HodgeAtoms.tangentFirstChernClass V.over 4).2.2 β = 3 ∧
          D = 6 ∧
          ∃ (hM : IsSeparatedDMFiniteType (M β))
            (hU : IsSeparatedDMFiniteType (U β))
            (hOpen : representableOpenImmersion (M β).X.toSchPseudofunctor
              (U β).X.toSchPseudofunctor (j β).left)
            (hFlat : IsFlatMorphismDMStacks (j β).left)
            (hPure : IsPureRelativeDimensionDMStacks (j β).left 0)
            (hSmoothU : SmoothAlgebraicStackOfDimension (U β) D)
            (hIβ : IsSeparatedDMFiniteType IβStack)
            (hOpenI : representableOpenImmersion (M β).X.toSchPseudofunctor
              IβStack.X.toSchPseudofunctor jIβ.left)
            (hFlatI : IsFlatMorphismDMStacks jIβ.left)
            (hPureI : IsPureRelativeDimensionDMStacks jIβ.left 0)
            (hSmoothI : SmoothAlgebraicStackOfDimension IβStack D),
            rationalChowReindex (X := (U β).X) (Int.add_zero D)
                (rationalChowFlatPullback hU hM (j β) hFlat 0 hPure D
                  (virtualFundamentalClass V 2 β D)) =
              ordinaryFundamentalClass (U β) D hU.1 hU.2.1 hU.2.2 hSmoothU ∧
            rationalChowReindex (X := IβStack.X) (Int.add_zero D)
                (rationalChowFlatPullback hIβ hM jIβ hFlatI 0 hPureI D
                  (virtualFundamentalClass V 2 β D)) =
              ordinaryFundamentalClass IβStack D hIβ.1 hIβ.2.1 hIβ.2.2 hSmoothI) ∧
        -- (d) the complement of U_β in M_{0,2}(X, β) maps under ev into the diagonal of X × X
        (∀ β (_ : degOne β),
          (∃ (Z : ClosedSubstack (M β).X),
            let Zc := Z.openComplement (M β)
            ∃ (eU : StackOver.Hom Zc.1 (U β)),
              (∀ T : Scheme.{0}, (eU.left.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
              Nonempty
                ((show Zc.1.X.toSchPseudofunctor ⟶ (M β).X.toSchPseudofunctor from
                    Pseudofunctor.StrongTrans.vcomp eU.left (j β).left) ≅ Zc.2.left) ∧
              ∀ (T : Scheme.{0}) (x : (M β).X.toSchPseudofunctor.obj ⟨op T⟩),
                Z.objects.prop ⟨op T⟩ x →
                  ∃ p : T ⟶ V.scheme,
                    p ≫ diagX = pt (yoneda.obj X2.left) (((ev β).left.app ⟨op T⟩).toFunctor.obj x)) ∧
          (∀ (K : Type) [Field K]
            (x : (M β).X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
            (¬ ∃ u : (U β).X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩,
              Nonempty (((j β).left.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj u ≅ x)) →
            ∃ p : Spec (CommRingCat.of K) ⟶ V.scheme,
              p ≫ diagX =
                pt (yoneda.obj X2.left)
                  (((ev β).left.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj x))) := by
  intro Y V i Ttop HQ HC P degOne P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5
    structureInc coeff iP5 hcmp hiP5 X2 i2 hi2 diagX UXX X2Stack ProdStack UXXStack
    openMapXX i2Stack M ev U j I hI
  have : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
  have : IsProjective V.over.hom := V.projective
  have : SmoothOfRelativeDimension 4 V.over.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  have : SmoothOfRelativeDimension 4 V.structureMap :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  have : AlgebraicGeometry.IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  let embedding : V.over ⟶ Over.mk toBaseP5 := Over.homMk iP5 hiP5
  have : AlgebraicGeometry.IsClosedImmersion embedding.left := by
    change AlgebraicGeometry.IsClosedImmersion (i.left ≫ (standardProjectiveComparison 5).hom)
    infer_instance
  have : IsSeparated (Over.mk toBaseP5).hom := by
    change IsSeparated (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    infer_instance
  have hDiagonal := evaluationDiagonalComplement embedding
  obtain ⟨hSmoothInc, Iβ, Φ, hIncidence⟩ :=
    degreeOneLineIncidenceComponents F hF hhom hSmooth I hI
  refine ⟨Iβ, Φ, ?_, hIncidence, ?_, ?_⟩
  · exact degreeOneStableMapField 5 V i UXX hDiagonal.1
  · intro β hβ D IβStack jIβ
    have hChern : (HodgeAtoms.tangentFirstChernClass V.over 4).2.2 β = 3 :=
      degreeOneTangentPairing F hF hhom hSmooth β hβ
    have hDim : D = 6 := by
      dsimp only [D]
      rw [hChern]
      decide
    have hM : IsSeparatedDMFiniteType (M β) := by
      obtain ⟨_, _, hft, hDM, hsep, _⟩ := stableMapDMRealization_properties.{0} V 2 β
      exact ⟨hDM, hsep, hft⟩
    have : SmoothOfRelativeDimension 6 (I.subschemeι ≫ structureInc) := hSmoothInc
    let f := (Iβ β hβ).ι ≫ I.subschemeι ≫ structureInc
    have : SmoothOfRelativeDimension 6 f := by
      simpa only [f, Category.assoc, Nat.zero_add] using
        (smoothOfRelativeDimension_comp (n := 0) (m := 6) (Iβ β hβ).ι
          (I.subschemeι ≫ structureInc))
    obtain ⟨hU, hOpen, hFlat, hPure, hSmoothU6, hIβ, hOpenI, hFlatI, hPureI, hSmoothI6⟩ :=
      representedEvaluationOpenGeometry (M β) hM X2 UXX (ev β) f
        (Φ β hβ) (hIncidence.1 β hβ).2.1
    have hSmoothU : SmoothAlgebraicStackOfDimension (U β) D := hDim.symm ▸ hSmoothU6
    have hSmoothI : SmoothAlgebraicStackOfDimension IβStack D := hDim.symm ▸ hSmoothI6
    exact ⟨hChern, hDim, hM, hU, hOpen, hFlat, hPure, hSmoothU,
      hIβ, hOpenI, hFlatI, hPureI, hSmoothI,
      smoothVirtualClass V 4 2 β (U β) (j β) hM hU hOpen hFlat hPure hSmoothU,
      smoothVirtualClass V 4 2 β IβStack jIβ hM hIβ hOpenI hFlatI hPureI hSmoothI⟩
  · intro β _
    exact hDiagonal.2 (M β) (ev β)


end HodgeAtoms
