module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.stable_map_iso
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-! # Support lemmas for the forward joining-line family

`stackObj_iso_of_curveIso` lifts an isomorphism of the underlying stable maps to an isomorphism
of the objects of the degree-one incidence stack over `U`: once the first components (the
stable maps) are isomorphic and the underlying maps of schemes agree, the second components
(points of the open subscheme `UXX ⊆ X2`) agree.
-/

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- An isomorphism of the source curves over the same test scheme respecting the markings and
the classifying maps to `V`, together with the equality of the two evaluation points of the
incidence stack, lifts to an isomorphism of the two objects of the incidence stack. -/
theorem stackObj_iso_of_curveIso
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (i : V.over ⟶ (standardProjectiveO1 5).1)
    [AlgebraicGeometry.IsClosedImmersion i.left]
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
    let P5 : Scheme.{0} := _root_.ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let diagP5 : P5 ⟶ Prod := pullback.diagonal toBaseP5
    let UopenP5 : Prod.Opens := ⟨(Set.range diagP5)ᶜ,
      isOpen_compl_iff.mpr diagP5.isClosedEmbedding.isClosed_range⟩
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
    ∀ {T : Scheme.{0}} (u u' : (U β).X.toSchPseudofunctor.obj ⟨op T⟩)
      (_hSnd : pt (yoneda.obj UXX.toScheme) u.snd = pt (yoneda.obj UXX.toScheme) u'.snd)
      (_hs : eqToHom u.fst.2.symm ≫ u.fst.1.base.hom =
        eqToHom u'.fst.2.symm ≫ u'.fst.1.base.hom)
      (φ : u.fst.1.fiber.obj.of.obj.curve.total ≅ u'.fst.1.fiber.obj.of.obj.curve.total)
      (_hπ : φ.hom ≫ u'.fst.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom u'.fst.2 =
        u.fst.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom u.fst.2)
      (_hf : φ.hom ≫ u'.fst.1.fiber.obj.of.obj.map ≫ pullback.fst V.structureMap
          u'.fst.1.base.hom =
        u.fst.1.fiber.obj.of.obj.map ≫ pullback.fst V.structureMap u.fst.1.base.hom)
      (_hmark : ∀ k : Fin 2,
        eqToHom u.fst.2.symm ≫ u.fst.1.fiber.obj.of.obj.curve.marking k ≫ φ.hom =
          eqToHom u'.fst.2.symm ≫ u'.fst.1.fiber.obj.of.obj.curve.marking k),
    Nonempty (u ≅ u') := by
  intro _ _ _ _ _ iP5 _ hiP5 X2 i2 _ X2Stack _ openMapXX M ev U T u u' hSnd hs φ hπ hf hmark
  obtain ⟨eFst⟩ := stableMapIso_of_totalIso V 2 β u.fst u'.fst hs φ hπ hmark hf
  have hEq : u.snd = u'.snd := pt_injective hSnd
  let eSnd : u.snd ≅ u'.snd := eqToIso hEq
  exact ⟨CategoricalPullback.mkIso eFst eSnd (w :=
    (HodgeAtoms.Stack.instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (yoneda.obj X2.left) (T := T)
      (((ev β).left.app ⟨op T⟩).toFunctor.obj u.fst)
      ((openMapXX.left.app ⟨op T⟩).toFunctor.obj u'.snd)).allEq _ _)⟩

end HodgeAtoms
