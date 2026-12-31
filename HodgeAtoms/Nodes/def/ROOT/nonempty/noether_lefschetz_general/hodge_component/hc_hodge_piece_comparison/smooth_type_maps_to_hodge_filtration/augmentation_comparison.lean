module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.HolomorphicDeRham
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.holomorphic_augmentation
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.presheaf_presentation
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.horizontal_compatibility
import Mathlib.CategoryTheory.Sites.LocallyBijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
public import Mathlib.Algebra.Category.Grp.Adjunctions

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory TopologicalSpace Opposite
open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower TauCeti.ComplexManifold

namespace HodgeAtoms

/-- The chart-evaluation identification of the holomorphic de Rham sheaf with the domain of
the native Dolbeault augmentation. The inclusion into smooth forms kills the vertical
differential and intertwines the horizontal differential with `∂`. -/
@[blueprint "holomorphic_de_rham_dolbeault_augmentation"]
theorem holomorphicDeRhamDolbeaultAugmentation
    (X : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)] :
    let Y := ComplexPoint X
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let I := sheafCompose J (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})
    let D := fun a => dolbeaultSheafComplex (E := Fin d → ℂ) Y a
    let G := fun a =>
      let B := holomorphicExteriorCotangentBundle d a (E := Fin d → ℂ) (by simp) Y
      let Z := B.1
      letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin d → ℂ)) ω := ⟨B.2.1⟩
      TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ)
        (⋀[ℂ]^a ((Fin d → ℂ) →L[ℂ] ℂ)) Z.Fiber
    ∃ (e : ∀ a, G a ⟶ (D a).X 0)
      (φ : ∀ a, holomorphicDeRhamSheaf X d a ≅ I.obj (G a)),
      (∀ a (U : Opens Y) (s : (G a).obj.obj (op U)) (x : U) (v : Fin a → (Fin d → ℂ)),
        ((e a).hom.app (op U) s).val.val x v = holomorphicFormValue d a Y U s x v) ∧
      let E := fun a => (φ a).hom ≫ I.map (e a)
      (∀ a, E a ≫ I.map ((D a).d 0 1) = 0) ∧
      (∀ a (U : Opens (TopCat.of Y)) (z : U)
        (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d (op U)) a)
        (y : Fin d → ℂ), y ∈ chartSectionDomain X d (op U) z.val →
        y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target →
          let s := ((holomorphicDeRhamSheafificationUnit X d).f a).app (op U)
            (Submodule.Quotient.mk θ)
          TauCeti.RoughForm.inChartAt (((E a).hom.app (op U) s).val.val) z y =
            (chartEvaluation X d (op U) z.val a θ y).restrictScalars ℝ) ∧
      (∀ a (U : Opens (TopCat.of Y)) (s : (holomorphicDeRhamSheaf X d a).obj.obj (op U)),
        ((E (a + 1)).hom.app (op U)
          ((holomorphicDeRhamSheafDifferential X d a).hom.app (op U) s)).val =
            (ofComplexManifold (Fin d → ℂ) U).del ((E a).hom.app (op U) s).val) := by
  intro Y J I D G
  have hNative (a : ℕ) : ∃ e : G a ⟶ (D a).X 0,
      (∀ (U : Opens Y) (s : (G a).obj.obj (op U)) (x : U) (v : Fin a → (Fin d → ℂ)),
        (e.hom.app (op U) s).val.val x v = holomorphicFormValue d a Y U s x v) ∧
      e ≫ (D a).d 0 1 = 0 := by
    obtain ⟨e, hEval, _, hKernel⟩ := dolbeaultHolomorphicAugmentation d a Y
    refine ⟨e, hEval, ?_⟩
    apply Sheaf.hom_ext
    ext U s
    exact (hKernel U.unop (e.hom.app U s)).2 ⟨s, rfl⟩
  choose e hEval hZero using hNative
  choose ρ hInj hSurj hChart using fun a =>
    holomorphicDeRhamPresheafPresentation X d a (e a) (hEval a)
  let f (a : ℕ) : holomorphicDeRhamSheaf X d a ⟶ I.obj (G a) :=
    ⟨sheafifyLift J (ρ a) (I.obj (G a)).property⟩
  have hfac (a : ℕ) :
      toSheafify J (holomorphicDeRhamPresheaf X d a) ≫ (f a).hom = ρ a :=
    toSheafify_sheafifyLift J (ρ a) (I.obj (G a)).property
  have hIso (a : ℕ) : IsIso (f a) := by
    apply (Sheaf.isLocallyBijective_iff_isIso (f a)).1
    constructor
    · change Presheaf.IsLocallyInjective J (f a).hom
      exact (Presheaf.comp_isLocallyInjective_iff J
        (toSheafify J (holomorphicDeRhamPresheaf X d a)) (f a).hom).1 (by
          rw [hfac a]
          exact hInj a)
    · change Presheaf.IsLocallySurjective J (f a).hom
      exact (Presheaf.comp_isLocallySurjective_iff J
        (toSheafify J (holomorphicDeRhamPresheaf X d a)) (f a).hom).1 (by
          rw [hfac a]
          exact hSurj a)
  let φ (a : ℕ) : holomorphicDeRhamSheaf X d a ≅ I.obj (G a) := by
    letI := hIso a
    exact asIso (f a)
  let E (a : ℕ) := (φ a).hom ≫ I.map (e a)
  refine ⟨e, φ, hEval, ?_, ?_⟩
  · have : I.PreservesZeroMorphisms := ⟨fun _ _ => by ext; rfl⟩
    intro a
    change E a ≫ I.map ((D a).d 0 1) = 0
    dsimp only [E]
    rw [Category.assoc, ← Functor.map_comp, hZero a, Functor.map_zero, Limits.comp_zero]
  · refine (fun h => ⟨h, holomorphicDeRhamDolbeaultHorizontal X d E h⟩) ?_
    intro a U z θ y hy hy'
    have hApp :
        (f a).hom.app (op U)
          (((holomorphicDeRhamSheafificationUnit X d).f a).app (op U)
            (Submodule.Quotient.mk θ)) = (ρ a).app (op U) (Submodule.Quotient.mk θ) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (hfac a) (op U))
        (Submodule.Quotient.mk θ)
    change TauCeti.RoughForm.inChartAt
      (((e a).hom.app (op U) ((f a).hom.app (op U)
        (((holomorphicDeRhamSheafificationUnit X d).f a).app (op U)
          (Submodule.Quotient.mk θ)))).val.val) z y = _
    rw [hApp]
    exact hChart a U z θ y hy hy'

end HodgeAtoms
