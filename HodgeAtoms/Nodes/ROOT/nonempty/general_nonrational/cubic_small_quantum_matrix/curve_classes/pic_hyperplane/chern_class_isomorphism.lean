module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.analytic_picard_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.structure_sheaf_gaga
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import Mathlib.Data.Finsupp.Interval

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

attribute [local instance 2000] AlgebraicGeometry.ComplexPoint.complexHasExt

/-- For a smooth cubic fourfold, under the stated vanishings of the structure-sheaf
cohomology, the canonical integral first Chern class of an algebraic invertible sheaf
induces an isomorphism from the Picard group to integral singular cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism"]
theorem cubicFourfoldChernClassIsomorphism
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left := (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : IsProjective Y.hom := HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ComplexPoint.secondCountableTopology Y
    letI : T2Space (ComplexPoint Y) :=
      ComplexPoint.t2Space_of_pair_mem_affineOpen Y (fun z w =>
        ProjectiveSpace.Presentation.pair_mem_affineOpen
          (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.hom))) z w)
    Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (X := Y.left)
        (SheafOfModules.unit Y.left.ringCatSheaf) 1) →
    Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (X := Y.left)
        (SheafOfModules.unit Y.left.ringCatSheaf) 2) →
    ∃ e : TauCeti.AlgebraicGeometry.LineBundleClass Y.left ≃
        AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2,
      (∀ a b, e (a * b) = e a + e b) ∧
      ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left,
        e (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) =
          HodgeAtoms.algebraicLineBundleFirstChernClass Y 4 L := by
  intro Y hV1 hV2
  have : Smooth Y.hom := hSmooth
  have : AlgebraicGeometry.IsIntegral Y.left := (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  have : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  have : SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  have : SecondCountableTopology (ComplexPoint Y) := ComplexPoint.secondCountableTopology Y
  have : T2Space (ComplexPoint Y) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Y (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.hom))) z w)
  let Pic := TauCeti.AlgebraicGeometry.LineBundleClass Y.left
  let H2 := AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2
  let c : Pic → H2 := TauCeti.AlgebraicGeometry.LineBundleClass.lift
    (HodgeAtoms.algebraicLineBundleFirstChernClass Y 4)
    (fun _ _ h => HodgeAtoms.algebraicLineBundleFirstChernClass_of_iso Y 4 h)
  have hmk (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
      c (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) =
        HodgeAtoms.algebraicLineBundleFirstChernClass Y 4 L :=
    TauCeti.AlgebraicGeometry.LineBundleClass.lift_mk L
  have hmul (a b : Pic) : c (a * b) = c a + c b := by
    obtain ⟨L, rfl⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_surjective a
    obtain ⟨M, rfl⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_surjective b
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct, hmk, hmk, hmk]
    exact HodgeAtoms.algebraicLineBundleFirstChernClass_tensor Y 4 L M
  let S := HodgeAtoms.exponentialSequence 4 (ComplexPoint Y)
  obtain ⟨gaga1⟩ := HodgeAtoms.structureSheaf_gaga Y 4 1
  obtain ⟨gaga2⟩ := HodgeAtoms.structureSheaf_gaga Y 4 2
  have hO1 : Subsingleton (Sheaf.H.{0} S.X₂ 1) := gaga1.surjective.subsingleton
  have hO2 : Subsingleton (Sheaf.H.{0} S.X₂ 2) := gaga2.surjective.subsingleton
  let δ : Sheaf.H.{0} S.X₃ 1 →+ Sheaf.H.{0} S.X₁ 2 :=
    Sheaf.H.δ (HodgeAtoms.exponentialSequence_shortExact 4 (ComplexPoint Y)) 1 2 rfl
  have hδ : Function.Bijective δ :=
    Sheaf.H.δ_bijective (HodgeAtoms.exponentialSequence_shortExact 4 (ComplexPoint Y))
      1 2 rfl hO1 hO2
  let X := TopCat.of (ComplexPoint Y)
  let zCoefficients : AddCommGrpCat.of (ULift.{0} ℤ) ≅ AddCommGrpCat.of ℤ :=
    (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso
  let zIso := (TopCat.Sheaf.constantFunctor X).mapIso zCoefficients
  let zCoh := (Abelian.extFunctorObj ((TopCat.Sheaf.constantFunctor X).obj
    (AddCommGrpCat.of (ULift.{0} ℤ))) 2).mapIso zIso
  have hzCoh := ConcreteCategory.bijective_of_isIso zCoh.hom
  let compare := HodgeAtoms.SheafSingular.singularToConstantSheafCohomology 4 (ComplexPoint Y) 2
  have hcompare : Function.Bijective compare :=
    HodgeAtoms.SheafSingular.singularToConstantSheafCohomology_bijective 4 (ComplexPoint Y) 2
  let transition (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
      Sheaf.H.{0} S.X₃ 1 := by
    have : (HodgeAtoms.generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω :=
      (HodgeAtoms.algebraicLineBundleCore_isHolomorphic Y L).1 4
    exact HodgeAtoms.lineBundleClass 4 (ComplexPoint Y)
      (HodgeAtoms.generalAnalyticLineBundle Y L).Fiber
  have hfactor (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
      compare (c (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)) = zCoh.hom (δ (transition L)) := by
    rw [hmk]
    unfold HodgeAtoms.algebraicLineBundleFirstChernClass HodgeAtoms.integralFirstChernClass
    dsimp only
    set_option maxRecDepth 2048 in
      exact (AddEquiv.ofBijective compare hcompare).apply_symm_apply
        (zCoh.hom (δ (transition L)))
  have hinj : Function.Injective c := by
    intro a b hab
    obtain ⟨L, rfl⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_surjective a
    obtain ⟨M, rfl⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_surjective b
    have h := congrArg compare hab
    rw [hfactor, hfactor] at h
    exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
      (HodgeAtoms.algebraicLineBundle_iso_of_transitionClass_eq Y 4 L M
        (hδ.injective (hzCoh.injective h)))
  have hsurj : Function.Surjective c := by
    intro x
    obtain ⟨z, hz⟩ := hzCoh.surjective (compare x)
    obtain ⟨ξ, hξ⟩ := hδ.surjective z
    have hY : «def.projective_variety» Y.left Y.hom := ⟨inferInstance, inferInstance⟩
    obtain ⟨L, hL⟩ := HodgeAtoms.exists_invertibleSheaf_firstChernClass_eq_connecting Y 4 hY ξ
    refine ⟨TauCeti.AlgebraicGeometry.LineBundleClass.mk L, hcompare.injective ?_⟩
    rw [hmk]
    exact (show compare (HodgeAtoms.algebraicLineBundleFirstChernClass Y 4 L) = zCoh.hom (δ ξ)
      from hL).trans ((congrArg zCoh.hom hξ).trans hz)
  exact ⟨Equiv.ofBijective c ⟨hinj, hsurj⟩, hmul, hmk⟩

end
