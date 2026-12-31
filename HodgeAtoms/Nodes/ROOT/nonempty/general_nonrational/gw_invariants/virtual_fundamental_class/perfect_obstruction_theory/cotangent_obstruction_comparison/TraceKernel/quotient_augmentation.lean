module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.quotient_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public section

open CategoryTheory Limits HomologicalComplex Opposite
open Stacks.SheafOfModules Stacks.Sites.FreeAlgebra Stacks.Sites.Conormal
open Stacks.AlgebraicGeometry.SheafOfModules (moduleOfDifferentialsOfSite universalDerivationOfSite)
open Stacks.CategoryTheory.Sheaf (canonicalTensorDifferentialSections)

open Simplicial Stacks.CategoryTheory.Sheaf
namespace HodgeAtoms.Stack
universe u

open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.AlgebraicGeometry.SheafOfModules (existsUnique_descDerivation)

set_option backward.isDefEq.respectTransparency false in
/-- The two universal derivations agree under the unique map they induce. -/
theorem traceKernel_differentials_iso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} (a : A ⟶ B) :
    ∃ i : moduleOfDifferentialsOfSite.{u,u,u,u} A B a ≅ (sheafDifferentialPair a).1,
      (universalDerivationOfSite.{u,u,u,u} A B a).postcomp i.hom.val =
        (sheafDifferentialPair a).2 := by
  let D := universalDerivationOfSite.{u,u,u,u} A B a
  let P := sheafDifferentialPair a
  obtain ⟨i, hi, _⟩ := existsUnique_descDerivation.{u,u,u,u} A B a P.1 P.2
  obtain ⟨j, hj⟩ := (sheafDifferentialPair_universal a _).surjective D
  change P.2.postcomp j.val = D at hj
  change D.postcomp i.val = P.2 at hi
  refine ⟨⟨i, j, ?_, ?_⟩, hi⟩
  · apply (existsUnique_descDerivation.{u,u,u,u} A B a _ D).unique
    · exact (congrArg (fun z => z.postcomp j.val) hi).trans hj
    · rfl
  · apply (sheafDifferentialPair_universal a _).injective
    exact (congrArg (fun z => z.postcomp i.val) hj).trans hi

set_option backward.isDefEq.respectTransparency false in
/-- Comparison with the presentation quotient recovers precisely the
project augmentation to the sheaf of differentials. -/
theorem traceKernel_quotient_augmentation
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J CommRingCat.{u}]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} (a : A ⟶ B)
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf B))]
    {E : CategoryTheory.Functor Cᵒᵖ (Type u)} (α : E ⟶ underlyingPresheaf J B)
    [Presheaf.IsLocallySurjective J (presentation J A B a E α).hom] :
    let T := presentationConormalSequence.{u,u,u,u} J A B a E α
    let L := Stacks.SheafOfModules.naiveCotangentComplex.{u,u,u,u} J A B a
    let F := single (SheafOfModules.{u} (Tensor.ringSheaf B)) (ComplexShape.up ℤ) 0
    let π := mkHomFromDouble (f := T.f) (hi₀₁ := Stacks.ComplexShape.upIntRelNegOneZero)
      (by decide : (-1 : ℤ) ≠ 0)
      (0 : T.X₁ ⟶ (F.obj T.X₃).X (-1))
      (T.g ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 T.X₃).inv)
      (by rw [zero_comp, ← Category.assoc, T.zero, zero_comp])
      (fun k _ => by rw [single_obj_d, comp_zero])
    let c := (cotangentComplexComparison_with_faces a).choose_spec.choose_spec.choose
    ∃ (e : T.X₃ ≅ (sheafDifferentialPair a).1) (q : L ⟶ F.obj T.X₃),
      naiveCotangentComplexComparison.{u,u,u,u} J A B a E α ≫ q = π ∧
      (∀ (U : Cᵒᵖ) (x : (freeAlgebraSheaf J A E).obj.obj U),
        e.hom.val.app U (T.g.val.app U
          (tensorDifferential.{u,u,u,u} J A _ B (freeAlgebraSheafCoefficientMap J A E)
            (presentation J A B a E α) U x)) =
          (sheafDifferentialPair a).2.d ((presentation J A B a E α).hom.app U x)) ∧
      (c.hom ≫ canonicalNaiveComparison.{u,u,u} J a) ≫ q ≫ F.map e.hom =
        (cotangentDegreeZeroAugmentation_existsUnique a).choose := by
  intro T L F π c
  obtain ⟨v, q, hπ, htv, hv⟩ := traceKernel_quotient_generator a α
  obtain ⟨i, hi⟩ := traceKernel_differentials_iso a
  refine ⟨v ≪≫ i, q, hπ, ?_, (cotangentDegreeZeroAugmentation_existsUnique a).choose_spec.2.2 _ ?_⟩
  · intro U x
    exact (congrArg (fun z => i.hom.val.app U z) (htv U x)).trans
      (congrArg (fun z => z.d (X := U) ((presentation J A B a E α).hom.app U x)) hi)
  intro V x
  have hd := congrArg (fun z => z.d (X := op V) x) hi
  have hh := (congrArg (fun z => i.hom.val.app (op V) z) (hv V x)).trans hd
  dsimp only
  simp only [comp_f, F, single_map_f_self]
  simp only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact hh

end HodgeAtoms.Stack
