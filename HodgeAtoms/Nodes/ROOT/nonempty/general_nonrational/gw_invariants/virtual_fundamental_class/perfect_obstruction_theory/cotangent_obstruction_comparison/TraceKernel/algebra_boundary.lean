module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.quotient_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.smooth_boundary
public section

open CategoryTheory Limits HomologicalComplex
open Stacks.AlgebraicGeometry.RingedSpaceThickening
open Stacks.Deformation Stacks.Deformation.AlgebraExtension
open Stacks.SheafOfModules (presentation presentationConormalSequence)

namespace HodgeAtoms.Stack

open Stacks.Sites.FreeAlgebra Stacks.Sites.Conormal
open Stacks.CategoryTheory.Sheaf (canonicalNaiveComparison)
open TauCeti.SheafOfModules (ringCatSheaf)
universe u

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from the full project complex takes the extension
class to the boundary of the pushout of the conormal sequence, after
augmentation. The quotient is identified on all polynomial sections. -/
theorem traceKernel_algebra_boundary
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] [HasWeakSheafify J CommRingCat.{u}]
    [J.WEqualsLocallyBijective CommRingCat.{u}] [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A O : Sheaf J CommRingCat.{u}} {a : A ⟶ O}
    [hd : HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf O))]
    {M : SheafOfModules.{u} (Stacks.Sheaves.Differentials.underlyingRingSheaf O)}
    {E : Cᵒᵖ ⥤ Type u} {α : E ⟶ Stacks.Sites.FreeAlgebra.underlyingPresheaf J O}
    [Presheaf.IsLocallySurjective J (presentation J A O a E α).hom]
    {P : AlgebraExtension a M} (β : GeneratorLift α P)
    (hz : kernel.ι (presentationConormalSequence.{u,u,u,u} J A O a E α).f ≫
      β.conormalHom = 0) :
    let _ : HasDerivedCategory.{u} (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) := hd
    let T := presentationConormalSequence.{u,u,u,u} J A O a E α
    ∃ (X : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O))
      (i : tensorModule M ⟶ X) (b : T.X₂ ⟶ X) (p : X ⟶ T.X₃) (h₀ : i ≫ p = 0)
      (hs : (ShortComplex.mk i p h₀).ShortExact),
      IsPushout T.f β.conormalHom b i ∧ b ≫ p = T.g ∧
      ∃ e : T.X₃ ≅ (sheafDifferentialPair a).1,
      (∀ (U : Cᵒᵖ) (x : (freeAlgebraSheaf J A E).obj.obj U),
        e.hom.val.app U (T.g.val.app U
          (tensorDifferential.{u,u,u,u} J A _ O (freeAlgebraSheafCoefficientMap J A E)
            (presentation J A O a E α) U x)) =
          (sheafDifferentialPair a).2.d ((presentation J A O a E α).hom.app U x)) ∧
      ∀ (r : A ⟶ O) (h : r = a),
      let c := (cotangentComplexComparison_with_faces r).choose_spec.choose_spec.choose
      let N := Stacks.SheafOfModules.naiveCotangentComplex.{u,u,u,u} J A O
      DerivedCategory.Q.map (c.hom ≫ canonicalNaiveComparison.{u,u,u} J r) ≫
          DerivedCategory.Q.map (eqToHom (congrArg N h)) ≫ (-P.extClass) =
        -(DerivedCategory.Q.map (eqToHom (congrArg cotangentCochainComplexOfSheafMap h)) ≫
          DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique a).choose ≫
          (DerivedCategory.singleFunctor _ 0).map e.inv ≫ hs.singleδ) := by
  intro inst T
  obtain ⟨X,i,b,p,h₀,hs,H,hb,hδ⟩ := algebraExtension_boundary_of_presentation β hz
  obtain ⟨e,q,hπ,he,ha⟩ := traceKernel_quotient_augmentation a α
  refine ⟨X,i,b,p,h₀,hs,H,hb,e,he,?_⟩
  intro r h
  subst r
  intro c N
  rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.id_comp, Preadditive.comp_neg]
  apply congrArg Neg.neg
  let F := single (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) (ComplexShape.up ℤ) 0
  have hx : P.extClass = DerivedCategory.Q.map q ≫ hs.singleδ := by
    apply (cancel_epi (presentationTwoTermIso a E α).hom).mp
    rw [hδ, ← hπ, Functor.map_comp, Category.assoc]
    rfl
  rw [hx, ← ha]
  simp only [Functor.map_comp, Category.assoc]
  have hi : DerivedCategory.Q.map (F.map e.hom) ≫ (DerivedCategory.singleFunctor _ 0).map e.inv =
      𝟙 _ := (DerivedCategory.singleFunctor _ 0).mapIso e |>.hom_inv_id
  erw [← Category.assoc (DerivedCategory.Q.map (F.map e.hom)), hi, Category.id_comp]

end HodgeAtoms.Stack
