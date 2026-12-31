module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_resolution
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_resolution.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_eval
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_standard
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_independence
import Mathlib.Algebra.MvPolynomial.Equiv
import StacksFrontier.Cotangent.Triangle.KeyFact
import StacksFrontier.Cotangent.StandardResolutionIsResolution

public noncomputable section
open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe u
set_option backward.isDefEq.respectTransparency false


/-- The second tower stage is a resolution over the initial base, with both families
of variables retained. -/
theorem towerMiddleResolution {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R) :
    SectionwisePolynomialResolution (a ≫ b) (towerStages a b ⋙ towerRightAug a b) := by
  apply (sectionwisePolynomialResolution_iff _ _).mpr
  intro U F S W ε
  let T := (PresheafPolynomial.towerResolution A).obj (towerTarget a b)
  let V := (evaluation Eᵒᵖ CommRingCat.{u}).obj U
  let L := T.left ⋙ Arrow.leftFunc ⋙ Under.forget _ ⋙ V
  let Q := T.left ⋙ Arrow.rightFunc ⋙ Under.forget _ ⋙ V
  refine ⟨fun n => ?_, ?_⟩
  · rw [show n = Opposite.op (SimplexCategory.mk n.unop.len) by rw [SimplexCategory.mk_len]]
    generalize n.unop.len = d
    cases d with
    | zero =>
      refine ⟨(R.obj U ⊕ P.obj U), ⟨AlgEquiv.ofCommutes
        (MvPolynomial.sumAlgEquiv (A.obj U) (R.obj U) (P.obj U)).toRingEquiv ?_⟩⟩
      intro x
      exact MvPolynomial.sumAlgEquiv_C_inl _ _ _ x
    | succ d =>
      let m := Opposite.op (SimplexCategory.mk d)
      refine ⟨(Q.obj m ⊕ L.obj m), ⟨AlgEquiv.ofCommutes
        (MvPolynomial.sumAlgEquiv (A.obj U) (Q.obj m) (L.obj m)).toRingEquiv ?_⟩⟩
      intro x
      exact MvPolynomial.sumAlgEquiv_C_inl _ _ _ x
  let G := (Arrow.leftFunc ⋙ PresheafPolynomial.forgetFunctor A).prod'
    (Arrow.rightFunc ⋙ PresheafPolynomial.forgetFunctor A)
  have ed : Nonempty ((((SimplicialObject.Augmented.whiskering _ _).obj G).obj T).ExtraDegeneracy) := by
    obtain ⟨_, adj, ha⟩ := towerResolution_adjunction A
    unfold T
    rw [ha]
    exact ⟨adj.resolutionExtraDegeneracy _⟩
  obtain ⟨d⟩ := ed
  let dr := d.map (CategoryTheory.Prod.snd _ _ ⋙ (evaluation _ _).obj U)
  let z := Functor.whiskerRight ε (Stacks.CommAlgCat.forgetAlgToAddCommGrp (A.obj U))
  have hz : QuasiIso ((AlgebraicTopology.alternatingFaceMapComplex _).map z) := by
    apply Stacks.AlgebraicTopology.quasiIso_alternatingFaceMapComplex_map_of_homotopyEquivalences_forget
    refine ⟨dr.section_, .rel _ _ ⟨dr.homotopy⟩, ?_⟩
    exact dr.section_comp_hom.symm ▸ Relation.EqvGen.refl _
  refine Stacks.CategoryTheory.SimplicialObject.trivialKanFibrations_whiskerRight_forget_of_surjective_of_quasiIso z ?_
  intro n y
  exact ⟨dr.section_.app n y, ConcreteCategory.congr_hom (dr.section_app_comp_hom_app n) y⟩

/-- The middle comparison is a quasi-isomorphism by sectionwise resolution independence. -/
theorem towerMiddleCochainMap_quasiIso_of_resolution {E : Type u} [SmallCategory E]
    {J : GrothendieckTopology E} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A P R : Sheaf J CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R)
    (c : towerStages a.hom b.hom ⋙ towerRightAug a.hom b.hom ⟶
      presheafCotangentAugmentedStages (a.hom ≫ b.hom)) :
    QuasiIso (towerMiddleCochainMap.{u} a b c) := by
  exact towerCochainFunctor_quasiIso_of_eval R _
    (presheafResolutionComparison _ (towerMiddleResolution a.hom b.hom)
      (standardSectionwiseResolution _) c)

end HodgeAtoms.Stack
