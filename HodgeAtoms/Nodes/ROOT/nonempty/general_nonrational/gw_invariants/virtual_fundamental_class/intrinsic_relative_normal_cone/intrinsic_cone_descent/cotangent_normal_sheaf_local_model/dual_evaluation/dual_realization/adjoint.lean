module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.natural

/-! # The realization of the derived dual and maps out of a pulled back complex -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Limits (IsZero)
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms.Stack

universe w

/-- Rearrangement for `derivedDualEvaluation_comp_pre`. -/
private theorem adjoint_glue {A : Type*} [Category* A] [MonoidalCategory A] [MonoidalClosed A]
    {M M₁ M' X Y Z : A} {b : M ⟶ M₁} {k : M₁ ⟶ M'} {δ : M ⟶ M'} (h₁ : b ≫ k = δ)
    {e : M ⟶ (ihom Z).obj (𝟙_ A)} {e' : M' ⟶ (ihom Y).obj (𝟙_ A)} {q : Y ⟶ Z}
    (h₂ : δ ≫ e' = e ≫ (pre q).app (𝟙_ A)) (c : X ⟶ Y) :
    e ≫ (pre (c ≫ q)).app (𝟙_ A) = b ≫ k ≫ e' ≫ (pre c).app (𝟙_ A) := by
  rw [reassoc_of% h₁, reassoc_of% h₂, pre_map, NatTrans.comp_app]

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- Let `φ` be a map from the termwise pullback of `A` to `P`, and let `β` be a map from the signed
dual of `P` to the pullback of the signed dual of `A` which corresponds to the dual of `φ`. Then the
evaluation map of `P` followed by the dual of the map from the derived pullback of `A` to `P` given
by `φ` is `β` followed by the realization of the derived dual for `A`. -/
theorem derivedDualEvaluation_comp_pre [(modulePullback R S g).Additive]
    {A : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ}
    {P : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ}
    (φ : ((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj A ⟶ P)
    (β : (sheafCochainDual S).obj (op P) ⟶
      ((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((sheafCochainDual R).obj (op A)))
    (hβ : β ≫ pullbackCochainDualComparison R S g A = (sheafCochainDual S).map φ.op) :
    letI := derived_monoidal_structure S
    letI := (derivedSheafMonoidalClosed S).some
    derivedDualEvaluation S P ≫
        (pre ((ringedToposPullbackCochainComparison R S g).app A ≫
          DerivedCategory.Q.map φ)).app (𝟙_ _) =
      DerivedCategory.Q.map β ≫ pullbackDualRealization R S g A := by
  let _ := derived_monoidal_structure S
  let _ := (derivedSheafMonoidalClosed S).some
  rw [pullbackDualRealization_eq]
  exact adjoint_glue ((DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map hβ))
    (isDerivedCochainDualEvaluation_naturality S φ _
      (isDerivedCochainDualEvaluation_derivedDualEvaluation S _) _
      (isDerivedCochainDualEvaluation_derivedDualEvaluation S _)) _

/-- Rearrangement for `evaluation_comp_pre_comparison`. -/
private theorem chart_map_glue {A : Type*} [Category* A] [MonoidalCategory A] [MonoidalClosed A]
    {N M M₁ X X' Y Z : A} {i : N ⟶ M} {e e₀ : M ⟶ (ihom Z).obj (𝟙_ A)} (he : e = e₀)
    {b : M ⟶ M₁} {r : M₁ ⟶ (ihom X).obj (𝟙_ A)} {x : X ⟶ X'} {c' : X' ⟶ Y} {k : Y ⟶ Z}
    {t : X ⟶ Z} (hx : x ≫ c' ≫ k = t) (h : e₀ ≫ (pre t).app (𝟙_ A) = b ≫ r)
    {ib : N ⟶ M₁} (hib : i ≫ b = ib) :
    (i ≫ e ≫ (pre (c' ≫ k)).app (𝟙_ A)) ≫ (pre x).app (𝟙_ A) = ib ≫ r := by
  have h₅ : (pre (c' ≫ k)).app (𝟙_ A) ≫ (pre x).app (𝟙_ A) = (pre t).app (𝟙_ A) := by
    rw [← hx, pre_map x, NatTrans.comp_app]
  rw [← hib, Category.assoc, Category.assoc, Category.assoc, h₅, he, h]

/-- The derived pullback of a map of complexes, followed by the comparison with the termwise pullback
and a map out of it, is the comparison followed by the composite of the termwise maps. -/
private theorem comparison_natural_comp {A A' B B' : Type*} [Category* A] [Category* A']
    [Category* B] [Category* B'] {Q : A ⥤ B'} {L : B' ⥤ B} {F : A ⥤ A'} {Q' : A' ⥤ B}
    (c : Q ⋙ L ⟶ F ⋙ Q') {X Y : A} {Z : A'} (f : X ⟶ Y) (k : F.obj Y ⟶ Z) :
    L.map (Q.map f) ≫ c.app Y ≫ Q'.map k = c.app X ≫ Q'.map (F.map f ≫ k) := by
  rw [Q'.map_comp]
  exact c.naturality_assoc f _

/-- Let `κ` be a map from the termwise pullback of a complex `B` to `P`, `f` a map from `A` to `B`, and
`β` a map from the signed dual of `P` to the pullback of the signed dual of `A` which corresponds to
the dual of the composite of `f` and `κ`. Then the map from a complex `N` to the derived dual of the
derived pullback of `B` given by a map `i` to the signed dual of `P`, the evaluation map of `P` and the
dual of `κ`, followed by the dual of the derived pullback of `f`, is `i` followed by `β` and by the
realization of the derived dual for `A`. -/
theorem evaluation_comp_pre_comparison [(modulePullback R S g).Additive]
    {A B : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ}
    {P N : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ}
    (κ : ((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj B ⟶ P)
    (i : N ⟶ (sheafCochainDual S).obj (op P)) :
    letI := derived_monoidal_structure S
    letI := (derivedSheafMonoidalClosed S).some
    ∀ (e : DerivedCategory.Q.obj ((sheafCochainDual S).obj (op P)) ⟶
        (ihom (DerivedCategory.Q.obj P)).obj (𝟙_ _)) (_ : isDerivedCochainDualEvaluation S P e)
      (f : A ⟶ B) (β : (sheafCochainDual S).obj (op P) ⟶
        ((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R).obj (op A)))
      (_ : β ≫ pullbackCochainDualComparison R S g A = (sheafCochainDual S).map
        (((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫ κ).op),
      (DerivedCategory.Q.map i ≫ e ≫ (pre ((ringedToposPullbackCochainComparison R S g).app B ≫
          DerivedCategory.Q.map κ)).app (𝟙_ _)) ≫
          (pre ((ringedToposTotalLeftPullback R S g).map (DerivedCategory.Q.map f))).app (𝟙_ _) =
        DerivedCategory.Q.map (i ≫ β) ≫ pullbackDualRealization R S g A := by
  let _ := derived_monoidal_structure S
  let _ := (derivedSheafMonoidalClosed S).some
  intro e he f β hβ
  exact chart_map_glue
    (isDerivedCochainDualEvaluation_unique S P e _ he
      (isDerivedCochainDualEvaluation_derivedDualEvaluation S P))
    (comparison_natural_comp (ringedToposPullbackCochainComparison R S g) f κ)
    (derivedDualEvaluation_comp_pre R S g _ β hβ) (DerivedCategory.Q.map_comp _ _).symm

end HodgeAtoms.Stack
