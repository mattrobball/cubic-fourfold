module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
public import HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism.api

/-!
# Restricting truncated obstruction arrows

A morphism from a complex on `L` to the truncated cotangent complex restricts along a map `F ⟶ L`.
A full obstruction theory on `F` may lift the restriction.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "tr(" Z ")" =>
  (DerivedCategory.TStructure.t (C := DifferentialStackModules Z)).truncGE (-1)

variable {S : Scheme.{u}} {L F : StackInGroupoids.{u}} (hL : IsDeligneMumford L)
  (hF : IsDeligneMumford F) (hS : IsAlgebraicStack (schemeStack S))
  {l : StackInGroupoids.Hom L (schemeStack S)} {f : StackInGroupoids.Hom F (schemeStack S)}
  (j : StackInGroupoids.Hom F L) (cj : (j ≫ l : St F ⟶ St (schemeStack S)) ≅ f ≫ 𝟙 (St (schemeStack S)))
  (B : RelativeDmCotangentPresentation l) (C : RelativeDmCotangentPresentation f)
  {M : DerivedCategory (DifferentialStackModules L)} (φ : M ⟶ tr(L).obj (B.cotangentObject hL hS))

/-- The restriction to `F` of a morphism to the truncated cotangent complex of `L`. -/
noncomputable def restrictTruncatedArrow :
    (dmStackDerivedPullback j hL hF).obj M ⟶ tr(F).obj (C.cotangentObject hF hS) :=
  dmTruncatedPullback j hL hF φ ≫
    tr(F).map (RelativeDmCotangentDescent hL hF hS hS l f j (𝟙 (St (schemeStack S))) cj B C).val

/-- The defining equation of `restrictTruncatedArrow`. -/
theorem restrictTruncatedArrow_eq : restrictTruncatedArrow hL hF hS j cj B C φ =
    dmTruncatedPullback j hL hF φ ≫
      tr(F).map (RelativeDmCotangentDescent hL hF hS hS l f j (𝟙 (St (schemeStack S))) cj B C).val :=
  (rfl)

/-- The complex of the obstruction theory `E` is the restriction of `M`, and the truncation of its
morphism is the restriction of `φ`. -/
def LiftsTruncatedArrow (E : RelativePerfectObstructionTheory f hF hS) : Prop :=
  ∃ κ : DerivedCategory.Q.obj E.resolution ≅ (dmStackDerivedPullback j hL hF).obj M,
    κ.hom ≫ restrictTruncatedArrow hL hF hS j cj B E.presentation φ =
      E.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _

/-- The defining condition of `LiftsTruncatedArrow`. -/
theorem liftsTruncatedArrow_iff (E : RelativePerfectObstructionTheory f hF hS) :
    LiftsTruncatedArrow hL hF hS j cj B φ E ↔
      ∃ κ : DerivedCategory.Q.obj E.resolution ≅ (dmStackDerivedPullback j hL hF).obj M,
        κ.hom ≫ restrictTruncatedArrow hL hF hS j cj B E.presentation φ =
          E.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ :=
  (Iff.rfl)

/-- The obstruction theory of a two-term morphism whose truncation is the restriction of `φ` lifts
this restriction. -/
theorem liftsTruncatedArrow_of_twoTerm {N : DerivedCategory (DifferentialStackModules F)}
    (P : GlobalTwoTermPresentation F hF N) (φ' : N ⟶ C.cotangentObject hF hS)
    (κ : N ≅ (dmStackDerivedPullback j hL hF).obj M)
    (hκ : κ.hom ≫ restrictTruncatedArrow hL hF hS j cj B C φ =
      φ' ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _)
    (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ'))
    (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ')) :
    LiftsTruncatedArrow hL hF hS j cj B φ (relativeObstructionTheoryOfTwoTermMorphism hF hS C P φ') :=
  relativeObstructionTheoryOfTwoTermMorphism_induction hF hS C P φ'
    (fun A M' g => ∃ κ' : M' ≅ (dmStackDerivedPullback j hL hF).obj M,
      κ'.hom ≫ restrictTruncatedArrow hL hF hS j cj B A φ =
        g ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _)
    fun _ e => ⟨e ≪≫ κ, (Category.assoc _ _ _).trans
      ((congrArg (fun w => e.hom ≫ w) hκ).trans (Category.assoc _ _ _).symm)⟩

end HodgeAtoms
