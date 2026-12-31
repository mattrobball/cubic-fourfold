module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_arrow

/-!
# The isomorphism given by a lift of a truncated arrow

An obstruction theory lifting the restriction of a truncated arrow has resolution complex
isomorphic to the derived pullback of the source complex, compatibly with the arrows.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- A theory which lifts the restriction of a truncated arrow, with the restriction written out. -/
theorem LiftsTruncatedArrow.exists_iso {S : Scheme.{0}} {L F : StackInGroupoids.{0}}
    {hL : IsDeligneMumford L} {hF : IsDeligneMumford F} {hS : IsAlgebraicStack (schemeStack S)}
    {l : StackInGroupoids.Hom L (schemeStack S)} {f : StackInGroupoids.Hom F (schemeStack S)}
    {j : StackInGroupoids.Hom F L}
    {cj : (j ≫ l : F.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      f ≫ 𝟙 (schemeStack S).toSchPseudofunctor}
    {B : RelativeDmCotangentPresentation l}
    {M : DerivedCategory (DifferentialStackModules L)}
    {φ : M ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (B.cotangentObject hL hS)}
    {E : RelativePerfectObstructionTheory f hF hS} (h : LiftsTruncatedArrow hL hF hS j cj B φ E) :
    ∃ κ : DerivedCategory.Q.obj E.resolution ≅ (dmStackDerivedPullback j hL hF).obj M,
      κ.hom ≫ dmTruncatedPullback j hL hF φ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map
          (RelativeDmCotangentDescent hL hF hS hS l f j (𝟙 (schemeStack S).toSchPseudofunctor) cj B
            E.presentation).val =
        E.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ := by
  obtain ⟨κ, hκ⟩ := (liftsTruncatedArrow_iff hL hF hS j cj B φ E).mp h
  exact ⟨κ, (congrArg (fun w => κ.hom ≫ w)
    (restrictTruncatedArrow_eq hL hF hS j cj B E.presentation φ)).symm.trans hκ⟩

end HodgeAtoms
