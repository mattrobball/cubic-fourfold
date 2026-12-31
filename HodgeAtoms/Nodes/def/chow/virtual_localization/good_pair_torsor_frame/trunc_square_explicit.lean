module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.trunc_square

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "tr(" Z ")" =>
  (DerivedCategory.TStructure.t (C := DifferentialStackModules Z)).truncGE (-1)
variable {S : Scheme.{u}} {X L F : StackInGroupoids.{u}}
  (hX : IsDeligneMumford X) (hL : IsDeligneMumford L) (hF : IsDeligneMumford F)
  (hS : IsAlgebraicStack (schemeStack S))
  {x : St X ⟶ St (schemeStack S)} {l : St L ⟶ St (schemeStack S)} {f : St F ⟶ St (schemeStack S)}
  (j : StackInGroupoids.Hom F L) (i : StackInGroupoids.Hom L X) (m : StackInGroupoids.Hom F X)
  (c : Cell(F, X; j.vcomp i, m))
  (ci : i ≫ x ≅ l ≫ 𝟙 (St (schemeStack S))) (cj : j ≫ l ≅ f ≫ 𝟙 (St (schemeStack S)))
  (cm : m ≫ x ≅ f ≫ 𝟙 (St (schemeStack S)))
  (A : RelativeDmCotangentPresentation x) (B : RelativeDmCotangentPresentation l)
  (C : RelativeDmCotangentPresentation f)

include cm in
/-- The comparison of two iterated pullbacks respects the truncated obstruction arrows, including
an identification of the intermediate obstruction complex on the first path. -/
theorem truncatedArrow_restrict_square_explicit {E : DerivedCategory (DifferentialStackModules X)}
    (φ : E ⟶ tr(X).obj (A.cotangentObject hX hS))
    {V : DerivedCategory (DifferentialStackModules L)}
    (e : V ≅ (@dmStackDerivedPullback X L i hX hL (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).obj E)
    {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
    {z : St Z ⟶ St (schemeStack S)} (D : RelativeDmCotangentPresentation z)
    (w : StackInGroupoids.Hom F Z) (g : StackInGroupoids.Hom Z X)
    (cg : g ≫ x ≅ z ≫ 𝟙 (St (schemeStack S))) (cw : w ≫ z ≅ f ≫ 𝟙 (St (schemeStack S)))
    (d : Cell(F, X; w.vcomp g, m)) :
    let left := restrictionComparison j i m c hX hL hF E ≪≫
      (@dmStackDerivedPullback L F j hL hF (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).mapIso e.symm
    let right := restrictionComparison w g m d hX hZ hF E
    let ψF := dmTruncatedPullback j hL hF (e.hom ≫ dmTruncatedPullback i hX hL φ ≫
        tr(L).map (RelativeDmCotangentDescent hX hL hS hS x l i (𝟙 (St (schemeStack S))) ci A B).val) ≫
      tr(F).map (RelativeDmCotangentDescent hL hF hS hS l f j (𝟙 (St (schemeStack S))) cj B C).val
    let ψZ := dmTruncatedPullback g hX hZ φ ≫
      tr(Z).map (RelativeDmCotangentDescent hX hZ hS hS x z g (𝟙 (St (schemeStack S))) cg A D).val
    let ψW := dmTruncatedPullback w hZ hF ψZ ≫
      tr(F).map (RelativeDmCotangentDescent hZ hF hS hS z f w (𝟙 (St (schemeStack S))) cw D C).val
    (left.symm ≪≫ right).hom ≫ ψW = ψF := by
  simpa only [restrictTruncatedArrow_eq] using
    truncatedArrow_restrict_square hX hL hF hS j i m c ci cj cm A B C φ e hZ D w g cg cw d

end HodgeAtoms
