module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.closed_triangle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.closed_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

/-- The canonical descended cotangent comparison along a closed immersion
starts a distinguished tower triangle for the prescribed presentations. -/
theorem coneSpecialization_cotangentTriangle {U M S : StackInGroupoids.{0}}
    {p : M.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (hS : IsAlgebraicStack S)
    (i : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (hi : HodgeAtoms.Stack.IsClosedImmersion i)
    (e : i ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p) (D : RelativeDmCotangentPresentation q)
    (I : RelativeDmCotangentPresentation i) :
    ∃ (β : D.cotangentObject hU hS ⟶ I.cotangentObject hU hM.isAlgebraicStack)
      (δ : I.cotangentObject hU hM.isAlgebraicStack ⟶
        ((dmStackDerivedPullback i hM hU).obj (A.cotangentObject hM hS))⟦(1 : ℤ)⟧),
      Triangle.mk (RelativeDmCotangentDescent hM hU hS hS p q i (𝟙 _) e A D).val β δ ∈
        distTriang _ := by
  obtain ⟨C, P, hc, hb, he, hcart⟩ := relativeDmCotangentClosedBaseLift A i hi e
  obtain ⟨β, δ, ht⟩ := closedCotangentTriangle_of_cartesian hU hM hS i hi e A I C hc P hb he hcart
  let j := dmCotangentIdentitySquareIso hU hS q C D
  have eq : (RelativeDmCotangentDescent hM hU hS hS p q i (𝟙 _) e A C).val =
      P.cotangentMap hM hU hS hS :=
    (relativeDmCotangent_pasting hM hU hU hS hS hS i (𝟙 _) (𝟙 _) (𝟙 _)
      e ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q).trans
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm) A C C).2.2 P
  have w := relativeDmCotangentDescent_comp_identitySquareIso hM hU hS hS p q i (𝟙 _) e A C D
  rw [eq] at w
  refine ⟨j.inv ≫ β, δ, isomorphic_distinguished _ ht _ (Triangle.isoMk
    (Triangle.mk (P.cotangentMap hM hU hS hS) β δ)
    (Triangle.mk (RelativeDmCotangentDescent hM hU hS hS p q i (𝟙 _) e A D).val (j.inv ≫ β) δ)
    (Iso.refl _) j (Iso.refl _) ?_ ?_ ?_).symm⟩
  · exact w.trans (Category.id_comp _).symm
  · exact (Category.comp_id β).trans (Iso.hom_inv_id_assoc j β).symm
  · simp

end HodgeAtoms
