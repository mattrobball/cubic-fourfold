module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.canonical_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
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
and the normalized comparison to the immersion cotangent complex are the
first two arrows of a distinguished triangle for the prescribed presentations. -/
theorem coneSpecialization_canonicalTriangle {U M S : StackInGroupoids.{0}}
    {p : M.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (hS : IsAlgebraicStack S)
    (i : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (hi : HodgeAtoms.Stack.IsClosedImmersion i)
    (e : i ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p) (D : RelativeDmCotangentPresentation q)
    (I : RelativeDmCotangentPresentation i) :
    let e' : 𝟙 U.toSchPseudofunctor ≫ q ≅ i ≫ p := λ_ q ≪≫ (ρ_ q).symm ≪≫ e.symm
    let e₀ : 𝟙 U.toSchPseudofunctor ≫ q ≅ q ≫ 𝟙 S.toSchPseudofunctor := λ_ q ≪≫ (ρ_ q).symm
    ∃ (β : D.cotangentObject hU hS ⟶ I.cotangentObject hU hM.isAlgebraicStack)
      (δ : I.cotangentObject hU hM.isAlgebraicStack ⟶
        ((dmStackDerivedPullback i hM hU).obj (A.cotangentObject hM hS))⟦(1 : ℤ)⟧),
      Triangle.mk (RelativeDmCotangentDescent hM hU hS hS p q i (𝟙 _) e A D).val β δ ∈
        distTriang _ ∧
      (RelativeDmCotangentDescent hU hU hS hS q q (𝟙 _) (𝟙 _) e₀ D D).val ≫ β =
        (RelativeDmCotangentDescent hU hU hS hM.isAlgebraicStack q i (𝟙 _) p e' D I).val := by
  intro e' e₀
  obtain ⟨B,J,δ,ht⟩ := closedCotangentTriangle_canonical hU hM hS i hi (e ≪≫ ρ_ q) A
  have hcell : (e ≪≫ ρ_ q) ≪≫ (ρ_ q).symm = e := by simp
  rw [hcell] at ht
  let j := dmCotangentIdentitySquareIso hU hS q B D
  let k := dmCotangentIdentitySquareIso hU hM.isAlgebraicStack i J I
  let b (X : RelativeDmCotangentPresentation q) (Y : RelativeDmCotangentPresentation i) :=
    (dmDerivedPullbackIdentityIso U hU).inv.app (X.cotangentObject hU hS) ≫
      (RelativeDmCotangentDescent hU hU hS hM.isAlgebraicStack q i (𝟙 _) p e' X Y).val
  have hid (X : RelativeDmCotangentPresentation q) :=
    (relativeDmCotangent_pasting hU hU hU hS hS hS (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) e₀ e₀ X X X).1
  have hleft := relativeDmCotangentDescent_comp_identitySquareIso hM hU hS hS p q i (𝟙 _) e A B D
  have hright := relativeDmCotangentDescent_comp_identitySquareIso hU hU hS hM.isAlgebraicStack
    q i (𝟙 _) p e' B J I
  have hl := (relativeDmCotangentDescent_comp_rightId hU hU hS hS hM.isAlgebraicStack
    (A := B) (B := B) (C := I) (e := e₀) (e' := e')).trans
    (relativeDmCotangentDescent_comp_rightId hU hU hS hS hM.isAlgebraicStack
      (A := B) (B := D) (C := I) (e := e₀) (e' := e')).symm
  have hb : b B J ≫ k.hom = j.hom ≫ b D I := by
    change b B J ≫ k.hom = ((dmDerivedPullbackIdentityIso U hU).inv.app _ ≫
      (RelativeDmCotangentDescent hU hU hS hS q q (𝟙 _) (𝟙 _) e₀ B D).val) ≫ b D I
    dsimp only [b,k]
    rw [Category.assoc, hright, Category.assoc, ← hl, hid B, Iso.inv_hom_id_app_assoc]
  let l (X : RelativeDmCotangentPresentation q) :=
    (RelativeDmCotangentDescent hM hU hS hS p q i (𝟙 _) e A X).val
  refine ⟨b D I, k.inv ≫ δ, isomorphic_distinguished _ ht _ (Triangle.isoMk
    (Triangle.mk (l B) (b B J) δ) (Triangle.mk (l D) (b D I) (k.inv ≫ δ))
    (Iso.refl _) j k ?_ hb ?_).symm, ?_⟩
  · exact hleft.trans (Category.id_comp _).symm
  · simp
  · dsimp only [b]
    rw [hid D, Iso.hom_inv_id_app_assoc]

end HodgeAtoms
