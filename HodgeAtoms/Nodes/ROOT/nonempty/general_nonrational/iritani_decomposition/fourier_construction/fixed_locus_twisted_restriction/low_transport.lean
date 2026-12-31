module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_descent_low_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import Mathlib.Tactic.CategoryTheory.Bicategory.PureCoherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.low_tower

public section
namespace HodgeAtoms
open CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- Transport one descended cotangent comparison along source and structure
2-cells: postcomposition with the identity-square descent iso for the changed
structure map agrees, up to the derived-pullback comparison of the source
2-cell, with the descended comparison for the changed square. -/
theorem bigJFixed_low_descent_transport
    {W X A D : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hX : IsDeligneMumford X)
    (hA : IsAlgebraicStack A) (hD : IsAlgebraicStack D)
    (p : St X ⟶ St A) (k k' : St W ⟶ St D)
    (x x' : St W ⟶ St X) (u : St D ⟶ St A)
    (e : x ≫ p ≅ k ≫ u) (e' : x' ≫ p ≅ k' ≫ u)
    (a : x ≅ x') (b : k ≅ k')
    (he : a.hom ▷ p ≫ e'.hom = e.hom ≫ b.hom ▷ u)
    (P : RelativeDmCotangentPresentation p)
    (L : RelativeDmCotangentPresentation k) (L' : RelativeDmCotangentPresentation k') :
    let γ := (RelativeDmCotangentDescent hW hW hD hD k k' (𝟙 (St W)) (𝟙 (St D))
      ((Bicategory.leftUnitor (a := St W) (b := St D) k) ≪≫ b ≪≫ (Bicategory.rightUnitor (a := St W) (b := St D) k').symm) L L').val
    let θ := (dmDerivedPullbackIdentityIso W hW).inv.app
      (L.cotangentObject hW hD) ≫ γ
    IsIso θ ∧
      (dmEtaleDerivedTwoMorphism hX hW a).hom.app (P.cotangentObject hX hA) ≫
          (RelativeDmCotangentDescent hX hW hA hD p k' x' u e' P L').val =
        (RelativeDmCotangentDescent hX hW hA hD p k x u e P L).val ≫ θ := by
  intro γ θ
  have hγ : IsIso γ := by
    exact HodgeAtoms.Stack.isIso_relativeDmCotangentDescent_of_equiv
      hW hW hD hD k k' (𝟙 (St W)) (StackInGroupoids.Hom.isFiberwiseEquiv_id W)
      (𝟙 (St D)) (StackInGroupoids.Hom.isFiberwiseEquiv_id D) ((Bicategory.leftUnitor (a := St W) (b := St D) k) ≪≫ b ≪≫ (Bicategory.rightUnitor (a := St W) (b := St D) k').symm) L L'
  have hθ : IsIso θ := by
    haveI := hγ
    infer_instance
  refine ⟨hθ, ?_⟩
  -- The pasted cell from composing the square `e` with the identity square `cellb`.
  set cellpaste : ((𝟙 (St W)) ≫ x) ≫ p ≅ k' ≫ ((𝟙 (St D)) ≫ u) :=
    Bicategory.associator (a := St W) (b := St W) (c := St X) (d := St A)
        (𝟙 (St W)) x p ≪≫
      Bicategory.whiskerLeftIso (a := St W) (b := St W) (c := St A) (𝟙 (St W)) e ≪≫
      (Bicategory.associator (a := St W) (b := St W) (c := St D) (d := St A)
        (𝟙 (St W)) k u).symm ≪≫
      Bicategory.whiskerRightIso (a := St W) (b := St D) (c := St A) ((Bicategory.leftUnitor (a := St W) (b := St D) k) ≪≫ b ≪≫ (Bicategory.rightUnitor (a := St W) (b := St D) k').symm) u ≪≫
      Bicategory.associator (a := St W) (b := St D) (c := St D) (d := St A)
        k' (𝟙 (St D)) u with hcellpaste
  have hpaste : (RelativeDmCotangentDescent hX hW hA hD p k x u e P L).val ≫
        (dmDerivedPullbackIdentityIso W hW).inv.app (L.cotangentObject hW hD) ≫ γ =
      (dmEtaleDerivedTwoMorphism hX hW
          (Bicategory.leftUnitor (a := St W) (b := St X) x)).inv.app
          (P.cotangentObject hX hA) ≫
        (RelativeDmCotangentDescent hX hW hA hD p k' ((𝟙 (St W)) ≫ x)
          ((𝟙 (St D)) ≫ u) cellpaste P L').val :=
    relativeDmCotangentDescent_comp_rightId hX hW hA hD hD
      (f := p) (f' := k) (f'' := k') (g := x) (h := u) (e := e)
      (h' := 𝟙 (St D)) (e' := ((Bicategory.leftUnitor (a := St W) (b := St D) k) ≪≫ b ≪≫ (Bicategory.rightUnitor (a := St W) (b := St D) k').symm)) (A := P) (B := L) (C := L')
  have hcompat : Bicategory.whiskerRightIso
        ((Bicategory.leftUnitor (a := St W) (b := St X) x) ≪≫ a) p ≪≫ e' =
      cellpaste ≪≫ Bicategory.whiskerLeftIso (a := St W) (b := St D) (c := St A)
        k' (Bicategory.leftUnitor (a := St D) (b := St A) u) := by
    rw [hcellpaste]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.comp_whiskerRight,
      Category.assoc]
    rw [he]
    bicategory
  have htrans : (RelativeDmCotangentDescent hX hW hA hD p k' x' u e' P L').val =
      (dmEtaleDerivedTwoMorphism hX hW
          ((Bicategory.leftUnitor (a := St W) (b := St X) x) ≪≫ a)).inv.app
          (P.cotangentObject hX hA) ≫
        (RelativeDmCotangentDescent hX hW hA hD p k' ((𝟙 (St W)) ≫ x)
          ((𝟙 (St D)) ≫ u) cellpaste P L').val :=
    relativeDmCotangentDescent_val_transport hX hW hA hD
      (f := p) (f' := k') (A := P) (A' := L')
      (g₁ := (𝟙 (St W)) ≫ x) (g₂ := x') (h₁ := (𝟙 (St D)) ≫ u) (h₂ := u)
      (e₁ := cellpaste) (e₂ := e')
      ((Bicategory.leftUnitor (a := St W) (b := St X) x) ≪≫ a)
      (Bicategory.leftUnitor (a := St D) (b := St A) u) hcompat
  have hkey : (dmEtaleDerivedTwoMorphism hX hW a).hom.app
        (P.cotangentObject hX hA) ≫
      (dmEtaleDerivedTwoMorphism hX hW
          ((Bicategory.leftUnitor (a := St W) (b := St X) x) ≪≫ a)).inv.app
          (P.cotangentObject hX hA) =
      (dmEtaleDerivedTwoMorphism hX hW
          (Bicategory.leftUnitor (a := St W) (b := St X) x)).inv.app
          (P.cotangentObject hX hA) := by
    rw [← cancel_epi ((dmEtaleDerivedTwoMorphism hX hW
      (Bicategory.leftUnitor (a := St W) (b := St X) x)).hom.app
        (P.cotangentObject hX hA))]
    simp only [← Category.assoc]
    rw [← dmEtaleDerivedTwoMorphism_trans_app hX hW
      (Bicategory.leftUnitor (a := St W) (b := St X) x) a,
      Iso.hom_inv_id_app, Iso.hom_inv_id_app]
  calc (dmEtaleDerivedTwoMorphism hX hW a).hom.app (P.cotangentObject hX hA) ≫
          (RelativeDmCotangentDescent hX hW hA hD p k' x' u e' P L').val
      = (dmEtaleDerivedTwoMorphism hX hW
            (Bicategory.leftUnitor (a := St W) (b := St X) x)).inv.app
            (P.cotangentObject hX hA) ≫
          (RelativeDmCotangentDescent hX hW hA hD p k' ((𝟙 (St W)) ≫ x)
            ((𝟙 (St D)) ≫ u) cellpaste P L').val := by
        rw [htrans, ← Category.assoc, hkey]
    _ = (RelativeDmCotangentDescent hX hW hA hD p k x u e P L).val ≫ θ := by
        rw [← hpaste]

set_option backward.isDefEq.respectTransparency false in
/-- Transport a paired low-degree comparison along coherent two-cells. -/
theorem bigJFixed_low_transport
    {W X Y A B D : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hA : IsAlgebraicStack A) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    (p : St X ⟶ St A) (q : St Y ⟶ St B) (k k' : St W ⟶ St D)
    (x x' : St W ⟶ St X) (y : St W ⟶ St Y) (u : St D ⟶ St A) (v : St D ⟶ St B)
    (e : x ≫ p ≅ k ≫ u) (f : y ≫ q ≅ k ≫ v)
    (e' : x' ≫ p ≅ k' ≫ u) (f' : y ≫ q ≅ k' ≫ v)
    (a : x ≅ x') (b : k ≅ k')
    (he : a.hom ▷ p ≫ e'.hom = e.hom ≫ b.hom ▷ u)
    (hf : f'.hom = f.hom ≫ b.hom ▷ v)
    (P : RelativeDmCotangentPresentation p) (Q : RelativeDmCotangentPresentation q)
    (L : RelativeDmCotangentPresentation k) (L' : RelativeDmCotangentPresentation k') :
    let α := (RelativeDmCotangentDescent hX hW hA hD p k x u e P L).val
    let β := (RelativeDmCotangentDescent hY hW hB hD q k y v f Q L).val
    let α' := (RelativeDmCotangentDescent hX hW hA hD p k' x' u e' P L').val
    let β' := (RelativeDmCotangentDescent hY hW hB hD q k' y v f' Q L').val
    IsIso ((homologyFunctor _ 0).map (biprod.desc α β)) →
    Epi ((homologyFunctor _ (-1)).map (biprod.desc α β)) →
    IsIso ((homologyFunctor _ 0).map (biprod.desc α' β')) ∧
      Epi ((homologyFunctor _ (-1)).map (biprod.desc α' β')) := by
  intro α β α' β' hIso hEpi
  set θ := (dmDerivedPullbackIdentityIso W hW).inv.app (L.cotangentObject hW hD) ≫
    (RelativeDmCotangentDescent hW hW hD hD k k' (𝟙 (St W)) (𝟙 (St D))
      ((Bicategory.leftUnitor (a := St W) (b := St D) k) ≪≫ b ≪≫
        (Bicategory.rightUnitor (a := St W) (b := St D) k').symm) L L').val with hθdef
  set φ := (dmEtaleDerivedTwoMorphism hX hW a).hom.app
    (P.cotangentObject hX hA) with hφdef
  set ψ := (dmEtaleDerivedTwoMorphism hX hW a).inv.app
    (P.cotangentObject hX hA) with hψdef
  obtain ⟨hθ₁, heqα⟩ := bigJFixed_low_descent_transport hW hX hA hD
    p k k' x x' u e e' a b he P L L'
  rw [← hθdef] at hθ₁
  rw [← hθdef, ← hφdef] at heqα
  have heqα' : φ ≫ α' = α ≫ θ := heqα
  have heβ : (Iso.refl y).hom ▷ q ≫ f'.hom = f.hom ≫ b.hom ▷ v := by
    simpa using hf
  obtain ⟨hθ₂, heqβ⟩ := bigJFixed_low_descent_transport hW hY hB hD
    q k k' y y v f f' (Iso.refl y) b heβ Q L L'
  rw [← hθdef, dmEtaleDerivedTwoMorphism_refl_app] at heqβ
  have heqβ' : β' = β ≫ θ := by
    simpa using heqβ
  have hα'' : α' = ψ ≫ α ≫ θ := by
    rw [← heqα', ← Category.assoc]
    simp only [hφdef, hψdef, Iso.inv_hom_id_app, Category.id_comp]
  have hβ'' : β' = (𝟙 _) ≫ β ≫ θ := by
    simp [heqβ']
  have hdesc : biprod.desc α' β' =
      biprod.map ψ (𝟙 _) ≫ biprod.desc α β ≫ θ := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc, ← Category.assoc, biprod.inl_map,
        Category.assoc ψ biprod.inl (biprod.desc α β ≫ θ),
        ← Category.assoc biprod.inl (biprod.desc α β) θ, biprod.inl_desc]
      exact hα''
    · rw [biprod.inr_desc, ← Category.assoc, biprod.inr_map,
        Category.assoc (𝟙 _) biprod.inr (biprod.desc α β ≫ θ),
        ← Category.assoc biprod.inr (biprod.desc α β) θ, biprod.inr_desc]
      exact hβ''
  haveI : IsIso ψ := by
    rw [hψdef]
    infer_instance
  haveI : IsIso (biprod.map ψ
      (𝟙 ((dmStackDerivedPullback y hY hW).obj (Q.cotangentObject hY hB)))) :=
    (inferInstance : IsIso (biprod.mapIso (asIso ψ)
      (Iso.refl ((dmStackDerivedPullback y hY hW).obj
        (Q.cotangentObject hY hB)))).hom)
  refine ⟨?_, ?_⟩
  · haveI := hθ₁
    haveI := hIso
    rw [hdesc]
    simp only [Functor.map_comp]
    infer_instance
  · haveI := hθ₁
    haveI := hEpi
    rw [hdesc]
    simp only [Functor.map_comp]
    infer_instance

end HodgeAtoms
