module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_etale_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square

public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- A coherent cube of changes of algebraic base gives a square on relative cotangents. -/
theorem verticalCotangentCube
    {Y U B C T : StackInGroupoids.{u}} {S : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U)
    (hS : IsAlgebraicStack S) (hB : IsAlgebraicStack B)
    (hC : IsAlgebraicStack C) (hT : IsAlgebraicStack T)
    {f : St[Y] ⟶ St[S]} {p : St[Y] ⟶ St[B]}
    {ρ : St[U] ⟶ St[C]} {σ : St[U] ⟶ St[T]} {F : St[U] ⟶ St[Y]}
    {b : St[B] ⟶ St[S]} {a : St[C] ⟶ St[S]}
    {l : St[T] ⟶ St[B]} {j : St[T] ⟶ St[C]}
    (e : (𝟙 St[Y] : St[Y] ⟶ St[Y]) ≫ f ≅ p ≫ b)
    (e' : F ≫ p ≅ σ ≫ l) (d : F ≫ f ≅ ρ ≫ a)
    (d' : (𝟙 St[U] : St[U] ⟶ St[U]) ≫ ρ ≅ σ ≫ j) (β : l ≫ b ≅ j ≫ a)
    (coh : Bicategory.whiskerRightIso (ρ_ F ≪≫ (λ_ F).symm) f ≪≫
        ((α_ (𝟙 St[U]) F f) ≪≫ Bicategory.whiskerLeftIso (𝟙 St[U]) d ≪≫
          (α_ (𝟙 St[U]) ρ a).symm ≪≫ Bicategory.whiskerRightIso d' a ≪≫ α_ σ j a) =
      ((α_ F (𝟙 St[Y]) f) ≪≫ Bicategory.whiskerLeftIso F e ≪≫
        (α_ F p b).symm ≪≫ Bicategory.whiskerRightIso e' b ≪≫ α_ σ l b) ≪≫
        Bicategory.whiskerLeftIso σ β)
    (A : RelativeDmCotangentPresentation f) (P : RelativeDmCotangentPresentation p)
    (G : RelativeDmCotangentPresentation ρ) (H : RelativeDmCotangentPresentation σ) :
    (dmStackDerivedPullback F hY hU).map
      ((dmDerivedPullbackIdentityIso Y hY).inv.app (A.cotangentObject hY hS) ≫
       (RelativeDmCotangentDescent hY hY hS hB f p (𝟙 _) b e A P).val) ≫
       (RelativeDmCotangentDescent hY hU hB hT p σ F l e' P H).val =
    (RelativeDmCotangentDescent hY hU hS hC f ρ F a d A G).val ≫
      (dmDerivedPullbackIdentityIso U hU).inv.app (G.cotangentObject hU hC) ≫
      (RelativeDmCotangentDescent hU hU hC hT ρ σ (𝟙 _) j d' G H).val := by
  have hp := relativeDmCotangentDescent_comp_eq_comp hY hY hU hU hS hB hC hT
    (f := f) (f₁ := p) (f₂ := ρ) (f₃ := σ) (g₁ := 𝟙 St[Y]) (h₁ := b)
    (k₁ := F) (l₁ := l) (g₂ := F) (h₂ := a) (k₂ := 𝟙 St[U]) (l₂ := j)
    (e₁ := e) (e₁' := e') (e₂ := d) (e₂' := d')
    (ρ_ F ≪≫ (λ_ F).symm) β coh A P G H
  let K := A.cotangentObject hY hS
  let c := dmDerivedPullbackCompIso (𝟙 St[Y]) F hY hY hU
  have hp' := congrArg (fun x => c.inv.app K ≫ x) hp
  dsimp only [c, K] at hp'
  rw [Iso.inv_hom_id_app_assoc, reassoc_of% (dmDerivedPullback_rightLeftUnit_app hY hU F
    (A.cotangentObject hY hS))] at hp'
  rw [CategoryTheory.Functor.map_comp, Category.assoc, hp', ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  exact (reassoc_of% ((dmDerivedPullbackIdentityIso U hU).inv.naturality
    (RelativeDmCotangentDescent hY hU hS hC f ρ F a d A G).val).symm) _

set_option backward.isDefEq.respectTransparency false in
/-- The differential of evaluation commutes with passing from absolute to
relative cotangents on both the target and the universal curve. -/
theorem verticalDifferentialSquare
    {Y U B C T : StackInGroupoids.{u}} {S : Scheme.{u}}
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U)
    (hS : IsAlgebraicStack (schemeStack S)) (hB : IsAlgebraicStack B)
    (hC : IsAlgebraicStack C) (hT : IsAlgebraicStack T)
    {f : St[Y] ⟶ St[schemeStack S]} {p : St[Y] ⟶ St[B]}
    {ρ : St[U] ⟶ St[C]} {σ : St[U] ⟶ St[T]} {F : St[U] ⟶ St[Y]}
    {b : St[B] ⟶ St[schemeStack S]} {a : St[C] ⟶ St[schemeStack S]}
    {l : St[T] ⟶ St[B]} {j : St[T] ⟶ St[C]}
    (e : (𝟙 St[Y] : St[Y] ⟶ St[Y]) ≫ f ≅ p ≫ b)
    (e' : F ≫ p ≅ σ ≫ l) (d : F ≫ f ≅ ρ ≫ a)
    (d' : (𝟙 St[U] : St[U] ⟶ St[U]) ≫ ρ ≅ σ ≫ j) (β : l ≫ b ≅ j ≫ a)
    (A : RelativeDmCotangentPresentation f) (P : RelativeDmCotangentPresentation p)
    (G : RelativeDmCotangentPresentation ρ) (H : RelativeDmCotangentPresentation σ) :
    (dmStackDerivedPullback F hY hU).map
      ((dmDerivedPullbackIdentityIso Y hY).inv.app (A.cotangentObject hY hS) ≫
       (RelativeDmCotangentDescent hY hY hS hB f p (𝟙 _) b e A P).val) ≫
       (RelativeDmCotangentDescent hY hU hB hT p σ F l e' P H).val =
    (RelativeDmCotangentDescent hY hU hS hC f ρ F a d A G).val ≫
      (dmDerivedPullbackIdentityIso U hU).inv.app (G.cotangentObject hU hC) ≫
      (RelativeDmCotangentDescent hU hU hC hT ρ σ (𝟙 _) j d' G H).val := by
  exact verticalCotangentCube hY hU hS hB hC hT e e' d d' β
    (iso_to_schemeStack_eq _ _) A P G H

end HodgeAtoms.Stack
