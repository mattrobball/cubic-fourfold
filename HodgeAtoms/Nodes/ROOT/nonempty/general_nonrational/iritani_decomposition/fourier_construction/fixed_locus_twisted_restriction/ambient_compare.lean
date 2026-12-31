module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.space_pullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.DmSquare
universe u
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
open TauCeti.AlgebraicGeometry.Spaces
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

/-- Identify the two pulled curves over a common ambient chart of the base,
without assuming the chart lies in the node locus. -/
theorem bigJFixed_ambient_compare {B C : StackInGroupoids.{0}}
    {X₁ X₂ D₁ D₂ U Z : Scheme.{0}} {p : St[B] ⟶ St[C]}
    {w₁ : St[schemeStack X₁] ⟶ St[C]} {w₂ : St[schemeStack X₂] ⟶ St[C]}
    {v₁ : St[schemeStack D₁] ⟶ St[B]} {v₂ : St[schemeStack D₂] ⟶ St[B]}
    {s₁ : D₁ ⟶ X₁} {s₂ : D₂ ⟶ X₂}
    {χ₁ : v₁ ≫ p ≅ sm(s₁;D₁,X₁) ≫ w₁}
    {χ₂ : v₂ ≫ p ≅ sm(s₂;D₂,X₂) ≫ w₂}
    (h₁ : IsTwoCartesianWithCell p w₁ v₁ sm(s₁;D₁,X₁) χ₁)
    (h₂ : IsTwoCartesianWithCell p w₂ v₂ sm(s₂;D₂,X₂) χ₂)
    (f₁ : U ⟶ X₁) (f₂ : U ⟶ X₂) (β : sm(f₁;U,X₁) ≫ w₁ ≅ sm(f₂;U,X₂) ≫ w₂)
    (k₁ : Z ⟶ D₁) (r : Z ⟶ U) (hk₁ : IsPullback k₁ r s₁ f₁) :
    ∃ k₂ : Z ⟶ D₂, IsPullback k₂ r s₂ f₂ ∧
    ∃ γ : sm(k₁;Z,D₁) ≫ v₁ ≅ sm(k₂;Z,D₂) ≫ v₂,
    ∀ V (x : St[schemeStack Z].obj V)
      (b₁ : ((schemeStackMap s₁).app V).toFunctor.obj (((schemeStackMap k₁).app V).toFunctor.obj x) ⟶
        ((schemeStackMap f₁).app V).toFunctor.obj (((schemeStackMap r).app V).toFunctor.obj x))
      (b₂ : ((schemeStackMap s₂).app V).toFunctor.obj (((schemeStackMap k₂).app V).toFunctor.obj x) ⟶
        ((schemeStackMap f₂).app V).toFunctor.obj (((schemeStackMap r).app V).toFunctor.obj x)),
      cellAt χ₁.hom V (((schemeStackMap k₁).app V).toFunctor.obj x) ≫
        (w₁.app V).toFunctor.map b₁ ≫
          cellAt β.hom V (((schemeStackMap r).app V).toFunctor.obj x) =
        (p.app V).toFunctor.map (cellAt γ.hom V x) ≫
          cellAt χ₂.hom V (((schemeStackMap k₂).app V).toFunctor.obj x) ≫
          (w₂.app V).toFunctor.map b₂ := by
  let b : sm(k₁;Z,D₁) ≫ sm(s₁;D₁,X₁) ≅ sm(r;Z,U) ≫ sm(f₁;U,X₁) := eqToIso (by
    change (schemeStackMap k₁).vcomp (schemeStackMap s₁) = (schemeStackMap r).vcomp (schemeStackMap f₁)
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, hk₁.w])
  have hp : IsPullback (AlgSpace.ofScheme.map r) (AlgSpace.ofScheme.map k₁)
      (AlgSpace.ofScheme.map f₁) (AlgSpace.ofScheme.map s₁) := by
    apply IsPullback.of_map (ObjectProperty.ι (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{0}))
    · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hk₁.w]
    · exact hk₁.flip.map yoneda
  have hb : IsTwoCartesianWithCell sm(s₁;D₁,X₁) sm(f₁;U,X₁) sm(k₁;Z,D₁) sm(r;Z,U) b :=
    traceKernel_twoCartesian_of_pullback hp _ _ (Iso.refl _) (Iso.refl _) b
  obtain ⟨d,hd,H⟩ := bigJFixed_test_paste h₁ hb
  obtain ⟨d',hd',H'⟩ := bigJFixed_test_bottom hd β
  let q := α_ sm(r;Z,U) sm(f₂;U,X₂) w₂
  obtain ⟨k,a,t,Ht⟩ := exists_lift_of_withCell h₂ (sm(k₁;Z,D₁) ≫ v₁)
    (sm(r;Z,U) ≫ sm(f₂;U,X₂)) (d' ≪≫ q.symm)
  obtain ⟨k₂,hk₂,_⟩ := schemeStackHom_representation k
  subst k
  have ht : ∀ V x, (p.app V).toFunctor.map (cellAt a.hom V x) ≫ cellAt d'.hom V x =
      cellAt χ₂.hom V (((schemeStackMap k₂).app V).toFunctor.obj x) ≫
        (w₂.app V).toFunctor.map (cellAt t.hom V x) := by
    intro V x
    have h := Ht V x
    simp only [q, cellAt_trans_hom, Iso.symm_hom] at h
    erw [Category.comp_id] at h
    exact h
  refine ⟨k₂, bigJFixed_test_pullback h₂ hd' a t ht, a.symm, ?_⟩
  intro V x b₁ b₂
  have h₁' : cellAt b.hom V x = b₁ := Discrete.hom_eq (X := _) (Y := _)
  have h₂' : cellAt t.hom V x = b₂ := Discrete.hom_eq (X := _) (Y := _)
  have ha : cellAt a.inv V x ≫ cellAt a.hom V x = 𝟙 _ :=
    congrArg (fun z => cellAt z V x) a.inv_hom_id
  erw [← h₂', ← ht, ← Category.assoc ((p.app V).toFunctor.map (cellAt a.symm.hom V x)), ← Functor.map_comp, ha, CategoryTheory.Functor.map_id,
    Category.id_comp, H', H, h₁']
  erw [Category.assoc]
  rfl

end HodgeAtoms.Stack
