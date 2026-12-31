module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell

import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cotangent_faces.mixed_cotangent_cube
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cotangent_faces.api
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z


/-- The comparison between relative target cotangents over the trivializing
cover respects a pair of overlap maps. The common base of the associated
target is a scheme, so the compatibility of its base cells is automatic. -/
theorem markedTargetOverlap {Y X P R W U V S H : StackInGroupoids.{0}} {B : Scheme.{0}}
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (hR : IsDeligneMumford R) (hW : IsDeligneMumford W)
    (hB : IsAlgebraicStack (schemeStack B)) (hS : IsAlgebraicStack S)
    (hU : IsAlgebraicStack U) (hV : IsAlgebraicStack V) (hH : IsAlgebraicStack H)
    (f : St Y ⟶ St (schemeStack B)) (x : St X ⟶ St S)
    (u : St P ⟶ St U) (w : St R ⟶ St V) (m : St W ⟶ St H)
    (q : St P ⟶ St Y) (p : St P ⟶ St X)
    (b : St U ⟶ St (schemeStack B)) (e : St U ⟶ St S)
    (eq : q ≫ f ≅ u ≫ b) (ep : p ≫ x ≅ u ≫ e)
    (a a' : St R ⟶ St P) (g d : St V ⟶ St U)
    (l : a ≫ u ≅ w ≫ g) (n : a' ≫ u ≅ w ≫ d)
    (c : a ≫ q ≅ a' ≫ q) (β : g ≫ b ≅ d ≫ b)
    (s act : St W ⟶ St X) (s₀ act₀ : St H ⟶ St S)
    (cs : s ≫ x ≅ m ≫ s₀) (ca : act ≫ x ≅ m ≫ act₀)
    (t : St R ⟶ St W) (v : St V ⟶ St H) (et : t ≫ m ≅ w ≫ v)
    (before : a ≫ p ≅ t ≫ s) (after : a' ≫ p ≅ t ≫ act)
    (eg : g ≫ e ≅ v ≫ s₀) (ed : d ≫ e ≅ v ≫ act₀)
    (thin : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) {a b : (St S).obj T} (f g : a ⟶ b), f = g)
    (A : RelativeDmCotangentPresentation f) (L : RelativeDmCotangentPresentation x)
    (C : RelativeDmCotangentPresentation u) (Q : RelativeDmCotangentPresentation w)
    (M : RelativeDmCotangentPresentation m) :
    let z := (RelativeDmCotangentDescent hY hP hB hU f u q b eq A C).val
    let y := (RelativeDmCotangentDescent hX hP hS hU x u p e ep L C).val
    let j := (RelativeDmCotangentDescent hP hR hU hV u w a' d n C Q).val
    let K := L.cotangentObject hX hS
    ∀ [hz : IsIso z] [hy : IsIso y] [hj : Mono j]
      (δ : (dmStackDerivedPullback s hX hW).obj K ≅ (dmStackDerivedPullback act hX hW).obj K),
      δ.hom ≫ (RelativeDmCotangentDescent hX hW hS hH x m act act₀ ca L M).val =
        (RelativeDmCotangentDescent hX hW hS hH x m s s₀ cs L M).val →
    let J := asIso z ≪≫ (asIso y).symm
    ((dmStackDerivedPullback a hP hR).mapIso J ≪≫
          (dmDerivedPullbackSquareOfTwoCell p a s t before hX hP hW hR).app K).hom ≫
        (dmStackDerivedPullback t hW hR).map δ.hom =
      (dmDerivedPullbackSquareOfTwoCell q a q a' c hY hP hP hR).hom.app (A.cotangentObject hY hB) ≫
        ((dmStackDerivedPullback a' hP hR).mapIso J ≪≫
          (dmDerivedPullbackSquareOfTwoCell p a' act t after hX hP hW hR).app K).hom := by
  intro z y j K hz hy hj δ hδ J
  let i := (RelativeDmCotangentDescent hP hR hU hV u w a g l C Q).val
  let F := dmStackDerivedPullback a hP hR
  let G := dmStackDerivedPullback a' hP hR
  let θ := (dmDerivedPullbackSquareOfTwoCell q a q a' c hY hP hP hR).hom.app (A.cotangentObject hY hB)
  have hz' : F.map z ≫ i = θ ≫ G.map z ≫ j := by
    have paste := relativeDmCotangentDescent_comp_eq_comp hY hP hP hR hB hU hU hV
      (f := f) (f₁ := u) (f₂ := u) (f₃ := w)
      (g₁ := q) (h₁ := b) (k₁ := a) (l₁ := g)
      (g₂ := q) (h₂ := b) (k₂ := a') (l₂ := d)
      (e₁ := eq) (e₁' := l) (e₂ := eq) (e₂' := n)
      c β (iso_to_schemeStack_eq _ _) A C C Q
    apply (cancel_epi ((dmDerivedPullbackCompIso q a hY hP hR).hom.app (A.cotangentObject hY hB))).mp
    dsimp only [θ]
    simp only [dmDerivedPullbackSquareOfTwoCell_hom_app, Category.assoc, Iso.hom_inv_id_app_assoc]
    exact paste
  exact (mixedCotangentCancel F G (asIso z) (asIso y) θ
    ((dmDerivedPullbackSquareOfTwoCell p a s t before hX hP hW hR).app K)
    ((dmDerivedPullbackSquareOfTwoCell p a' act t after hX hP hW hR).app K)
    ((dmStackDerivedPullback t hW hR).mapIso δ) i j hz'
    (mixedCotangentCubePair hX hW hP hR hS hH hU hV x m e v p u t w ep et
      s s₀ g a cs eg before l act act₀ d a' ca ed after n thin L M C Q δ δ hδ rfl)).w

end HodgeAtoms
