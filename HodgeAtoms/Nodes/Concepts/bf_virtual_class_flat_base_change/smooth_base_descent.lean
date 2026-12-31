module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackRightUnit

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Let `q : X ⟶ B` factor through `r : B' ⟶ B` as `p : X ⟶ B'` followed by `r`, and let a square lie over `p`.
The pull-back of the cotangent map from `q` to `p`, followed by the cotangent map of the square over `p`, is
the cotangent map of the square over `q` which is pasted from the two. -/
theorem relativeDmCotangentDescent_changeBase_comp
    {X X' B B' P : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hB : IsAlgebraicStack B) (hB' : IsAlgebraicStack B') (hP : IsAlgebraicStack P)
    (q : St X ⟶ St B) (p : St X ⟶ St B') (r : St B' ⟶ St B) (a : (𝟙 (St X)) ≫ q ≅ p ≫ r)
    (p' : St X' ⟶ St P) (g : St X' ⟶ St X) (i : St P ⟶ St B') (e : g ≫ p ≅ p' ≫ i)
    (b : g ≫ q ≅ p' ≫ i ≫ r)
    (hb : Bicategory.whiskerRightIso (Bicategory.rightUnitor (a := St X') (b := St X) g) q ≪≫ b =
      Bicategory.associator (a := St X') (b := St X) (c := St X) (d := St B) g (𝟙 (St X)) q ≪≫
        Bicategory.whiskerLeftIso (a := St X') (b := St X) (c := St B) g a ≪≫
        (Bicategory.associator (a := St X') (b := St X) (c := St B') (d := St B) g p r).symm ≪≫
        Bicategory.whiskerRightIso (a := St X') (b := St B') (c := St B) e r ≪≫
        Bicategory.associator (a := St X') (b := St P) (c := St B') (d := St B) p' i r)
    (A : RelativeDmCotangentPresentation q) (A' : RelativeDmCotangentPresentation p)
    (I : RelativeDmCotangentPresentation p') :
    (dmStackDerivedPullback g hX hX').map
        ((dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hB) ≫
          (RelativeDmCotangentDescent hX hX hB hB' q p (𝟙 (St X)) r a A A').val) ≫
        (RelativeDmCotangentDescent hX hX' hB' hP p p' g i e A' I).val =
      (RelativeDmCotangentDescent hX hX' hB hP q p' g (i ≫ r) b A I).val := by
  have hc := relativeDmCotangentDescent_comp hX hX hX' hB hB' hP
    (f := q) (f' := p) (f'' := p') (g := 𝟙 (St X)) (h := r) (e := a)
    (g' := g) (h' := i) (e' := e) (A := A) (A' := A') (A'' := I)
  have hu : (dmEtaleDerivedTwoMorphism hX hX'
      (Bicategory.rightUnitor (a := St X') (b := St X) g)).inv.app (A.cotangentObject hX hB) =
      (dmStackDerivedPullback g hX hX').map
          ((dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hB)) ≫
        (dmDerivedPullbackCompIso (𝟙 (St X)) g hX hX hX').inv.app (A.cotangentObject hX hB) := by
    simpa using congrArg (fun η => η.inv.app (A.cotangentObject hX hB))
      (dmEtaleDerivedPullbackRightUnit hX hX' g)
  have hl := relativeDmCotangentDescent_val_congr_left (g := g ≫ 𝟙 (St X)) (h := i ≫ r)
    (e := Bicategory.associator (a := St X') (b := St X) (c := St X) (d := St B) g (𝟙 (St X)) q ≪≫
        Bicategory.whiskerLeftIso (a := St X') (b := St X) (c := St B) g a ≪≫
        (Bicategory.associator (a := St X') (b := St X) (c := St B') (d := St B) g p r).symm ≪≫
        Bicategory.whiskerRightIso (a := St X') (b := St B') (c := St B) e r ≪≫
        Bicategory.associator (a := St X') (b := St P) (c := St B') (d := St B) p' i r)
    (A := A) (A' := I) hX hX' hB hP (e' := b)
    (α := Bicategory.rightUnitor (a := St X') (b := St X) g) hb
  have h₁ : (dmStackDerivedPullback g hX hX').map
      (RelativeDmCotangentDescent hX hX hB hB' q p (𝟙 (St X)) r a A A').val ≫
        (RelativeDmCotangentDescent hX hX' hB' hP p p' g i e A' I).val =
      (dmDerivedPullbackCompIso (𝟙 (St X)) g hX hX hX').inv.app (A.cotangentObject hX hB) ≫
        (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.rightUnitor (a := St X') (b := St X) g)).hom.app (A.cotangentObject hX hB) ≫
        (RelativeDmCotangentDescent hX hX' hB hP q p' g (i ≫ r) b A I).val := by
    rw [hl]
    exact ((congrArg (fun z => (dmDerivedPullbackCompIso (𝟙 (St X)) g hX hX hX').inv.app
      (A.cotangentObject hX hB) ≫ z) hc).trans
      (by rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp])).symm
  rw [Functor.map_comp, Category.assoc, h₁, ← Category.assoc, ← hu,
    ← Category.assoc, Iso.inv_hom_id_app]
  exact Category.id_comp _

end HodgeAtoms.Stack
