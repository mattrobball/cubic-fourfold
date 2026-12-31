module

public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackRightUnit
import Mathlib.Tactic.CategoryTheory.Bicategory.PureCoherence

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Factoring a cotangent descent square through the relabelled base
inserts the comparison of relative cotangent objects on the same source. -/
theorem bigJFixed_relabel_descent {X X' B B' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hB : IsAlgebraicStack B) (hB' : IsAlgebraicStack B')
    (p : St X ⟶ St B) (p' : St X' ⟶ St B') (q : St X' ⟶ St B)
    (g : St X' ⟶ St X) (i : St B' ⟶ St B)
    (e : g ≫ p ≅ p' ≫ i) (c : 𝟙 (St X') ≫ q ≅ p' ≫ i)
    (A : RelativeDmCotangentPresentation p) (C : RelativeDmCotangentPresentation q)
    (D : RelativeDmCotangentPresentation p') :
    let v := e ≪≫ c.symm ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm
    (RelativeDmCotangentDescent hX hX' hB hB p q g (𝟙 (St B)) v A C).val ≫
      (dmDerivedPullbackIdentityIso X' hX').inv.app (C.cotangentObject hX' hB) ≫
      (RelativeDmCotangentDescent hX' hX' hB hB' q p' (𝟙 (St X')) i c C D).val =
        (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e A D).val := by
  intro v
  set cellC : ((𝟙 (St X')) ≫ g) ≫ p ≅ p' ≫ (i ≫ (𝟙 (St B))) :=
    Bicategory.associator (B := SchPseudofunctor.{0}) (𝟙 (St X')) g p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (𝟙 (St X')) v ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) (𝟙 (St X')) q (𝟙 (St B))).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c (𝟙 (St B)) ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) p' i (𝟙 (St B)) with hcellC
  set t : ((𝟙 (St X')) ≫ g) ≫ p ≅ p' ≫ i :=
    cellC ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p'
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) i) with ht
  have paste := relativeDmCotangentDescent_comp_rightId hX hX' hB hB hB'
    (f := p) (f' := q) (f'' := p') (g := g) (h := 𝟙 (St B)) (e := v)
    (h' := i) (e' := c) (A := A) (B := C) (C := D)
  have hcompat : Bicategory.whiskerRightIso
      (Bicategory.leftUnitor (a := St X') (b := St X) g) p ≪≫ e = t := by
    rw [ht, hcellC]
    dsimp only [v]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Category.assoc]
    have hx : e.hom = e.hom ≫ c.inv ≫ c.hom := by rw [Iso.inv_hom_id, Category.comp_id]
    conv_lhs => rw [hx]
    bicategory
  have EqA := relativeDmCotangentDescent_val_congr_bottom (g := (𝟙 (St X')) ≫ g)
    (h := i ≫ (𝟙 (St B))) (e := cellC) (e' := t) (A := A) (A' := D)
    hX hX' hB hB'
    (h' := i) (β := Bicategory.rightUnitor (a := St B') (b := St B) i)
    (show cellC ≪≫ Bicategory.whiskerLeftIso (a := St X') (b := St B') (c := St B) p'
        (Bicategory.rightUnitor (a := St B') (b := St B) i) = t from rfl)
  have EqB := relativeDmCotangentDescent_val_congr_left (g := (𝟙 (St X')) ≫ g)
    (h := i) (e := t) (A := A) (A' := D)
    hX hX' hB hB'
    (e' := e) (α := Bicategory.leftUnitor (a := St X') (b := St X) g) hcompat
  refine paste.trans ?_
  rw [EqA, ← EqB, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

end HodgeAtoms.Stack
