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
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- P0: change of presentation on the right. -/
theorem relativeDmCotangentDescent_comp_identitySquareIso
    {X X' B B' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hB : IsAlgebraicStack B) (hB' : IsAlgebraicStack B')
    (p : St X ⟶ St B) (p' : St X' ⟶ St B') (g : St X' ⟶ St X) (i : St B' ⟶ St B)
    (e : g ≫ p ≅ p' ≫ i)
    (A : RelativeDmCotangentPresentation p) (C D : RelativeDmCotangentPresentation p') :
    (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e A C).val ≫
        (dmCotangentIdentitySquareIso hX' hB' p' C D).hom =
      (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e A D).val := by
  set cell' : (𝟙 (St X')) ≫ p' ≅ p' ≫ (𝟙 (St B')) :=
    (Bicategory.leftUnitor (a := St X') (b := St B') p').trans
      (Bicategory.rightUnitor (a := St X') (b := St B') p').symm
      with hcell'
  set cellC : ((𝟙 (St X')) ≫ g) ≫ p ≅ p' ≫ ((𝟙 (St B')) ≫ i) :=
    (Bicategory.associator (a := St X') (b := St X') (c := St X) (d := St B) (𝟙 (St X')) g p).trans
      ((Bicategory.whiskerLeftIso (a := St X') (b := St X') (c := St B) (𝟙 (St X')) e).trans
        ((Bicategory.associator (a := St X') (b := St X') (c := St B') (d := St B)
          (𝟙 (St X')) p' i).symm.trans
          ((Bicategory.whiskerRightIso (a := St X') (b := St B') (c := St B) cell' i).trans
            (Bicategory.associator (a := St X') (b := St B') (c := St B') (d := St B)
              p' (𝟙 (St B')) i))))
      with hcellC
  set t : ((𝟙 (St X')) ≫ g) ≫ p ≅ p' ≫ i :=
    cellC ≪≫ Bicategory.whiskerLeftIso (a := St X') (b := St B') (c := St B) p'
      (Bicategory.leftUnitor (a := St B') (b := St B) i)
      with ht
  have hu : (dmCotangentIdentitySquareIso hX' hB' p' C D).hom =
      (dmDerivedPullbackIdentityIso X' hX').inv.app (C.cotangentObject hX' hB') ≫
        (RelativeDmCotangentDescent hX' hX' hB' hB' p' p' (𝟙 (St X')) (𝟙 (St B'))
          cell' C D).val := rfl
  have paste := relativeDmCotangentDescent_comp_rightId hX hX' hB hB' hB'
    (f := p) (f' := p') (f'' := p') (g := g) (h := i) (e := e)
    (h' := 𝟙 (St B')) (e' := cell') (A := A) (B := C) (C := D)
  have hcompat : Bicategory.whiskerRightIso
      (Bicategory.leftUnitor (a := St X') (b := St X) g) p ≪≫ e = t := by
    rw [ht, hcellC, hcell']
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Category.assoc]
    bicategory
  have EqA := relativeDmCotangentDescent_val_congr_bottom (g := (𝟙 (St X')) ≫ g)
    (h := (𝟙 (St B')) ≫ i) (e := cellC) (e' := t) (A := A) (A' := D)
    hX hX' hB hB'
    (h' := i) (β := Bicategory.leftUnitor (a := St B') (b := St B) i)
    (show cellC ≪≫ Bicategory.whiskerLeftIso (a := St X') (b := St B') (c := St B) p'
        (Bicategory.leftUnitor (a := St B') (b := St B) i) = t from rfl)
  have EqB := relativeDmCotangentDescent_val_congr_left (g := (𝟙 (St X')) ≫ g)
    (h := i) (e := t) (A := A) (A' := D)
    hX hX' hB hB'
    (e' := e) (α := Bicategory.leftUnitor (a := St X') (b := St X) g) hcompat
  calc (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e A C).val ≫
        (dmCotangentIdentitySquareIso hX' hB' p' C D).hom
      = (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.leftUnitor (a := St X') (b := St X) g)).inv.app
            (A.cotangentObject hX hB) ≫
          (RelativeDmCotangentDescent hX hX' hB hB' p p' ((𝟙 (St X')) ≫ g) ((𝟙 (St B')) ≫ i)
            cellC A D).val := by
        rw [hu]; exact paste
    _ = (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.leftUnitor (a := St X') (b := St X) g)).inv.app
            (A.cotangentObject hX hB) ≫
          (RelativeDmCotangentDescent hX hX' hB hB' p p' ((𝟙 (St X')) ≫ g) i t A D).val :=
        congrArg (fun x =>
          (dmEtaleDerivedTwoMorphism hX hX'
            (Bicategory.leftUnitor (a := St X') (b := St X) g)).inv.app
            (A.cotangentObject hX hB) ≫ x) EqA
    _ = (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.leftUnitor (a := St X') (b := St X) g)).inv.app
            (A.cotangentObject hX hB) ≫
          ((dmEtaleDerivedTwoMorphism hX hX'
              (Bicategory.leftUnitor (a := St X') (b := St X) g)).hom.app
              (A.cotangentObject hX hB) ≫
            (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e A D).val) :=
        congrArg (fun x =>
          (dmEtaleDerivedTwoMorphism hX hX'
            (Bicategory.leftUnitor (a := St X') (b := St X) g)).inv.app
            (A.cotangentObject hX hB) ≫ x) EqB.symm
    _ = (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e A D).val := by
        rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- P0': change of presentation on the left. -/
theorem dmStackDerivedPullback_map_identitySquareIso_comp
    {X X' B B' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hB : IsAlgebraicStack B) (hB' : IsAlgebraicStack B')
    (p : St X ⟶ St B) (p' : St X' ⟶ St B') (g : St X' ⟶ St X) (i : St B' ⟶ St B)
    (e : g ≫ p ≅ p' ≫ i)
    (A C : RelativeDmCotangentPresentation p) (D : RelativeDmCotangentPresentation p') :
    (dmStackDerivedPullback g hX hX').map (dmCotangentIdentitySquareIso hX hB p A C).hom ≫
        (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e C D).val =
      (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e A D).val := by
  set cell₁ : (𝟙 (St X)) ≫ p ≅ p ≫ (𝟙 (St B)) :=
    (Bicategory.leftUnitor (a := St X) (b := St B) p).trans
      (Bicategory.rightUnitor (a := St X) (b := St B) p).symm
      with hcell₁
  set e₁₂ :=
    Bicategory.associator (a := St X') (b := St X) (c := St X) (d := St B) g (𝟙 (St X)) p ≪≫
      Bicategory.whiskerLeftIso (a := St X') (b := St X) (c := St B) g cell₁ ≪≫
      (Bicategory.associator (a := St X') (b := St X) (c := St B) (d := St B) g p (𝟙 (St B))).symm ≪≫
      Bicategory.whiskerRightIso (a := St X') (b := St B) (c := St B) e (𝟙 (St B)) ≪≫
      Bicategory.associator (a := St X') (b := St B') (c := St B) (d := St B) p' i (𝟙 (St B))
      with he₁₂
  set e₂₂ : ((g ≫ 𝟙 (St X)) ≫ p) ≅ p' ≫ i :=
    e₁₂ ≪≫ Bicategory.whiskerLeftIso (a := St X') (b := St B') (c := St B) p'
      (Bicategory.rightUnitor (a := St B') (b := St B) i)
      with he₂₂
  let L_A := A.cotangentObject hX hB
  have hu : (dmCotangentIdentitySquareIso hX hB p A C).hom =
      (dmDerivedPullbackIdentityIso X hX).inv.app L_A ≫
        (RelativeDmCotangentDescent hX hX hB hB p p (𝟙 (St X)) (𝟙 (St B)) cell₁ A C).val := rfl
  have compEq := relativeDmCotangentDescent_comp hX hX hX' hB hB hB'
    (f := p) (f' := p) (f'' := p') (g := 𝟙 (St X)) (h := 𝟙 (St B)) (e := cell₁)
    (g' := g) (h' := i) (e' := e) (A := A) (A' := C) (A'' := D)
  have h1 : (dmStackDerivedPullback g hX hX').map
        (RelativeDmCotangentDescent hX hX hB hB p p (𝟙 (St X)) (𝟙 (St B)) cell₁ A C).val ≫
        (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e C D).val =
      (dmDerivedPullbackCompIso (𝟙 (St X)) g hX hX hX').inv.app L_A ≫
        (RelativeDmCotangentDescent hX hX' hB hB' p p' (g ≫ 𝟙 (St X)) (i ≫ 𝟙 (St B))
          e₁₂ A D).val := by
    calc (dmStackDerivedPullback g hX hX').map
          (RelativeDmCotangentDescent hX hX hB hB p p (𝟙 (St X)) (𝟙 (St B)) cell₁ A C).val ≫
          (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e C D).val
        = (dmDerivedPullbackCompIso (𝟙 (St X)) g hX hX hX').inv.app L_A ≫
            (dmDerivedPullbackCompIso (𝟙 (St X)) g hX hX hX').hom.app L_A ≫
            ((dmStackDerivedPullback g hX hX').map
                (RelativeDmCotangentDescent hX hX hB hB p p (𝟙 (St X)) (𝟙 (St B))
                  cell₁ A C).val ≫
              (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e C D).val) := by
          rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      _ = (dmDerivedPullbackCompIso (𝟙 (St X)) g hX hX hX').inv.app L_A ≫
            (RelativeDmCotangentDescent hX hX' hB hB' p p' (g ≫ 𝟙 (St X)) (i ≫ 𝟙 (St B))
              e₁₂ A D).val := by
          rw [← compEq]
  have hRU := dmEtaleDerivedPullbackRightUnit hX hX' g
  have hRUC : (dmEtaleDerivedTwoMorphism hX hX'
      (Bicategory.rightUnitor (a := St X') (b := St X) g)).inv.app L_A =
      (dmStackDerivedPullback g hX hX').map
          ((dmDerivedPullbackIdentityIso X hX).inv.app L_A) ≫
        (dmDerivedPullbackCompIso (𝟙 (St X)) g hX hX hX').inv.app L_A := by
    have happ := congrArg (fun η => η.inv.app L_A) hRU
    simpa using happ
  have EqA' := relativeDmCotangentDescent_val_congr_bottom (g := g ≫ 𝟙 (St X))
    (h := i ≫ 𝟙 (St B)) (e := e₁₂) (e' := e₂₂) (A := A) (A' := D)
    hX hX' hB hB'
    (h' := i) (β := Bicategory.rightUnitor (a := St B') (b := St B) i)
    (show e₁₂ ≪≫ Bicategory.whiskerLeftIso (a := St X') (b := St B') (c := St B) p'
        (Bicategory.rightUnitor (a := St B') (b := St B) i) = e₂₂ from rfl)
  have hcompatB : Bicategory.whiskerRightIso
      (Bicategory.rightUnitor (a := St X') (b := St X) g) p ≪≫ e = e₂₂ := by
    rw [he₂₂, he₁₂, hcell₁]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Category.assoc]
    bicategory
  have EqB' := relativeDmCotangentDescent_val_congr_left (g := g ≫ 𝟙 (St X))
    (h := i) (e := e₂₂) (A := A) (A' := D)
    hX hX' hB hB'
    (e' := e) (α := Bicategory.rightUnitor (a := St X') (b := St X) g) hcompatB
  calc (dmStackDerivedPullback g hX hX').map (dmCotangentIdentitySquareIso hX hB p A C).hom ≫
        (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e C D).val
      = (dmStackDerivedPullback g hX hX').map
          ((dmDerivedPullbackIdentityIso X hX).inv.app L_A) ≫
          (dmStackDerivedPullback g hX hX').map
            (RelativeDmCotangentDescent hX hX hB hB p p (𝟙 (St X)) (𝟙 (St B)) cell₁ A C).val ≫
            (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e C D).val := by
        rw [hu, Functor.map_comp, Category.assoc]
    _ = (dmStackDerivedPullback g hX hX').map
          ((dmDerivedPullbackIdentityIso X hX).inv.app L_A) ≫
          (dmDerivedPullbackCompIso (𝟙 (St X)) g hX hX hX').inv.app L_A ≫
          (RelativeDmCotangentDescent hX hX' hB hB' p p' (g ≫ 𝟙 (St X)) (i ≫ 𝟙 (St B))
            e₁₂ A D).val := by
        rw [h1]
    _ = (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.rightUnitor (a := St X') (b := St X) g)).inv.app L_A ≫
          (RelativeDmCotangentDescent hX hX' hB hB' p p' (g ≫ 𝟙 (St X)) (i ≫ 𝟙 (St B))
            e₁₂ A D).val := by
        rw [← Category.assoc, ← hRUC]
    _ = (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.rightUnitor (a := St X') (b := St X) g)).inv.app L_A ≫
          (RelativeDmCotangentDescent hX hX' hB hB' p p' (g ≫ 𝟙 (St X)) i e₂₂ A D).val :=
        congrArg (fun x =>
          (dmEtaleDerivedTwoMorphism hX hX'
            (Bicategory.rightUnitor (a := St X') (b := St X) g)).inv.app L_A ≫ x) EqA'
    _ = (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.rightUnitor (a := St X') (b := St X) g)).inv.app L_A ≫
          ((dmEtaleDerivedTwoMorphism hX hX'
              (Bicategory.rightUnitor (a := St X') (b := St X) g)).hom.app L_A ≫
            (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e A D).val) :=
        congrArg (fun x =>
          (dmEtaleDerivedTwoMorphism hX hX'
            (Bicategory.rightUnitor (a := St X') (b := St X) g)).inv.app L_A ≫ x) EqB'.symm
    _ = (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e A D).val := by
        rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

end HodgeAtoms.Stack

