module


public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {k index : Type u} [CommRing k] [Subsingleton index] [Inhabited index]

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme k index)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

local notation "scaling" => projectiveLineScalingMorphism (k := k) (index := index)






set_option maxHeartbeats 1200000


section ProductAction

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]
variable {M Y : C} [MonObj M]


open scoped MonObj in
/-- The product scaling morphism is unital and associative. -/
@[blueprint "def.standard_projective_line_scaling_action.product_laws"]
theorem projectiveLineScalingProduct_laws (B : C) (a : ModObj M Y) :
    ((η[M] ▷ (B ⊗ Y)) ≫ projectiveLineScalingProductMorphism B a = (λ_ (B ⊗ Y)).hom) ∧
    ((μ[M] ▷ (B ⊗ Y)) ≫ projectiveLineScalingProductMorphism B a =
      (α_ M M (B ⊗ Y)).hom ≫ M ◁ projectiveLineScalingProductMorphism B a ≫
        projectiveLineScalingProductMorphism B a) := by
  have unit : (η[M] ▷ Y) ≫ a.smul = (λ_ Y).hom := a.one_smul
  have assoc : (μ[M] ▷ Y) ≫ a.smul =
      (α_ M M Y).hom ≫ M ◁ a.smul ≫ a.smul := a.mul_smul
  constructor
  · apply CartesianMonoidalCategory.hom_ext
    · simp [projectiveLineScalingProductMorphism_def, leftUnitor_hom]
    · simp only [projectiveLineScalingProductMorphism_def, Category.assoc, lift_snd,
        comp_lift_assoc, whiskerRight_fst, whiskerRight_snd_assoc]
      rw [← lift_whiskerRight_assoc, unit]
      simp [leftUnitor_hom]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [projectiveLineScalingProductMorphism_def]
    · simp only [projectiveLineScalingProductMorphism_def, Category.assoc,
        lift_snd, whiskerRight_fst, whiskerRight_snd_assoc,
        comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc,
        associator_hom_fst, associator_hom_snd_fst,
        associator_hom_snd_snd_assoc]
      rw [← lift_whiskerRight_assoc, assoc]
      have hassoc :
          lift (fst (M ⊗ M) (B ⊗ Y)) (snd (M ⊗ M) (B ⊗ Y) ≫ snd B Y) ≫
              (α_ M M Y).hom =
            lift (fst (M ⊗ M) (B ⊗ Y) ≫ fst M M)
              (lift (fst (M ⊗ M) (B ⊗ Y) ≫ snd M M)
                (snd (M ⊗ M) (B ⊗ Y) ≫ snd B Y)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [reassoc_of% hassoc, lift_whiskerLeft_assoc]


end ProductAction

end HodgeAtoms
