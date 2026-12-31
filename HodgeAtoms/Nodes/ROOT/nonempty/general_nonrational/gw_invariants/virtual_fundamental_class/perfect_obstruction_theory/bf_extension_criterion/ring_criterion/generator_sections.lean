module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators

/-!
# Sections of the cotangent complex given by polynomials

A polynomial section of a stage of the polynomial resolution has a differential in the
corresponding sheaf of modules of the cotangent complex. This file gives its rules: it is additive,
satisfies the Leibniz rule, kills constants, commutes with restriction, and its boundary is the
alternating sum of the differentials of its faces.
-/

public section

open CategoryTheory Opposite HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack.GeneratorSections

universe w

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)

local notation "Simp" φ:arg => cotangentSimplicialModuleOfSheafMap φ
local notation "Poly" φ:arg n:arg =>
  Functor.obj (presheafCotangentAugmentedStages (Sheaf.homEquiv φ)) (op (SimplexCategory.mk n))
set_option quotPrecheck false in
local notation "Adj" => PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)

/-- The differential of a sum of polynomial sections. -/
theorem generator_add (n : ℕ) (V : C) (x y : (Poly φ n).left.right.obj (op V)) :
    cotangentSheafGenerator φ n V (x + y) =
      cotangentSheafGenerator φ n V x + cotangentSheafGenerator φ n V y := by
  refine (cotangentSheafGenerator_eq φ n V _).trans ?_
  refine (congrArg (((Adj).unit.app (PresheafCotangent.augmentedModule (Poly φ n))).app (op V))
    (PresheafCotangent.generator_add (Poly φ n) (op V) x y)).trans ?_
  refine (map_add _ _ _).trans ?_
  exact congrArg₂ (· + ·) (cotangentSheafGenerator_eq φ n V x).symm
    (cotangentSheafGenerator_eq φ n V y).symm

/-- The Leibniz rule for the differential of a product of polynomial sections. -/
theorem generator_mul (n : ℕ) (V : C) (x y : (Poly φ n).left.right.obj (op V)) :
    cotangentSheafGenerator φ n V (x * y) =
      (show (ringCatSheaf B).obj.obj (op V) from (Poly φ n).hom.right.app (op V) x) •
          cotangentSheafGenerator φ n V y +
        (show (ringCatSheaf B).obj.obj (op V) from (Poly φ n).hom.right.app (op V) y) •
          cotangentSheafGenerator φ n V x := by
  refine (cotangentSheafGenerator_eq φ n V _).trans ?_
  refine (congrArg (((Adj).unit.app (PresheafCotangent.augmentedModule (Poly φ n))).app (op V))
    (PresheafCotangent.generator_mul (Poly φ n) (op V) x y)).trans ?_
  refine (map_add _ _ _).trans ?_
  refine congrArg₂ (· + ·) ((map_smul _ _ _).trans ?_) ((map_smul _ _ _).trans ?_)
  · exact congrArg (fun z => (show (ringCatSheaf B).obj.obj (op V) from
      (Poly φ n).hom.right.app (op V) x) • z) (cotangentSheafGenerator_eq φ n V y).symm
  · exact congrArg (fun z => (show (ringCatSheaf B).obj.obj (op V) from
      (Poly φ n).hom.right.app (op V) y) • z) (cotangentSheafGenerator_eq φ n V x).symm

/-- The differential of a constant of the degree zero stage vanishes. -/
theorem generator_C (V : C) (t : A.obj.obj (op V)) :
    cotangentSheafGenerator φ 0 V (MvPolynomial.C t) = 0 := by
  refine (cotangentSheafGenerator_eq φ 0 V _).trans ?_
  refine (congrArg (((Adj).unit.app (PresheafCotangent.augmentedModule (Poly φ 0))).app (op V))
    (PresheafCotangent.generator_algebraMap (Poly φ 0) (op V) t)).trans ?_
  exact map_zero _

/-- The differential of a polynomial section commutes with restriction. -/
theorem generator_restrict (n : ℕ) {V V' : C} (f : V' ⟶ V)
    (x : (Poly φ n).left.right.obj (op V)) :
    ((Simp φ).obj (op (SimplexCategory.mk n))).val.map f.op (cotangentSheafGenerator φ n V x) =
      cotangentSheafGenerator φ n V' ((Poly φ n).left.right.map f.op x) := by
  refine Eq.trans ?_ (cotangentSheafGenerator_eq φ n V' _).symm
  refine (congrArg (((Simp φ).obj (op (SimplexCategory.mk n))).val.map f.op)
    (cotangentSheafGenerator_eq φ n V x)).trans ?_
  refine (PresheafOfModules.naturality_apply
    ((Adj).unit.app (PresheafCotangent.augmentedModule (Poly φ n))) f.op _).symm.trans ?_
  exact congrArg (((Adj).unit.app (PresheafCotangent.augmentedModule (Poly φ n))).app (op V'))
    (PresheafCotangent.generator_map (Poly φ n) f.op x).symm

/-- The boundary from degree one to degree zero of the differential of a polynomial section. -/
theorem boundary_one (V : C) (u : (Poly φ 1).left.right.obj (op V)) :
    (((AlgebraicTopology.alternatingFaceMapComplex _).obj (Simp φ)).d 1 0).val.app (op V)
        (cotangentSheafGenerator φ 1 V u) =
      cotangentSheafGenerator φ 0 V
          (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).map
            (SimplexCategory.δ (0 : Fin 2)).op).left.right.app (op V) u) -
        cotangentSheafGenerator φ 0 V
          (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).map
            (SimplexCategory.δ (1 : Fin 2)).op).left.right.app (op V) u) := by
  have hd : ((AlgebraicTopology.alternatingFaceMapComplex _).obj (Simp φ)).d 1 0 =
      (Simp φ).map (SimplexCategory.δ (0 : Fin 2)).op -
        (Simp φ).map (SimplexCategory.δ (1 : Fin 2)).op := by
    refine (AlgebraicTopology.alternatingFaceMapComplex_obj_d (Simp φ) 0).trans ?_
    rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
    rfl
  refine (congrArg (fun k => k.val.app (op V) (cotangentSheafGenerator φ 1 V u)) hd).trans ?_
  exact congrArg₂ (· - ·)
    (cotangentSheafGenerator_map φ (n := 1) (m := 0) (SimplexCategory.δ (0 : Fin 2)).op V u)
    (cotangentSheafGenerator_map φ (n := 1) (m := 0) (SimplexCategory.δ (1 : Fin 2)).op V u)

/-- The boundary from degree two to degree one of the differential of a polynomial section. -/
theorem boundary_two (V : C) (u : (Poly φ 2).left.right.obj (op V)) :
    (((AlgebraicTopology.alternatingFaceMapComplex _).obj (Simp φ)).d 2 1).val.app (op V)
        (cotangentSheafGenerator φ 2 V u) =
      cotangentSheafGenerator φ 1 V
          (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).map
            (SimplexCategory.δ (0 : Fin 3)).op).left.right.app (op V) u) -
        cotangentSheafGenerator φ 1 V
          (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).map
            (SimplexCategory.δ (1 : Fin 3)).op).left.right.app (op V) u) +
        cotangentSheafGenerator φ 1 V
          (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).map
            (SimplexCategory.δ (2 : Fin 3)).op).left.right.app (op V) u) := by
  have hd : ((AlgebraicTopology.alternatingFaceMapComplex _).obj (Simp φ)).d 2 1 =
      (Simp φ).map (SimplexCategory.δ (0 : Fin 3)).op -
        (Simp φ).map (SimplexCategory.δ (1 : Fin 3)).op +
        (Simp φ).map (SimplexCategory.δ (2 : Fin 3)).op := by
    refine (AlgebraicTopology.alternatingFaceMapComplex_obj_d (Simp φ) 1).trans ?_
    rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, Fin.sum_univ_three]
    simp [sub_eq_add_neg]
    rfl
  refine (congrArg (fun k => k.val.app (op V) (cotangentSheafGenerator φ 2 V u)) hd).trans ?_
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·)
    (cotangentSheafGenerator_map φ (n := 2) (m := 1) (SimplexCategory.δ (0 : Fin 3)).op V u)
    (cotangentSheafGenerator_map φ (n := 2) (m := 1) (SimplexCategory.δ (1 : Fin 3)).op V u))
    (cotangentSheafGenerator_map φ (n := 2) (m := 1) (SimplexCategory.δ (2 : Fin 3)).op V u)

end HodgeAtoms.Stack.GeneratorSections
