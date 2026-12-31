module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.cotangent_epi_neg_one
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.exact_retract
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.homology_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right

/-!
# Cohomology of a summand of an obstruction theory on a closed substack

Let `i : F ⟶ X` be a closed immersion whose conormal differential splits, and let `ρ` be a summand of
the restriction of an obstruction theory of `X`. If the projector of `ρ` kills the conormal sheaf and
does not change the map to the cotangent complex of `F`, then the restriction of this map to the
summand is an isomorphism on `H⁰` and an epimorphism on `H⁻¹`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A composite with a map given by a pulled back map, in terms of the pullback of the composite. -/
private theorem homology_comp_of_eq {C D A : Type*} [Category* C] [Category* D] [Category* A]
    (P : C ⥤ D) (H : D ⥤ A) {E L N : C} (m : E ⟶ L) (κ : L ⟶ N) {N' : D} (d : P.obj N ⟶ N')
    {Q : A} (s : H.obj N' ⟶ Q) (w : H.obj (P.obj L) ⟶ Q) (h : w = H.map (P.map κ ≫ d) ≫ s) :
    H.map (P.map m) ≫ w = H.map (P.map (m ≫ κ) ≫ d) ≫ s := by
  rw [h, P.map_comp, Category.assoc, H.map_comp (P.map m), Category.assoc]

/-- A summand `ρ` of the restriction of an obstruction theory `m` along a closed immersion `i` maps
to the cotangent complex by an isomorphism on `H⁰` and an epimorphism on `H⁻¹`, if its projector
kills the conormal sheaf in `H⁰` and does not change the map to the cotangent complex. -/
theorem closed_summand_cohomology {S : Scheme.{u}} (X F : StackOver S)
    (hX : IsDeligneMumford X.X) (hF : IsDeligneMumford F.X) (i : StackInGroupoids.Hom F.X X.X)
    (hi : Stack.IsClosedImmersion i) (hS : IsDeligneMumford (schemeStack S))
    (cell : (i ≫ X.toBase : F.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      F.toBase ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation X.toBase) (C : RelativeDmCotangentPresentation F.toBase)
    {E : DerivedCategory (DifferentialStackModules X.X)}
    (m : E ⟶ A.cotangentObject hX hS.isAlgebraicStack)
    (h₀ : IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules F.X) 0).map
      ((dmStackDerivedPullback i hX hF).map m)))
    (h₁ : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules F.X) (-1)).map
      ((dmStackDerivedPullback i hX hF).map m)))
    {N : DerivedCategory (DifferentialStackModules F.X)}
    (ρ : Retract N ((dmStackDerivedPullback i hX hF).obj E))
    (habs : (ρ.r ≫ ρ.i) ≫ (dmStackDerivedPullback i hX hF).map m ≫
        (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack X.toBase F.toBase i
          (𝟙 (schemeStack S).toSchPseudofunctor) cell A C).val =
      (dmStackDerivedPullback i hX hF).map m ≫
        (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack X.toBase F.toBase i
          (𝟙 (schemeStack S).toSchPseudofunctor) cell A C).val)
    (s : (dmModulePullback i hX hF).obj (dmBaseDifferentials hX X.toBase) ⟶
      dmConormalModule i hX hF)
    (hs : dmConormalDifferential hF hX hS i X.toBase ≫ s = 𝟙 _)
    (hk : ∀ w : (DerivedCategory.homologyFunctor (DifferentialStackModules F.X) 0).obj
        ((dmStackDerivedPullback i hX hF).obj E) ≅
          (dmModulePullback i hX hF).obj (dmBaseDifferentials hX X.toBase),
      w.hom = (DerivedCategory.homologyFunctor (DifferentialStackModules F.X) 0).map
          ((dmStackDerivedPullback i hX hF).map
              (m ≫ dmCotangentToDifferentials (X := X) hX A) ≫
            dmDegreeZeroPullback i hX hF _) ≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso
            (DifferentialStackModules F.X) 0).hom.app _ →
      dmConormalDifferential hF hX hS i X.toBase ≫ w.inv ≫
        (DerivedCategory.homologyFunctor (DifferentialStackModules F.X) 0).map (ρ.r ≫ ρ.i) = 0) :
    IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules F.X) 0).map
        (ρ.i ≫ (dmStackDerivedPullback i hX hF).map m ≫
          (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack X.toBase F.toBase
            i (𝟙 (schemeStack S).toSchPseudofunctor) cell A C).val)) ∧
      Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules F.X) (-1)).map
        (ρ.i ≫ (dmStackDerivedPullback i hX hF).map m ≫
          (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack X.toBase F.toBase
            i (𝟙 (schemeStack S).toSchPseudofunctor) cell A C).val)) := by
  obtain ⟨d', w₀, z, hd', hw₀, -, hsq⟩ := dmCotangent_homologyZero_square X F hX hF i
    (𝟙 (schemeStack S).toSchPseudofunctor) cell A C
  obtain ⟨hepi, hz, hexact⟩ := dmConormal_differential_exact_right X F hX hF i hi cell hS d' hd'
  have hδ := relativeDmCotangentDescent_epi_neg_one X F hX hF i hi hS cell A C s hs
  let w := @asIso _ _ _ _ _ h₀ ≪≫ w₀
  refine homology_retract_of_right_exact ρ _ habs ?_ (ShortComplex.mk _ d' hz) hexact w z ?_
    (hk w (homology_comp_of_eq _ _ m _ _ _ _ hw₀))
  · rw [Functor.map_comp]
    exact @epi_comp _ _ _ _ _ _ h₁ _ hδ
  · rw [Functor.map_comp, Category.assoc]
    exact (congrArg (fun k => _ ≫ k) hsq).trans (Category.assoc _ _ _).symm

end HodgeAtoms
