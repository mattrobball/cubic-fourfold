module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import StacksFrontier.Homology.DerivedCategory.LocallySmall
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.SheafTensorColimits
import TauCeti.Algebra.Homology.ShortComplex.Colimit
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection_single

public section
open CategoryTheory Limits
namespace HodgeAtoms

universe u v w d

/-- A family of retracts of a derived object sums to that object if the images of
the corresponding projectors sum to its homology in every degree. -/
theorem derivedSumOfProjectorImages
    {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
    [HasDerivedCategory.{d} C] {I : Type w}
    [HasCoproductsOfShape I (DerivedCategory C)]
    {K : DerivedCategory C} (X : I → DerivedCategory C)
    (i : ∀ j, X j ⟶ K) (r : ∀ j, K ⟶ X j) (hi : ∀ j, i j ≫ r j = 𝟙 _)
    (hs : ∀ n : ℤ, IsIso (Sigma.desc (fun j : I =>
      image.ι ((DerivedCategory.homologyFunctor C n).map (r j ≫ i j))))) :
    IsIso (Sigma.desc i) := by
  apply (DerivedCategory.isIso_iff C _).mpr
  intro n
  let F := DerivedCategory.homologyFunctor C n
  have : PreservesColimitsOfShape (Discrete I) (DerivedCategory.Q (C := C)) :=
    Stacks.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts C I
  have : PreservesColimitsOfShape (Discrete I) F :=
    Stacks.CategoryTheory.Limits.preservesColimitsOfShape_of_comp_localization
      DerivedCategory.Q F (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
      (𝟭 C) (DerivedCategory.homologyFunctorFactors C n ≪≫
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).rightUnitor.symm)
  let p (j : I) := F.map (r j ≫ i j)
  have hsplit (j : I) : F.map (i j) ≫ F.map (r j) = 𝟙 _ := by
    rw [← F.map_comp, hi, F.map_id]
  have (j : I) : Mono (F.map (i j)) := mono_of_mono_fac (hsplit j)
  have (j : I) : Epi (F.map (r j)) := epi_of_epi_fac (hsplit j)
  have (j : I) : StrongEpi (F.map (r j)) := strongEpi_of_epi _
  let e (j : I) : F.obj (X j) ≅ image (p j) :=
    image.isoStrongEpiMono (F.map (r j)) (F.map (i j)) (F.map_comp _ _).symm
  let b := Cofan.mk (F.obj K) (fun j : I => image.ι (p j))
  have : IsIso (Sigma.desc b.inj) := hs n
  obtain ⟨h⟩ := nonempty_isColimit_cofan_of_iso _ (Cofan.isColimitOfIsIsoSigmaDesc b)
    e (Iso.refl (F.obj K)) (fun j => F.map (i j)) (fun j => by
      rw [Iso.refl_hom, Category.comp_id]
      exact (image.isoStrongEpiMono_hom_comp_ι (F.map (r j)) (F.map (i j))
        (F.map_comp _ _).symm).symm)
  let a := isColimitCofanMkObjOfIsColimit F X (Sigma.ι X) (coproductIsCoproduct X)
  let s := a.coconePointUniqueUpToIso h
  have he : F.map (Sigma.desc i) = s.hom := by
    refine Cofan.IsColimit.hom_ext a _ _ fun j => ?_
    change F.map (Sigma.ι X j) ≫ F.map (Sigma.desc i) = _
    rw [← F.map_comp, Sigma.ι_comp_desc]
    exact (IsColimit.comp_coconePointUniqueUpToIso_hom a h (Discrete.mk j)).symm
  change IsIso (F.map (Sigma.desc i))
  rw [he]
  exact s.isIso_hom

end HodgeAtoms
