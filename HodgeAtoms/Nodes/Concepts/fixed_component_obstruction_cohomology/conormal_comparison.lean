module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.tower_epi
public import StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequenceSquare
import StacksFrontier.Deformation.ToposThickening.CanonicalObstructionBaseNaturality

public section

open CategoryTheory Limits Stacks.CategoryTheory.Sheaf Stacks.Sites.Conormal
open Stacks.Deformation.ToposThickening.CotangentObstruction

namespace HodgeAtoms

universe u
variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  {Q R O P : Sheaf J CommRingCat.{u}}
  [J.WEqualsLocallyBijective CommRingCat.{u}]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory (targetModules.{u,u,u} J O)]

set_option backward.isDefEq.respectTransparency false

/-- The comparison needed to get surjectivity in degree minus one can be
verified on conormal generators of the two quotients. -/
theorem towerCotangentBaseChange_epi_of_conormal
    (g : Q ⟶ R) (h : R ⟶ O) (φ : R ⟶ P) (π : P ⟶ O) (σ : O ⟶ P)
    [Presheaf.IsLocallySurjective J h.hom] [Presheaf.IsLocallySurjective J π.hom]
    (hφ : φ ≫ π = h) (hσ : σ ≫ π = 𝟙 O) (hg : g ≫ φ = g ≫ h ≫ σ)
    (s : Stacks.Sites.Conormal.conormalSheaf.{u,u,u,u} J P O π ⟶ Stacks.Sites.Conormal.conormalSheaf.{u,u,u,u} J R O h)
    (hs : ∀ (U : Cᵒᵖ) (x : kernelIdeal h.hom U)
      (hx : φ.hom.app U x ∈ kernelIdeal π.hom U),
      s.val.app U (conormalClass.{u,u,u,u} J P P O (𝟙 P) π U ⟨_, hx⟩) =
        conormalClass.{u,u,u,u} J R R O (𝟙 R) h U x) :
    Epi ((DerivedCategory.homologyFunctor _ (-1)).map
      (DerivedCategory.Q.map (towerCotangentBaseChange.{u,u,u} J g h))) := by
  subst h
  have he : conormalBaseMap φ π ≫ s = 𝟙 _ := by
    refine sheafify_hom_ext J R O (φ ≫ π) (conormalPresheaf (φ ≫ π).hom) _ (fun U x => ?_)
    obtain ⟨y, rfl⟩ := (kernelIdeal (φ ≫ π).hom U).toCotangent_surjective x
    have e := conormalSheafMapOfSquare_conormalClass.{u,u,u,u} J R P R P O O
      (𝟙 R) (𝟙 P) (φ ≫ π) π φ (𝟙 O) (Category.comp_id _).symm U y
    exact (congrArg (fun z => s.val.app U z) e).trans (hs U y _)
  have : Mono (conormalBaseMap φ π) := by
    have : Mono (conormalBaseMap φ π ≫ s) := by rw [he]; infer_instance
    exact mono_of_mono _ s
  let v := towerCotangentChangeOfBase.{u,u,u} J φ π
  let w := (cotangentComplexHomologyNegOneIsoConormal.{u,u,u} J π).hom
  have : Mono (HomologicalComplex.homologyMap v (-1) ≫ w) := by
    dsimp only [v, w]
    rw [homologyMap_towerCotangentChangeOfBase_conormalIso_hom]
    infer_instance
  have : Mono (HomologicalComplex.homologyMap v (-1)) := mono_of_mono _ w
  apply towerCotangentBaseChange_epi_of_section g (φ ≫ π) φ π σ rfl hσ hg
  let z := (DerivedCategory.homologyFunctorFactors (targetModules.{u,u,u} J O) (-1)).hom.app
    (cotangentComplex.{u,u,u} J π)
  have : Mono ((DerivedCategory.homologyFunctor _ (-1)).map (DerivedCategory.Q.map v) ≫ z) := by
    dsimp only [z]
    rw [DerivedCategory.homologyFunctorFactors_hom_naturality]
    infer_instance
  exact mono_of_mono ((DerivedCategory.homologyFunctor _ (-1)).map (DerivedCategory.Q.map v)) z

end HodgeAtoms
