module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import Mathlib.CategoryTheory.Sites.LocallySurjective
import HodgeAtoms.Nodes.Concepts.bf_full_cone_of_delta_epi.epi_surjective_on_affine
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Epimorphisms of finite locally free modules are locally surjective

A section of the target of an epimorphism of finite locally free modules on a stack lies in the
image after restriction to the members of an affine open cover of the test scheme.
-/

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The restrictions of an object of the total category of a stack to the members of an affine open
cover of its scheme generate a covering sieve. -/
theorem generate_affineCover_mem_restrictedTopology
    {F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}} (V : F.CoGrothendieck) :
    Sieve.generate (Presieve.ofArrows
        (fun i : V.base.affineCover.I₀ =>
          (⟨V.base.affineCover.X i, (F.map (V.base.affineCover.f i).op.toLoc).toFunctor.obj V.fiber⟩ :
            F.CoGrothendieck))
        (fun i => (⟨V.base.affineCover.f i, 𝟙 _⟩ : (⟨V.base.affineCover.X i,
          (F.map (V.base.affineCover.f i).op.toLoc).toFunctor.obj V.fiber⟩ : F.CoGrothendieck) ⟶ V))) ∈
      (Pseudofunctor.CoGrothendieck.forget F).restrictedTopology Scheme.fppfTopology V := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff, Presieve.map_ofArrows]
  refine Scheme.zariskiTopology_le_fppfTopology _ ?_
  refine Precoverage.generate_mem_toGrothendieck ?_
  exact (Scheme.ofArrows_mem_precoverage_iff _).mpr
    ⟨fun x => ⟨V.base.affineCover.idx x, V.base.affineCover.covers x⟩, fun i =>
      inferInstanceAs (IsOpenImmersion (V.base.affineCover.f i))⟩

/-- Every section of the target of an epimorphism `δ` of finite locally free modules on a stack lies
locally in the image of `δ`. -/
theorem stackFiniteLocallyFree_epi_imageSieve_mem {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z} (δ : M₀.carrier ⟶ M₁.carrier) [Epi δ]
    (V : Z.toSchPseudofunctor.CoGrothendieck)
    (b : ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid))).obj
        M₁.carrier).obj.obj (op V)) :
    Presheaf.imageSieve ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid))).map δ).hom b ∈
      (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology V := by
  refine GrothendieckTopology.superset_covering _ ?_ (generate_affineCover_mem_restrictedTopology V)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  have : IsAffine (⟨V.base.affineCover.X i, (Z.toSchPseudofunctor.map
      (V.base.affineCover.f i).op.toLoc).toFunctor.obj V.fiber⟩ :
        Z.toSchPseudofunctor.CoGrothendieck).base := inferInstanceAs (IsAffine (V.base.affineCover.X i))
  obtain ⟨a, ha⟩ := stackFiniteLocallyFree_epi_surjective_on_affine δ
    (⟨V.base.affineCover.X i, (Z.toSchPseudofunctor.map
      (V.base.affineCover.f i).op.toLoc).toFunctor.obj V.fiber⟩ :
        Z.toSchPseudofunctor.CoGrothendieck)
    (((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid))).obj
        M₁.carrier).obj.map (Quiver.Hom.op ⟨V.base.affineCover.f i, 𝟙 _⟩) b)
  exact ⟨a, ha⟩

end HodgeAtoms.Stack
