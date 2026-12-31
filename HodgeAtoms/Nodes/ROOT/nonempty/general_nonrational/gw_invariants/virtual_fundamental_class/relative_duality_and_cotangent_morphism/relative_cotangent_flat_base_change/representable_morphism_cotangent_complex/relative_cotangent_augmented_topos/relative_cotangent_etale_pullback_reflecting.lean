module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification.api
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphismHom
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.CechNerveSpectralSequence

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- The sheaf-valued Čech pullback functor reflects étale covering sieves: if the
coproduct comparison from the coproduct of the images of the domains of arrows in a
sieve to the image of its codomain is an epimorphism of sheaves on the total site,
then the sieve is étale covering. -/
@[blueprint "relative_cotangent_etale_pullback_reflecting"]
theorem relativeCechEtalePullbackFunctor_reflects_covering (hX : IsDeligneMumford X) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let K := SimplicialSpaceEtaleSite.topology D
    letI : HasWeakSheafify K (Type (u + 1)) := (@instHasSheafifyType _ _ K).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) :=
      Sheaf.instHasColimitsOfSize
    let uFunc := relativeCechEtalePullbackFunctor hS f hf a hX
    ∀ (c : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S : Sieve c),
      Epi (Limits.Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ c // S.arrows k }) => uFunc.map i.2.1) →
      S ∈ etaleTopology X.toSchPseudofunctor c := by
  intro D K uFunc c Z hZ
  let : HasWeakSheafify K (Type (u + 1)) := (@instHasSheafifyType _ _ K).isRightAdjoint
  let : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  let J := etaleTopology X.toSchPseudofunctor
  let A := presheafToSheaf J (Type (u + 1))
  let ε := (relativeCotangentAugmentation hS f hf a hX).geometric
  have : ∀ F, IsIso (ε.adj.unit.app F) := relativeCechDescentGeometricUnitIso hS f hf a hX
  have : ε.L.Faithful := ε.adj.faithful_L_of_mono_unit_app
  obtain ⟨e⟩ : Nonempty (uFunc ≅ yoneda ⋙ A ⋙ ε.L) :=
    relativeCechLiftIdentification_natIso hS f hf a hX
  -- Each leg factors through the sieve. Cancel the joint epimorphism after pullback.
  have hE : Epi (A.map Z.functorInclusion) := by
    constructor
    intro G u v huv
    apply ε.L.map_injective
    apply (cancel_epi (e.hom.app c)).mp
    apply Epi.left_cancellation (self := hZ)
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc,
      e.hom.naturality_assoc, e.hom.naturality_assoc]
    have hi : A.map (yoneda.map i.2.1) ≫ u = A.map (yoneda.map i.2.1) ≫ v := by
      rw [← (Stacks.CategoryTheory.Sieve.toFunctor_comp_functorInclusion Z) i.2.1 i.2.2, A.map_comp,
        Category.assoc, Category.assoc, huv]
    have hi' := congrArg ε.L.map hi
    rw [ε.L.map_comp, ε.L.map_comp] at hi'
    exact congrArg (e.hom.app i.1 ≫ ·) hi'
  -- The identity section locally lifts to the sieve, hence the sieve covers.
  have hloc : Presheaf.IsLocallySurjective J Z.functorInclusion :=
    (Stacks.Cohomology.isLocallySurjective_iff_epi_presheafToSheaf_map J _).mpr hE
  have hcover := Presheaf.IsLocallySurjective.imageSieve_mem
    (CA := fun T : Type (u + 1) => T) (FA := TypeCat.Fun) (self := hloc) (U := c)
    (yonedaEquiv (𝟙 (yoneda.obj c)))
  refine J.superset_covering ?_ hcover
  intro d k hk
  change ∃ t : { l : d ⟶ c // Z l }, t.val = k ≫ 𝟙 c at hk
  rw [Category.comp_id] at hk
  obtain ⟨t, ht⟩ := hk
  rw [← ht]
  exact t.property

end HodgeAtoms.Stack
