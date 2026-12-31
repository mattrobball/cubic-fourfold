module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareTwistedLift_atlasCover

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X S X' S' : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : StackInGroupoids.Hom X S)
    (f' : StackInGroupoids.Hom X' S')
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hf' : IsRepresentableWith (fun _ _ _ => True) f')
    (a : SmoothAtlas S.toSchPseudofunctor) (a' : SmoothAtlas S'.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "UnprimedDiagram" => strictifyRepresentedDiagram
    (relativeCechDiagram f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)

set_option quotPrecheck false in
local notation "PrimedDiagram" => strictifyRepresentedDiagram
    (relativeCechDiagram f' a'.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)

set_option quotPrecheck false in
local notation "PrimedTotalSite" => SimplicialSpaceEtaleSite PrimedDiagram

set_option quotPrecheck false in
local notation "raw" U:arg => ObjectProperty.FullSubcategory.obj U

set_option backward.isDefEq.respectTransparency false in
/-- A singleton covering on which the base-changed structure map factors through
an atlas of the original target degree. -/
theorem relativeCechSquareAtlasTriangle
    (p : PrimedDiagram ⟶ UnprimedDiagram) (W : PrimedTotalSite) :
    ∃ (B : PrimedTotalSite) (γ : B ⟶ W) (A : Scheme.{u})
      (aat : yoneda.obj A ⟶ ((UnprimedDiagram).obj (raw W).right).obj)
      (s : (raw B).left ⟶ AlgSpace.ofScheme.obj A),
      EtaleAtlas aat ∧ s.hom ≫ aat =
        (raw B).hom.hom ≫ ((PrimedDiagram).map (InducedCategory.Hom.hom γ).right ≫
          p.app (raw W).right).hom ∧
      Sieve.ofArrows (fun _ : Unit => B) (fun _ => γ) ∈
        (SimplicialSpaceEtaleSite.topology PrimedDiagram) W := by
  obtain ⟨A, aat, ha⟩ := ((UnprimedDiagram).obj (raw W).right).property.exists_etaleAtlas
  obtain ⟨B, hd, γ, s, hr, hw, hp, hc⟩ :=
    relativeCechSquareTwistedLift_atlasCover hS hS' f f' hf hf' a a' p W aat ha
  refine ⟨B, γ, A, aat, s, ha, hp.w.symm.trans ?_, hc⟩
  rw [hr]
  exact (Category.assoc (InducedCategory.Hom.hom γ).left.hom (raw W).hom.hom
    (p.app (raw W).right).hom).symm.trans
      ((congrArg (fun j => j ≫ (p.app (raw W).right).hom)
        (congrArg InducedCategory.Hom.hom hw)).trans (Category.assoc _ _ _))

end HodgeAtoms.Stack
