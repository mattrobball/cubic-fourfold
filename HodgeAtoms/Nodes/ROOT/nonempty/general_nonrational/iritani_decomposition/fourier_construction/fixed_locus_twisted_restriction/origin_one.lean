module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_test
import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedEquivalence
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory

attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
set_option quotPrecheck false in
local notation "IdAt" Y:arg =>
  let F := (schemeStack Y).toSchPseudofunctor
  (⟨AlgSpace.ofScheme.obj Y, 𝟙 F,
    isRepresentableWith_strongTrans_id (U := Y) (P := @Etale) (fun _ => inferInstance)⟩ :
    AlgebraicSpaceEtaleObject F)

/-- A unit endomorphism taking the normalized value one on the affine
identity chart is the identity on the entire étale site. -/
theorem bigJFixed_origin_one {R : Type} [CommRing R] :
    let U := Spec (.of R)
    let V := IdAt U
    let X := (schemeStack U).toSchPseudofunctor
    ∀ d : 𝟙_ (DifferentialStackModules (schemeStack U)) ⟶ 𝟙_ _,
    d.val.app (op V) (1 : (structureSheafCommRing X).obj.obj (op V)) =
      (toSheafify (etaleTopology X) (structurePresheaf X)).app (op V)
        ((representedGlobalSectionsEvaluation U).symm ((Scheme.ΓSpecIso (.of R)).inv 1)) →
    d = 𝟙 _ := by
  intro U V X d hd
  obtain ⟨hV⟩ := bigJFixed_unit_terminal U
  apply (Stacks.SheafOfModules.unitHomEquivOfIsTerminal hV
    (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X)))).injective
  change d.val.app (op V) (1 : (structureSheafCommRing X).obj.obj (op V)) = (1 : (structureSheafCommRing X).obj.obj (op V))
  refine hd.trans ?_
  rw [map_one, map_one]
  exact map_one ((toSheafify (etaleTopology X) (structurePresheaf X)).app (op V)).hom

end HodgeAtoms
