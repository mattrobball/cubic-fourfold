module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import TauCeti.Algebra.Category.ModuleCat.Differentials.Presheaf

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing PresheafOfModulesOfCommRing.DifferentialsConstruction

universe u

namespace HodgeAtoms.Stack

/-- The presheaf on the scheme-object site of an étale object `V` of the small étale site of `X`
of the sectionwise Kähler differentials of the restriction of a morphism of sheaves of
commutative rings `α : S ⟶ O_X`, pushed forward along the chart site functor with the
sheafification unit of the structure presheaf as the scalar comparison. -/
@[blueprint "HodgeAtoms.Stack.relativeChartDifferentialPresheaf"]
def relativeChartDifferentialPresheaf {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {S : Sheaf (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1}}
    (α : S ⟶ structureSheafCommRing X.toSchPseudofunctor) :
    PresheafOfModules.{u + 1}
      (chartRealizationStructureRingPresheaf (ofAlgSpace V.V).toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat) := by
  let F := relativeChartSiteFunctor V
  let η := toSheafify (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor)
  let φ : (chartRealizationStructureRingPresheaf (ofAlgSpace V.V).toSchPseudofunctor ⋙
      forget₂ CommRingCat RingCat) ⟶
      (F.op ⋙ (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing X.toSchPseudofunctor)).obj) :=
    ⟨fun U => (forget₂ CommRingCat RingCat).map (η.app (F.op.obj U)),
      fun U W g => (CategoryTheory.Functor.whiskerRight η
        (forget₂ CommRingCat RingCat)).naturality (F.op.map g)⟩
  exact (PresheafOfModules.pushforward (F := F) φ).obj (relativeDifferentials' α.hom)

end HodgeAtoms.Stack
