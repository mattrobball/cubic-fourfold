module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_normalized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_terminal
import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
public noncomputable section
open scoped CategoryTheory.MonoidalCategory
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

/-- On the identity section pair the pulled transition function is
the sheafified value on the original space. -/
theorem bigJFixed_chart_function {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (A : AlgSpace.{0}) (f : StackInGroupoids.Hom Y X)
    (t : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (w : (ofAlgSpace A).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w) :
    let V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨A,t,ht⟩
    let W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨A,w,hw⟩
    ∀ p : (sectionPairPresheaf f V hX hY).obj (op W), p.1 = 𝟙 A →
      ∀ v : globalFunctions A.obj,
        chartRingSection Y W (globalFunctionsMap p.1.hom v) =
          (toSheafify (etaleTopology Y.toSchPseudofunctor)
            (structurePresheaf Y.toSchPseudofunctor)).app (op W) v := by
  intro V W p hp v
  rw [chartRingSection_eq, hp]
  exact congrArg ((toSheafify _ (structurePresheaf Y.toSchPseudofunctor)).app (op W))
    (globalFunctionsMap_id_apply v)
end HodgeAtoms
