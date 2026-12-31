module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pullback_epi
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.restricted_topology_cofinal
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseShortExact
import StacksFrontier.AlgebraicGeometry.Spaces.ShortExactQuasicoherent
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Pushforward
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

/-- Pulling back morphisms of finite locally free modules along a stack morphism is
functorial for composition. -/
theorem stackFiniteLocallyFree_pullbackMap_comp
    {W Z : StackInGroupoids.{u}} (p : StackInGroupoids.Hom W Z)
    {M N P : StackFiniteLocallyFreeModule Z}
    (φ : M.carrier ⟶ N.carrier) (ψ : N.carrier ⟶ P.carrier) :
    stackFiniteLocallyFree_pullbackMap p (φ ≫ ψ) =
      stackFiniteLocallyFree_pullbackMap p φ ≫
        stackFiniteLocallyFree_pullbackMap p ψ := by
  apply SheafOfModules.hom_ext
  simp only [SheafOfModules.comp_val, stackFiniteLocallyFree_pullbackMap_val]
  exact Functor.map_comp _ _ _

/-- Pulling back the zero morphism of finite locally free modules along a stack morphism
gives the zero morphism. -/
theorem stackFiniteLocallyFree_pullbackMap_zero
    {W Z : StackInGroupoids.{u}} (p : StackInGroupoids.Hom W Z)
    {M N : StackFiniteLocallyFreeModule Z} :
    stackFiniteLocallyFree_pullbackMap p (0 : M.carrier ⟶ N.carrier) = 0 := by
  apply SheafOfModules.hom_ext
  rw [stackFiniteLocallyFree_pullbackMap_val]
  rfl

/-- Pullback along any stack morphism preserves short exact sequences of finite locally free
modules.  Exactness is checked sectionwise: pullback is precomposition on the big site. -/
theorem stackFiniteLocallyFree_pullbackMap_shortExact
    {W Z : StackInGroupoids.{u}} (p : StackInGroupoids.Hom W Z)
    {M N P : StackFiniteLocallyFreeModule Z}
    {u : M.carrier ⟶ N.carrier} {v : N.carrier ⟶ P.carrier}
    {h : u ≫ v = 0}
    (hS : (ShortComplex.mk u v h).ShortExact) :
    (ShortComplex.mk
      (stackFiniteLocallyFree_pullbackMap p u)
      (stackFiniteLocallyFree_pullbackMap p v)
      (by
        rw [← stackFiniteLocallyFree_pullbackMap_comp, h,
          stackFiniteLocallyFree_pullbackMap_zero])).ShortExact := by
  have hW := restrictedTopology_hasSheafify_addCommGrp W
  have hZ := restrictedTopology_hasSheafify_addCommGrp Z
  haveI : HasSheafify
      ((Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology) AddCommGrpCat.{u} := hW.1
  haveI :
      ((Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology).WEqualsLocallyBijective AddCommGrpCat.{u} := hW.2
  haveI : HasSheafify
      ((Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology) AddCommGrpCat.{u} := hZ.1
  haveI :
      ((Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology).WEqualsLocallyBijective AddCommGrpCat.{u} := hZ.2
  let S := ShortComplex.mk
    (stackFiniteLocallyFree_pullbackMap p u)
    (stackFiniteLocallyFree_pullbackMap p v)
    (by
      rw [← stackFiniteLocallyFree_pullbackMap_comp, h,
        stackFiniteLocallyFree_pullbackMap_zero])
  change S.ShortExact
  haveI : Epi v := hS.epi_g
  haveI : Epi (stackFiniteLocallyFree_pullbackMap p v) :=
    stackFiniteLocallyFree_pullbackMap_epi p v
  refine Stacks.SheafOfModules.shortExact_of_sectionwise_of_epi (S := S) ?_ ?_
  · intro T
    have hmono : Mono u := hS.mono_f
    have hinj := Stacks.SheafOfModules.injective_app_of_mono u
      (op ((Pseudofunctor.CoGrothendieck.map p).obj T.unop))
    rw [stackFiniteLocallyFree_pullbackMap_val]
    exact hinj
  · intro T
    have hex := Stacks.SheafOfModules.exact_val_app_of_shortExact hS
      (op ((Pseudofunctor.CoGrothendieck.map p).obj T.unop))
    rw [stackFiniteLocallyFree_pullbackMap_val p u,
      stackFiniteLocallyFree_pullbackMap_val p v]
    exact hex

end HodgeAtoms.Stack
