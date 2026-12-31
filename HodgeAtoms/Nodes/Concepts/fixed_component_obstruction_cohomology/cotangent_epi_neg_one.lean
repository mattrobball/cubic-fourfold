module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.is_dm_conormal_differential.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseSheafification
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.cotangent_epi_neg_one.reduction
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.cotangent_epi_neg_one.derivation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.evaluation_transpose
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.cotangent_epi_neg_one.conormal_sheaf

public section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Stacks.CategoryTheory.Sheaf Stacks.Sites.Conormal
open PresheafOfModulesOfCommRing
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
/-- For a closed immersion of Deligne--Mumford stacks whose conormal
differential has a retraction, the map of cotangent complexes is onto in
degree minus one. -/
theorem relativeDmCotangentDescent_epi_neg_one {S : Scheme.{u}} (X F : StackOver S)
    (hX : IsDeligneMumford X.X) (hF : IsDeligneMumford F.X) (i : StackInGroupoids.Hom F.X X.X)
    (hi : Stack.IsClosedImmersion i) (hS : IsDeligneMumford (schemeStack S))
    (cell : (i ≫ X.toBase : F.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      F.toBase ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation X.toBase) (C : RelativeDmCotangentPresentation F.toBase)
    (s : (dmModulePullback i hX hF).obj (dmBaseDifferentials hX X.toBase) ⟶
      dmConormalModule i hX hF)
    (hs : dmConormalDifferential hF hX hS i X.toBase ≫ s = 𝟙 _) :
    Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules F.X) (-1)).map
      (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack X.toBase F.toBase i
        (𝟙 (schemeStack S).toSchPseudofunctor) cell A C).val) := by
  let g1 := inducedEtaleRingedToposMorphism X.toBase hS hX
  let η := inducedEtaleRingedToposMorphism i hX hF
  have hsurj : Presheaf.IsLocallySurjective (etaleTopology F.X.toSchPseudofunctor)
      η.structureMap.hom := isLocallySurjective_structureMap_of_isClosedImmersion hX hF hi
  have h1 : (etaleTopology F.X.toSchPseudofunctor).WEqualsLocallyBijective CommRingCat.{u + 1} :=
    Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijective_commRingCat.{u + 1, u + 1, 0} _
  have h2 := etaleSite_hasBinaryProducts X.X hX
  let _ : HasDerivedCategory.{u + 1} (targetModules.{u + 1, u + 1, u + 1}
      (etaleTopology F.X.toSchPseudofunctor) (structureSheafCommRing F.X.toSchPseudofunctor)) :=
    smallEtaleHasDerivedCategory F.X
  obtain ⟨R', a, ha, t, ht, hred⟩ :=
    relativeDmCotangentDescent_epi_neg_one_of_tower X F hX hF i hS cell A C
  apply hred
  obtain ⟨e, -, he⟩ := dmConormalModule_iso_conormalSheaf X F hX hF i hi
  refine towerCotangentBaseChange_epi_of_directImage_derivation g1.structureMap η a t ht
    ((sheafDifferentialPair g1.structureMap).2.postcomp
      (((dmModulePullbackAdj i hX hF).homEquiv _ _ (s ≫ e.hom)).val)) ?_
  intro V U p z hz
  obtain ⟨y, hy, hy'⟩ := he (op U) ⟨_, hz⟩
  have hd := (dmConormalDifferential_spec hF hX hS i X.toBase).app_dmConormalClass
    V U p z y (hy.trans (dmConormalPulledBackFunction_def i hX hF p z).symm)
  have hsy : s.val.app (op U) ((dmConormalDifferential hF hX hS i X.toBase).val.app (op U)
      (dmConormalClass i hX hF U y)) = dmConormalClass i hX hF U y :=
    congrArg (fun f => f.val.app (op U) (dmConormalClass i hX hF U y)) hs
  have hev := dmEvaluateDirectImage_transpose i hX hF
    (sheafDifferentialPair g1.structureMap).1 _ (s ≫ e.hom) p
    ((sheafDifferentialPair g1.structureMap).2.d z)
  rw [dmEvaluateDirectImage_eq, ← hd] at hev
  refine hev.trans ?_
  change e.hom.val.app (op U) (s.val.app (op U) _) = _
  rw [hsy, ← hy']
  exact Stacks.SheafOfModules.iso_inv_hom_app_apply e.symm (op U) _

end HodgeAtoms
