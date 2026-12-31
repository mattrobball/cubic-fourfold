module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.cartesian_scheme_sections_descent.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSections
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.discrete_is_stack

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

variable {r : ℕ} (hF : EtaleModuleHasRank F r)


/-- For a Deligne–Mumford stack `Y` and a finite locally free module `F` of rank `r` on its small
étale ringed site, assign to each scheme object `x : T → Y` the sections of the scheme projective
bundle of the dual of the pullback of `F` to `T`. The total category of this section presheaf has
a groupoid as its fibre over every scheme and is a stack for the fppf topology on schemes. -/
theorem stackProjectiveBundleTotal_isStack :
    (∀ T : Scheme.{u}, IsGroupoid ((totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (stackProjectiveBundleSections hY F hF))).obj ⟨op T⟩)) ∧
      (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (stackProjectiveBundleSections hY F hF))).IsStack Scheme.fppfTopology.{u} := by
  let K := Scheme.fppfTopology.{u}
  let X := Y.toSchPseudofunctor
  let Sec := stackProjectiveBundleSections hY F hF
  have hSec : Presieve.IsSheaf ((Pseudofunctor.CoGrothendieck.forget X).inducedTopology K) Sec :=
    cartesianSchemeSections_isSheaf (projectiveBundleTestFun hY F hF)
      (projectiveBundleTestπ hY F hF) (fun a => projectiveBundleTestMap_isPullback hY F hF a)
  exact totalStack_isStack K X (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Sec) Y.isGroupoid
    (fun x => isGroupoid Sec x) Y.isStack (presheafPseudofunctor_isStack _ Sec hSec)








end HodgeAtoms.Stack
