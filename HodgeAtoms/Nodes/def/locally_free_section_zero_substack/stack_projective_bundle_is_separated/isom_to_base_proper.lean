module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated.isom_space_postcomp_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated.isom_map_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.proper_space_hom_comp_closed_immersion
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a separated Deligne–Mumford stack `Y` and a finite locally free module `F` of constant
rank, including rank zero, objects `a` and `b` of the projective bundle over a scheme `T` with
the same structure map to the base have proper isomorphism projection `Isom_T(a, b) ⟶ T`. -/
theorem stackProjectiveBundle_isomToBase_isProper
    {S : Scheme.{u}} {Y : StackOver S} (hY : IsDeligneMumford Y.X)
    (hYsep : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r)
    (T : Scheme.{u})
    (a b : StackInGroupoids.Hom (schemeStack T) (stackProjectiveBundleStack Y hY F hF).X)
    (hstr :
      (stackProjectiveBundleStack Y hY F hF).str
          ((a.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
        (stackProjectiveBundleStack Y hY F hF).str
          ((b.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))
    (R : SpaceRep a b) :
    IsProperHom R.isomToBase := by
  let π : StackOver.Hom (stackProjectiveBundleStack Y hY F hF) Y :=
    stackProjectiveBundleProj Y hY F hF
  let idT : ULift.{u + 1} (Discrete (T ⟶ T)) := ⟨⟨𝟙 T⟩⟩
  let x := (a.app (.mk (op T))).toFunctor.obj idT
  let y := (b.app (.mk (op T))).toFunctor.obj idT
  have himages :
      Y.str ((π.left.app (.mk (op T))).toFunctor.obj x) =
        Y.str ((π.left.app (.mk (op T))).toFunctor.obj y) := by
    rw [StackOver.Hom.str_app, StackOver.Hom.str_app]
    exact hstr
  let aY : StackInGroupoids.Hom (schemeStack T) Y.X := a ≫ π.left
  let bY : StackInGroupoids.Hom (schemeStack T) Y.X := b ≫ π.left
  have hAlgY : IsAlgebraicStack Y.X := hYsep.1
  obtain ⟨RY, _⟩ := (hAlgY.diagonal T aY).2.2 T bY
  have hstrY :
      Y.str ((aY.app (.mk (op T))).toFunctor.obj idT) =
        Y.str ((bY.app (.mk (op T))).toFunctor.obj idT) := by
    change Y.str ((π.left.app (.mk (op T))).toFunctor.obj x) =
      Y.str ((π.left.app (.mk (op T))).toFunctor.obj y)
    exact himages
  have hPropY : IsProperHom RY.isomToBase := hYsep.2 T aY bY hstrY RY
  -- The bundle projection induces a map of representing spaces, hence a closed immersion of
  -- relative isomorphism presheaves over `T`, cut out by agreement of the projective-bundle
  -- sections; composing with the proper morphism for `Y` gives properness over `T`.
  obtain ⟨q, -, -, hq⟩ := exists_spaceRep_isom_postcomp_map π.left R RY
  obtain ⟨hX, hRY, i, hfactor, hclosed, -⟩ :=
    stackProjectiveBundle_isomMap_exists_closedImmersion hY F hF T a b R RY q hq
  have hcomp : IsProperHom (i ≫ RY.isomToBase) :=
    isProperHom_comp_closedImmersion i RY.isomToBase hX hRY hclosed hPropY
  exact hfactor ▸ hcomp

end HodgeAtoms.Stack
