module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.AlgebraicIndependent.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Every element of the function field of an integral affine scheme is the germ of a
global function on some nonempty affine open with an open immersion into V. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.exists.germ_repr"]
theorem coarsePair_allRegularGerms_exists_germRepr {V : Scheme.{u}}
    (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V) [IsIntegral V] :
    ∀ y : V.functionField,
      ∃ (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
        (i : U.1 ⟶ V) (_ : IsOpenImmersion i) (s : globalFunctions (yoneda.obj U.1)),
        letI : Nonempty U.1 := U.2.2
        letI : Nonempty i.opensRange :=
          Nonempty.map (fun x : U.1 =>
            (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
        y = V.germToFunctionField i.opensRange
          ((IsOpenImmersion.ΓIsoTop i).hom
            (representedGlobalSectionsEvaluation U.1 s)) := by
  classical
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · refine ⟨⟨V, hV.1, hV.2.1⟩, 𝟙 V, inferInstance, 0, ?_⟩
    rw [map_zero, map_zero, map_zero]
  · obtain ⟨U, hU, f', hne, hgU, -⟩ := exists_isUnit_germ_eq V y hy
    have hUaff : IsAffineOpen U := hU
    have hΩ : U.ι.opensRange = U := Scheme.Opens.opensRange_ι U
    let hf : Γ(V, U.ι.opensRange) := V.presheaf.map (homOfLE (le_of_eq hΩ)).op f'
    let : Nonempty (U.ι.opensRange) :=
      Nonempty.map (fun x : U => (⟨x.1, by rw [hΩ]; exact x.2⟩ : U.ι.opensRange)) hne
    have hgU' : V.germToFunctionField U.ι.opensRange
        (V.presheaf.map (homOfLE (le_of_eq hΩ)).op f') = y :=
      (TopCat.Presheaf.germ_res_apply V.presheaf (homOfLE (le_of_eq hΩ))
        (genericPoint V) _ f').trans hgU
    refine ⟨⟨U.toScheme, hUaff, hne⟩, U.ι, inferInstance,
      (representedGlobalSectionsEvaluation U.toScheme).symm ((IsOpenImmersion.ΓIsoTop U.ι).inv hf), ?_⟩
    rw [(representedGlobalSectionsEvaluation U.toScheme).apply_symm_apply]
    have hhom : (IsOpenImmersion.ΓIsoTop U.ι).hom ((IsOpenImmersion.ΓIsoTop U.ι).inv hf) = hf :=
      congrArg (fun φ : Γ(V, U.ι.opensRange) ⟶ Γ(V, U.ι.opensRange) => φ hf)
        (IsOpenImmersion.ΓIsoTop U.ι).inv_hom_id
    rw [hhom]
    exact hgU'.symm

end HodgeAtoms.Stack
