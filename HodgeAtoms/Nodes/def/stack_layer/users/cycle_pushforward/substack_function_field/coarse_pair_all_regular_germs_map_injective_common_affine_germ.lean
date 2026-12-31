module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Data.Fintype.Order

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Two function-field elements have representatives on one common affine open. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_injective.common_affine_germ"]
theorem coarsePair_allRegularGerms_existsCommonAffineGerm {V : Scheme.{u}}
    [IsIntegral V] :
    ∀ (f g : V.functionField),
      ∃ (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
        (i : U.1 ⟶ V) (hI : IsOpenImmersion i)
        (s t : globalFunctions (yoneda.obj U.1)),
        letI : IsOpenImmersion i := hI
        letI : Nonempty U.1 := U.2.2
        letI : Nonempty i.opensRange :=
          Nonempty.map (fun x : U.1 =>
            (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
        f = V.germToFunctionField i.opensRange
          ((IsOpenImmersion.ΓIsoTop i).hom
            (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) ∧
        g = V.germToFunctionField i.opensRange
          ((IsOpenImmersion.ΓIsoTop i).hom
            (t.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) := by
  intro f g
  obtain ⟨A, hA, a, ha⟩ := V.presheaf.exists_germ_eq (x := genericPoint V) f
  obtain ⟨B, hB, b, hb⟩ := V.presheaf.exists_germ_eq (x := genericPoint V) g
  obtain ⟨R, i, hi, hx, hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := V) (U := A ⊓ B) (x := genericPoint V) ⟨hA, hB⟩
  let : IsOpenImmersion i := hi
  have hx' : genericPoint V ∈ i.opensRange := Scheme.Hom.mem_opensRange.mpr hx
  have hle : i.opensRange ≤ A ⊓ B := hsub
  let j := homOfLE (hle.trans inf_le_left)
  let k := homOfLE (hle.trans inf_le_right)
  obtain ⟨s, hs⟩ := (representedGlobalSectionsEvaluation (Spec R)).surjective
    ((IsOpenImmersion.ΓIsoTop i).inv (V.presheaf.map j.op a))
  obtain ⟨t, ht⟩ := (representedGlobalSectionsEvaluation (Spec R)).surjective
    ((IsOpenImmersion.ΓIsoTop i).inv (V.presheaf.map k.op b))
  rw [representedGlobalSectionsEvaluation_apply] at hs ht
  obtain ⟨x, _⟩ := hx
  refine ⟨⟨Spec R, inferInstance, ⟨x⟩⟩, i, hi, s, t, ?_, ?_⟩
  · rw [hs, Iso.inv_hom_id_apply]
    exact ha.symm.trans (V.presheaf.germ_res_apply j _ hx' a).symm
  · rw [ht, Iso.inv_hom_id_apply]
    exact hb.symm.trans (V.presheaf.germ_res_apply k _ hx' b).symm

end HodgeAtoms.Stack
