module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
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

/-- If the germs of two sections over affine opens of an integral scheme agree in the
function field, the sections agree on some nonempty affine open contained in both images. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.exists.common_refinement"]
theorem coarsePair_allRegularGerms_exists_commonRefinement {V : Scheme.{u}}
    (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V) [IsIntegral V]
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V) [IsOpenImmersion i]
    (U₀ : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i₀ : U₀.1 ⟶ V) [IsOpenImmersion i₀]
    (s : globalFunctions (yoneda.obj U.1))
    (s₀ : globalFunctions (yoneda.obj U₀.1))
    (h : letI : Nonempty U.1 := U.2.2
      letI : Nonempty i.opensRange :=
        Nonempty.map (Set.rangeFactorization (fun x : U.1 => i x)) U.2.2
      letI : Nonempty U₀.1 := U₀.2.2
      letI : Nonempty i₀.opensRange :=
        Nonempty.map (Set.rangeFactorization (fun x : U₀.1 => i₀ x)) U₀.2.2
      V.germToFunctionField i.opensRange
          ((IsOpenImmersion.ΓIsoTop i).hom
            (representedGlobalSectionsEvaluation U.1 s)) =
        V.germToFunctionField i₀.opensRange
          ((IsOpenImmersion.ΓIsoTop i₀).hom
            (representedGlobalSectionsEvaluation U₀.1 s₀))) :
    ∃ D : V.Opens, ∃ _ : Nonempty ↥D, IsAffineOpen D ∧
      ∃ h1 : D ≤ i.opensRange, ∃ h2 : D ≤ i₀.opensRange,
        V.presheaf.map (homOfLE h1).op ((IsOpenImmersion.ΓIsoTop i).hom
            (representedGlobalSectionsEvaluation U.1 s)) =
          V.presheaf.map (homOfLE h2).op ((IsOpenImmersion.ΓIsoTop i₀).hom
            (representedGlobalSectionsEvaluation U₀.1 s₀)) := by
  classical
  set a : Γ(V, i.opensRange) := (IsOpenImmersion.ΓIsoTop i).hom
    (representedGlobalSectionsEvaluation U.1 s) with ha
  set a' : Γ(V, i₀.opensRange) := (IsOpenImmersion.ΓIsoTop i₀).hom
    (representedGlobalSectionsEvaluation U₀.1 s₀) with ha'
  have hne1 : Nonempty ((i.opensRange) : V.Opens) :=
    Nonempty.map (Set.rangeFactorization (fun x : U.1 => i x)) U.2.2
  have hne2 : Nonempty ((i₀.opensRange) : V.Opens) :=
    Nonempty.map (Set.rangeFactorization (fun x : U₀.1 => i₀ x)) U₀.2.2
  letI : Nonempty i.opensRange := hne1
  letI : Nonempty i₀.opensRange := hne2
  have hgx1 : genericPoint V ∈ i.opensRange :=
    ((genericPoint_spec V).mem_open_set_iff (i.opensRange).isOpen).mpr (by simpa using hne1)
  have hgx2 : genericPoint V ∈ i₀.opensRange :=
    ((genericPoint_spec V).mem_open_set_iff (i₀.opensRange).isOpen).mpr (by simpa using hne2)
  have hgxD : genericPoint V ∈ i.opensRange ⊓ i₀.opensRange :=
    TopologicalSpace.Opens.mem_inf.mpr ⟨hgx1, hgx2⟩
  obtain ⟨W, hW, hgW, hWD⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp V.isBasis_affineOpens) hgxD
  have h1 : W ≤ i.opensRange := hWD.trans inf_le_left
  have h2 : W ≤ i₀.opensRange := hWD.trans inf_le_right
  letI : Nonempty W := ⟨⟨genericPoint V, hgW⟩⟩
  have hg1 : V.germToFunctionField W (V.presheaf.map (homOfLE h1).op a) =
      V.germToFunctionField i.opensRange a :=
    TopCat.Presheaf.germ_res_apply V.presheaf (homOfLE h1) (genericPoint V) hgW a
  have hg2 : V.germToFunctionField W (V.presheaf.map (homOfLE h2).op a') =
      V.germToFunctionField i₀.opensRange a' :=
    TopCat.Presheaf.germ_res_apply V.presheaf (homOfLE h2) (genericPoint V) hgW a'
  have hg12 : V.germToFunctionField W (V.presheaf.map (homOfLE h1).op a) =
      V.germToFunctionField W (V.presheaf.map (homOfLE h2).op a') := by
    rw [hg1, hg2]
    exact h
  have heq : V.presheaf.map (homOfLE h1).op a = V.presheaf.map (homOfLE h2).op a' :=
    V.germToFunctionField_injective W hg12
  exact ⟨W, ⟨⟨genericPoint V, hgW⟩⟩, hW, h1, h2, heq⟩

end HodgeAtoms.Stack
