module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.AlgebraicGeometry.AffineScheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPullback_imageContainment
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For fixed data as in `coarsePair_allRegularGerms`, at most one bijection sends each regular
germ on an affine open of the chart to the associated coarse-pair rational germ. Every element of
the function field is represented by such a germ: it is the stalk at the generic point by Stacks
Project, Morphisms, Lemma 29.50.5 (Tag 01RR); stalk elements have local-section representatives by
Stacks Project, Stalks, Section 6.11 (Tag 0078); and affine opens form a basis by Schemes, Lemma
26.9.2 (Tag 01II). -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.unique"]
theorem coarsePair_allRegularGerms_unique {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (hd : DenseRange (Points.map j)) [IsIntegral V]
    (e₁ e₂ : V.functionField ≃
      rationalSection W.W.toStack
        (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)))
    (he₁ : ∀ (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
      (i : U.1 ⟶ V) [IsOpenImmersion i]
      (s : globalFunctions (yoneda.obj U.1)),
      letI : Nonempty U.1 := U.2.2
      letI : Nonempty i.opensRange :=
        Nonempty.map (fun x : U.1 =>
          (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
      e₁ (V.germToFunctionField i.opensRange
        ((IsOpenImmersion.ΓIsoTop i).hom (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))))) =
        coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
          (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)
          (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U i
            (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)) s)
    (he₂ : ∀ (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
      (i : U.1 ⟶ V) [IsOpenImmersion i]
      (s : globalFunctions (yoneda.obj U.1)),
      letI : Nonempty U.1 := U.2.2
      letI : Nonempty i.opensRange :=
        Nonempty.map (fun x : U.1 =>
          (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
      e₂ (V.germToFunctionField i.opensRange
        ((IsOpenImmersion.ΓIsoTop i).hom (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))))) =
        coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
          (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)
          (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U i
            (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)) s) :
    e₁ = e₂ := by
  have hpoint : ∀ x : V.functionField, e₁ x = e₂ x := by
    intro x
    obtain ⟨O, hηO, s₀, hs₀⟩ := V.presheaf.exists_germ_eq x
    obtain ⟨A, hA, hηA, hAsub⟩ :=
      AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hηO
    let U : { U : Scheme // IsAffine U ∧ Nonempty U } :=
      ⟨A.toScheme, hA, ⟨⟨genericPoint V, hηA⟩⟩⟩
    let i : U.1 ⟶ V := A.ι
    letI : IsOpenImmersion i := inferInstance
    letI : Nonempty i.opensRange :=
      Nonempty.map (fun x : U.1 =>
        (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
    have hiO : i.opensRange ≤ O := by
      intro y hy
      rcases Scheme.Hom.mem_opensRange.mp hy with ⟨z, rfl⟩
      exact hAsub z.property
    let t₀ : Γ(V, i.opensRange) := V.presheaf.map (homOfLE hiO).op s₀
    let t : Γ(U.1, ⊤) := (IsOpenImmersion.ΓIsoTop i).inv t₀
    let s : globalFunctions (yoneda.obj U.1) :=
      ⟨fun j => Scheme.Γ.map j.val.op t, fun {j j'} f => by
        have h : j.val.op ≫ f.hom = j'.val.op := by
          rw [← f.map_val]
          rfl
        change (Scheme.Γ.map j.val.op ≫ Scheme.Γ.map f.hom) t = _
        rw [← Functor.map_comp, h]⟩
    have hsEval : s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)) = t := by
      change Scheme.Γ.map (𝟙 U.1).op t = t
      rfl
    have hIso : (IsOpenImmersion.ΓIsoTop i).hom t = t₀ := by
      simp [t]
    have hgerm : V.germToFunctionField i.opensRange t₀ = x := by
      dsimp [t₀, Scheme.germToFunctionField]
      rw [TopCat.Presheaf.germ_res_apply]
      exact hs₀
    have hrepr : ∃ s : globalFunctions (yoneda.obj U.1),
        V.germToFunctionField i.opensRange
          ((IsOpenImmersion.ΓIsoTop i).hom
            (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) = x := by
      refine ⟨s, ?_⟩
      rw [hsEval, hIso, hgerm]
    obtain ⟨s, hs⟩ := hrepr
    rw [← hs, he₁ U i s, he₂ U i s]
  exact Equiv.ext hpoint

end HodgeAtoms.Stack
