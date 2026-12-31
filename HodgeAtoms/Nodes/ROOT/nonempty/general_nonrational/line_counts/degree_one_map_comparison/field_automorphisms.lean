module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

set_option linter.style.haveILetI false

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms

/-- A field-valued stable map that is a closed immersion has no automorphisms in the open stack
or in the stable-map stack. -/
@[blueprint "stable_map_open_object_automorphisms_of_closed_immersion"]
theorem stableMapOpenObjectAutomorphismsOfClosedImmersion
    (V : SmoothProjectiveComplexVariety)
    (UXX : (schemePower V.over 2).left.Opens) :
    let X2 := schemePower V.over 2
    let X2Stack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack X2.left, schemeStackMap X2.hom⟩
    let UXXStack : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩
    let openMapXX : StackOver.Hom UXXStack X2Stack :=
      StackOver.Hom.mk' (schemeStackMap UXX.ι) (fun T a =>
        Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom)
    let M (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (ComplexPoint V.over)) : StackOver (Spec (CommRingCat.of ℂ)) :=
      stableMapDMRealization V 2 β
    let ev (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (ComplexPoint V.over)) : StackOver.Hom (M β) X2Stack :=
      evaluationProductMorphism V 2 β
    let U (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (ComplexPoint V.over)) : StackOver (Spec (CommRingCat.of ℂ)) :=
      StackOver.twoFibreProduct (ev β) openMapXX
    (∀ β (K : Type) [Field K]
      (u : (U β).X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      let f := u.fst.1.fiber.obj.of.obj
      IsClosedImmersion f.map →
      Subsingleton (Aut u) ∧ Subsingleton (Aut u.fst)) := by
  intro X2 X2Stack UXXStack openMapXX M ev U β K _inst u f hf
  have hEndF : Subsingleton (f ⟶ f) := by
    haveI : IsClosedImmersion f.map := hf
    refine ⟨fun a b => ?_⟩
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    exact (cancel_mono f.map).mp (a.hom_comp_map.trans b.hom_comp_map.symm)
  let ξ := u.fst.1.fiber
  let m := ξ.obj
  let p := m.of
  have hP : Subsingleton (p ⟶ p) := by
    refine ⟨fun φ ψ => ?_⟩
    exact (ObjectProperty.ι _).map_injective
      (hEndF.allEq ((ObjectProperty.ι _).map φ) ((ObjectProperty.ι _).map ψ))
  have hM : Subsingleton (m ⟶ m) := by
    refine ⟨fun φ ψ => ?_⟩
    exact (CategoryTheory.Core.inclusion _).map_injective
      (hP.allEq ((CategoryTheory.Core.inclusion _).map φ)
        ((CategoryTheory.Core.inclusion _).map ψ))
  have hXi : Subsingleton (ξ ⟶ ξ) := by
    refine ⟨fun φ ψ => ?_⟩
    exact (ObjectProperty.ι _).map_injective
      (hM.allEq ((ObjectProperty.ι _).map φ) ((ObjectProperty.ι _).map ψ))
  have hFstHom : Subsingleton (u.fst ⟶ u.fst) := by
    let T := Spec (CommRingCat.of K)
    let g := SliceExtension.g u.fst
    let x := (SliceExtension.base_eq u.fst).symm ▸ ξ
    have hx : (inclFibre T g).obj x = u.fst := SliceExtension.mk_eta u.fst
    have hX : Subsingleton (x ⟶ x) := by
      have transport
          {F : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}}
          {B B' : Over (Spec (CommRingCat.of ℂ))} (e : B' = B)
          {z : ↑(F.obj ⟨op B⟩)} (hz : Subsingleton (z ⟶ z)) :
          Subsingleton ((e ▸ z) ⟶ (e ▸ z)) := by
        subst e
        exact hz
      exact transport (SliceExtension.base_eq u.fst).symm (z := ξ) hXi
    rw [← hx]
    refine ⟨fun a b => ?_⟩
    exact (Functor.FullyFaithful.ofFullyFaithful (inclFibre T g)).homEquiv.symm.injective
      (hX.allEq _ _)
  have hSndHom : Subsingleton (u.snd ⟶ u.snd) :=
    inferInstanceAs (Subsingleton (
      (show ULift (Discrete _) from u.snd).down ⟶
      (show ULift (Discrete _) from u.snd).down))
  refine ⟨?_, ?_⟩
  · refine ⟨fun a b => ?_⟩
    apply Aut.ext
    apply Iso.ext
    apply CategoricalPullback.hom_ext
    · exact hFstHom.allEq a.asIso.hom.fst b.asIso.hom.fst
    · exact hSndHom.allEq a.asIso.hom.snd b.asIso.hom.snd
  · refine ⟨fun a b => ?_⟩
    apply Aut.ext
    apply Iso.ext
    exact hFstHom.allEq a.asIso.hom b.asIso.hom

end HodgeAtoms
