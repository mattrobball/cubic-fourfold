module

import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms

/-- Over any test scheme a stable map that is monic into the relative target
has at most one endomorphism, also after restriction to an evaluation open. -/
theorem stableMapOpenEnd_of_mono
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
    ∀ β (T : Scheme.{0}) (u : (U β).X.toSchPseudofunctor.obj ⟨op T⟩),
      let f := u.fst.1.fiber.obj.of.obj
      Mono f.map → Subsingleton (u ⟶ u) ∧ Subsingleton (u.fst ⟶ u.fst) := by
  intro X2 X2Stack UXXStack openMapXX M ev U β T u f hf
  have hEndF : Subsingleton (f ⟶ f) := by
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
  refine ⟨⟨fun a b => ?_⟩, hFstHom⟩
  apply CategoricalPullback.hom_ext
  · exact hFstHom.allEq a.fst b.fst
  · exact hSndHom.allEq a.snd b.snd

end HodgeAtoms
