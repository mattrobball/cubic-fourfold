module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.aligned_projection
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.adjusted
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
import HodgeAtoms.Nodes.def.stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.def.chow.edidin_graham_equivariant_chow_group_public.mixed.api
public section

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans


namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtensionTotalComparison

/-- Compose the vertical comparison with the image of a change of source,
tracking both the test marking and the fixed torsor. -/
theorem mixedVerticalTotalMap_comp
    {G : Grp (Over S)} {F Y : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y}
    (f : A.action ⟶ B.action)
    {v : StackActionQuotientTotal G B} {w' w : StackActionQuotientTotal G A}
    {t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (k : w' ⟶ w) (e : v ⟶ (stackActionQuotientTotalMap G f).obj w')
    {V : Scheme.{0}}
    (hv : (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).IsHomLift (𝟙 V) e.base)
    (a : w.base.base.left ⟶ V) (b : w'.base.base.left ⟶ V) (c : v.base.base.left ⟶ V)
    (hb : ∃ h, b = eqToHom h) (hc : ∃ h, c = eqToHom h)
    (hn : k.base.base.left ≫ a = b)
    (s : w.base ⟶ t) (r : w'.base ⟶ t) (p : v.base ⟶ t)
    (hk : k.base ≫ s = r) (he : e.base ≫ r = p) :
    ∃ j : v ⟶ (stackActionQuotientTotalMap G f).obj w,
      j.base.base.left ≫ a = c ∧ j.base ≫ s = p := by
  let m : v.base ⟶ w'.base := e.base
  refine ⟨e ≫ (stackActionQuotientTotalMap G f).map k, ?_, ?_⟩
  · change (m.base.left ≫ k.base.base.left) ≫ a = c
    rw [Category.assoc, hn]
    have hh := IsHomLift.fac' (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))) (𝟙 V) e.base
    change m.base.left = _ at hh
    obtain ⟨_, rfl⟩ := hb
    obtain ⟨_, rfl⟩ := hc
    rw [hh]
    simp only [Category.id_comp, eqToHom_trans]
    exact eqToHom_trans _ _
  · change (m ≫ k.base) ≫ s = p
    exact (Category.assoc m k.base s).trans ((congrArg (m ≫ ·) hk).trans he)

/-- Combine a testwise alignment in the action quotient with a vertical
comparison for the equivariant map on the same test. -/
theorem mixedAlignedTotalMap
    {G : Grp (Over S)} {F Y : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y}
    (f : A.action ⟶ B.action)
    {C : SchPseudofunctor.{0}}
    (W : C.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (χ : (W ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙
      totalProj (quotientSlice G.X (Over.mk (𝟙 S))) ≅ Pseudofunctor.CoGrothendieck.forget C)
    (hχ : ∀ x, ∃ h, χ.hom.app x = eqToHom h)
    {v : StackActionQuotientTotal G B} {x' x : C.CoGrothendieck}
    {t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (i : x' ⟶ x) (hx : x'.base = x.base) (hi : i.base = eqToHom hx)
    (e : v ⟶ (stackActionQuotientTotalMap G f).obj (W.obj x'))
    (hv : (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).IsHomLift (𝟙 x'.base) e.base)
    (c : v.base.base.left ⟶ x.base) (hc : ∃ h, c = eqToHom h)
    (s : (W.obj x).base ⟶ t) (r : (W.obj x').base ⟶ t) (p : v.base ⟶ t)
    (hk : (W.map i).base ≫ s = r) (he : e.base ≫ r = p) :
    ∃ j : v ⟶ (stackActionQuotientTotalMap G f).obj (W.obj x),
      j.base.base.left ≫ χ.hom.app x = c ∧ j.base ≫ s = p := by
  have hn := χ.hom.naturality i
  change (W.map i).base.base.left ≫ χ.hom.app x = χ.hom.app x' ≫ i.base at hn
  rw [hi] at hn
  rw [hx] at hv
  refine mixedVerticalTotalMap_comp (G := G) (A := A) (B := B) f (W.map i) e hv
    (χ.hom.app x) _ c ?_ hc hn s r p hk he
  obtain ⟨h, hh⟩ := hχ x'
  exact ⟨h.trans hx, by rw [hh]; exact eqToHom_trans h hx⟩

end HodgeAtoms.Stack
