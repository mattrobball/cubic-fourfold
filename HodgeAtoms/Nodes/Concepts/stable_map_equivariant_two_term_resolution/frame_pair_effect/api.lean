module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_class
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_natural
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_rep
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.scheme_change
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_naturality.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_quotient_aut
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import Mathlib.Tactic.Choose

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_system

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_effect
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_naturality.api
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_functions.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_affine_sections.api

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open MonoidalCategory CartesianMonoidalCategory

open scoped MonObj

attribute [local instance] FrameTestSystem.act

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    {z : X.toSchPseudofunctor ⟶ B} {e : (schemeStack S).toSchPseudofunctor ⟶ B}
    {H : Grp (Over S)} {I : Type*} {A : I → Scheme.{0}}
    {v : ∀ i, StackInGroupoids.Hom (schemeStack (A i)) X}
    (D : FrameTestSystem z e H A v)

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposing a comparison over a map of represented presheaves applies the given strong transformation to its components. -/
theorem frameTestWhisker
    {C : SchPseudofunctor.{0}} {U V : Scheme.{0}}
    {u : (schemeStack U).toSchPseudofunctor ⟶ C}
    {w : (schemeStack V).toSchPseudofunctor ⟶ C}
    (g : yoneda.obj U ⟶ yoneda.obj V)
    (α : u ≅ ofPresheafHom g ≫ w) (l : C ⟶ B) :
    ∃ β : (u ≫ l) ≅ ofPresheafHom g ≫ w ≫ l,
      ∀ (T : Scheme.{0}) (p : T ⟶ U), (β.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨p⟩⟩ =
        (l.app ⟨op T⟩).toFunctor.map ((α.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨p⟩⟩) := by
  refine ⟨Bicategory.whiskerRightIso α l ≪≫ (α_ _ _ _),?_⟩
  intro T p
  simp only [Iso.trans_hom,Bicategory.whiskerRightIso_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,Cat.Hom₂.comp_app,Cat.whiskerRight_app,
    Cat.associator_hom_app,eqToHom_refl]
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- A comparison over a map of represented presheaves into the stack induces a cartesian equivariant map whose point effect is the image of the comparison. -/
theorem frameTestMappedEffect
    (i j : I) (g : yoneda.obj (A i) ⟶ yoneda.obj (A j))
    (α : (show (schemeStack (A i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor from v i) ≅
      ofPresheafHom g ≫ v j) (k : A i ⟶ A j) (hk : g = yoneda.map k) :
    ∃ (f : D.W i ⟶ D.W j) (β : ∀ (T : Scheme.{0}) (p : T ⟶ A i),
      (((v i).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩ ⟶
      (((v j).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p ≫ k⟩⟩),
      IsPullback f.left (D.π i).left (D.π j).left k ∧ IsModHom H.X f ∧
      FrameTestEffect D i j k β f ∧
      ∀ T p, β T p ≍ (z.app ⟨op T⟩).toFunctor.map
        ((α.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨p⟩⟩) := by
  subst g
  obtain ⟨b,hb⟩ := frameTestWhisker (u := v i) (w := v j) (yoneda.map k) α z
  obtain ⟨f,hp,hm,he⟩ := frameTestEffectExists D i j k b
  refine ⟨f,_,hp,hm,he,?_⟩
  intro T p
  simp only [frameTestCell,Iso.app_hom,Cat.Hom.toNatIso_hom,
    Pseudofunctor.StrongTrans.isoApp_hom]
  exact (hb T p).heq

variable (F : FrameTestSystem z e H (FrameAffineTest.U (X := X)) FrameAffineTest.v)

set_option backward.isDefEq.respectTransparency false in
/-- A scheme point regarded as a point of the underlying space of a scheme chart. -/
def frameChartPointOfHom
    {Y : StackInGroupoids.{0}} (W : FrameSchemeChart Y) {T : Scheme.{0}}
    (p : T ⟶ W.U) : W.obj.V.obj.obj (op T) := p

set_option backward.isDefEq.respectTransparency false in
/-- A section pair gives an equivariant cartesian comparison from the composite test into the target test, acting on points by the inverse pair isomorphism under the classifying map. -/
theorem framePairEffect
    {Y : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (V : FrameSchemeChart X) (W : FrameSchemeChart Y)
    (s : (sectionPairPresheaf g V.obj hX hY).obj (op W.obj)) :
    let i : FrameAffineTest X := { U := W.U, v := W.v.vcomp g, aff := W.aff }
    let j : FrameAffineTest X := { U := V.U, v := V.v, aff := V.aff }
    let k := framePairMap hX hY g V W s
    ∃ (f : F.W i ⟶ F.W j) (β : ∀ (T : Scheme.{0}) (p : T ⟶ W.U),
      ((i.v.vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩ ⟶
      ((j.v.vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p ≫ k⟩⟩),
      IsPullback f.left (F.π i).left (F.π j).left k ∧ IsModHom H.X f ∧
      FrameTestEffect F i j k β f ∧
      ∀ T p, β T p ≍ (z.app ⟨op T⟩).toFunctor.map
        ((s.2.inv.as.app ⟨op T⟩).toNatTrans.app ⟨⟨frameChartPointOfHom W p⟩⟩) := by
  intro i j k
  exact frameTestMappedEffect F i j s.1.hom s.2.symm k
    (yoneda.map_preimage (X := W.U) (Y := V.U) s.1.hom).symm

end HodgeAtoms
