module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_atlas
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_atlas_paste
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift_app_squareComparison
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift.api
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_atlas_base_change
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_presentation_cell

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Stacks.CategoryTheory.Limits.CategoricalPullback

set_option backward.isDefEq.respectTransparency false

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option quotPrecheck false in
local notation "fstP" => TauCeti.Stack.twoFiberProduct.fst.{1,0}
set_option quotPrecheck false in
local notation "sndP" => TauCeti.Stack.twoFiberProduct.snd.{1,0}

/-- The chart comparison induced by an étale cover satisfies the
compatibility required in a relative cotangent presentation. -/
def productPresentationCell {X B : StackInGroupoids.{0}} (p : StackInGroupoids.Hom X B)
    (a : SmoothAtlas B.toSchPseudofunctor) (c : SmoothAtlas X.toSchPseudofunctor)
    (j : c.U ⟶ a.U)
    (s : StackInGroupoids.Hom (schemeStack c.U) (twoFibreProductStack p a.map))
    (u : s ≫ fstP p a.map ≅ c.map) (v : s ≫ sndP p a.map ≅ SchemeMap j)
    (h : IsRepresentableWith (HoldsViaSome @Etale) s)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) s) :
    RelativeDmCotangentPresentation p where
  source := c
  base := a
  chartMap := j
  chartComm := (chartSquareCell s (fstP p a.map) (sndP p a.map) p a.map c.map
    (SchemeMap j) (twoFibreProductComm p a.map) u v).symm
  etaleCover := by
    refine ⟨s, u, v, ?_, h, hs⟩
    apply Iso.ext
    simp only [chartSquareCell, Iso.symm_inv, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Iso.symm_hom]
    erw [← Category.assoc, ← Bicategory.comp_whiskerRight, u.hom_inv_id,
      Bicategory.id_whiskerRight, Category.id_comp]

/-- The source atlas may be kept fixed when changing the base atlas by a
cartesian square. The chart comparison over the base is the prescribed one. -/
theorem productAtlasMap {X B D : StackInGroupoids.{0}}
    (p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (π : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (a : SmoothAtlas D.toSchPseudofunctor) (b : SmoothAtlas B.toSchPseudofunctor)
    (k : b.U ⟶ a.U) (ek : SchemeMap k ≫ a.map ≅ b.map ≫ π)
    (c : SmoothAtlas X.toSchPseudofunctor)
    (j : c.U ⟶ b.U)
    (s : (schemeStack c.U).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{1,0} p b.map)
    (u : s ≫ fstP p b.map ≅ c.map) (v : s ≫ sndP p b.map ≅ SchemeMap j)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) s)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) s)
    (L : TauCeti.Stack.twoFiberProduct.{1,0} p b.map ⟶
      TauCeti.Stack.twoFiberProduct.{1,0} (p.vcomp π) a.map)
    (l₁ : L ≫ fstP (p.vcomp π) a.map ≅ fstP p b.map)
    (l₂ : L ≫ sndP (p.vcomp π) a.map ≅ sndP p b.map ≫ SchemeMap k)
    (h : IsRepresentableWith (HoldsViaSome @Etale) (s ≫ L) ∧
      IsRepresentableWith (HoldsViaSome @Surjective) (s ≫ L))
    (key : let R := fstP p b.map
           let S := sndP p b.map
           let f : X.toSchPseudofunctor ⟶ D.toSchPseudofunctor := p.vcomp π
           l₁.hom ▷ f ≫ ((α_ R p π).inv ≫ (twoFibreProductComm.{0, 1} p b.map).hom ▷ π ≫
             (α_ S b.map π).hom ≫ S ◁ ek.inv ≫ (α_ S (SchemeMap k) a.map).inv) =
           (α_ L (fstP f a.map) f).hom ≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) L (twoFibreProductComm.{0, 1} f a.map)).hom ≫
             (α_ L (sndP f a.map) a.map).inv ≫ l₂.hom ▷ a.map) :
    ∃ (G : RelativeDmCotangentPresentation p) (F : RelativeDmCotangentPresentation (p.vcomp π))
      (P : RelativeDmCotangentPresentationMap F G (𝟙 X.toSchPseudofunctor) π
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (p.vcomp π))),
      G.base = b ∧ F.base = a ∧ HEq P.baseMap k ∧ HEq P.baseComm ek ∧ IsIso P.sourceMap := by
  let R := fstP p b.map
  let S := sndP p b.map
  let f : X.toSchPseudofunctor ⟶ D.toSchPseudofunctor := p.vcomp π
  let z := s ≫ L
  let U := fstP f a.map
  let V := sndP f a.map
  let x := (α_ s L U) ≪≫ Bicategory.whiskerLeftIso s l₁
  let y := (α_ s L V) ≪≫ Bicategory.whiskerLeftIso s l₂ ≪≫ (α_ s S (SchemeMap k)).symm ≪≫
    Bicategory.whiskerRightIso v (SchemeMap k) ≪≫ schemeStackMapCompIso j k _ rfl
  let C : SmoothAtlas X.toSchPseudofunctor := ⟨c.U, s ≫ R,
    isRepresentableWith_of_iso u.symm c.isSmooth, isRepresentableWith_of_iso u.symm c.isSurjective⟩
  let F := productPresentationCell f a C (j ≫ k) z x y h.1 h.2
  let gcell := ((α_ s R p) ≪≫ Bicategory.whiskerLeftIso s (twoFibreProductComm.{0, 1} p b.map) ≪≫
    (α_ s S b.map).symm ≪≫ Bicategory.whiskerRightIso v b.map).symm
  let G : RelativeDmCotangentPresentation p := ⟨b, C, j, gcell, by
    refine ⟨s, Iso.refl _, v, ?_, ht, hs⟩
    apply Iso.ext
    simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom,
      Bicategory.id_whiskerRight, Category.id_comp]
    rfl⟩
  let i := 𝟙 c.U
  let γ : SchemeMap i ≫ z ≅ s ≫ L :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_id_eq (X := c.U))) z ≪≫
        Bicategory.leftUnitor (B := SchPseudofunctor.{0}) z
  let l := l₁ ≪≫ (ρ_ R).symm
  let src := Bicategory.whiskerLeftIso (SchemeMap i) x.symm ≪≫
    (α_ (SchemeMap i) z U).symm ≪≫ Bicategory.whiskerRightIso γ U ≪≫
    (α_ s L U) ≪≫ Bicategory.whiskerLeftIso s l ≪≫ (α_ s R (𝟙 _)).symm
  have hj : i ≫ (j ≫ k) = j ≫ k := Category.id_comp _
  suffices H : ∃ P : RelativeDmCotangentPresentationMap F G (𝟙 X.toSchPseudofunctor) π
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f), HEq P.baseMap k ∧
      HEq P.baseComm ek ∧ IsIso P.sourceMap by
    obtain ⟨P,hP⟩ := H
    exact ⟨G,F,P,rfl,rfl,hP⟩
  refine ⟨⟨i,k,src,ek,hj,?_⟩, HEq.rfl, HEq.rfl, (inferInstance : IsIso (𝟙 c.U))⟩
  refine relativeDmCotangent_mapA_coherent (f' := p) F b k (𝟙 X.toSchPseudofunctor) π
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f) ek z x y ?_ L l l₂ ?_
    s j v i γ hj src rfl gcell rfl
  · apply Iso.ext
    change x.hom ▷ f ≫ (chartSquareCell z U V f a.map C.map (SchemeMap (j ≫ k))
      (twoFibreProductComm f a.map) x y).hom = _
    simp only [chartSquareCell, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Iso.symm_hom]
    erw [← Category.assoc, ← Bicategory.comp_whiskerRight, x.hom_inv_id,
      Bicategory.id_whiskerRight, Category.id_comp]
    rfl
  · dsimp only
    simp only [l, Iso.trans_hom, Iso.symm_hom, Bicategory.comp_whiskerRight, Category.assoc]
    erw [Bicategory.triangle_assoc R f, ← Category.assoc ( (ρ_ R).inv ▷ f),
      ← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.id_comp]
    exact key

end HodgeAtoms.Stack
