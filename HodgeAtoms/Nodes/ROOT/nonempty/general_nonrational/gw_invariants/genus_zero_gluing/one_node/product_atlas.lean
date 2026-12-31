module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_refinement

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- **The product atlas.** Let `B = D × Y` be 2-Cartesian over `Spec K`, with `Y` smooth,
and let `a` be a smooth atlas of `D`. Then there is a smooth atlas `b` of `B` whose scheme is
the pullback of `a.U → Spec K` along `Y → Spec K`, with the induced comparisons to `a`, to
`Y` and to `Spec K`, and the comparison to `a` is a smooth atlas lift over `B → D`. -/
@[blueprint "product_atlas.exists_productAtlas"]
theorem exists_productAtlas {K : Type} [Field K] {B D : StackInGroupoids.{0}}
    {Y : Scheme.{0}} (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    (y : Y ⟶ Spec (CommRingCat.of K)) [Smooth y]
    (d : StackInGroupoids.Hom D (schemeStack (Spec (CommRingCat.of K)))) (π : StackInGroupoids.Hom B D)
    (v : StackInGroupoids.Hom B (schemeStack Y)) (hsq : IsTwoCartesian v π (schemeStackMap y) d)
    (a : SmoothAtlas D.toSchPseudofunctor) :
    ∃ (b : SmoothAtlas B.toSchPseudofunctor) (k : b.U ⟶ a.U) (m : b.U ⟶ Y)
      (s : a.U ⟶ Spec (CommRingCat.of K))
      (ek : SchemeMap k ≫ a.map ≅ b.map ≫ π) (em : SchemeMap m ≅ b.map ≫ v)
      (es : SchemeMap s ≅ a.map ≫ d),
      IsPullback m k y s ∧ IsSmoothAtlasLift π a b k ek ∧
        ∃ (r : StackInGroupoids.Hom (schemeStack b.U) (twoFibreProductStack π a.map))
          (eB : r ≫ TauCeti.Stack.twoFiberProduct.fst π a.map ≅ b.map)
          (eD : r ≫ TauCeti.Stack.twoFiberProduct.snd π a.map ≅ SchemeMap k),
          smoothAtlasLiftCell π a b k r eB eD = ek ∧
          ∀ w : Scheme.{0}ᵒᵖ, (r.app ⟨w⟩).toFunctor.IsEquivalence := by
  obtain ⟨s_a, ⟨hs_a⟩⟩ := exists_schemeStackMap_iso (a.map ≫ d)
  have hsqR : IsTwoCartesian v π (schemeStackMap y) d := hsq
  let bU := Limits.pullback s_a y
  have hθ : yoneda.map (Limits.pullback.snd s_a y) ≫ yoneda.map y =
      yoneda.map (Limits.pullback.fst s_a y) ≫ yoneda.map s_a := by
    simp only [← Functor.map_comp]
    exact congrArg yoneda.map (Limits.pullback.condition).symm
  have θcone : (SchemeMap (Limits.pullback.snd s_a y)) ≫ schemeStackMap y ≅
      ((SchemeMap (Limits.pullback.fst s_a y)) ≫ a.map) ≫ d :=
    (Pseudofunctor.ofPresheafMapComp (yoneda.map (Limits.pullback.snd s_a y))
        (yoneda.map y)).symm ≪≫
      eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hθ) ≪≫
      Pseudofunctor.ofPresheafMapComp (yoneda.map (Limits.pullback.fst s_a y))
        (yoneda.map s_a) ≪≫
      Bicategory.whiskerLeftIso (SchemeMap (Limits.pullback.fst s_a y)) hs_a.symm ≪≫
      (Bicategory.associator (SchemeMap (Limits.pullback.fst s_a y)) a.map d).symm
  obtain ⟨bmap, ⟨hbmap_v⟩, ⟨hbmap_π⟩⟩ := isTwoCartesian_lift_over_scheme hsq
    (SchemeMap (Limits.pullback.snd s_a y))
    ((SchemeMap (Limits.pullback.fst s_a y)) ≫ a.map) θcone
  have θouter : (bmap ≫ v) ≫ schemeStackMap y ≅
      (SchemeMap (Limits.pullback.fst s_a y)) ≫ (a.map ≫ d) :=
    Bicategory.whiskerRightIso hbmap_v (schemeStackMap y) ≪≫ θcone ≪≫
      Bicategory.associator (SchemeMap (Limits.pullback.fst s_a y)) a.map d
  have hY : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (schemeStack bU).toSchPseudofunctor.obj V),
      (((bmap.vcomp v).app V).toFunctor.obj z).down.as =
        z.down.as ≫ Limits.pullback.snd s_a y := by
    intro V z
    have h := Discrete.eq_of_hom ((hbmap_v.hom.as.app V).toNatTrans.app z)
    have h2 : (((SchemeMap (Limits.pullback.snd s_a y)).app V).toFunctor.obj z).down.as =
        z.down.as ≫ Limits.pullback.snd s_a y := rfl
    exact h.trans h2
  have hOuterCell : IsTwoCartesianWithCell (schemeStackMap y) (a.map.vcomp d)
      (bmap.vcomp v) (SchemeMap (Limits.pullback.fst s_a y)) θouter := by
    refine (isTwoCartesianWithCell_iff_points).mpr ⟨?_, ?_, ?_⟩
    · intro V x y f g _ _
      exact HodgeAtoms.schemeStack_hom_subsingleton V f g
    · intro V x y aa bb _
      obtain ⟨⟨u1⟩⟩ := x
      obtain ⟨⟨u2⟩⟩ := y
      have hYeq : u1 ≫ Limits.pullback.snd s_a y = u2 ≫ Limits.pullback.snd s_a y := by
        have h := Discrete.eq_of_hom aa
        rw [hY V ⟨⟨u1⟩⟩, hY V ⟨⟨u2⟩⟩] at h
        exact h
      have hAeq : u1 ≫ Limits.pullback.fst s_a y = u2 ≫ Limits.pullback.fst s_a y :=
        Discrete.eq_of_hom bb
      have hxy : u1 = u2 := Limits.pullback.hom_ext hAeq hYeq
      subst hxy
      exact ⟨𝟙 _, HodgeAtoms.schemeStack_hom_subsingleton V _ _,
        HodgeAtoms.schemeStack_hom_subsingleton V _ _⟩
    · intro V aa bb θ
      obtain ⟨⟨u⟩⟩ := aa
      obtain ⟨⟨w⟩⟩ := bb
      have hθ : u ≫ y = w ≫ s_a := by
        have h1 := Discrete.eq_of_hom θ
        have h2 := Discrete.eq_of_hom ((hs_a.hom.as.app V).toNatTrans.app ⟨⟨w⟩⟩)
        exact h1.trans h2
      have hTopObj : ((bmap.vcomp v).app V).toFunctor.obj
          ⟨⟨Limits.pullback.lift w u hθ.symm⟩⟩ = ⟨⟨u⟩⟩ := by
        set z := ((bmap.vcomp v).app V).toFunctor.obj
          ⟨⟨Limits.pullback.lift w u hθ.symm⟩⟩ with hz
        obtain ⟨⟨u'⟩⟩ := z
        have h1 := hY V ⟨⟨Limits.pullback.lift w u hθ.symm⟩⟩
        rw [← hz] at h1
        have hd : u' = u := h1.trans (Limits.pullback.lift_snd w u hθ.symm)
        rw [hd]
      have hLeftObj : ((SchemeMap (Limits.pullback.fst s_a y)).app V).toFunctor.obj
          ⟨⟨Limits.pullback.lift w u hθ.symm⟩⟩ = ⟨⟨w⟩⟩ := by
        set z := ((SchemeMap (Limits.pullback.fst s_a y)).app V).toFunctor.obj
          ⟨⟨Limits.pullback.lift w u hθ.symm⟩⟩ with hz
        obtain ⟨⟨w'⟩⟩ := z
        have h1 : (((SchemeMap (Limits.pullback.fst s_a y)).app V).toFunctor.obj
            ⟨⟨Limits.pullback.lift w u hθ.symm⟩⟩).down.as =
            Limits.pullback.lift w u hθ.symm ≫ Limits.pullback.fst s_a y := rfl
        rw [← hz] at h1
        have hd : w' = w := h1.trans (Limits.pullback.lift_fst w u hθ.symm)
        rw [hd]
      exact ⟨⟨⟨Limits.pullback.lift w u hθ.symm⟩⟩, eqToHom hTopObj, eqToHom hLeftObj,
        HodgeAtoms.schemeStack_hom_subsingleton V _ _⟩
  have hOuter : IsTwoCartesian (A := schemeStack bU) (B := schemeStack Y)
      (C := schemeStack a.U) (D := schemeStack (Spec (CommRingCat.of K)))
      (bmap.vcomp v) (SchemeMap (Limits.pullback.fst s_a y))
      (schemeStackMap y) (a.map.vcomp d) :=
    isTwoCartesian_of_withCell hOuterCell
  have hCartB : IsTwoCartesian (A := schemeStack bU) (B := B)
      (C := schemeStack a.U) (D := D) bmap
      (SchemeMap (Limits.pullback.fst s_a y)) π a.map :=
    isTwoCartesian_paste_cancel_scheme (Spec (CommRingCat.of K)) rfl rfl hsqR hOuter hbmap_π
  obtain ⟨cell', hcellEq⟩ := hCartB.exists_lift_isEquivalence
  let r_b : StackInGroupoids.Hom (schemeStack bU) (twoFibreProductStack π a.map) :=
    twoFibreProductLift π a.map bmap (SchemeMap (Limits.pullback.fst s_a y)) cell'
  have hrEquiv : ∀ w : Scheme.{0}ᵒᵖ,
      ((r_b).app ⟨w⟩).toFunctor.IsEquivalence := fun w => hcellEq w
  have hrRepEtale : IsRepresentableWith (HoldsViaSome @Etale) r_b :=
    IsRepresentableWith.of_fiberwiseEquiv r_b
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff r_b).mpr
        (fun T => hrEquiv (Opposite.op T))) (HoldsViaSome @Etale)
      (fun T => holdsViaSome_id (P := @Etale) (fun W => inferInstanceAs (Etale (𝟙 W))) T)
  have hrRepSmooth : IsRepresentableWith (HoldsViaSome @Smooth) r_b :=
    IsRepresentableWith.of_fiberwiseEquiv r_b
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff r_b).mpr
        (fun T => hrEquiv (Opposite.op T))) (HoldsViaSome @Smooth)
      (fun T => holdsViaSome_id (P := @Smooth) (fun W => inferInstanceAs (Smooth (𝟙 W))) T)
  have hrRepSurj : IsRepresentableWith (HoldsViaSome @Surjective) r_b :=
    IsRepresentableWith.of_fiberwiseEquiv r_b
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff r_b).mpr
        (fun T => hrEquiv (Opposite.op T))) (HoldsViaSome @Surjective)
      (fun T => holdsViaSome_id (P := @Surjective) (fun W => inferInstanceAs (Surjective (𝟙 W))) T)
  let b : SmoothAtlas B.toSchPseudofunctor := ⟨bU, bmap,
    isRepresentableWith_of_iso
      (twoFibreProductLift_fstIso π a.map bmap
        (SchemeMap (Limits.pullback.fst s_a y)) cell')
      (compositionRepresentableEtaleSmooth r_b
        (TauCeti.Stack.twoFiberProduct.fst π a.map) hrRepEtale
        (twoFiberProductFst_isRepresentableWith_gen π a.map B.isGroupoid
          (schemeStack a.U).isGroupoid a.isSmooth)),
    isRepresentableWith_of_iso
      (twoFibreProductLift_fstIso π a.map bmap
        (SchemeMap (Limits.pullback.fst s_a y)) cell')
      (compositionRepresentableSurjective r_b
        (TauCeti.Stack.twoFiberProduct.fst π a.map) hrRepEtale hrRepSurj
        (twoFiberProductFst_isRepresentableWith_gen π a.map B.isGroupoid
          (schemeStack a.U).isGroupoid a.isSurjective))⟩
  refine ⟨b, Limits.pullback.fst s_a y, Limits.pullback.snd s_a y, s_a,
    smoothAtlasLiftCell π a b (Limits.pullback.fst s_a y) r_b
      (twoFibreProductLift_fstIso π a.map bmap (SchemeMap (Limits.pullback.fst s_a y)) cell')
      (twoFibreProductLift_sndIso π a.map bmap (SchemeMap (Limits.pullback.fst s_a y)) cell'),
    hbmap_v.symm, hs_a.symm, (IsPullback.of_hasPullback s_a y).flip, ?_, ?_⟩
  exact (isSmoothAtlasLift_iff π a b _ _).mpr ⟨r_b,
    twoFibreProductLift_fstIso π a.map bmap (SchemeMap (Limits.pullback.fst s_a y)) cell',
    twoFibreProductLift_sndIso π a.map bmap (SchemeMap (Limits.pullback.fst s_a y)) cell',
    rfl, hrRepSmooth, hrRepSurj⟩
  exact ⟨r_b, twoFibreProductLift_fstIso π a.map bmap (SchemeMap (Limits.pullback.fst s_a y)) cell',
    twoFibreProductLift_sndIso π a.map bmap (SchemeMap (Limits.pullback.fst s_a y)) cell',
    rfl, hrEquiv⟩

end HodgeAtoms.Stack
