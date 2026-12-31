module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_groupoid_laws
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The kernel pair of a represented presentation is a groupoid scheme over `S`: if
`s ≫ q = t ≫ q`, the representing scheme `Z` of `P ×_{W'} P`, with its two projections,
carries composition, identity and inverse from composition and inversion of isomorphisms
in the fibres of `W'`, as a groupoid over `S` (the object and arrow identifications lie
over `S`, so `q` is the structure morphism of the object scheme), and its points over a
test scheme are exactly the pairs of maps into `P` equipped with an isomorphism of their
`W'` points. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_data_groupoid_scheme"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openData_groupoidScheme
    (W' : StackInGroupoids.{u}) (P : Scheme.{u})
    (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (Rrep : SpaceRep pW' pW') (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Rrep.space)
    (s t : Z ⟶ P) (hs : yoneda.map s = e.hom ≫ Rrep.toSource)
    (ht : yoneda.map t = e.hom ≫ Rrep.toBase)
    (S : Scheme.{u}) (q : P ⟶ S) (hq : s ≫ q = t ≫ q) :
    ∃ (G : Stacks.Groupoids.GroupoidScheme S) (eU : G.objects.left ≅ P)
      (eR : G.arrows.left ≅ Z),
      eU.hom ≫ q = G.objects.hom ∧ (eR.hom ≫ s) ≫ q = G.arrows.hom ∧
      eR.hom ≫ s = G.source.left ≫ eU.hom ∧ eR.hom ≫ t = G.target.left ≫ eU.hom ∧
      ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
        Nonempty
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp pW').app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp pW').app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
        ∃ w : T ⟶ G.arrows.left, w ≫ G.source.left = u₁ ≫ eU.inv ∧
          w ≫ G.target.left = u₂ ≫ eU.inv := by
  obtain ⟨A, hAs, hAt, -, -⟩ := wellNighAffine_groupoid_laws W' P pW' Rrep Z e s t
    hs.symm ht.symm
  subst hAs
  subst hAt
  have hu_s : A.unit ≫ A.source = 𝟙 P := A.unit_source
  have hu_t : A.unit ≫ A.target = 𝟙 P := A.unit_target
  have hinv_s : A.inverse ≫ A.source = A.target := A.inverse_source
  have hinv_t : A.inverse ≫ A.target = A.source := A.inverse_target
  let src : (Over.mk (A.source ≫ q) : Over S) ⟶ (Over.mk q : Over S) :=
    Over.homMk A.source rfl
  let tgt : (Over.mk (A.source ≫ q) : Over S) ⟶ (Over.mk q : Over S) :=
    Over.homMk A.target hq.symm
  have hsrc_left : src.left = A.source := rfl
  have htgt_left : tgt.left = A.target := rfl
  have hcond : (pullback.fst src tgt).left ≫ A.source =
      (pullback.snd src tgt).left ≫ A.target := by
    have h := congrArg Over.Hom.left (pullback.condition (f := src) (g := tgt))
    simpa only [Over.comp_left, hsrc_left, htgt_left] using h
  have hMcond : (pullback.snd src tgt).left ≫ A.target =
      (pullback.fst src tgt).left ≫ A.source := hcond.symm
  let compLeft : (pullback src tgt).left ⟶ Z :=
    pullback.lift (f := A.target) (g := A.source) (pullback.snd src tgt).left
      (pullback.fst src tgt).left hMcond ≫ A.composition
  have hcompLeft_s : compLeft ≫ A.source =
      (pullback.snd src tgt).left ≫ A.source := by
    show (pullback.lift (f := A.target) (g := A.source) (pullback.snd src tgt).left
      (pullback.fst src tgt).left hMcond ≫ A.composition) ≫ A.source = _
    rw [Category.assoc, A.composition_source, ← Category.assoc, pullback.lift_fst]
  have hcompLeft_t : compLeft ≫ A.target =
      (pullback.fst src tgt).left ≫ A.target := by
    show (pullback.lift (f := A.target) (g := A.source) (pullback.snd src tgt).left
      (pullback.fst src tgt).left hMcond ≫ A.composition) ≫ A.target = _
    rw [Category.assoc, A.composition_target, ← Category.assoc, pullback.lift_snd]
  have hpbhom : (pullback src tgt).hom =
      (pullback.fst src tgt).left ≫ (A.source ≫ q) :=
    (Over.w (pullback.fst src tgt)).symm
  let compOver : pullback src tgt ⟶ (Over.mk (A.source ≫ q) : Over S) :=
    Over.homMk compLeft (by
      show compLeft ≫ (A.source ≫ q) = (pullback src tgt).hom
      rw [hpbhom, ← Category.assoc, hcompLeft_s, Category.assoc]
      have e1 : (pullback.snd src tgt).left ≫ (A.source ≫ q) =
          (pullback.snd src tgt).left ≫ (A.target ≫ q) :=
        congrArg (fun r => (pullback.snd src tgt).left ≫ r) hq
      have e2 : (pullback.snd src tgt).left ≫ (A.target ≫ q) =
          ((pullback.snd src tgt).left ≫ A.target) ≫ q :=
        (Category.assoc _ _ _).symm
      have e3 : ((pullback.snd src tgt).left ≫ A.target) ≫ q =
          ((pullback.fst src tgt).left ≫ A.source) ≫ q :=
        congrArg (· ≫ q) hcond.symm
      have e4 : ((pullback.fst src tgt).left ≫ A.source) ≫ q =
          (pullback.fst src tgt).left ≫ (A.source ≫ q) :=
        Category.assoc _ _ _
      exact e1.trans (e2.trans (e3.trans e4)))
  have hcompOver_left : compOver.left = compLeft := rfl
  let idOver : (Over.mk q : Over S) ⟶ (Over.mk (A.source ≫ q) : Over S) :=
    Over.homMk A.unit (by
      show A.unit ≫ (A.source ≫ q) = q
      rw [← Category.assoc, A.unit_source, Category.id_comp])
  have hidOver_left : idOver.left = A.unit := rfl
  let invOver : (Over.mk (A.source ≫ q) : Over S) ⟶
      (Over.mk (A.source ≫ q) : Over S) :=
    Over.homMk A.inverse (by
      show A.inverse ≫ (A.source ≫ q) = A.source ≫ q
      rw [← Category.assoc, A.inverse_source]; exact hq.symm)
  have hinvOver_left : invOver.left = A.inverse := rfl
  have hcomp_pt : ∀ {T : Over S} (a b : T ⟶ (Over.mk (A.source ≫ q) : Over S))
      (w : a ≫ src = b ≫ tgt) (w' : b.left ≫ A.target = a.left ≫ A.source),
      (pullback.lift a b w ≫ compOver).left =
        pullback.lift (f := A.target) (g := A.source) b.left a.left w' ≫
          A.composition := by
    intro T a b w w'
    have hX : (pullback.lift a b w).left ≫
          pullback.lift (f := A.target) (g := A.source) (pullback.snd src tgt).left
            (pullback.fst src tgt).left hMcond =
        pullback.lift (f := A.target) (g := A.source) b.left a.left w' := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Over.comp_left, pullback.lift_snd,
          pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, ← Over.comp_left, pullback.lift_fst,
          pullback.lift_snd]
    simp only [Over.comp_left, hcompOver_left]
    show (pullback.lift a b w).left ≫
        (pullback.lift (f := A.target) (g := A.source) (pullback.snd src tgt).left
          (pullback.fst src tgt).left hMcond ≫ A.composition) = _
    rw [← Category.assoc, hX]
  refine ⟨{ objects := Over.mk q
            arrows := Over.mk (A.source ≫ q)
            source := src
            target := tgt
            identity := idOver
            inverse := invOver
            comp := compOver
            source_identity := by
              ext
              simp only [Over.comp_left, hidOver_left, hsrc_left, Over.id_left]
              exact hu_s
            target_identity := by
              ext
              simp only [Over.comp_left, hidOver_left, htgt_left, Over.id_left]
              exact hu_t
            source_inverse := by
              ext
              simp only [Over.comp_left, hinvOver_left, hsrc_left, htgt_left]
              exact hinv_s
            target_inverse := by
              ext
              simp only [Over.comp_left, hinvOver_left, hsrc_left, htgt_left]
              exact hinv_t
            source_comp := by
              ext
              simp only [Over.comp_left, hcompOver_left, hsrc_left]
              exact hcompLeft_s
            target_comp := by
              ext
              simp only [Over.comp_left, hcompOver_left, htgt_left]
              exact hcompLeft_t
            left_identity := by
              intro T f w
              ext
              have hw' : f.left ≫ A.target =
                  (f ≫ tgt ≫ idOver).left ≫ A.source := by
                simp [Category.assoc, Over.comp_left, htgt_left, hidOver_left, hu_s]
              rw [hcomp_pt _ _ w hw']
              have h1 : (f ≫ tgt ≫ idOver).left =
                  f.left ≫ A.target ≫ A.unit := by
                simp only [Over.comp_left, htgt_left, hidOver_left]
              simp only [h1]
              exact A.right_unit f.left
            right_identity := by
              intro T f w
              ext
              have hw' : (f ≫ src ≫ idOver).left ≫ A.target =
                  f.left ≫ A.source := by
                simp [Category.assoc, Over.comp_left, hsrc_left, hidOver_left, hu_t]
              rw [hcomp_pt _ _ w hw']
              have h1 : (f ≫ src ≫ idOver).left =
                  f.left ≫ A.source ≫ A.unit := by
                simp only [Over.comp_left, hsrc_left, hidOver_left]
              simp only [h1]
              exact A.left_unit f.left
            left_inverse := by
              intro T f w
              ext
              have hw' : f.left ≫ A.target =
                  (f ≫ invOver).left ≫ A.source := by
                simp [Category.assoc, Over.comp_left, hinvOver_left, hinv_s]
              rw [hcomp_pt _ _ w hw']
              simp only [Over.comp_left, hinvOver_left, hsrc_left, hidOver_left]
              exact A.left_inverse f.left
            right_inverse := by
              intro T f w
              ext
              have hw' : (f ≫ invOver).left ≫ A.target =
                  f.left ≫ A.source := by
                simp [Category.assoc, Over.comp_left, hinvOver_left, hinv_t]
              rw [hcomp_pt _ _ w hw']
              simp only [Over.comp_left, hinvOver_left, htgt_left, hidOver_left]
              exact A.right_inverse f.left
            assoc := by
              intro T f g h wfg wgh w1 w2
              ext
              have hwfg' : g.left ≫ A.target = f.left ≫ A.source := by
                have hh := congrArg Over.Hom.left wfg
                simpa only [Over.comp_left, hsrc_left, htgt_left] using hh.symm
              have hwgh' : h.left ≫ A.target = g.left ≫ A.source := by
                have hh := congrArg Over.Hom.left wgh
                simpa only [Over.comp_left, hsrc_left, htgt_left] using hh.symm
              have hw1' : h.left ≫ A.target =
                  ((pullback.lift f g wfg ≫ compOver).left) ≫ A.source := by
                rw [Over.comp_left, hcompOver_left, Category.assoc, hcompLeft_s,
                  ← Category.assoc, ← Over.comp_left, pullback.lift_snd]
                exact hwgh'
              have hw2' : ((pullback.lift g h wgh ≫ compOver).left) ≫ A.target =
                  f.left ≫ A.source := by
                rw [Over.comp_left, hcompOver_left, Category.assoc, hcompLeft_t,
                  ← Category.assoc, ← Over.comp_left, pullback.lift_fst]
                exact hwfg'
              simp only [hcomp_pt _ _ w1 hw1', hcomp_pt _ _ w2 hw2',
                hcomp_pt f g wfg hwfg', hcomp_pt g h wgh hwgh']
              exact (A.associativity h.left g.left f.left hwgh' hwfg').symm },
    Iso.refl _, Iso.refl _, by simp, by simp, by simp [hsrc_left],
    by simp [htgt_left], by
      intro T u₁ u₂ hι
      obtain ⟨ι⟩ := hι
      let c0 : CategoricalPullback (pW'.app ⟨op T⟩).toFunctor
          (pW'.app ⟨op T⟩).toFunctor := ⟨⟨⟨𝟙 T ≫ u₁⟩⟩, ⟨⟨𝟙 T ≫ u₂⟩⟩, ι⟩
      have toSource_pointOf : Rrep.toSource.app (op T) (Rrep.pointOf c0) =
          pt (yoneda.obj P) c0.fst := by
        obtain ⟨δ⟩ : Nonempty (Rrep.objOf (Rrep.pointOf c0) ≅ c0) :=
          (Rrep.pointOf_eq_iff).1 (Rrep.pointOf_objOf (Rrep.pointOf c0))
        rw [Rrep.toSource_app]
        exact Pseudofunctor.ofPresheaf.eq_of_hom δ.hom.fst
      have toBase_pointOf : Rrep.toBase.app (op T) (Rrep.pointOf c0) =
          pt (yoneda.obj P) c0.snd := by
        obtain ⟨δ⟩ : Nonempty (Rrep.objOf (Rrep.pointOf c0) ≅ c0) :=
          (Rrep.pointOf_eq_iff).1 (Rrep.pointOf_objOf (Rrep.pointOf c0))
        rw [Rrep.toBase_app]
        exact Pseudofunctor.ofPresheaf.eq_of_hom δ.hom.snd
      have hpt_s : yoneda.map (pt (yoneda.obj P) c0.fst) =
          yonedaEquiv.symm (Rrep.pointOf c0) ≫ Rrep.toSource := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact toSource_pointOf.symm
      have hpt_t : yoneda.map (pt (yoneda.obj P) c0.snd) =
          yonedaEquiv.symm (Rrep.pointOf c0) ≫ Rrep.toBase := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact toBase_pointOf.symm
      let w : T ⟶ Z :=
        yoneda.preimage (yonedaEquiv.symm (Rrep.pointOf c0) ≫ e.inv)
      have hlift_s : w ≫ A.source = pt (yoneda.obj P) c0.fst := by
        apply yoneda.map_injective
        show yoneda.map ((yoneda.preimage
            (yonedaEquiv.symm (Rrep.pointOf c0) ≫ e.inv)) ≫ A.source) =
          yoneda.map (pt (yoneda.obj P) c0.fst)
        rw [Functor.map_comp, Functor.map_preimage, hs,
          Category.assoc (yonedaEquiv.symm (Rrep.pointOf c0)) e.inv
            (e.hom ≫ Rrep.toSource),
          ← Category.assoc e.inv e.hom Rrep.toSource, Iso.inv_hom_id,
          Category.id_comp]
        exact hpt_s.symm
      have hlift_t : w ≫ A.target = pt (yoneda.obj P) c0.snd := by
        apply yoneda.map_injective
        show yoneda.map ((yoneda.preimage
            (yonedaEquiv.symm (Rrep.pointOf c0) ≫ e.inv)) ≫ A.target) =
          yoneda.map (pt (yoneda.obj P) c0.snd)
        rw [Functor.map_comp, Functor.map_preimage, ht,
          Category.assoc (yonedaEquiv.symm (Rrep.pointOf c0)) e.inv
            (e.hom ≫ Rrep.toBase),
          ← Category.assoc e.inv e.hom Rrep.toBase, Iso.inv_hom_id,
          Category.id_comp]
        exact hpt_t.symm
      have hfst : pt (yoneda.obj P) c0.fst = 𝟙 T ≫ u₁ :=
        (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj P)
          (op T)).apply_symm_apply _
      have hsnd : pt (yoneda.obj P) c0.snd = 𝟙 T ≫ u₂ :=
        (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj P)
          (op T)).apply_symm_apply _
      refine ⟨w, ?_, ?_⟩
      · simp only [hsrc_left, Iso.refl_inv]
        exact hlift_s.trans (hfst.trans (Category.id_comp u₁))
      · simp only [htgt_left, Iso.refl_inv]
        exact hlift_t.trans (hsnd.trans (Category.id_comp u₂))⟩

end HodgeAtoms.Stack
