module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The square formed by the lift of `V0 → P → W'` to the full substack cut out by
`invariantAffineOpenQ`, the map `o : V0 → P`, the inclusion of that full substack into `W'`
and `pW'` is 2-cartesian: over every scheme, an object of the full substack together with a
lift to `P` comes from `V0`, because every such lift factors through the monomorphism `o`
by the defining property of the full substack, and the monomorphism makes the factorisation
unique. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_substack_data_cartesian"]
theorem invariantAffineOpenSubstackData_cartesian (W' : StackInGroupoids.{u})
    (P : Scheme.{u}) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (V0 : Scheme.{u}) (o : V0 ⟶ P) [Mono o]
    [(invariantAffineOpenQ W' P pW' V0 o).IsClosedUnderMapObj]
    (hStack : (invariantAffineOpenQ W' P pW' V0 o).fullsubcategory.IsStack
      Scheme.fppfTopology)
    (hV0 : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y : (schemeStack V0).toSchPseudofunctor.obj a),
        (invariantAffineOpenQ W' P pW' V0 o).prop a
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW').app a).toFunctor.obj y)) :
    HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P)
      (HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift (G := schemeStack V0)
        (invariantAffineOpenQ W' P pW' V0 o) hStack
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o))
      (invariantAffineOpenQ W' P pW' V0 o).ι pW' := by
  have hcomp : ∀ {G Y : StackInGroupoids.{u}}
      (P : Y.toSchPseudofunctor.ObjectProperty) [P.IsClosedUnderMapObj]
      (hStack : P.fullsubcategory.IsStack Scheme.fppfTopology)
      (φ : StackInGroupoids.Hom G Y)
      (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.toSchPseudofunctor.obj T),
        P.prop T ((φ.app T).toFunctor.obj w)),
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift P hStack φ h) P.ι = φ := by
    intro G Y P _inst hStack φ h
    cases φ with | mk app nat nn ni nc =>
    simp only [HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift,
      Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
      Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
    congr 1
    funext a b f
    apply Iso.ext
    ext x
    simp
    change (nat f).hom.toNatTrans.app x ≫ 𝟙 _ = (nat f).hom.toNatTrans.app x
    exact Category.comp_id _
  refine ⟨{ apex := (schemeStack V0).toSchPseudofunctor
            fst := HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift
              (G := schemeStack V0) (invariantAffineOpenQ W' P pW' V0 o) hStack
              ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0
            snd := HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)
            comm := by
              refine Pseudofunctor.StrongTrans.isoMk (fun b => Iso.refl _) ?_
              · intro a b f
                ext x
                have hι : ((invariantAffineOpenQ W' P pW' V0 o).ι.naturality
                      f).hom.toNatTrans.app
                    (((HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift
                      (invariantAffineOpenQ W' P pW' V0 o) hStack
                      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0).app
                      a).toFunctor.obj x) = 𝟙 _ := by
                  rw [Pseudofunctor.ObjectProperty.ι_naturality]
                  rfl
                have h2 : (((HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift
                        (invariantAffineOpenQ W' P pW' V0 o) hStack
                        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0).vcomp
                      (invariantAffineOpenQ W' P pW' V0 o).ι).naturality
                      f).hom.toNatTrans.app x =
                    (((invariantAffineOpenQ W' P pW' V0 o).ι.app b).toFunctor.map
                      (((HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift
                        (invariantAffineOpenQ W' P pW' V0 o) hStack
                        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0).naturality
                        f).hom.toNatTrans.app x)) ≫
                      (((invariantAffineOpenQ W' P pW' V0 o).ι.naturality
                        f).hom.toNatTrans.app
                        (((HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift
                          (invariantAffineOpenQ W' P pW' V0 o) hStack
                          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0).app
                          a).toFunctor.obj x)) :=
                  Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ f x
                rw [hι] at h2
                erw [Category.comp_id] at h2
                have key : ((invariantAffineOpenQ W' P pW' V0 o).ι.app b).toFunctor.map
                      (((HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift
                        (invariantAffineOpenQ W' P pW' V0 o) hStack
                        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0).naturality
                        f).hom.toNatTrans.app x) =
                    (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW').naturality
                      f).hom.toNatTrans.app x := by
                  have hφ := hcomp (G := schemeStack V0)
                    (invariantAffineOpenQ W' P pW' V0 o) hStack
                    ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0
                  have hheq : HEq ((((HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift
                          (invariantAffineOpenQ W' P pW' V0 o) hStack
                          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0).vcomp
                        (invariantAffineOpenQ W' P pW' V0 o).ι).naturality
                        f).hom.toNatTrans.app x)
                      ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW').naturality
                        f).hom.toNatTrans.app x) := by
                    rw [hφ]
                    exact HEq.rfl
                  exact (eq_of_heq (hheq.symm.trans (heq_of_eq h2))).symm
                rw [Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
                  NatTrans.comp_app, Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
                  Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.refl_hom, Iso.refl_hom,
                  Cat.Hom.toNatTrans_id,
                  Cat.Hom.toNatTrans_id, NatTrans.id_app, NatTrans.id_app]
                erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
                  Pseudofunctor.StrongTrans.comp_naturality_hom_app,
                  Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
                erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id, key,
                  Pseudofunctor.StrongTrans.comp_naturality_hom_app,
                  CategoryTheory.Functor.map_id, Category.id_comp]
            isGroupoidValued_source := fun T =>
              objectProperty_fullsubcategory_isGroupoid W'
                (invariantAffineOpenQ W' P pW' V0 o) T
            isGroupoidValued_target := W'.isGroupoid
            isGroupoidValued_base := (schemeStack P).isGroupoid
            isEquivalence := ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  · intro b
    constructor
    · exact ⟨fun _ => Discrete.hom_eq⟩
    · refine ⟨fun {x y} k => ?_⟩
      have hsnd : x.down.as ≫ o = y.down.as ≫ o := Discrete.eq_of_hom k.snd
      have hw : x.down.as = y.down.as := (cancel_mono o).mp hsnd
      have hpre : x ⟶ y := Discrete.eqToHom hw
      refine ⟨hpre, ?_⟩
      apply Limits.CategoricalPullback.hom_ext
      · show (((HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift
              (invariantAffineOpenQ W' P pW' V0 o) hStack
              ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0).app
              ⟨b⟩).toFunctor).map hpre = k.fst
        apply ((invariantAffineOpenQ W' P pW' V0 o).prop ⟨b⟩).fullyFaithfulι.map_injective
        have hk := k.w
        simp at hk
        set_option backward.isDefEq.respectTransparency false in
        simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
          Pseudofunctor.StrongTrans.isoMk_hom_as_app, Iso.refl_hom, Cat.Hom.toNatTrans_id,
          NatTrans.id_app, Category.id_comp, Category.comp_id] at hk
        have hk2 : ((invariantAffineOpenQ W' P pW' V0 o).ι.app ⟨b⟩).toFunctor.map k.fst =
            ((pW').app ⟨b⟩).toFunctor.map k.snd :=
          (Category.comp_id _).symm.trans (hk.trans (Category.id_comp _))
        have hφ := hcomp (G := schemeStack V0) (invariantAffineOpenQ W' P pW' V0 o) hStack
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0
        have h1 : (((invariantAffineOpenQ W' P pW' V0 o).prop ⟨b⟩).ι).map
              (((HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift
                (invariantAffineOpenQ W' P pW' V0 o) hStack
                ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0).app
                ⟨b⟩).toFunctor.map
                hpre) =
            ((pW').app ⟨b⟩).toFunctor.map k.snd := by
          have h2 : (((HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift
                  (invariantAffineOpenQ W' P pW' V0 o) hStack
                  ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0).app
                  ⟨b⟩).toFunctor ⋙
                ((invariantAffineOpenQ W' P pW' V0 o).ι.app ⟨b⟩).toFunctor).map
                hpre =
              ((pW').app ⟨b⟩).toFunctor.map
                (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).app ⟨b⟩).toFunctor.map
                  hpre) := by
            have hheq : HEq (((((HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift
                        (invariantAffineOpenQ W' P pW' V0 o) hStack
                        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW') hV0).vcomp
                      (invariantAffineOpenQ W' P pW' V0 o).ι).app ⟨b⟩).toFunctor.map hpre))
                (((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW').app
                  ⟨b⟩).toFunctor.map hpre)) := by
              rw [hφ]
            exact eq_of_heq hheq
          rw [show ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).app ⟨b⟩).toFunctor.map
              hpre = k.snd from
            Discrete.hom_eq] at h2
          exact h2
        exact h1.trans hk2.symm
      · show (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).app ⟨b⟩).toFunctor).map hpre = k.snd
        exact Discrete.hom_eq
    · refine ⟨fun z => ?_⟩
      have hQ := z.fst.property
      rw [invariantAffineOpenQ_prop] at hQ
      have hiso : Nonempty (((W'.toSchPseudofunctor.map (𝟙 b.unop).op.toLoc).toFunctor.obj
            z.fst.obj) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z.snd.down.as)).vcomp pW').app
            ⟨op b.unop⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 b.unop)))) := by
        refine ⟨(Cat.Hom.toNatIso (W'.toSchPseudofunctor.mapId ⟨b⟩)).app z.fst.obj ≪≫ z.iso ≪≫
          eqToIso (congrArg ((pW'.app ⟨b⟩).toFunctor.obj) ?_)⟩
        apply ULift.ext
        apply Discrete.ext
        show z.snd.down.as = 𝟙 b.unop ≫ z.snd.down.as
        simp
      obtain ⟨wmap, hwmap⟩ := hQ b.unop (𝟙 b.unop) z.snd.down.as hiso
      refine ⟨⟨⟨wmap⟩⟩, ⟨?_⟩⟩
      refine Limits.CategoricalPullback.mkIso ?_ ?_ ?_
      · exact ((invariantAffineOpenQ W' P pW' V0 o).prop ⟨b⟩).fullyFaithfulι.preimageIso
          ((Iso.refl _) ≪≫
            ((pW'.app ⟨b⟩).toFunctor.mapIso
              (eqToIso (ULift.ext (Discrete.ext hwmap)))) ≪≫ z.iso.symm)
      · exact eqToIso (ULift.ext (Discrete.ext hwmap))
      · erw [Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_hom,
          Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        simp only [Pseudofunctor.StrongTrans.isoMk_hom_as_app, Iso.refl_hom, Cat.Hom.toNatTrans_id,
          NatTrans.id_app]
        erw [CategoryTheory.Functor.FullyFaithful.preimageIso_hom,
          CategoryTheory.Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.trans_hom,
          Iso.refl_hom, Functor.mapIso_hom, Iso.symm_hom, Category.id_comp, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
        exact (Category.id_comp _).symm

end HodgeAtoms.Stack
