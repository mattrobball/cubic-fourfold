module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Over the open locus `U'` of `T` cut out by the saturated open `U` of the atlas `a0`
(node `finite_inertia_slice_open_locus`), the 2-fibre product of `iota : W → W0` with
`t : h_T → W0` is fibrewise equivalent to the stack of `U'`, when `iota` is fully
faithful on every fibre: the object of `W` over `U'` supplied by the lifting property
gives the comparison, the factorisation property and the locus characterisation make it
essentially surjective, and full faithfulness makes it fully faithful. -/
@[blueprint "finite_inertia_slice_open_pullback_equiv"]
theorem finiteInertia_sliceOpenPullbackEquiv (W0 : StackInGroupoids.{u})
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (U : Scheme.{u}) (o : U ⟶ U0)
    (W : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W W0)
    (hfac : ∀ (T : Scheme.{u}) (y : W.toSchPseudofunctor.obj ⟨op T⟩)
      (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ U0),
      Nonempty (((ι.app ⟨op S⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
          ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
      ∃ w : S ⟶ U, w ≫ o = u)
    (hlift : ∀ (T : Scheme.{u}) (x : W0.toSchPseudofunctor.obj ⟨op T⟩),
      (∀ (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ U0),
        Nonempty (((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
            ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
        ∃ w : S ⟶ U, w ≫ o = u) →
      ∃ y : W.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty (((ι.app ⟨op T⟩).toFunctor.obj y) ≅ x))
    (hff : ∀ T : Scheme.{u}, Nonempty (((ι.app ⟨op T⟩).toFunctor).FullyFaithful))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W0)
    (U' : Scheme.{u}) (ιU : U' ⟶ T) (_hιU : AlgebraicGeometry.IsOpenImmersion ιU)
    (hchar : ∀ (S : Scheme.{u}) (g : S ⟶ T),
      (∃ f : S ⟶ U', f ≫ ιU = g) ↔
        ∀ (S' : Scheme.{u}) (g' : S' ⟶ S) (u : S' ⟶ U0),
          Nonempty
            (((W0.toSchPseudofunctor.map g'.op.toLoc).toFunctor.obj
                ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g)))) ≅
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
                ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) →
          ∃ w : S' ⟶ U, w ≫ o = u) :
    ∃ φ : StackInGroupoids.Hom (schemeStack U') (twoFibreProductStack ι t),
      φ.IsFiberwiseEquiv ∧
      Nonempty
        ((show (schemeStack U').toSchPseudofunctor ⟶
            (schemeStack T).toSchPseudofunctor from
            φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι t)) ≅
          (show (schemeStack U').toSchPseudofunctor ⟶
            (schemeStack T).toSchPseudofunctor from
            HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU))) := by
  classical
  -- The point of `W0` over `U'` classified by `ιU` then `t`.
  let xU' : W0.toSchPseudofunctor.obj ⟨op U'⟩ :=
    (t.app ⟨op U'⟩).toFunctor.obj (ULift.up (Discrete.mk ιU))
  -- Every `U0`-lift of this point (over every `S → U'`) factors through `o`: this is the
  -- locus characterisation at `ιU : U' → T`, since `𝟙 ≫ ιU = ιU`.
  have hx : ∀ (S : Scheme.{u}) (g : S ⟶ U') (u : S ⟶ U0),
      Nonempty (((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj xU') ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
          ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
      ∃ w : S ⟶ U, w ≫ o = u := fun S g u hu ↦
    (hchar U' ιU).mp ⟨𝟙 U', Category.id_comp ιU⟩ S g u hu
  -- Hence this point comes from `W` over `U'`.
  obtain ⟨y', ⟨e0⟩⟩ := hlift U' xU' hx
  -- The object of the 2-fibre product over `U'`, and the classifying map of `h_U'`.
  let z' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ι t).obj ⟨op U'⟩ :=
    ⟨y', ULift.up (Discrete.mk ιU), e0⟩
  let φ : StackInGroupoids.Hom (schemeStack U') (twoFibreProductStack ι t) :=
    pointTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} ι t) U' z'
  refine ⟨φ, ?_, ?_⟩
  · -- Fibrewise equivalence: faithful and full by discreteness of `h_U'` and full
    -- faithfulness of `ι`, essentially surjective by the locus characterisation.
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro S
    obtain ⟨hFF⟩ := hff S
    haveI : Mono ιU := by
      haveI := _hιU
      exact AlgebraicGeometry.IsOpenImmersion.mono ιU
    haveI : ∀ X : LocallyDiscrete Scheme.{u}ᵒᵖ,
        IsDiscrete ((schemeStack U').toSchPseudofunctor.obj X) := fun X ↦ by
      rw [schemeStack_toSchPseudofunctor]; infer_instance
    haveI : ∀ X : LocallyDiscrete Scheme.{u}ᵒᵖ,
        IsDiscrete ((schemeStack T).toSchPseudofunctor.obj X) := fun X ↦ by
      rw [schemeStack_toSchPseudofunctor]; infer_instance
    have hobj : ∀ a : (schemeStack U').toSchPseudofunctor.obj ⟨op S⟩,
        (φ.app ⟨op S⟩).toFunctor.obj a =
          ((TauCeti.Stack.twoFiberProduct ι t).map a.down.as.op.toLoc).toFunctor.obj z' :=
      fun a ↦ rfl
    have hz'snd : z'.snd = ULift.up (Discrete.mk ιU) := rfl
    refine { faithful := ?_, full := ?_, essSurj := ?_ }
    · refine ⟨?_⟩
      intro X Y f g _
      exact Subsingleton.elim _ _
    · refine ⟨?_⟩
      intro a b h
      have hobjEq : ((φ.app ⟨op S⟩).toFunctor.obj a).snd =
          ((φ.app ⟨op S⟩).toFunctor.obj b).snd :=
        IsDiscrete.eq_of_hom h.snd
      have hcomp : a.down.as ≫ ιU = b.down.as ≫ ιU := by
        have h2 := congrArg (fun m : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩ ↦
          m.down.as) hobjEq
        exact h2
      have hab : a = b := ULift.ext (Discrete.ext ((cancel_mono ιU).mp hcomp))
      subst hab
      refine ⟨𝟙 a, ?_⟩
      rw [CategoryTheory.Functor.map_id]
      apply CategoryTheory.Limits.CategoricalPullback.hom_ext
      · have hsnd : h.snd = 𝟙 _ := Subsingleton.elim _ _
        have hw := h.w
        rw [hsnd] at hw
        simp only [CategoryTheory.Functor.map_id, Category.comp_id] at hw
        have hι : (ι.app ⟨op S⟩).toFunctor.map h.fst = 𝟙 _ :=
          (cancel_mono (((φ.app ⟨op S⟩).toFunctor.obj a).iso.hom)).mp
            (by simpa using hw)
        have hfst : h.fst = 𝟙 _ := hFF.map_injective (by rw [hι]; simp)
        simp only [hfst]; rfl
      · exact Subsingleton.elim _ _
    · refine ⟨?_⟩
      intro z
      -- The second component of `z` is a map `g : S → T`; we show it factors through `ιU`.
      set g : S ⟶ T := z.snd.down.as with hg
      have hfactor : ∃ f : S ⟶ U', f ≫ ιU = g := by
        refine (hchar S g).mpr ?_
        intro S' g' u hθ
        obtain ⟨θ'⟩ := hθ
        refine hfac S z.fst S' g' u ⟨?_⟩
        exact (Cat.Hom.toNatIso (ι.naturality g'.op.toLoc)).app z.fst ≪≫
          (W0.toSchPseudofunctor.map g'.op.toLoc).toFunctor.mapIso z.iso ≪≫ θ'
      obtain ⟨f, hf⟩ := hfactor
      -- The image object over the point `f`, and the identification of first components.
      let af : (schemeStack U').toSchPseudofunctor.obj ⟨op S⟩ :=
        ULift.up (Discrete.mk f)
      let φf := (φ.app ⟨op S⟩).toFunctor.obj af
      have hsndEq : φf.snd = z.snd := by
        apply ULift.ext
        apply Discrete.ext
        show ((φ.app ⟨op S⟩).toFunctor.obj af).snd.down.as = g
        rw [hobj af]
        simp only [hz'snd, TauCeti.Stack.twoFiberProduct.map_obj_snd']
        exact hf
      let sndIso : φf.snd ≅ z.snd := eqToIso hsndEq
      let isoImg : (ι.app ⟨op S⟩).toFunctor.obj φf.fst ≅
          (ι.app ⟨op S⟩).toFunctor.obj z.fst :=
        φf.iso ≪≫ (t.app ⟨op S⟩).toFunctor.mapIso sndIso ≪≫ z.iso.symm
      let aIso : φf.fst ≅ z.fst := hFF.preimageIso isoImg
      have hmap : (ι.app ⟨op S⟩).toFunctor.map aIso.hom = isoImg.hom := by
        simp [aIso, isoImg]
      refine ⟨af, ⟨?_⟩⟩
      exact CategoryTheory.Limits.CategoricalPullback.mkIso aIso sndIso (by
        rw [hmap]
        simp only [isoImg, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl)
  · refine ⟨eqToIso ?_⟩
    apply strongTrans_eq_of_pt
    intro S x
    rfl

end HodgeAtoms.Stack
