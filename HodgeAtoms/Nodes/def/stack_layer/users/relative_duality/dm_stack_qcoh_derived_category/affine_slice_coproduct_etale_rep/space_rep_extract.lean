module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {I : Type} [Small.{u} I] {A : I → Scheme.{u}} {X : SchPseudofunctor.{u}}
  {q : ∀ i, (schemeStack (A i)).toSchPseudofunctor.StrongTrans X}
  {qσ : (schemeStack (∐ A)).toSchPseudofunctor.StrongTrans X}
  {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans X}
  {R : SpaceRep qσ t} {Ri : ∀ i, SpaceRep (q i) t}

/-- Local extraction of a summand point: a point of the representing space of the coproduct
fibre whose first component factors through the `i`-th summand comes from a unique point of
the `i`-th summand representing space, under a leg `l i` whose image under the representing
equivalence of `R` is the pullback triple built from `α` and the summand equivalence. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep_space_rep_extract"]
theorem coproduct_spaceRep_extract
    (α : ∀ (i : I) (b : Scheme.{u}ᵒᵖ) (x : (yoneda.obj (A i)).obj b),
      ((q i).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (qσ.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (x ≫ Limits.Sigma.ι A i))))
    (l : ∀ i, (Ri i).space ⟶ R.space)
    (hl : ∀ (i : I) (b : Scheme.{u}ᵒᵖ) (z : (Ri i).space.obj b),
      Nonempty ((R.equiv b).obj (ULift.up (Discrete.mk ((l i).app b z))) ≅
        (⟨ULift.up (Discrete.mk
            ((pt (yoneda.obj (A i)) (T := b.unop)
              (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).fst) ≫ Limits.Sigma.ι A i)),
          ULift.up (Discrete.mk
            (pt (yoneda.obj T) (T := b.unop)
              (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).snd)),
          (α i b (pt (yoneda.obj (A i)) (T := b.unop)
            (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).fst)).symm ≪≫
            (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).iso⟩ :
          CategoricalPullback (qσ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) :
    ∀ (i : I) {b : Scheme.{u}ᵒᵖ} (z : R.space.obj b) (qi : b.unop ⟶ A i),
      pt (yoneda.obj (∐ A)) (T := b.unop)
          (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst) =
        qi ≫ Limits.Sigma.ι A i →
      ∃ zr : (Ri i).space.obj b, (l i).app b zr = z ∧
        pt (yoneda.obj (A i)) (T := b.unop)
            (((Ri i).equiv b).obj (ULift.up (Discrete.mk zr))).fst = qi ∧
        ∀ zr' : (Ri i).space.obj b, (l i).app b zr' = z →
          pt (yoneda.obj (A i)) (T := b.unop)
              (((Ri i).equiv b).obj (ULift.up (Discrete.mk zr'))).fst = qi → zr' = zr := by
  intro i b z qi hz
  classical
  -- The triple of `R` at `z`, and its two points.
  haveI : ((Ri i).equiv b).IsEquivalence := (Ri i).isEquivalence b
  haveI : (R.equiv b).IsEquivalence := R.isEquivalence b
  -- The target triple for `Ri i`: first point `qi`, second point that of `R` at `z`.
  let Piso : ((q i).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk qi)) ≅
      (t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk
        (pt (yoneda.obj T) (T := b.unop)
          (((R.equiv b).obj (ULift.up (Discrete.mk z))).snd)))) :=
    (α i b qi) ≪≫ cast (congrArg (fun p =>
        (qσ.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
          (t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk
            (pt (yoneda.obj T) (T := b.unop)
              (((R.equiv b).obj (ULift.up (Discrete.mk z))).snd))))) hz)
      (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso)
  let P : CategoricalPullback ((q i).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk qi), ULift.up (Discrete.mk
      (pt (yoneda.obj T) (T := b.unop)
        (((R.equiv b).obj (ULift.up (Discrete.mk z))).snd))), Piso⟩
  obtain ⟨⟨⟨zr⟩⟩, ⟨eiso⟩⟩ := Functor.EssSurj.mem_essImage ((Ri i).equiv b) P
  have hf : pt (yoneda.obj (A i)) (T := b.unop)
      (((Ri i).equiv b).obj (ULift.up (Discrete.mk zr))).fst = qi :=
    hom_eq (yoneda.obj (A i)) (T := b.unop) eiso.hom.fst
  have hs : pt (yoneda.obj T) (T := b.unop)
      (((Ri i).equiv b).obj (ULift.up (Discrete.mk zr))).snd =
        pt (yoneda.obj T) (T := b.unop)
          (((R.equiv b).obj (ULift.up (Discrete.mk z))).snd) :=
    hom_eq (yoneda.obj T) (T := b.unop) eiso.hom.snd
  -- morphisms in the discrete fibres over `b` are unique
  have hsubAi : ∀ {M N : (schemeStack (A i)).toSchPseudofunctor.obj ⟨b⟩}
      (f g : M ⟶ N), f = g := fun f g =>
    (@IsDiscrete.subsingleton _ _
      (TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ ⟨b⟩) _ _).elim f g
  have hsubT : ∀ {M N : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩}
      (f g : M ⟶ N), f = g := fun f g =>
    (@IsDiscrete.subsingleton _ _
      (TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ ⟨b⟩) _ _).elim f g
  have hsubσ : ∀ {M N : (schemeStack (∐ A)).toSchPseudofunctor.obj ⟨b⟩}
      (f g : M ⟶ N), f = g := fun f g =>
    (@IsDiscrete.subsingleton _ _
      (TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ ⟨b⟩) _ _).elim f g
  -- transport of an isomorphism along an equality of `∐A`-points, as a hom
  have castHom : ∀ {Yobj : X.obj ⟨b⟩} {p q : (yoneda.obj (∐ A)).obj b} (h : p = q)
      (I : (qσ.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅ Yobj),
      (cast (congrArg (fun p => (qσ.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅ Yobj)
        h) I).hom =
        (qσ.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj (∐ A)) (T := b.unop)
          (M := ULift.up (Discrete.mk q)) (N := ULift.up (Discrete.mk p)) h.symm) ≫ I.hom := by
    intro Yobj p q h I
    subst h
    have h1 : (qσ.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj (∐ A)) (T := b.unop)
          (M := ULift.up (Discrete.mk p)) (N := ULift.up (Discrete.mk p)) rfl) = 𝟙 _ :=
      (congrArg (qσ.app ⟨b⟩).toFunctor.map (hsubσ _
        (𝟙 (ULift.up (Discrete.mk p) :
          (schemeStack (∐ A)).toSchPseudofunctor.obj ⟨b⟩)))).trans
        ((qσ.app ⟨b⟩).toFunctor.map_id _)
    rw [h1, Category.id_comp]
    rfl
  -- `Piso.hom` in terms of `α`, the transport morphism, and `R`'s isomorphism
  have hPiso : Piso.hom = (α i b qi).hom ≫
      (qσ.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj (∐ A)) (T := b.unop)
        (M := ULift.up (Discrete.mk (qi ≫ Limits.Sigma.ι A i)))
        (N := ULift.up (Discrete.mk
          (pt (yoneda.obj (∐ A)) (T := b.unop)
            (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst)))) hz.symm) ≫
        (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom := by
    show (α i b qi).hom ≫ (cast (congrArg (fun p =>
        (qσ.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
          (t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk
            (pt (yoneda.obj T) (T := b.unop)
              (((R.equiv b).obj (ULift.up (Discrete.mk z))).snd))))) hz)
        (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso)).hom = _
    exact congrArg (fun f => (α i b qi).hom ≫ f) (castHom hz _)
  -- transport of `α` along a morphism of the discrete fibre of `A i`
  have hαT : ∀ {x₁ x₂ : (yoneda.obj (A i)).obj b}
      (f : (ULift.up (Discrete.mk x₁) : (schemeStack (A i)).toSchPseudofunctor.obj ⟨b⟩) ⟶
        ULift.up (Discrete.mk x₂)),
      ((q i).app ⟨b⟩).toFunctor.map f ≫ (α i b x₂).hom =
        (α i b x₁).hom ≫ (qσ.app ⟨b⟩).toFunctor.map
          (homOfEq (yoneda.obj (∐ A)) (T := b.unop)
            (M := ULift.up (Discrete.mk (x₁ ≫ Limits.Sigma.ι A i)))
            (N := ULift.up (Discrete.mk (x₂ ≫ Limits.Sigma.ι A i)))
            (congrArg (· ≫ Limits.Sigma.ι A i)
              (hom_eq (yoneda.obj (A i)) (T := b.unop) f))) := by
    intro x₁ x₂ f
    have e : x₁ = x₂ := hom_eq (yoneda.obj (A i)) (T := b.unop) f
    subst e
    have h1 : ((q i).app ⟨b⟩).toFunctor.map f = 𝟙 _ :=
      (congrArg ((q i).app ⟨b⟩).toFunctor.map (hsubAi f
        (𝟙 (ULift.up (Discrete.mk x₁) :
          (schemeStack (A i)).toSchPseudofunctor.obj ⟨b⟩)))).trans
        (((q i).app ⟨b⟩).toFunctor.map_id _)
    have h2 : (qσ.app ⟨b⟩).toFunctor.map
        (homOfEq (yoneda.obj (∐ A)) (T := b.unop)
          (M := ULift.up (Discrete.mk (x₁ ≫ Limits.Sigma.ι A i)))
          (N := ULift.up (Discrete.mk (x₁ ≫ Limits.Sigma.ι A i)))
          (congrArg (· ≫ Limits.Sigma.ι A i)
            (hom_eq (yoneda.obj (A i)) (T := b.unop) f))) = 𝟙 _ :=
      (congrArg (qσ.app ⟨b⟩).toFunctor.map (hsubσ _
        (𝟙 (ULift.up (Discrete.mk (x₁ ≫ Limits.Sigma.ι A i)) :
          (schemeStack (∐ A)).toSchPseudofunctor.obj ⟨b⟩)))).trans
        ((qσ.app ⟨b⟩).toFunctor.map_id _)
    rw [h1, h2, Category.id_comp, Category.comp_id]
  have key : ∀ (w : (Ri i).space.obj b)
      (hfw : pt (yoneda.obj (A i)) (T := b.unop)
          (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst = qi)
      (hsw : pt (yoneda.obj T) (T := b.unop)
          (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).snd =
        pt (yoneda.obj T) (T := b.unop)
          (((R.equiv b).obj (ULift.up (Discrete.mk z))).snd)),
      (((q i).app ⟨b⟩).toFunctor.map
            (homOfEq (yoneda.obj (A i)) (T := b.unop)
              (M := ULift.up (Discrete.mk
                (pt (yoneda.obj (A i)) (T := b.unop)
                  (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)))
              (N := ULift.up (Discrete.mk qi)) hfw) ≫ Piso.hom =
          (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom ≫
            (t.app ⟨b⟩).toFunctor.map
              (homOfEq (yoneda.obj T) (T := b.unop)
                (M := ULift.up (Discrete.mk
                  (pt (yoneda.obj T) (T := b.unop)
                    (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).snd)))
                (N := ULift.up (Discrete.mk
                  (pt (yoneda.obj T) (T := b.unop)
                    (((R.equiv b).obj (ULift.up (Discrete.mk z))).snd)))) hsw))
        ↔ (l i).app b w = z := by
    intro w hfw hsw
    -- the discrete-fibre morphisms between the points (terms as in `hl`/`hPiso`)
    let fAi := homOfEq (yoneda.obj (A i)) (T := b.unop)
      (M := ULift.up (Discrete.mk
        (pt (yoneda.obj (A i)) (T := b.unop)
          (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)))
      (N := ULift.up (Discrete.mk qi)) hfw
    let fT := homOfEq (yoneda.obj T) (T := b.unop)
      (M := ULift.up (Discrete.mk
        (pt (yoneda.obj T) (T := b.unop)
          (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).snd)))
      (N := ULift.up (Discrete.mk
        (pt (yoneda.obj T) (T := b.unop)
          (((R.equiv b).obj (ULift.up (Discrete.mk z))).snd)))) hsw
    let fσ := homOfEq (yoneda.obj (∐ A)) (T := b.unop)
      (M := ULift.up (Discrete.mk
        ((pt (yoneda.obj (A i)) (T := b.unop)
          (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst) ≫
            Limits.Sigma.ι A i)))
      (N := ULift.up (Discrete.mk
        (pt (yoneda.obj (∐ A)) (T := b.unop)
          (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst))))
      ((congrArg (· ≫ Limits.Sigma.ι A i) hfw).trans hz.symm)
    let fσ1 := homOfEq (yoneda.obj (∐ A)) (T := b.unop)
      (M := ULift.up (Discrete.mk
        ((pt (yoneda.obj (A i)) (T := b.unop)
          (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst) ≫
            Limits.Sigma.ι A i)))
      (N := ULift.up (Discrete.mk (qi ≫ Limits.Sigma.ι A i)))
      (congrArg (· ≫ Limits.Sigma.ι A i)
        (hom_eq (yoneda.obj (A i)) (T := b.unop) fAi))
    let fσ2 := homOfEq (yoneda.obj (∐ A)) (T := b.unop)
      (M := ULift.up (Discrete.mk (qi ≫ Limits.Sigma.ι A i)))
      (N := ULift.up (Discrete.mk
        (pt (yoneda.obj (∐ A)) (T := b.unop)
          (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst)))) hz.symm
    have hαTf : ((q i).app ⟨b⟩).toFunctor.map fAi ≫ (α i b qi).hom =
        (α i b (pt (yoneda.obj (A i)) (T := b.unop)
          (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).hom ≫
          (qσ.app ⟨b⟩).toFunctor.map fσ1 := hαT fAi
    have hfα : (α i b (pt (yoneda.obj (A i)) (T := b.unop)
          (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).inv ≫
        ((q i).app ⟨b⟩).toFunctor.map fAi =
        (qσ.app ⟨b⟩).toFunctor.map fσ1 ≫ (α i b qi).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc]
      symm
      rw [Iso.comp_inv_eq]
      exact hαTf.symm
    have hcompσ : (qσ.app ⟨b⟩).toFunctor.map fσ1 ≫ (qσ.app ⟨b⟩).toFunctor.map fσ2 =
        (qσ.app ⟨b⟩).toFunctor.map fσ :=
      ((qσ.app ⟨b⟩).toFunctor.map_comp fσ1 fσ2).symm.trans (congrArg _ (hsubσ _ _))
    -- the `Piso` compatibility (HP) is equivalent to the `B ≅ Y` compatibility (HB)
    have hHBiff : ((qσ.app ⟨b⟩).toFunctor.map fσ ≫ (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom =
          (α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).inv ≫ (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map fT) ↔
        (((q i).app ⟨b⟩).toFunctor.map fAi ≫ Piso.hom =
          (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map fT) := by
      constructor
      · intro hHB
        have e1 : ((q i).app ⟨b⟩).toFunctor.map fAi ≫ Piso.hom =
            ((q i).app ⟨b⟩).toFunctor.map fAi ≫ ((α i b qi).hom ≫
              (qσ.app ⟨b⟩).toFunctor.map fσ2 ≫
              (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom) :=
          congrArg (fun g => ((q i).app ⟨b⟩).toFunctor.map fAi ≫ g) hPiso
        have e2 : ((q i).app ⟨b⟩).toFunctor.map fAi ≫ ((α i b qi).hom ≫
              (qσ.app ⟨b⟩).toFunctor.map fσ2 ≫
              (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom) =
            ((α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).hom ≫
              (qσ.app ⟨b⟩).toFunctor.map fσ1) ≫
              ((qσ.app ⟨b⟩).toFunctor.map fσ2 ≫
                (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom) :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ ((qσ.app ⟨b⟩).toFunctor.map fσ2 ≫
              (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom)) hαTf)
        have e3 : ((α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).hom ≫
              (qσ.app ⟨b⟩).toFunctor.map fσ1) ≫
              ((qσ.app ⟨b⟩).toFunctor.map fσ2 ≫
                (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom) =
            (α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).hom ≫
              ((qσ.app ⟨b⟩).toFunctor.map fσ ≫
                (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom) :=
          (Category.assoc _ _ _).trans
            (congrArg ((α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).hom ≫ ·)
              ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom) hcompσ)))
        have e4 : (α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).hom ≫
              ((qσ.app ⟨b⟩).toFunctor.map fσ ≫
                (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom) =
            (α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).hom ≫
              ((α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).inv ≫
                (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom ≫
                (t.app ⟨b⟩).toFunctor.map fT) :=
          congrArg ((α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).hom ≫ ·) hHB
        have e5 : (α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).hom ≫
              ((α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).inv ≫
                (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom ≫
                (t.app ⟨b⟩).toFunctor.map fT) =
            (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom ≫
              (t.app ⟨b⟩).toFunctor.map fT :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ ((((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom ≫
                (t.app ⟨b⟩).toFunctor.map fT))
              (Iso.hom_inv_id (α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)))).trans
              (Category.id_comp _))
        exact e1.trans (e2.trans (e3.trans (e4.trans e5)))
      · intro hHP
        have e1 : (qσ.app ⟨b⟩).toFunctor.map fσ ≫
              (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom =
            (qσ.app ⟨b⟩).toFunctor.map fσ1 ≫ (qσ.app ⟨b⟩).toFunctor.map fσ2 ≫
              (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom :=
          (congrArg (· ≫ (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom) hcompσ).symm.trans
            (Category.assoc _ _ _)
        have g1 : (α i b qi).inv ≫ Piso.hom =
            (qσ.app ⟨b⟩).toFunctor.map fσ2 ≫
              (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom :=
          (congrArg ((α i b qi).inv ≫ ·) hPiso).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ ((qσ.app ⟨b⟩).toFunctor.map
                  (homOfEq (yoneda.obj (∐ A)) (T := b.unop)
                    (M := ULift.up (Discrete.mk (qi ≫ Limits.Sigma.ι A i)))
                    (N := ULift.up (Discrete.mk
                      (pt (yoneda.obj (∐ A)) (T := b.unop)
                        (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst)))) hz.symm) ≫
                  (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom))
                (Iso.inv_hom_id (α i b qi))).trans (Category.id_comp _)))
        have e2 : (qσ.app ⟨b⟩).toFunctor.map fσ1 ≫ (qσ.app ⟨b⟩).toFunctor.map fσ2 ≫
              (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom =
            (qσ.app ⟨b⟩).toFunctor.map fσ1 ≫ (α i b qi).inv ≫ Piso.hom :=
          congrArg ((qσ.app ⟨b⟩).toFunctor.map fσ1 ≫ ·) g1.symm
        have e3 : (qσ.app ⟨b⟩).toFunctor.map fσ1 ≫ (α i b qi).inv ≫ Piso.hom =
            (α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).inv ≫
              (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom ≫
              (t.app ⟨b⟩).toFunctor.map fT :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ Piso.hom) hfα).symm.trans
              ((Category.assoc _ _ _).trans
                (congrArg ((α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).inv ≫ ·) hHP)))
        exact e1.trans (e2.trans e3)
    -- `l w = z` gives HB, from `hl` at `w`
    have hHBofL : (l i).app b w = z →
        ((qσ.app ⟨b⟩).toFunctor.map fσ ≫ (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom =
          (α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).inv ≫ (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map fT) := by
      intro hlw
      obtain ⟨e⟩ := hl i b w
      rw [hlw] at e
      have ew' : (qσ.app ⟨b⟩).toFunctor.map e.hom.fst ≫ ((α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).inv ≫ (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom) =
          (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom ≫ (t.app ⟨b⟩).toFunctor.map e.hom.snd := e.hom.w
      have hidσ : (qσ.app ⟨b⟩).toFunctor.map fσ ≫ (qσ.app ⟨b⟩).toFunctor.map e.hom.fst =
          𝟙 _ :=
        ((qσ.app ⟨b⟩).toFunctor.map_comp fσ e.hom.fst).symm.trans
          ((congrArg _ (hsubσ _ _)).trans ((qσ.app ⟨b⟩).toFunctor.map_id _))
      have hidT : (t.app ⟨b⟩).toFunctor.map e.hom.snd ≫ (t.app ⟨b⟩).toFunctor.map fT =
          𝟙 _ :=
        ((t.app ⟨b⟩).toFunctor.map_comp e.hom.snd fT).symm.trans
          ((congrArg _ (hsubT _ _)).trans ((t.app ⟨b⟩).toFunctor.map_id _))
      have hRHS : (α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).inv ≫ (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map fT =
          (qσ.app ⟨b⟩).toFunctor.map fσ ≫ (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom := by
        have s1 : (qσ.app ⟨b⟩).toFunctor.map fσ ≫ (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom =
            (qσ.app ⟨b⟩).toFunctor.map fσ ≫ (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom ≫
              (t.app ⟨b⟩).toFunctor.map e.hom.snd ≫ (t.app ⟨b⟩).toFunctor.map fT :=
          congrArg (fun g => (qσ.app ⟨b⟩).toFunctor.map fσ ≫ g)
            ((Category.comp_id (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom).symm.trans
              (congrArg ((((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom ≫ ·) hidT.symm))
        have s2 : (qσ.app ⟨b⟩).toFunctor.map fσ ≫ (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom ≫
              (t.app ⟨b⟩).toFunctor.map e.hom.snd ≫ (t.app ⟨b⟩).toFunctor.map fT =
            (qσ.app ⟨b⟩).toFunctor.map fσ ≫ (qσ.app ⟨b⟩).toFunctor.map e.hom.fst ≫
              ((α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).inv ≫ (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom) ≫
              (t.app ⟨b⟩).toFunctor.map fT :=
          congrArg ((qσ.app ⟨b⟩).toFunctor.map fσ ≫ ·)
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ (t.app ⟨b⟩).toFunctor.map fT) ew'.symm).trans
                (Category.assoc _ _ _)))
        have s3 : (qσ.app ⟨b⟩).toFunctor.map fσ ≫ (qσ.app ⟨b⟩).toFunctor.map e.hom.fst ≫
              ((α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).inv ≫ (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom) ≫
              (t.app ⟨b⟩).toFunctor.map fT =
            (α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).inv ≫ (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom ≫
              (t.app ⟨b⟩).toFunctor.map fT :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (((α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).inv ≫ (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom) ≫
                (t.app ⟨b⟩).toFunctor.map fT)) hidσ).trans
              ((Category.id_comp _).trans (Category.assoc _ _ _)))
        exact (s1.trans (s2.trans s3)).symm
      exact hRHS.symm
    -- HB gives `l w = z`: build `B ≅ Y`, compose with `hl`, reflect along `R.equiv`
    have hLofHB : ((qσ.app ⟨b⟩).toFunctor.map fσ ≫ (((R.equiv b).obj (ULift.up (Discrete.mk z))).iso).hom =
          (α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).inv ≫ (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map fT) →
        (l i).app b w = z := by
      intro hHB
      obtain ⟨e⟩ := hl i b w
      have isoBY : (⟨ULift.up (Discrete.mk
              ((pt (yoneda.obj (A i)) (T := b.unop)
                (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst) ≫
                  Limits.Sigma.ι A i)),
            ULift.up (Discrete.mk
              (pt (yoneda.obj T) (T := b.unop)
                (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).snd)),
            (α i b (pt (yoneda.obj (A i)) (T := b.unop) (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst)).symm ≪≫
              (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).iso⟩ :
          CategoricalPullback (qσ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) ≅
          (((R.equiv b).obj (ULift.up (Discrete.mk z)))) :=
        CategoricalPullback.mkIso
          ⟨fσ, homOfEq (yoneda.obj (∐ A)) (T := b.unop)
              (M := ULift.up (Discrete.mk
                (pt (yoneda.obj (∐ A)) (T := b.unop)
                  (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst))))
              (N := ULift.up (Discrete.mk
                ((pt (yoneda.obj (A i)) (T := b.unop)
                  (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).fst) ≫
                    Limits.Sigma.ι A i)))
              (((congrArg (· ≫ Limits.Sigma.ι A i) hfw).trans hz.symm).symm),
            hsubσ _ _, hsubσ _ _⟩
          ⟨fT, homOfEq (yoneda.obj T) (T := b.unop)
              (M := ULift.up (Discrete.mk
                (pt (yoneda.obj T) (T := b.unop)
                  (((R.equiv b).obj (ULift.up (Discrete.mk z))).snd))))
              (N := ULift.up (Discrete.mk
                (pt (yoneda.obj T) (T := b.unop)
                  (((Ri i).equiv b).obj (ULift.up (Discrete.mk w))).snd))) hsw.symm,
            hsubT _ _, hsubT _ _⟩
          (hHB.trans (Category.assoc _ _ _).symm)
      have isoTarget : ((R.equiv b).obj (ULift.up (Discrete.mk ((l i).app b w)))) ≅
          (((R.equiv b).obj (ULift.up (Discrete.mk z)))) := e ≪≫ isoBY
      exact hom_eq R.space ((R.equiv b).preimageIso isoTarget).hom
    constructor
    · intro hHP
      exact hLofHB (hHBiff.mpr hHP)
    · intro hlw
      exact hHBiff.mp (hHBofL hlw)
  refine ⟨zr, ?_, hf, ?_⟩
  · refine (key zr hf hs).mp ?_
    exact (congrArg (· ≫ Piso.hom)
        (congrArg ((q i).app ⟨b⟩).toFunctor.map (hsubAi _ _))).trans
      (eiso.hom.w.trans
        (congrArg (fun g => (((Ri i).equiv b).obj (ULift.up (Discrete.mk zr))).iso.hom ≫ g)
          (congrArg ((t.app ⟨b⟩).toFunctor.map) (hsubT _ _)).symm))
  · intro zr' hlz' hf'
    have hs' : pt (yoneda.obj T) (T := b.unop)
        (((Ri i).equiv b).obj (ULift.up (Discrete.mk zr'))).snd =
      pt (yoneda.obj T) (T := b.unop)
        (((R.equiv b).obj (ULift.up (Discrete.mk z))).snd) := by
      obtain ⟨e⟩ := hl i b zr'
      rw [hlz'] at e
      exact (hom_eq (yoneda.obj T) (T := b.unop) e.hom.snd).symm
    have hHP' := (key zr' hf' hs').mpr hlz'
    have iso' : ((Ri i).equiv b).obj (ULift.up (Discrete.mk zr')) ≅ P :=
      CategoricalPullback.mkIso
        ⟨homOfEq (yoneda.obj (A i)) (T := b.unop)
            (M := ULift.up (Discrete.mk
              (pt (yoneda.obj (A i)) (T := b.unop)
                (((Ri i).equiv b).obj (ULift.up (Discrete.mk zr'))).fst)))
            (N := ULift.up (Discrete.mk qi)) hf',
          homOfEq (yoneda.obj (A i)) (T := b.unop)
            (M := ULift.up (Discrete.mk qi))
            (N := ULift.up (Discrete.mk
              (pt (yoneda.obj (A i)) (T := b.unop)
                (((Ri i).equiv b).obj (ULift.up (Discrete.mk zr'))).fst))) hf'.symm,
          hsubAi _ _, hsubAi _ _⟩
        ⟨homOfEq (yoneda.obj T) (T := b.unop)
            (M := ULift.up (Discrete.mk
              (pt (yoneda.obj T) (T := b.unop)
                (((Ri i).equiv b).obj (ULift.up (Discrete.mk zr'))).snd)))
            (N := ULift.up (Discrete.mk
              (pt (yoneda.obj T) (T := b.unop)
                (((R.equiv b).obj (ULift.up (Discrete.mk z))).snd)))) hs',
          homOfEq (yoneda.obj T) (T := b.unop)
            (M := ULift.up (Discrete.mk
              (pt (yoneda.obj T) (T := b.unop)
                (((R.equiv b).obj (ULift.up (Discrete.mk z))).snd))))
            (N := ULift.up (Discrete.mk
              (pt (yoneda.obj T) (T := b.unop)
                (((Ri i).equiv b).obj (ULift.up (Discrete.mk zr'))).snd))) hs'.symm,
          hsubT _ _, hsubT _ _⟩
        hHP'
    exact hom_eq ((Ri i).space) (((Ri i).equiv b).preimageIso (iso' ≪≫ eiso.symm)).hom

end HodgeAtoms.Stack
