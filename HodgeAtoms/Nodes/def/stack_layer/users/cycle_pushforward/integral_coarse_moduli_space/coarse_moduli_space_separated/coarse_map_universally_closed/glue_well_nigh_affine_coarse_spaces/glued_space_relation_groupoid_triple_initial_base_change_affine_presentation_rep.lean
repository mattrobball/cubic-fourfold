module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_pullback_paste
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Representation property transported to the pulled-back presentation: in the situation
of the relation-chart step, given the presentation data of the previous step (a scheme
`S` presenting the double chart `W i ×_X W j` with the finite, flat, locally of finite
presentation, surjective representation property, a morphism `σ : S ⟶ M i j` compatible
with the presentation followed by `ψij`, and `P`, `πS : P ⟶ S`, `p1 : P ⟶ B` forming a
pullback square over `M i j` (`P` realizes `S ×_{M i j} B`), together with `vS` to the
2-fibre product of the double chart and `B` over
`M i j` compatible with both projections), every base change of `vS` along a scheme is
represented by a scheme finite, flat, locally of finite presentation and surjective
over the base. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_initial_base_change_affine_presentation_rep"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_presentation_rep (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (hW : ∀ i, IsAlgebraicStack (W i))
    (V : I → Scheme.{u})
    (hV : ∀ i, IsAffine (V i))
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) (W i))
    (hv : ∀ i (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (W i)),
      ∃ (R : SpaceRep (v i) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (hf_et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (f i))
    (hf_sep : ∀ i, IsRepresentableWith IsSeparatedHom (f i))
    (hf_stab : ∀ i, IsStabilizerPreserving (f i))
    (U : I → Scheme.{u})
    (hU : ∀ i, IsAffine (U i))
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (hw_init : ∀ i (A : AlgSpace.{u}) (h : StackInGroupoids.Hom (W i) (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj (U i) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : I → I → Scheme.{u}) (mi : ∀ i j, M i j ⟶ U i) (mj : ∀ i j, M i j ⟶ U j)
    (het : ∀ i j, Etale (mi i j) ∧ Etale (mj i j) ∧ JointlyMono₂ (mi i j) (mj i j))
    (hchar : ∀ (i j : I) (T : Scheme.{u})
        (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j),
        (∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((f i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((f j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) ↔
        ∃ r : T ⟶ M i j,
          r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
          r ≫ mj i j = uⱼ)
    {i j : I}
    {B : Scheme.{u}} (_hB : IsAffine B) {b : B ⟶ M i j}
    (ψij : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
      (schemeStack (M i j)).toSchPseudofunctor)
    (_hψij_init : ∀ (A : AlgSpace.{u})
      (h : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
        (ofAlgSpace A).toSchPseudofunctor),
      ∃! d : AlgSpace.ofScheme.obj (M i j) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (ψij.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (S : Scheme.{u}) (σ : S ⟶ M i j)
    (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack (f i) (f j)))
    (hs_rep : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack (f i) (f j))),
      ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (_hσmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (s.vcomp ψij) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map σ))))
    (P : Scheme.{u}) (πS : P ⟶ S) (p1 : P ⟶ B) (_hpull : IsPullback πS p1 σ b)
    (vS : StackInGroupoids.Hom (schemeStack P)
      (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)))
    (_hmodfst : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp (TauCeti.Stack.twoFiberProduct.fst ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)))
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πS)).vcomp s)))
    (_hmodsnd : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp (TauCeti.Stack.twoFiberProduct.snd ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1)))) :
    ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T)
        (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
          (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))),
      ∃ (R : SpaceRep vS t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p := by
  classical
  obtain ⟨mσ⟩ := _hσmod
  have hpt : ∀ (T : Scheme.{u}) (x : T ⟶ S) (y : T ⟶ B),
      pt (AlgSpace.ofScheme.obj (M i j)).obj
          (((s.vcomp ψij).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
        (AlgSpace.ofScheme.map b).hom.app (op T) y →
      ∃! t : T ⟶ P, t ≫ πS = x ∧ t ≫ p1 = y := by
    intro T x y hxy
    have hmT : pt (yoneda.obj (M i j))
          (((s.vcomp ψij).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) = x ≫ σ := by
      have hm := hom_eq (yoneda.obj (M i j))
        ((mσ.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
      calc pt (yoneda.obj (M i j))
              (((s.vcomp ψij).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))
          = pt (yoneda.obj (M i j))
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map σ)).app ⟨op T⟩).toFunctor.obj
                (ULift.up (Discrete.mk x))) := hm
        _ = x ≫ σ := rfl
    have heq : x ≫ σ = y ≫ b := hmT.symm.trans hxy
    exact ⟨_hpull.lift x y heq,
      ⟨_hpull.lift_fst x y heq, _hpull.lift_snd x y heq⟩,
      fun t ht => _hpull.hom_ext
        (ht.1.trans (_hpull.lift_fst x y heq).symm)
        (ht.2.trans (_hpull.lift_snd x y heq).symm)⟩
  obtain ⟨mfst⟩ := _hmodfst
  have hl1 : Nonempty (@Iso ((schemeStack P).toSchPseudofunctor ⟶
        (twoFibreProductStack (f i) (f j)).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (vS.vcomp (TauCeti.Stack.twoFiberProduct.fst ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)))
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πS)).vcomp s)) := by
    haveI : ∀ t, IsGroupoid ↥(((twoFibreProductStack (f i) (f j)).toSchPseudofunctor).obj t) :=
      fun t => inferInstanceAs
        (IsGroupoid ↥(((twoFibreProductStack (f i) (f j)).toSchPseudofunctor).obj t))
    have hIsoI : ∀ t, IsIso (mfst.app t) :=
      fun t => Cat.Hom₂.isIso_of_isIso_app (mfst.app t)
    exact ⟨Pseudofunctor.StrongTrans.isoMk (fun t => @asIso _ _ _ _ (mfst.app t) (hIsoI t))
      (fun f => mfst.naturality f)⟩
  obtain ⟨msnd⟩ := _hmodsnd
  have hl2 : Nonempty (@Iso ((schemeStack P).toSchPseudofunctor ⟶
        (schemeStack B).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (vS.vcomp (TauCeti.Stack.twoFiberProduct.snd ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1))) := by
    haveI : ∀ t, IsGroupoid ↥(((schemeStack B).toSchPseudofunctor).obj t) :=
      fun t => inferInstanceAs (IsGroupoid ↥(((schemeStack B).toSchPseudofunctor).obj t))
    have hIsoI : ∀ t, IsIso (msnd.app t) :=
      fun t => Cat.Hom₂.isIso_of_isIso_app (msnd.app t)
    exact ⟨Pseudofunctor.StrongTrans.isoMk (fun t => @asIso _ _ _ _ (msnd.app t) (hIsoI t))
      (fun f => msnd.naturality f)⟩
  have hCartV : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S)
      (B := twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j))
          from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from
          HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)) vS
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map πS))
      (show StackInGroupoids.Hom
        (twoFibreProductStack
          (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j))
            from ψij)
          (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from
            HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
        (twoFibreProductStack (f i) (f j)) from
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)) s := by
    apply presentationPullbackPaste _ _ S B P s (AlgSpace.ofScheme.obj (M i j)) ψij
      (AlgSpace.ofScheme.map b).hom _ _ _ πS p1 hpt vS hl1 hl2
    exact stackTwoFibreProductCartesianCell_isTwoCartesian _ _
  have hs_rep' : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack S).toSchPseudofunctor)
      (G := (twoFibreProductStack (f i) (f j)).toSchPseudofunctor) s :=
    ⟨(schemeStack S).isGroupoid, (twoFibreProductStack (f i) (f j)).isGroupoid, hs_rep⟩
  obtain ⟨cell, hcell⟩ := hCartV.exists_lift_isEquivalence
  let e : StackInGroupoids.Hom (schemeStack P)
      (twoFibreProductStack
        (show StackInGroupoids.Hom
          (twoFibreProductStack
            (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j))
              from ψij)
            (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from
              HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
          (twoFibreProductStack (f i) (f j)) from
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)) s) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)) s vS
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map πS)) cell
  let pr : StackInGroupoids.Hom
      (twoFibreProductStack
        (show StackInGroupoids.Hom
          (twoFibreProductStack
            (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j))
              from ψij)
            (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from
              HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
          (twoFibreProductStack (f i) (f j)) from
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)) s)
      (twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j))
          from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from
          HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)) :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)) s
  have he : e.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).2 (fun b => hcell (op b))
  have hf : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e' : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e'.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) pr :=
    twoFiberProductFst_isRepresentableWith_gen
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)) s
      (twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j))
          from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from
          HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).isGroupoid
      hs_rep'.1 hs_rep'
  have hcomp := IsRepresentableWith.precomp_fiberwiseEquiv e he pr hf
  have hvS := isRepresentableWith_of_iso
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)) s vS
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map πS)) cell) hcomp
  intro T t
  obtain ⟨R, hR⟩ := hvS.2.2 T t
  exact ⟨R, hR⟩

end HodgeAtoms.Stack
