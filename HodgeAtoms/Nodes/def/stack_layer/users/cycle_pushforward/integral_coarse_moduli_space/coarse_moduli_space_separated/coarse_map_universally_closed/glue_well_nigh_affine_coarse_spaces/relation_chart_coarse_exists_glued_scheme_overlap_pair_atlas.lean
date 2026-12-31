module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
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
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The atlas step for the pairwise overlap coarse scheme: the scheme pullback
`P i j = A i ×_S A j`, the scheme maps `qq k : A k ⟶ U k` read off from `a k ≫ w k`,
and the tautological objects over `P i j` coming from the atlases `a i` and `a j`,
isomorphic in the double chart by the 2-Cartesian squares `hcart`, with `w`-points
`πi ≫ qq i` and `πj ≫ qq j`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_atlas"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairAtlas
    (X W' W'' : StackInGroupoids.{u})
    (f' : StackInGroupoids.Hom W' X) (f'' : StackInGroupoids.Hom W'' X)
    (S : Scheme.{u})
    (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack f' f''))
    (hsrep : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k)) (ι : ∀ k, A k ⟶ S)
    (hιopen : ∀ k, IsOpenImmersion (ι k))
    (hιcov : ∀ x : S.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x)
    (hsat : ∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ A k, w ≫ ι k = u₁) ↔ ∃ w : T ⟶ A k, w ≫ ι k = u₂))
    (O : K → StackInGroupoids.{u})
    (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack f' f''))
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (hcart : ∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) (a k)
      (ofPresheafHom (yoneda.map (ι k))) (o k) s)
    (hopen : ∀ k (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (hfin : ∀ k (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (O k)),
      ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : K → Scheme.{u})
    (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
    (hwinit : ∀ k (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (U k) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∃ (P : K → K → Scheme.{u}) (πi : ∀ i j, P i j ⟶ A i) (πj : ∀ i j, P i j ⟶ A j)
      (qq : ∀ k, A k ⟶ U k),
      (∀ k, pt (yoneda.obj (U k))
          (((w k).app ⟨op (A k)⟩).toFunctor.obj
            (((a k).app ⟨op (A k)⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 (A k)))))) = qq k) ∧
      (∀ i j, πi i j ≫ ι i = πj i j ≫ ι j) ∧
      (∀ i j (T : Scheme.{u}) (ti : T ⟶ A i) (tj : T ⟶ A j),
        ti ≫ ι i = tj ≫ ι j →
        ∃! u : T ⟶ P i j, u ≫ πi i j = ti ∧ u ≫ πj i j = tj) ∧
      (∀ i j, ∃ (zi : (O i).toSchPseudofunctor.obj ⟨op (P i j)⟩)
        (zj : (O j).toSchPseudofunctor.obj ⟨op (P i j)⟩)
        (_e : ((o i).app ⟨op (P i j)⟩).toFunctor.obj zi ≅
          ((o j).app ⟨op (P i j)⟩).toFunctor.obj zj),
        pt (yoneda.obj (U i)) (((w i).app ⟨op (P i j)⟩).toFunctor.obj zi) =
          πi i j ≫ qq i ∧
        pt (yoneda.obj (U j)) (((w j).app ⟨op (P i j)⟩).toFunctor.obj zj) =
          πj i j ≫ qq j ∧
        zi = ((a i).app ⟨op (P i j)⟩).toFunctor.obj
          (ULift.up (Discrete.mk (πi i j))) ∧
        zj = ((a j).app ⟨op (P i j)⟩).toFunctor.obj
          (ULift.up (Discrete.mk (πj i j)))) := by
  classical
  -- The point of a composite atlas-then-coarse map pulls back along scheme maps.
  have hpt : ∀ k (T : Scheme.{u}) (t : T ⟶ A k),
      pt (yoneda.obj (U k))
          ((((a k).vcomp (w k)).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk t))) =
        t ≫ pt (yoneda.obj (U k))
          ((((a k).vcomp (w k)).app ⟨op (A k)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (A k))))) := by
    intro k T t
    let eta := (a k).vcomp (w k)
    let phi : T ⟶ U k := t ≫ pt (yoneda.obj (U k))
      ((((a k).vcomp (w k)).app ⟨op (A k)⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (A k)))))
    have hNat : ((eta.app ⟨op T⟩).toFunctor.obj
          (((schemeStack (A k)).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
            (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
              ULift.up (Discrete.mk (𝟙 (A k)))))) ≅
        (((schemeStack (U k)).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
          ((eta.app ⟨op (A k)⟩).toFunctor.obj
            (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
              ULift.up (Discrete.mk (𝟙 (A k)))))) :=
      (Cat.Hom.toNatIso (eta.naturality t.op.toLoc)).app _
    have hF : ((schemeStack (A k)).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
          (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
            ULift.up (Discrete.mk (𝟙 (A k)))) =
        (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op T⟩ from
          ULift.up (Discrete.mk t)) := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      show (yoneda.obj (A k)).map (Opposite.op t) (𝟙 (A k)) = t
      simp
    have hG : ((schemeStack (U k)).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
          ((eta.app ⟨op (A k)⟩).toFunctor.obj
            (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
              ULift.up (Discrete.mk (𝟙 (A k))))) =
        (show (schemeStack (U k)).toSchPseudofunctor.obj ⟨op T⟩ from
          ULift.up (Discrete.mk phi)) := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      show (yoneda.obj (U k)).map (Opposite.op t)
          (pt (yoneda.obj (U k))
            ((((a k).vcomp (w k)).app ⟨op (A k)⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 (A k)))))) = phi
      simp [phi]
    rw [hF, hG] at hNat
    exact hom_eq (yoneda.obj (U k)) hNat.hom
  refine ⟨fun i j => pullback (ι i) (ι j), fun i j => pullback.fst (ι i) (ι j),
    fun i j => pullback.snd (ι i) (ι j),
    fun k => pt (yoneda.obj (U k))
      (((w k).app ⟨op (A k)⟩).toFunctor.obj
        (((a k).app ⟨op (A k)⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (A k)))))), fun k => rfl,
    fun i j => pullback.condition (f := ι i) (g := ι j), ?_, ?_⟩
  · intro i j T ti tj h
    refine ⟨pullback.lift ti tj h, ⟨pullback.lift_fst ti tj h,
      pullback.lift_snd ti tj h⟩, ?_⟩
    intro u hu
    apply pullback.hom_ext
    · rw [hu.1, pullback.lift_fst ti tj h]
    · rw [hu.2, pullback.lift_snd ti tj h]
  · intro i j
    obtain ⟨ci⟩ := (hcart i).twoCell
    obtain ⟨cj⟩ := (hcart j).twoCell
    let zi : (O i).toSchPseudofunctor.obj ⟨op (pullback (ι i) (ι j))⟩ :=
      ((a i).app ⟨op (pullback (ι i) (ι j))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (pullback.fst (ι i) (ι j))))
    let zj : (O j).toSchPseudofunctor.obj ⟨op (pullback (ι i) (ι j))⟩ :=
      ((a j).app ⟨op (pullback (ι i) (ι j))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (pullback.snd (ι i) (ι j))))
    let ei : ((o i).app ⟨op (pullback (ι i) (ι j))⟩).toFunctor.obj zi ≅
        ((s).app ⟨op (pullback (ι i) (ι j))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (pullback.fst (ι i) (ι j) ≫ ι i))) := {
      hom := (ci.hom.as.app ⟨op (pullback (ι i) (ι j))⟩).toNatTrans.app
        (ULift.up (Discrete.mk (pullback.fst (ι i) (ι j))))
      inv := (ci.inv.as.app ⟨op (pullback (ι i) (ι j))⟩).toNatTrans.app
        (ULift.up (Discrete.mk (pullback.fst (ι i) (ι j))))
      hom_inv_id := congrArg
        (fun m => (m.as.app ⟨op (pullback (ι i) (ι j))⟩).toNatTrans.app
          (ULift.up (Discrete.mk (pullback.fst (ι i) (ι j))))) ci.hom_inv_id
      inv_hom_id := congrArg
        (fun m => (m.as.app ⟨op (pullback (ι i) (ι j))⟩).toNatTrans.app
          (ULift.up (Discrete.mk (pullback.fst (ι i) (ι j))))) ci.inv_hom_id }
    let ej : ((o j).app ⟨op (pullback (ι i) (ι j))⟩).toFunctor.obj zj ≅
        ((s).app ⟨op (pullback (ι i) (ι j))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (pullback.snd (ι i) (ι j) ≫ ι j))) := {
      hom := (cj.hom.as.app ⟨op (pullback (ι i) (ι j))⟩).toNatTrans.app
        (ULift.up (Discrete.mk (pullback.snd (ι i) (ι j))))
      inv := (cj.inv.as.app ⟨op (pullback (ι i) (ι j))⟩).toNatTrans.app
        (ULift.up (Discrete.mk (pullback.snd (ι i) (ι j))))
      hom_inv_id := congrArg
        (fun m => (m.as.app ⟨op (pullback (ι i) (ι j))⟩).toNatTrans.app
          (ULift.up (Discrete.mk (pullback.snd (ι i) (ι j))))) cj.hom_inv_id
      inv_hom_id := congrArg
        (fun m => (m.as.app ⟨op (pullback (ι i) (ι j))⟩).toNatTrans.app
          (ULift.up (Discrete.mk (pullback.snd (ι i) (ι j))))) cj.inv_hom_id }
    have hSeq : ((s).app ⟨op (pullback (ι i) (ι j))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (pullback.fst (ι i) (ι j) ≫ ι i))) =
        ((s).app ⟨op (pullback (ι i) (ι j))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (pullback.snd (ι i) (ι j) ≫ ι j))) := by
      rw [pullback.condition (f := ι i) (g := ι j)]
    refine ⟨zi, zj, ei.trans (eqToIso hSeq ≪≫ ej.symm), ?_, ?_, rfl, rfl⟩
    · exact hpt i _ _
    · exact hpt j _ _

end HodgeAtoms.Stack
