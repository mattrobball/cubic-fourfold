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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The map from the triple fibre product to the outer chart: in the situation of the
relation-chart step, the point characterisation for the pair `(i, k)` applied to the outer
two points of a triple point gives a morphism from the triple fibre product to `M i k`
compatible with the two outer coarse projections. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_map"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleMap (X : StackInGroupoids.{u})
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
          r ≫ mj i j = uⱼ) :
    ∀ i j k, ∃ ψ : Pseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k))
        (ofAlgSpace (AlgSpace.ofScheme.obj (M i k))).toSchPseudofunctor,
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (ψ.vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i k)).hom))
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (ψ.vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i k)).hom))
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp
          (w k)))) := by
  intro i j k
  have hr (T : Scheme.{u}ᵒᵖ)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).obj ⟨T⟩) :
      ∃ r : unop T ⟶ M i k,
        r ≫ mi i k = pt (yoneda.obj (U i)) (((w i).app ⟨T⟩).toFunctor.obj y.fst.fst) ∧
        r ≫ mj i k = pt (yoneda.obj (U k)) (((w k).app ⟨T⟩).toFunctor.obj y.snd) :=
    (hchar i k (unop T) y.fst.fst
      (pt (yoneda.obj (U k)) (((w k).app ⟨T⟩).toFunctor.obj y.snd))).mp
      ⟨y.snd, y.iso, rfl⟩
  choose r hr₁ hr₂ using hr
  let ψ : Pseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k))
      (ofAlgSpace (AlgSpace.ofScheme.obj (M i k))).toSchPseudofunctor :=
    { app T := Functor.toCatHom
        { obj y := ⟨⟨r T.as y⟩⟩
          map {x y} φ := Pseudofunctor.ofPresheaf.homMk (by
            change r T.as x = r T.as y
            apply (het i k).2.2.right_cancellation
            · rw [hr₁ T.as x, hr₁ T.as y]
              exact Pseudofunctor.ofPresheaf.eq_of_hom (((w i).app T).toFunctor.map φ.fst.fst)
            · rw [hr₂ T.as x, hr₂ T.as y]
              exact Pseudofunctor.ofPresheaf.eq_of_hom (((w k).app T).toFunctor.map φ.snd))
          map_id _ := Subsingleton.elim _ _
          map_comp _ _ := Subsingleton.elim _ _ }
      naturality {T T'} g := Cat.Hom.isoMk (NatIso.ofComponents
        (fun y ↦ Pseudofunctor.ofPresheaf.isoMk (by
          change r T'.as (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
              ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).map
              g).toFunctor.obj y) = g.as.unop ≫ r T.as y
          have hqi : pt (yoneda.obj (U i))
              (((w i).app T').toFunctor.obj
                (((W i).toSchPseudofunctor.map g).toFunctor.obj y.fst.fst)) =
              g.as.unop ≫
                pt (yoneda.obj (U i)) (((w i).app T).toFunctor.obj y.fst.fst) :=
            Pseudofunctor.ofPresheaf.eq_of_hom (((w i).naturality g).hom.toNatTrans.app y.fst.fst)
          have hqk : pt (yoneda.obj (U k))
              (((w k).app T').toFunctor.obj
                (((W k).toSchPseudofunctor.map g).toFunctor.obj y.snd)) =
              g.as.unop ≫
                pt (yoneda.obj (U k)) (((w k).app T).toFunctor.obj y.snd) :=
            Pseudofunctor.ofPresheaf.eq_of_hom (((w k).naturality g).hom.toNatTrans.app y.snd)
          apply (het i k).2.2.right_cancellation
          · rw [Category.assoc, hr₁ T'.as (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
                ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).map
                g).toFunctor.obj y), hr₁ T.as y]
            exact hqi
          · rw [Category.assoc, hr₂ T'.as (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
                ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).map
                g).toFunctor.obj y), hr₂ T.as y]
            exact hqk))
        (fun _ ↦ Subsingleton.elim _ _))
      naturality_naturality _ := by ext; exact Subsingleton.elim _ _
      naturality_id _ := by ext; exact Subsingleton.elim _ _
      naturality_comp _ _ := by ext; exact Subsingleton.elim _ _ }
  refine ⟨ψ, ?_, ?_⟩
  · apply modification_pointwise_iff.mpr
    intro T y
    change (AlgSpace.ofScheme.map (mi i k)).hom.app (op T)
        (pt (yoneda.obj (M i k)) (((ψ.app ⟨op T⟩).toFunctor.obj y))) =
      pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y.fst.fst)
    rw [AlgSpace.ofScheme_map_hom]
    exact hr₁ (op T) y
  · apply modification_pointwise_iff.mpr
    intro T y
    change (AlgSpace.ofScheme.map (mj i k)).hom.app (op T)
        (pt (yoneda.obj (M i k)) (((ψ.app ⟨op T⟩).toFunctor.obj y))) =
      pt (yoneda.obj (U k)) (((w k).app ⟨op T⟩).toFunctor.obj y.snd)
    rw [AlgSpace.ofScheme_map_hom]
    exact hr₂ (op T) y

end HodgeAtoms.Stack
