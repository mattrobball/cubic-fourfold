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
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_initial_initiality

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The initiality step for the pairwise overlap coarse scheme: given the atlas, the
open overlap schemes and the representing property, there is a morphism `wV i j` from
the overlap stack to the scheme stack of `V i j`, initial among morphisms to algebraic
spaces and compatible with both projections followed by the coarse maps. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_initial"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairInitial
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
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (P : K → K → Scheme.{u}) (πi : ∀ i j, P i j ⟶ A i) (πj : ∀ i j, P i j ⟶ A j)
    (qq : ∀ k, A k ⟶ U k)
    (hqq : ∀ k, pt (yoneda.obj (U k))
        (((w k).app ⟨op (A k)⟩).toFunctor.obj
          (((a k).app ⟨op (A k)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (A k)))))) = qq k)
    (hfac : ∀ i j, πi i j ≫ ι i = πj i j ≫ ι j)
    (huniv : ∀ i j (T : Scheme.{u}) (ti : T ⟶ A i) (tj : T ⟶ A j),
      ti ≫ ι i = tj ≫ ι j →
      ∃! u : T ⟶ P i j, u ≫ πi i j = ti ∧ u ≫ πj i j = tj)
    (hatlas : ∀ i j, ∃ (zi : (O i).toSchPseudofunctor.obj ⟨op (P i j)⟩)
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
        (ULift.up (Discrete.mk (πj i j))))
    (V : K → K → Scheme.{u})
    (f : ∀ i j, V i j ⟶ U i) (g : ∀ i j, V i j ⟶ U j)
    (q : ∀ i j, P i j ⟶ V i j)
    (hVopen : ∀ i j, IsOpenImmersion (f i j) ∧ IsOpenImmersion (g i j))
    (hq : ∀ i j, Surjective (q i j) ∧
      (∀ x, Function.Injective ((q i j).stalkMap x)) ∧
      q i j ≫ f i j = πi i j ≫ qq i ∧ q i j ≫ g i j = πj i j ≫ qq j)
    (hrep : ∀ (i j : K) (T : Scheme.{u}) (zᵢ : (O i).toSchPseudofunctor.obj ⟨op T⟩)
        (uⱼ : T ⟶ U j),
        (∃ (zⱼ : (O j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((o i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((o j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) ↔
        ∃ v : T ⟶ V i j,
          v ≫ f i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
          v ≫ g i j = uⱼ) :
    ∃ (wV : ∀ i j, StackInGroupoids.Hom (twoFibreProductStack (o i) (o j))
        (schemeStack (V i j))),
      (∀ i j (A' : AlgSpace.{u})
        (h : StackInGroupoids.Hom (twoFibreProductStack (o i) (o j)) (ofAlgSpace A')),
        ∃! d : AlgSpace.ofScheme.obj (V i j) ⟶ A',
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((wV i j).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) ∧
      (∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((wV i j).vcomp (ofPresheafHom (yoneda.map (f i j))))
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (o i) (o j)).vcomp (w i)))) ∧
      (∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((wV i j).vcomp (ofPresheafHom (yoneda.map (g i j))))
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (o i) (o j)).vcomp (w j)))) := by
  classical
  -- Applying the representing property to a fibre object, with the `w_j`-point of
  -- its second component, gives a point of `V i j` over both coarse points.
  have hchoose : ∀ (i j : K) (Vv : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (twoFibreProductStack (o i) (o j)).toSchPseudofunctor.obj Vv),
      ∃ v : Vv.as.unop ⟶ V i j,
        v ≫ f i j =
          pt (yoneda.obj (U i)) (((w i).app Vv).toFunctor.obj x.fst) ∧
        v ≫ g i j =
          pt (yoneda.obj (U j)) (((w j).app Vv).toFunctor.obj x.snd) := by
    intro i j Vv x
    exact (hrep i j Vv.as.unop x.fst
      (pt (yoneda.obj (U j)) (((w j).app Vv).toFunctor.obj x.snd))).mp
      ⟨x.snd, x.iso, rfl⟩
  -- The chosen point is constant along fibre arrows, by monicity of `f i j`.
  have hmap : ∀ (i j : K) (Vv : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {x y : (twoFibreProductStack (o i) (o j)).toSchPseudofunctor.obj Vv}
      (k : x ⟶ y),
      Classical.choose (hchoose i j Vv x) = Classical.choose (hchoose i j Vv y) := by
    intro i j Vv x y k
    haveI := (hVopen i j).1
    apply (CategoryTheory.cancel_mono (f i j)).mp
    rw [(Classical.choose_spec (hchoose i j Vv x)).1,
      (Classical.choose_spec (hchoose i j Vv y)).1]
    exact Discrete.eq_of_hom (((w i).app Vv).toFunctor.map k.fst)
  -- The chosen point is compatible with restriction, again by monicity of `f i j`.
  have hpull : ∀ (i j : K) {Vv Ww : LocallyDiscrete Scheme.{u}ᵒᵖ} (v : Vv ⟶ Ww)
      (x : (twoFibreProductStack (o i) (o j)).toSchPseudofunctor.obj Vv),
      Classical.choose (hchoose i j Ww
          (((twoFibreProductStack (o i) (o j)).toSchPseudofunctor.map v).toFunctor.obj x)) =
        v.as.unop ≫ Classical.choose (hchoose i j Vv x) := by
    intro i j Vv Ww v x
    haveI := (hVopen i j).1
    apply (CategoryTheory.cancel_mono (f i j)).mp
    rw [(Classical.choose_spec (hchoose i j Ww
        (((twoFibreProductStack (o i) (o j)).toSchPseudofunctor.map v).toFunctor.obj x))).1,
      Category.assoc, (Classical.choose_spec (hchoose i j Vv x)).1]
    have hU : pt (yoneda.obj (U i)) (((w i).app Ww).toFunctor.obj
          (((O i).toSchPseudofunctor.map v).toFunctor.obj x.fst)) =
        v.as.unop ≫ pt (yoneda.obj (U i)) (((w i).app Vv).toFunctor.obj x.fst) :=
      Discrete.eq_of_hom (((w i).naturality v).hom.toNatTrans.app x.fst)
    exact hU
  let wV : ∀ i j, StackInGroupoids.Hom (twoFibreProductStack (o i) (o j))
      (schemeStack (V i j)) := fun i j =>
    HodgeAtoms.schemeStackHomOfPoints
      (fun Vv x => Classical.choose (hchoose i j Vv x)) (hmap i j) (hpull i j)
  have hfcompat : ∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((wV i j).vcomp (ofPresheafHom (yoneda.map (f i j))))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (o i) (o j)).vcomp (w i))) := by
    intro i j
    apply HodgeAtoms.Stack.modification_pointwise_iff.mpr
    intro T x
    exact (Classical.choose_spec (hchoose i j ⟨op T⟩ x)).1
  have hgcompat : ∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((wV i j).vcomp (ofPresheafHom (yoneda.map (g i j))))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (o i) (o j)).vcomp (w j))) := by
    intro i j
    apply HodgeAtoms.Stack.modification_pointwise_iff.mpr
    intro T x
    exact (Classical.choose_spec (hchoose i j ⟨op T⟩ x)).2
  exact ⟨wV, fun i j A' h =>
    glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairInitialInitiality
      X W' W'' f' f'' S s hsrep K A hA ι hιopen hιcov hsat O o a hcart hopen hfin U w hwinit
      P πi πj qq hqq hfac huniv hatlas V f g q hVopen hq hrep wV hfcompat hgcompat i j A' h,
    hfcompat, hgcompat⟩

end HodgeAtoms.Stack
