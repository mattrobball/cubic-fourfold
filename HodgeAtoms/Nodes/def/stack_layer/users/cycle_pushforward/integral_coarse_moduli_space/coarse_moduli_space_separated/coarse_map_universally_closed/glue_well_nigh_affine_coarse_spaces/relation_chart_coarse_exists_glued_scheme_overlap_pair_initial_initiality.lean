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
import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_initiality_of_equiv
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom.scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_initial_initiality_basechange_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_initial_initiality_open_basechange_initial

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The initiality step for the pairwise overlap coarse scheme, for a given
compatible morphism `wV i j` from the overlap stack to the scheme stack of `V i j`:
it is initial among morphisms to algebraic spaces. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_initial_initiality"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairInitialInitiality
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
          v ≫ g i j = uⱼ)
    (wV : ∀ i j, StackInGroupoids.Hom (twoFibreProductStack (o i) (o j))
        (schemeStack (V i j)))
    (hfcompat : ∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((wV i j).vcomp (ofPresheafHom (yoneda.map (f i j))))
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (o i) (o j)).vcomp (w i))))
    (hgcompat : ∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((wV i j).vcomp (ofPresheafHom (yoneda.map (g i j))))
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (o i) (o j)).vcomp (w j)))) :
    ∀ i j (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (twoFibreProductStack (o i) (o j)) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (V i j) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((wV i j).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h) := by
  intro i j A' h
  -- Step 1 (child basechange_equiv): identify the overlap with the base change
  -- `O i ×_{U i} V i j`, preserving `wV` up to modification.
  obtain ⟨e, he, ⟨mew⟩⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairInitialInitialityBasechangeEquiv
      (twoFibreProductStack f' f'') (O i) (O j) (o i) (o j) (U i) (U j) (V i j)
      (w i) (w j) (f i j) (g i j) (hrep i j) (hopen j) (hVopen i j).1 (wV i j) (hfcompat i j)
  -- Invariance of `qq i` under the relation of `a i`, from `hqq i` via the
  -- modification characterising `a i` followed by `w i` as a scheme map.
  have hqqinv : ∀ (T : Scheme.{u}) (x₁ x₂ : T ⟶ A i),
      Nonempty ((((ofPresheafHom (yoneda.map x₁)).vcomp (a i)).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map x₂)).vcomp (a i)).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T)))) →
      x₁ ≫ qq i = x₂ ≫ qq i := by
    obtain ⟨qV, hmod⟩ := schemeStackStrongTrans_exists_yonedaMap ((a i).vcomp (w i))
    have hqV : qV = qq i := by
      have h2 : pt (yoneda.obj (U i)) ((((a i).vcomp (w i)).app ⟨op (A i)⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (A i))))) = qV := by
        have h := modification_pointwise_iff.mp hmod (A i)
          (ULift.up (Discrete.mk (𝟙 (A i))))
        exact h.trans (Category.id_comp qV)
      rw [← hqq i]
      exact h2.symm
    have hpt : ∀ (T : Scheme.{u}) (x : T ⟶ A i),
        pt (yoneda.obj (U i)) ((((a i).vcomp (w i)).app ⟨op T⟩).toFunctor.obj
          (ULift.up (Discrete.mk x))) = x ≫ qq i := by
      intro T x
      have h := modification_pointwise_iff.mp hmod T (ULift.up (Discrete.mk x))
      rw [hqV] at h
      exact h
    intro T x₁ x₂ ⟨eiso⟩
    have heq := Discrete.eq_of_hom (((w i).app ⟨op T⟩).toFunctor.map eiso.hom)
    exact (hpt T x₁).symm.trans (heq.trans (hpt T x₂))
  -- Step 2 (child open_basechange_initial): the second projection of that base
  -- change is initial, by the restricted finite relation groupoid of `A i`.
  have hbase := glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairInitialInitialityOpenBasechangeInitial
    (O i) (A i) (U i) (V i j) (hA i) (a i) (hfin i) (w i) (hwinit i) (qq i) (hqq i)
    hqqinv (f i j) (hVopen i j).1
  -- Transport initiality of the second projection along `e`
  -- (`coarseInitiality_of_equiv`), then transfer along `mew`.
  obtain ⟨d, ⟨m⟩, huniq⟩ :=
    coarseInitiality_of_equiv e he
      (show StackInGroupoids.Hom
          (twoFibreProductStack (w i)
            (show StackInGroupoids.Hom (schemeStack (V i j)) (schemeStack (U i))
              from ofPresheafHom (yoneda.map (f i j))))
          (ofAlgSpace (AlgSpace.ofScheme.obj (V i j)))
        from TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (w i)
          (show StackInGroupoids.Hom (schemeStack (V i j)) (schemeStack (U i))
            from ofPresheafHom (yoneda.map (f i j)))) hbase A' h
  obtain ⟨mew'⟩ := HodgeAtoms.Stack.nonempty_modification_symm
    (G := (schemeStack (V i j)).toSchPseudofunctor) (fun _ => inferInstance) ⟨mew⟩
  refine ⟨d, ?_, ?_⟩
  · exact ⟨(Pseudofunctor.StrongTrans.whiskerRight ⟨mew'⟩
      (HodgeAtoms.Stack.ofPresheafHom d.hom)).as.vcomp m⟩
  · intro d' ⟨m'⟩
    exact huniq d' ⟨(Pseudofunctor.StrongTrans.whiskerRight ⟨mew⟩
      (HodgeAtoms.Stack.ofPresheafHom d'.hom)).as.vcomp m'⟩

end HodgeAtoms.Stack
