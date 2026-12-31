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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_diagonal_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The flip of the relation charts: in the situation of the relation-chart step, there is
for each pair of indices a morphism `M i j ⟶ M j i` exchanging the two projections. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_flip"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_flip (X : StackInGroupoids.{u})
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
    ∀ i j, ∃ σ : M i j ⟶ M j i, σ ≫ mi j i = mj i j ∧ σ ≫ mj j i = mi i j := by
  -- The initial chart `M'` of `relationChartCoarse`, with its point characterisation.
  obtain ⟨M', mi', mj', c', hEt', hInit', hTriI', hTriJ'⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarse X hX W hW V hV v hv f hf_et hf_sep
      hf_stab U hU w hw_init
  have hMono' := glue_wellNighAffine_coarseSpaces_relationChartJointlyMono X hX W hW V hV v hv
    f hf_et hf_sep hf_stab U hU w hw_init M' mi' mj' c' hEt' hInit' hTriI' hTriJ'
  have hchar' := glue_wellNighAffine_coarseSpaces_relationChartPoint X hX W hW V hV v hv f hf_et
    hf_sep hf_stab U hU w hw_init M' mi' mj' c' hEt' hInit' hTriI' hTriJ' hMono'
  -- The canonical morphism from the double chart to `M i j` built from `hchar`.
  have hψ : ∀ i j, ∃ ψ : Pseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
        (ofAlgSpace (AlgSpace.ofScheme.obj (M i j))).toSchPseudofunctor,
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (ψ.vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mi i j)).hom))
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (ψ.vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (mj i j)).hom))
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j))) := by
    intro i j
    have hr (T : Scheme.{u}ᵒᵖ)
        (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨T⟩) :
        ∃ r : unop T ⟶ M i j,
          r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨T⟩).toFunctor.obj y.fst) ∧
          r ≫ mj i j = pt (yoneda.obj (U j)) (((w j).app ⟨T⟩).toFunctor.obj y.snd) :=
      (hchar i j (unop T) y.fst
        (pt (yoneda.obj (U j)) (((w j).app ⟨T⟩).toFunctor.obj y.snd))).mp ⟨y.snd, y.iso, rfl⟩
    choose r hr₁ hr₂ using hr
    let ψ : Pseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
        (ofAlgSpace (AlgSpace.ofScheme.obj (M i j))).toSchPseudofunctor :=
      { app T := Functor.toCatHom
          { obj y := ⟨⟨r T.as y⟩⟩
            map {x y} φ := Pseudofunctor.ofPresheaf.homMk (by
              change r T.as x = r T.as y
              apply (het i j).2.2.right_cancellation
              · rw [hr₁ T.as x, hr₁ T.as y]
                exact Pseudofunctor.ofPresheaf.eq_of_hom (((w i).app T).toFunctor.map φ.fst)
              · rw [hr₂ T.as x, hr₂ T.as y]
                exact Pseudofunctor.ofPresheaf.eq_of_hom (((w j).app T).toFunctor.map φ.snd))
            map_id _ := Subsingleton.elim _ _
            map_comp _ _ := Subsingleton.elim _ _ }
        naturality {T T'} g := Cat.Hom.isoMk (NatIso.ofComponents
          (fun y ↦ Pseudofunctor.ofPresheaf.isoMk (by
            change r T'.as (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).map
                g).toFunctor.obj y) = g.as.unop ≫ r T.as y
            have hqi : pt (yoneda.obj (U i))
                (((w i).app T').toFunctor.obj
                  (((W i).toSchPseudofunctor.map g).toFunctor.obj y.fst)) =
                g.as.unop ≫
                  pt (yoneda.obj (U i)) (((w i).app T).toFunctor.obj y.fst) :=
              Pseudofunctor.ofPresheaf.eq_of_hom (((w i).naturality g).hom.toNatTrans.app y.fst)
            have hqj : pt (yoneda.obj (U j))
                (((w j).app T').toFunctor.obj
                  (((W j).toSchPseudofunctor.map g).toFunctor.obj y.snd)) =
                g.as.unop ≫
                  pt (yoneda.obj (U j)) (((w j).app T).toFunctor.obj y.snd) :=
              Pseudofunctor.ofPresheaf.eq_of_hom (((w j).naturality g).hom.toNatTrans.app y.snd)
            apply (het i j).2.2.right_cancellation
            · rw [Category.assoc, hr₁ T'.as (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).map
                  g).toFunctor.obj y), hr₁ T.as y]
              exact hqi
            · rw [Category.assoc, hr₂ T'.as (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).map
                  g).toFunctor.obj y), hr₂ T.as y]
              exact hqj))
          (fun _ ↦ Subsingleton.elim _ _))
        naturality_naturality _ := by ext; exact Subsingleton.elim _ _
        naturality_id _ := by ext; exact Subsingleton.elim _ _
        naturality_comp _ _ := by ext; exact Subsingleton.elim _ _ }
    refine ⟨ψ, ?_, ?_⟩
    · apply modification_pointwise_iff.mpr
      intro T y
      change (AlgSpace.ofScheme.map (mi i j)).hom.app (op T)
          (pt (yoneda.obj (M i j)) (((ψ.app ⟨op T⟩).toFunctor.obj y))) =
        pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y.fst)
      rw [AlgSpace.ofScheme_map_hom]
      exact hr₁ (op T) y
    · apply modification_pointwise_iff.mpr
      intro T y
      change (AlgSpace.ofScheme.map (mj i j)).hom.app (op T)
          (pt (yoneda.obj (M i j)) (((ψ.app ⟨op T⟩).toFunctor.obj y))) =
        pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj y.snd)
      rw [AlgSpace.ofScheme_map_hom]
      exact hr₂ (op T) y
  -- The comparison map `M' i j ⟶ M i j` is an isomorphism over both projections.
  have hφ : ∀ i j, ∃ φs : M' i j ⟶ M i j, φs ≫ mi i j = mi' i j ∧ φs ≫ mj i j = mj' i j ∧
      Etale φs ∧ Mono φs ∧ Surjective φs := by
    intro i j
    obtain ⟨ψ, hψi, hψj⟩ := hψ i j
    obtain ⟨φalg, hφmod, -⟩ := hInit' i j (AlgSpace.ofScheme.obj (M i j)) ψ
    obtain ⟨μ⟩ := hφmod
    let φs : M' i j ⟶ M i j := AlgSpace.ofScheme.preimage φalg
    have hφalg : AlgSpace.ofScheme.map φs = φalg := AlgSpace.ofScheme.map_preimage φalg
    have hμpt : ∀ (T : Scheme.{u})
        (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op T⟩),
        φalg.hom.app (op T) (pt (yoneda.obj (M' i j)) (((c' i j).app ⟨op T⟩).toFunctor.obj y)) =
          pt (yoneda.obj (M i j)) (((ψ.app ⟨op T⟩).toFunctor.obj y)) := by
      intro T y
      have h := hom_eq (yoneda.obj (M i j)) ((μ.app ⟨op T⟩).toNatTrans.app y)
      have hleft := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj φalg.hom
        (((c' i j).app ⟨op T⟩).toFunctor.obj y)
      exact hleft.symm.trans h
    have hproji : φs ≫ mi i j = mi' i j := by
      apply AlgSpace.ofScheme.map_injective
      have heq : φalg ≫ AlgSpace.ofScheme.map (mi i j) = AlgSpace.ofScheme.map (mi' i j) := by
        obtain ⟨_, _, huniq⟩ := hInit' i j (AlgSpace.ofScheme.obj (U i))
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))
        refine (huniq _ ?_).trans (huniq _ (hTriI' i j)).symm
        apply modification_pointwise_iff.mpr
        intro T y
        have hψpt : pt (yoneda.obj (M i j)) (((ψ.app ⟨op T⟩).toFunctor.obj y)) ≫ mi i j =
            pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y.fst) :=
          modification_pointwise_iff.mp hψi T y
        change (φalg ≫ AlgSpace.ofScheme.map (mi i j)).hom.app (op T)
            (pt (yoneda.obj (M' i j)) (((c' i j).app ⟨op T⟩).toFunctor.obj y)) =
          pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y.fst)
        show (AlgSpace.ofScheme.map (mi i j)).hom.app (op T)
            (φalg.hom.app (op T) (pt (yoneda.obj (M' i j)) (((c' i j).app ⟨op T⟩).toFunctor.obj y))) =
          pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y.fst)
        rw [hμpt T y, AlgSpace.ofScheme_map_hom]
        exact hψpt
      simp only [Functor.map_comp, hφalg]
      exact heq
    have hprojj : φs ≫ mj i j = mj' i j := by
      apply AlgSpace.ofScheme.map_injective
      have heq : φalg ≫ AlgSpace.ofScheme.map (mj i j) = AlgSpace.ofScheme.map (mj' i j) := by
        obtain ⟨_, _, huniq⟩ := hInit' i j (AlgSpace.ofScheme.obj (U j))
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j))
        refine (huniq _ ?_).trans (huniq _ (hTriJ' i j)).symm
        apply modification_pointwise_iff.mpr
        intro T y
        have hψpt : pt (yoneda.obj (M i j)) (((ψ.app ⟨op T⟩).toFunctor.obj y)) ≫ mj i j =
            pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj y.snd) :=
          modification_pointwise_iff.mp hψj T y
        change (φalg ≫ AlgSpace.ofScheme.map (mj i j)).hom.app (op T)
            (pt (yoneda.obj (M' i j)) (((c' i j).app ⟨op T⟩).toFunctor.obj y)) =
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj y.snd)
        show (AlgSpace.ofScheme.map (mj i j)).hom.app (op T)
            (φalg.hom.app (op T) (pt (yoneda.obj (M' i j)) (((c' i j).app ⟨op T⟩).toFunctor.obj y))) =
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj y.snd)
        rw [hμpt T y, AlgSpace.ofScheme_map_hom]
        exact hψpt
      simp only [Functor.map_comp, hφalg]
      exact heq
    refine ⟨φs, hproji, hprojj, ?_, ?_, ?_⟩
    · haveI : Etale (mi i j) := (het i j).1
      haveI : Etale (φs ≫ mi i j) := hproji.symm ▸ (hEt' i j).1
      exact AlgebraicGeometry.Etale.of_comp φs (mi i j)
    · constructor
      intro T x y hxy
      refine (hMono' i j).right_cancellation x y ?_ ?_
      · rw [← hproji, ← Category.assoc, ← Category.assoc, hxy]
      · rw [← hprojj, ← Category.assoc, ← Category.assoc, hxy]
    · obtain ⟨Z, p, -, hpsurj, zi, hzi⟩ :=
        glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_diagonalLift X hX W hW V hV
          v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar i (M i j) (mi i j)
      obtain ⟨zj, e, hzj⟩ := (hchar i j Z zi (p ≫ mj i j)).mpr ⟨p, hzi.symm, rfl⟩
      obtain ⟨s, hs1, hs2⟩ := (hchar' i j Z zi (p ≫ mj i j)).mp ⟨zj, e, hzj⟩
      have hsφ : s ≫ φs = p := by
        refine (het i j).2.2.right_cancellation (s ≫ φs) p ?_ ?_
        · rw [Category.assoc, hproji, hs1, hzi]
        · rw [Category.assoc, hprojj, hs2]
      haveI : Surjective (s ≫ φs) := hsφ.symm ▸ hpsurj
      exact AlgebraicGeometry.Surjective.of_comp s φs
  -- The flip on the initial chart, from initiality applied to the factor swap.
  have hσ' : ∀ i j, ∃ σ : M' i j ⟶ M' j i, σ ≫ mi' j i = mj' i j ∧ σ ≫ mj' j i = mi' i j := by
    intro i j
    let ψ0 : Pseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j))
        (ofAlgSpace (AlgSpace.ofScheme.obj (M' j i))).toSchPseudofunctor :=
      (TauCeti.Stack.twoFiberProduct.swap (f i) (f j)).vcomp (c' j i)
    obtain ⟨σalg, hσmod, -⟩ := hInit' i j (AlgSpace.ofScheme.obj (M' j i)) ψ0
    obtain ⟨μσ⟩ := hσmod
    let σ' : M' i j ⟶ M' j i := AlgSpace.ofScheme.preimage σalg
    have hσalg : AlgSpace.ofScheme.map σ' = σalg := AlgSpace.ofScheme.map_preimage σalg
    have hμpt : ∀ (T : Scheme.{u})
        (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f i) (f j)).obj ⟨op T⟩),
        σalg.hom.app (op T) (pt (yoneda.obj (M' i j)) (((c' i j).app ⟨op T⟩).toFunctor.obj y)) =
          pt (yoneda.obj (M' j i)) (((ψ0.app ⟨op T⟩).toFunctor.obj y)) := by
      intro T y
      have h := hom_eq (yoneda.obj (M' j i)) ((μσ.app ⟨op T⟩).toNatTrans.app y)
      have hleft := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj σalg.hom
        (((c' i j).app ⟨op T⟩).toFunctor.obj y)
      exact hleft.symm.trans h
    refine ⟨σ', ?_, ?_⟩
    · apply AlgSpace.ofScheme.map_injective
      have heq : σalg ≫ AlgSpace.ofScheme.map (mi' j i) = AlgSpace.ofScheme.map (mj' i j) := by
        obtain ⟨_, _, huniq⟩ := hInit' i j (AlgSpace.ofScheme.obj (U j))
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j))
        refine (huniq _ ?_).trans (huniq _ (hTriJ' i j)).symm
        apply modification_pointwise_iff.mpr
        intro T y
        have htri : pt (yoneda.obj (M' j i)) (((ψ0.app ⟨op T⟩).toFunctor.obj y)) ≫ mi' j i =
            pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj y.snd) :=
          modification_pointwise_iff.mp (hTriI' j i) T
            (((TauCeti.Stack.twoFiberProduct.swap (f i) (f j)).app ⟨op T⟩).toFunctor.obj y)
        change (σalg ≫ AlgSpace.ofScheme.map (mi' j i)).hom.app (op T)
            (pt (yoneda.obj (M' i j)) (((c' i j).app ⟨op T⟩).toFunctor.obj y)) =
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj y.snd)
        show (AlgSpace.ofScheme.map (mi' j i)).hom.app (op T)
            (σalg.hom.app (op T) (pt (yoneda.obj (M' i j)) (((c' i j).app ⟨op T⟩).toFunctor.obj y))) =
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj y.snd)
        rw [hμpt T y, AlgSpace.ofScheme_map_hom]
        exact htri
      simp only [Functor.map_comp, hσalg]
      exact heq
    · apply AlgSpace.ofScheme.map_injective
      have heq : σalg ≫ AlgSpace.ofScheme.map (mj' j i) = AlgSpace.ofScheme.map (mi' i j) := by
        obtain ⟨_, _, huniq⟩ := hInit' i j (AlgSpace.ofScheme.obj (U i))
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))
        refine (huniq _ ?_).trans (huniq _ (hTriI' i j)).symm
        apply modification_pointwise_iff.mpr
        intro T y
        have htri : pt (yoneda.obj (M' j i)) (((ψ0.app ⟨op T⟩).toFunctor.obj y)) ≫ mj' j i =
            pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y.fst) :=
          modification_pointwise_iff.mp (hTriJ' j i) T
            (((TauCeti.Stack.twoFiberProduct.swap (f i) (f j)).app ⟨op T⟩).toFunctor.obj y)
        change (σalg ≫ AlgSpace.ofScheme.map (mj' j i)).hom.app (op T)
            (pt (yoneda.obj (M' i j)) (((c' i j).app ⟨op T⟩).toFunctor.obj y)) =
          pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y.fst)
        show (AlgSpace.ofScheme.map (mj' j i)).hom.app (op T)
            (σalg.hom.app (op T) (pt (yoneda.obj (M' i j)) (((c' i j).app ⟨op T⟩).toFunctor.obj y))) =
          pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y.fst)
        rw [hμpt T y, AlgSpace.ofScheme_map_hom]
        exact htri
      simp only [Functor.map_comp, hσalg]
      exact heq
  choose φs hφmi hφmj hφet hφmono hφsurj using hφ
  choose σ' hσ'mi hσ'mj using hσ'
  have hiso : ∀ i j, IsIso (φs i j) := by
    intro i j
    haveI : Etale (φs i j) := hφet i j
    haveI : Mono (φs i j) := hφmono i j
    haveI : Surjective (φs i j) := hφsurj i j
    refine (AlgebraicGeometry.isIso_iff_isOpenImmersion_and_surjective (φs i j)).mpr ⟨?_, hφsurj i j⟩
    exact AlgebraicGeometry.IsOpenImmersion.of_etale_of_universallyInjective (φs i j)
  intro i j
  haveI := hiso i j
  refine ⟨inv (φs i j) ≫ σ' i j ≫ φs j i, ?_, ?_⟩
  · calc (inv (φs i j) ≫ σ' i j ≫ φs j i) ≫ mi j i
        = inv (φs i j) ≫ σ' i j ≫ (φs j i ≫ mi j i) := by simp only [Category.assoc]
      _ = inv (φs i j) ≫ σ' i j ≫ mi' j i := by rw [hφmi j i]
      _ = inv (φs i j) ≫ mj' i j := by rw [hσ'mi i j]
      _ = inv (φs i j) ≫ (φs i j ≫ mj i j) := by rw [hφmj i j]
      _ = mj i j := by simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  · calc (inv (φs i j) ≫ σ' i j ≫ φs j i) ≫ mj j i
        = inv (φs i j) ≫ σ' i j ≫ (φs j i ≫ mj j i) := by simp only [Category.assoc]
      _ = inv (φs i j) ≫ σ' i j ≫ mj' j i := by rw [hφmj j i]
      _ = inv (φs i j) ≫ mi' i j := by rw [hσ'mj i j]
      _ = inv (φs i j) ≫ (φs i j ≫ mi i j) := by rw [hφmi i j]
      _ = mi i j := by simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

end HodgeAtoms.Stack
