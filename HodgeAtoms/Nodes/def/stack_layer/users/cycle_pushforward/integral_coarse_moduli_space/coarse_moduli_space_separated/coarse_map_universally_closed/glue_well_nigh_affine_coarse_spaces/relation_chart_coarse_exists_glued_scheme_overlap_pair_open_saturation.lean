module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_open_projections_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_geometric_injective
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.AlgebraicClosure

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Saturation of the pairwise overlap ranges in the atlas charts: two points of
`A i` with the same coarse point in `U i` lie in the range of `πi i j` simultaneously,
and symmetrically for `πj i j` in `A j`. The proof lifts both points to geometric
points over a common algebraically closed field, identifies their images in `O i` by
geometric injectivity of the coarse map, transfers the resulting isomorphism of
objects of the double chart through the 2-Cartesian squares and the saturation
hypothesis `hsat`, and closes with the universal property of `P i j`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_open_saturation"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpenSaturation
    (X W' W'' : StackInGroupoids.{u})
    (f' : StackInGroupoids.Hom W' X) (f'' : StackInGroupoids.Hom W'' X)
    (S : Scheme.{u})
    (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack f' f''))
    (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k)) (ι : ∀ k, A k ⟶ S)
    (hιopen : ∀ k, IsOpenImmersion (ι k))
    (hsat : ∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ A k, w ≫ ι k = u₁) ↔ ∃ w : T ⟶ A k, w ≫ ι k = u₂))
    (O : K → StackInGroupoids.{u})
    (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack f' f''))
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (hcart : ∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) (a k)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ι k))) (o k) s)
    (hfin : ∀ k (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (O k)),
      ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : K → Scheme.{u})
    (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
    (hwinit : ∀ k (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (U k) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (qq : ∀ k, A k ⟶ U k)
    (hqq : ∀ k, pt (yoneda.obj (U k))
        (((w k).app ⟨op (A k)⟩).toFunctor.obj
          (((a k).app ⟨op (A k)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (A k)))))) = qq k)
    (hW : ∀ k, IsAlgebraicStack (O k))
    (hU : ∀ k, IsAffine (U k))
    (P : K → K → Scheme.{u}) (πi : ∀ i j, P i j ⟶ A i) (πj : ∀ i j, P i j ⟶ A j)
    (hfac : ∀ i j, πi i j ≫ ι i = πj i j ≫ ι j)
    (huniv : ∀ i j (T : Scheme.{u}) (ti : T ⟶ A i) (tj : T ⟶ A j),
      ti ≫ ι i = tj ≫ ι j →
      ∃! u : T ⟶ P i j, u ≫ πi i j = ti ∧ u ≫ πj i j = tj) :
    ∀ i j,
      (∀ x y : (A i).carrier, (qq i).base y = (qq i).base x →
        (y ∈ Set.range (πi i j).base ↔ x ∈ Set.range (πi i j).base)) ∧
      (∀ x y : (A j).carrier, (qq j).base y = (qq j).base x →
        (y ∈ Set.range (πj i j).base ↔ x ∈ Set.range (πj i j).base)) := by
  classical
  have hπ := glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpenProjectionsOpen
    S K A ι hιopen P πi πj hfac huniv
  -- The point of a composite atlas-then-coarse map pulls back along scheme maps.
  have hptaux : ∀ k (T : Scheme.{u}) (t : T ⟶ A k),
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
  have hptq : ∀ k (T : Scheme.{u}) (t : T ⟶ A k),
      pt (yoneda.obj (U k))
          ((((w k).app ⟨op T⟩).toFunctor.obj
            (((a k).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t))))) =
        t ≫ qq k := by
    intro k T t
    have h := hptaux k T t
    rw [show pt (yoneda.obj (U k))
        ((((a k).vcomp (w k)).app ⟨op (A k)⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (A k))))) = qq k from hqq k] at h
    exact h
  -- One direction of saturation for the first projection.
  have claim : ∀ (i j : K) (x y : (A i).carrier), (qq i).base y = (qq i).base x →
      x ∈ Set.range (πi i j).base → y ∈ Set.range (πi i j).base := by
    intro i j x y hxy hx
    obtain ⟨t0, ht1, ht2⟩ := Scheme.Pullback.exists_preimage_pullback y x hxy
    set γ0 : Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))) ⟶ pullback (qq i) (qq i) :=
      Spec.map (CommRingCat.ofHom
        (algebraMap ↥((pullback (qq i) (qq i)).residueField t0) (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0)))) ≫
      (pullback (qq i) (qq i)).fromSpecResidueField t0 with hγ0def
    have hγ0base : ∀ p : (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0)))).carrier, γ0.base p = t0 := by
      intro p
      rw [Subsingleton.elim p ⟨⊥, inferInstance⟩]
      show (Spec.map (CommRingCat.ofHom
          (algebraMap ↥((pullback (qq i) (qq i)).residueField t0) (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0)))) ≫
        (pullback (qq i) (qq i)).fromSpecResidueField t0).base ⟨⊥, inferInstance⟩ = t0
      have hmap : (Spec.map (CommRingCat.ofHom
            (algebraMap ↥((pullback (qq i) (qq i)).residueField t0)
              (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))).base
            ⟨⊥, inferInstance⟩ = ⟨⊥, inferInstance⟩ := Subsingleton.elim _ _
      calc (Spec.map (CommRingCat.ofHom
              (algebraMap ↥((pullback (qq i) (qq i)).residueField t0)
                (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0)))) ≫
            (pullback (qq i) (qq i)).fromSpecResidueField t0).base ⟨⊥, inferInstance⟩
          = ((pullback (qq i) (qq i)).fromSpecResidueField t0).base
              ((Spec.map (CommRingCat.ofHom
                (algebraMap ↥((pullback (qq i) (qq i)).residueField t0)
                  (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))).base
                ⟨⊥, inferInstance⟩) := rfl
        _ = ((pullback (qq i) (qq i)).fromSpecResidueField t0).base
              ⟨⊥, inferInstance⟩ := by rw [hmap]
        _ = t0 := Scheme.fromSpecResidueField_apply t0 _
    set α : Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))) ⟶ A i := γ0 ≫ pullback.snd (qq i) (qq i) with hαdef
    set β : Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))) ⟶ A i := γ0 ≫ pullback.fst (qq i) (qq i) with hβdef
    have hαbase : ∀ p : (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0)))).carrier, α.base p = x := by
      intro p
      simp only [hαdef, Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply,
        hγ0base p, ht2]
    have hβbase : ∀ p : (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0)))).carrier, β.base p = y := by
      intro p
      simp only [hβdef, Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply,
        hγ0base p, ht1]
    have hαβqq : α ≫ qq i = β ≫ qq i := by
      simp only [hαdef, hβdef, Category.assoc]
      exact congrArg (γ0 ≫ ·) (pullback.condition (f := qq i) (g := qq i)).symm
    haveI := (hπ i j).1
    have hrangeα : Set.range α.base ⊆ Set.range (πi i j).base := by
      rintro _ ⟨p, rfl⟩
      rw [hαbase p]
      exact hx
    set pbar := IsOpenImmersion.lift (πi i j) α hrangeα with hpbdef
    have hpbfac : pbar ≫ πi i j = α := IsOpenImmersion.lift_fac ..
    have hvrep : IsRepresentableWith
        (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (a i) :=
      ⟨(schemeStack (A i)).isGroupoid, (O i).isGroupoid, fun T t => by
        obtain ⟨R, Z, e, p, h⟩ := hfin i T t
        exact ⟨R, Z, e, p, h⟩⟩
    obtain ⟨eiso⟩ := wellNighAffine_coarse_geometric_injective (O i) (hW i) (A i) (hA i)
      (a i) hvrep (U i) (hU i) (w i) (hwinit i) (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))
      (((a i).app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.obj (ULift.up (Discrete.mk α)))
      (((a i).app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.obj (ULift.up (Discrete.mk β)))
      (by rw [hptq i _ α, hptq i _ β]; exact hαβqq)
    obtain ⟨ci⟩ := (hcart i).twoCell
    let ei : ((o i).app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.obj
          (((a i).app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.obj (ULift.up (Discrete.mk α))) ≅
        ((s).app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (α ≫ ι i))) := {
      hom := (ci.hom.as.app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toNatTrans.app
        (ULift.up (Discrete.mk α))
      inv := (ci.inv.as.app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toNatTrans.app
        (ULift.up (Discrete.mk α))
      hom_inv_id := congrArg
        (fun m => (m.as.app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toNatTrans.app
          (ULift.up (Discrete.mk α))) ci.hom_inv_id
      inv_hom_id := congrArg
        (fun m => (m.as.app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toNatTrans.app
          (ULift.up (Discrete.mk α))) ci.inv_hom_id }
    let ej : ((o i).app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.obj
          (((a i).app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.obj (ULift.up (Discrete.mk β))) ≅
        ((s).app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (β ≫ ι i))) := {
      hom := (ci.hom.as.app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toNatTrans.app
        (ULift.up (Discrete.mk β))
      inv := (ci.inv.as.app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toNatTrans.app
        (ULift.up (Discrete.mk β))
      hom_inv_id := congrArg
        (fun m => (m.as.app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toNatTrans.app
          (ULift.up (Discrete.mk β))) ci.hom_inv_id
      inv_hom_id := congrArg
        (fun m => (m.as.app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toNatTrans.app
          (ULift.up (Discrete.mk β))) ci.inv_hom_id }
    have hsiso : ((s).app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (α ≫ ι i))) ≅
        ((s).app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (β ≫ ι i))) :=
      ei.symm ≪≫ ((o i).app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.mapIso eiso ≪≫ ej
    have hobj : ∀ u : Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))) ⟶ S,
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp s).app
            ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))))) =
        ((s).app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) := by
      intro u
      have hin : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).app
            ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))))) =
        ULift.up (Discrete.mk u) := by
        apply ULift.ext
        apply CategoryTheory.Discrete.ext
        show (yoneda.map u).app _ _ = u
        exact Category.id_comp u
      exact congrArg ((s.app ⟨op (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))))⟩).toFunctor.obj) hin
    have hsiso' := (eqToIso (hobj (α ≫ ι i))) ≪≫ hsiso ≪≫ (eqToIso (hobj (β ≫ ι i))).symm
    obtain ⟨w', hw'⟩ := (hsat j (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0)))) (α ≫ ι i) (β ≫ ι i) ⟨hsiso'⟩).mp
      ⟨pbar ≫ πj i j, by
        calc (pbar ≫ πj i j) ≫ ι j = pbar ≫ (πj i j ≫ ι j) := Category.assoc _ _ _
          _ = pbar ≫ (πi i j ≫ ι i) := by rw [hfac i j]
          _ = (pbar ≫ πi i j) ≫ ι i := (Category.assoc _ _ _).symm
          _ = α ≫ ι i := by rw [hpbfac]⟩
    obtain ⟨u, hu, -⟩ := huniv i j (Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0)))) β w' hw'.symm
    refine ⟨u.base ⟨⊥, inferInstance⟩, ?_⟩
    have hpt_u : (πi i j).base (u.base ⟨⊥, inferInstance⟩) = y := by
      have h := congrArg (fun f : Spec (.of (AlgebraicClosure ↥((pullback (qq i) (qq i)).residueField t0))) ⟶ A i => f.base ⟨⊥, inferInstance⟩) hu.1
      simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] at h
      exact h.trans (hβbase _)
    exact hpt_u
  intro i j
  refine ⟨fun x y hxy => ⟨fun hy => claim i j y x hxy.symm hy,
    fun hx => claim i j x y hxy hx⟩, ?_⟩
  have hswaprange : Set.range (πj i j).base = Set.range (πi j i).base := by
    obtain ⟨u, hu, -⟩ := huniv j i (P i j) (πj i j) (πi i j) (hfac i j).symm
    obtain ⟨u', hu', -⟩ := huniv i j (P j i) (πj j i) (πi j i) (hfac j i).symm
    have huu' : u ≫ u' = 𝟙 (P i j) := by
      obtain ⟨u0, -, huniq⟩ := huniv i j (P i j) (πi i j) (πj i j) (hfac i j)
      apply (huniq _ ⟨by rw [Category.assoc, hu'.1, hu.2],
        by rw [Category.assoc, hu'.2, hu.1]⟩).trans
      exact (huniq _ ⟨Category.id_comp _, Category.id_comp _⟩).symm
    have hu'u : u' ≫ u = 𝟙 (P j i) := by
      obtain ⟨u0, -, huniq⟩ := huniv j i (P j i) (πi j i) (πj j i) (hfac j i)
      apply (huniq _ ⟨by rw [Category.assoc, hu.1, hu'.2],
        by rw [Category.assoc, hu.2, hu'.1]⟩).trans
      exact (huniq _ ⟨Category.id_comp _, Category.id_comp _⟩).symm
    haveI : IsIso u := ⟨⟨u', huu', hu'u⟩⟩
    have hsurj : Function.Surjective u.base := by
      intro z
      refine ⟨u'.base z, ?_⟩
      have h := congrArg (fun f : P j i ⟶ P j i => f.base z) hu'u
      simpa using h
    rw [← hu.1]
    simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    rw [hsurj.range_eq, Set.image_univ]
  intro x y hxy
  rw [hswaprange]
  exact ⟨fun hy => claim j i y x hxy.symm hy, fun hx => claim j i x y hxy hx⟩
