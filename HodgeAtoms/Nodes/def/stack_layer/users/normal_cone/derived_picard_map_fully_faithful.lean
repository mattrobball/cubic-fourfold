module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.truncated_picard_pushforward_kernel_cokernel_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_term_slice_exact_helper
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp_four_conj
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

public section

universe wA w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

private theorem app_full_faithful_of_heq {B : Type*} [Category* B]
    {P1 Q1 P2 Q2 : Σ P : PicardStackDiagram B, P.Transition} (e1 : P1 = P2) (e2 : Q1 = Q2)
    (a : P1.1.Hom Q1.1 P1.2 Q1.2) (b : P2.1.Hom Q2.1 P2.2 Q2.2) (hab : HEq a b)
    (X : LocallyDiscrete B)
    (hb : (b.toStrongTrans.app X).toFunctor.Full ∧ (b.toStrongTrans.app X).toFunctor.Faithful) :
    (a.toStrongTrans.app X).toFunctor.Full ∧ (a.toStrongTrans.app X).toFunctor.Faithful := by
  subst e1 e2
  obtain rfl := eq_of_heq hab
  exact hb

/-- A chosen quotient pushforward is fully faithful on every fibre when its square induces an
isomorphism on kernels and a monomorphism on cokernels. -/
private theorem additivePushforward_app_full_faithful
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [Abelian (Sheaf J AddCommGrpCat.{w})]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e)
    (hker : IsIso (Limits.kernel.map d.hom e.hom sq.left sq.right sq.w.symm))
    (hcoker : Mono (Limits.cokernel.map d.hom e.hom sq.left sq.right sq.w))
    (g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e))
    (hg : IsAdditiveQuotientPushforward J sq g) (X : LocallyDiscrete Cᵒᵖ) :
    (g.toStrongTrans.app X).toFunctor.Full ∧ (g.toStrongTrans.app X).toFunctor.Faithful := by
  have hg1 := congrArg (fun t => t.app X) hg.1
  rw [hg1]
  have hX : X = ⟨Opposite.op X.as.unop⟩ := rfl
  rw [hX, ((@Classical.choose _ _ (QuotientObject.exists_joint_monoidal_assignment (J := J)))
    d.hom e.hom).trans_app sq.left sq.right sq.w.symm X.as.unop]
  refine ⟨⟨fun {x y} m => ?_⟩, ⟨fun {x y} a b hab => ?_⟩⟩
  · obtain ⟨a, ha, -⟩ := TwoTermSliceExact.twoTermSlicePushforward_full_of_mono J
      sq.left sq.right sq.w.symm hker hcoker X.as.unop m
    exact ⟨a, ha⟩
  · exact TwoTermSliceExact.twoTermSlicePushforward_faithful_aux J
      sq.left sq.right sq.w.symm hker X.as.unop a b hab

/-- A chain map which is an isomorphism on `H⁰` and a monomorphism on `H¹` induces on good
truncation arrows an isomorphism of kernels and a monomorphism of cokernels. -/
private theorem transportedTrunc_kernel_iso_cokernel_mono
    {A : Type*} [Category* A] [hA : Abelian A]
    (T : @CochainComplex A _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _ ⥤ Arrow A)
    (hT : T = transportedGoodTruncationArrow (A := A)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive))
    {K L : CochainComplex A ℤ} (g : K ⟶ L)
    (h0 : IsIso (HomologicalComplex.homologyMap g 0))
    (h1 : Mono (HomologicalComplex.homologyMap g 1)) :
    IsIso (Limits.kernel.map (T.obj K).hom (T.obj L).hom (T.map g).left (T.map g).right
        (T.map g).w.symm) ∧
      Mono (Limits.cokernel.map (T.obj K).hom (T.obj L).hom (T.map g).left (T.map g).right
        (T.map g).w) := by
  have hT' : T = goodTruncationArrow A := hT.trans (by rfl)
  subst hT'
  obtain ⟨e0K, e0L, e1K, e1L, hk, hc⟩ := goodTruncationArrow_kernel_cokernel_map_conj g
  refine ⟨?_, ?_⟩
  · rw [hk]
    infer_instance
  · rw [hc]
    exact mono_comp' inferInstance (mono_comp' h1 inferInstance)

/-- For a derived Picard assignment, the map of quotient Picard diagrams attached to a derived
morphism which is an isomorphism on `H⁰` and a monomorphism on `H¹` is fully faithful on every
fibre. -/
@[blueprint "derived_picard_map_fully_faithful"]
theorem derivedPicardMap_app_full_faithful
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{w}]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasDerivedCategory.{wA} (Sheaf J AddCommGrpCat.{w})]
    (H : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ → PicardStackDiagram Cᵒᵖ)
    (h : ∀ K, (H K).Transition)
    (G : PicardStackDiagram.LocalizedMaps H h
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj)
    (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
    (hG : IsDerivedPicardAssignment J
      (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive))
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) H h (@G) (@chain))
    {K L : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ}
    (u : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L)
    (h0 : IsIso ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 0).map u))
    (h1 : Mono ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map u))
    (X : LocallyDiscrete Cᵒᵖ) :
    ((G u).toStrongTrans.app X).toFunctor.Full ∧
      ((G u).toStrongTrans.app X).toFunctor.Faithful := by
  obtain ⟨hobj, hchain, hloc⟩ := hG
  obtain ⟨-, -, -, -, heqv, hroof⟩ := hloc
  obtain ⟨P, s, hs, g, hu⟩ := DerivedCategory.right_fac u
  have hfac : DerivedCategory.Q.map s ≫ u = DerivedCategory.Q.map g := by
    rw [hu]
    exact IsIso.hom_inv_id_assoc _ _
  have hmap : ∀ n : ℤ, HomologicalComplex.homologyMap g n =
      (DerivedCategory.homologyFunctorFactors (Sheaf J AddCommGrpCat.{w}) n).inv.app P ≫
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) n).map
            (DerivedCategory.Q.map s) ≫
          (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) n).map u) ≫
        (DerivedCategory.homologyFunctorFactors (Sheaf J AddCommGrpCat.{w}) n).hom.app L := by
    intro n
    rw [← Functor.map_comp, hfac]
    exact (NatIso.naturality_1
      (DerivedCategory.homologyFunctorFactors (Sheaf J AddCommGrpCat.{w}) n) g).symm
  have hg0 : IsIso (HomologicalComplex.homologyMap g 0) := by
    rw [hmap]
    infer_instance
  have hg1 : Mono (HomologicalComplex.homologyMap g 1) := by
    rw [hmap]
    exact mono_comp' inferInstance (mono_comp' (mono_comp' inferInstance h1) inferInstance)
  have hsq := transportedTrunc_kernel_iso_cokernel_mono
    (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)) rfl g hg0 hg1
  obtain ⟨g', hg', hheq⟩ := hchain g
  have hpush := additivePushforward_app_full_faithful J _ hsq.1 hsq.2 g' hg' X
  have hchainff : ((chain g).toStrongTrans.app X).toFunctor.Full ∧
      ((chain g).toStrongTrans.app X).toFunctor.Faithful :=
    app_full_faithful_of_heq (hobj P) (hobj L) (chain g) g' hheq X hpush
  obtain ⟨i, hi1, hi2⟩ := heqv s hs
  have hmod := hroof s g u hs hfac i hi2 hi1
  have hiX := (show PicardStackDiagram.IsEquivalence i from
    ⟨chain s, hi2, hi1⟩).app_isEquivalence X
  obtain ⟨m, hm, -⟩ := hmod
  have := hm X
  have iso := Cat.Hom.toNatIso (asIso (m.app X))
  rw [PicardStackMorphism.comp_toStrongTrans_app] at iso
  obtain ⟨_, _⟩ := hchainff
  have hcomp : (i.toStrongTrans.app X ≫ (chain g).toStrongTrans.app X).toFunctor.Full ∧
      (i.toStrongTrans.app X ≫ (chain g).toStrongTrans.app X).toFunctor.Faithful := by
    rw [Cat.Hom.comp_toFunctor]
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _⟩ := hcomp
  exact ⟨Functor.Full.of_iso iso.symm, Functor.Faithful.of_iso iso.symm⟩

end HodgeAtoms.Stack
