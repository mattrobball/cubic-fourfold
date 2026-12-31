module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_iter
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_bridge.api
public import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.chowDimension
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.space_rep_equivalence
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u

/-- Over a field `K`, the `ULift (Fin m)`-indexed projective space appearing in
`edidinGrahamStandardPair_geometry` is isomorphic over `Spec K` to Oka's `ℙ^{m-1}_K` for
`0 < m`. -/
noncomputable def standardProjOverIso (K : Type u) [Field K] (m : ℕ) (hm : 0 < m) :
    Over.mk (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin m)) K) ≫
      Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin m)) K).symm.toRingHom)) ≅
    Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec (m - 1) K) := by
  let eIdx : Fin ((m - 1) + 1) ≃ ULift.{u} (Fin m) :=
    (finCongr (Nat.sub_add_cancel hm)).trans Equiv.ulift.symm
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin ((m - 1) + 1)) K
  let ℬ := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin m)) K
  let f : 𝒜 →+*ᵍ ℬ :=
    { toRingHom := (MvPolynomial.rename eIdx).toRingHom
      map_mem := fun {_} {_} h => h.rename_isHomogeneous }
  let g : ℬ →+*ᵍ 𝒜 :=
    { toRingHom := (MvPolynomial.rename eIdx.symm).toRingHom
      map_mem := fun {_} {_} h => h.rename_isHomogeneous }
  have hfg : Function.RightInverse g f := by
    intro p
    change MvPolynomial.rename eIdx (MvPolynomial.rename eIdx.symm p) = p
    rw [MvPolynomial.rename_rename]
    have hcomp : (⇑eIdx ∘ ⇑eIdx.symm) = id := funext eIdx.apply_symm_apply
    rw [hcomp]
    exact AlgHom.congr_fun MvPolynomial.rename_id p
  have hgf : Function.LeftInverse g f := by
    intro p
    change MvPolynomial.rename eIdx.symm (MvPolynomial.rename eIdx p) = p
    rw [MvPolynomial.rename_rename]
    have hcomp : (⇑eIdx.symm ∘ ⇑eIdx) = id := funext eIdx.symm_apply_apply
    rw [hcomp]
    exact AlgHom.congr_fun MvPolynomial.rename_id p
  refine Over.isoMk (Proj.mapIso f g hfg hgf) ?_
  change (Proj.mapIso f g hfg hgf).hom ≫ AlgebraicGeometry.ProjectiveSpace.toSpec (m - 1) K =
    Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom
      (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin m)) K).symm.toRingHom)
  rw [AlgebraicGeometry.ProjectiveSpace.toSpec, Proj.mapIso_hom, ← Category.assoc,
    Proj.map_toSpecZero, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply congrArg (fun φ => Spec.map (CommRingCat.ofHom φ))
  apply RingHom.ext
  intro r
  apply Subtype.ext
  change MvPolynomial.rename eIdx (MvPolynomial.C r) = MvPolynomial.C r
  exact MvPolynomial.rename_C eIdx r

/-- An isomorphism of schemes over `S` induces a fibrewise equivalence of their scheme stacks
over `S`. -/
theorem schemeStackOver_iso_hom {S : Scheme.{u}} {A B : Over S} (e : A ≅ B) :
    ∃ φ : StackOver.Hom (schemeStackOver A) (schemeStackOver B), φ.left.IsFiberwiseEquiv := by
  rw [schemeStackOver_def, schemeStackOver_def]
  let f : StackInGroupoids.Hom (schemeStack A.left) (schemeStack B.left) :=
    schemeStackMap e.hom.left
  have hw : f.vcomp (schemeStackMap B.hom) = schemeStackMap A.hom := by
    change (schemeStackMap e.hom.left).vcomp (schemeStackMap B.hom) = schemeStackMap A.hom
    rw [← schemeStackMap_comp_eq, Over.w e.hom]
  have : IsIso e.hom.left :=
    ⟨⟨e.inv.left,
      by rw [← Over.comp_left, e.hom_inv_id]; rfl,
      by rw [← Over.comp_left, e.inv_hom_id]; rfl⟩⟩
  refine ⟨Over.homMk f hw, ?_⟩
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  exact schemeStackMap_isEquivalence e.hom.left ⟨op T⟩

/-- The 2-fibre product of the `r`-fold explicit scheme product of `ℙ^n_K` with a stack `X`
over `Spec K` admits a fibrewise equivalence to `projProductIter K (List.replicate r n) X`
compatible up to 2-isomorphism with the projection to `X`. -/
theorem exists_constOverProd_projProductIter_equiv (K : Type u) [Field K] (n : ℕ)
    (X : StackOver (Spec (CommRingCat.of K))) :
    ∀ r : ℕ,
      let Psch : Over (Spec (CommRingCat.of K)) :=
        Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec n K)
      ∃ e : StackOver.Hom
        (StackOver.twoFibreProduct (toBaseHomL (schemeStackOver (constOverProd Psch r)))
          (toBaseHomL X))
        (projProductIter K (List.replicate r n) X),
        e.left.IsFiberwiseEquiv ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (e.left.vcomp (projProductIter_proj K (List.replicate r n) X).left)
          (StackOver.twoFibreProductSnd (toBaseHomL (schemeStackOver (constOverProd Psch r)))
            (toBaseHomL X)).left) := by
  intro r
  let S := Spec (CommRingCat.of K)
  let Psch : Over S := Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec n K)
  induction r with
  | zero =>
      change ∃ e : StackOver.Hom
        (StackOver.twoFibreProduct (toBaseHomL (schemeStackOver (constOverProd Psch 0)))
          (toBaseHomL X))
        (projProductIter K [] X),
        e.left.IsFiberwiseEquiv ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (e.left.vcomp (projProductIter_proj K [] X).left)
          (StackOver.twoFibreProductSnd (toBaseHomL (schemeStackOver (constOverProd Psch 0)))
            (toBaseHomL X)).left)
      have hB0 : schemeStackOver (constOverProd Psch 0) = baseStackL S := by
        rw [constOverProd_zero, schemeStackOver_def]
        rfl
      have aux0 : ∀ (B0 : StackOver S), B0 = baseStackL S →
          ∃ e : StackOver.Hom
            (StackOver.twoFibreProduct (toBaseHomL B0) (toBaseHomL X))
            (projProductIter K [] X),
            e.left.IsFiberwiseEquiv ∧
            Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
              (e.left.vcomp (projProductIter_proj K [] X).left)
              (StackOver.twoFibreProductSnd (toBaseHomL B0) (toBaseHomL X)).left) := by
        intro B0 hEq
        subst hEq
        let s := StackOver.twoFibreProductSnd (toBaseHomL (baseStackL S)) (toBaseHomL X)
        have hs : s.left.IsFiberwiseEquiv := by
          rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
          intro T
          have hα : ((toBaseHomL (baseStackL S)).left.app ⟨op T⟩).toFunctor.IsEquivalence := by
            rw [toBaseHomL_left]
            exact schemeStackMap_isEquivalence (𝟙 S) ⟨op T⟩
          change ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (toBaseHomL (baseStackL S)).left (toBaseHomL X).left).app ⟨op T⟩).toFunctor.IsEquivalence
          have := hα
          infer_instance
        obtain ⟨e0, he0, ⟨σ0⟩⟩ := projProductIter_proj_nil_equiv K X
        let e : StackOver.Hom
            (StackOver.twoFibreProduct (toBaseHomL (baseStackL S)) (toBaseHomL X))
            (projProductIter K [] X) :=
          StackOver.Hom.mk' (s.left.vcomp e0.left) (fun T x =>
            (StackOver.Hom.str_app e0 T ((s.left.app ⟨op T⟩).toFunctor.obj x)).trans
              (StackOver.Hom.str_app s T x))
        let us : (StackOver.twoFibreProduct (toBaseHomL (baseStackL S))
            (toBaseHomL X)).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := s.left
        let ue0 : X.X.toSchPseudofunctor ⟶ (projProductIter K [] X).X.toSchPseudofunctor := e0.left
        let up0 : (projProductIter K [] X).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
          (projProductIter_proj K [] X).left
        have hσ0 : ue0 ≫ up0 ≅ 𝟙 X.X.toSchPseudofunctor := σ0
        refine ⟨e, hs.comp he0, ⟨?_⟩⟩
        exact Bicategory.associator us ue0 up0 ≪≫
          Bicategory.whiskerLeftIso us hσ0 ≪≫
          Bicategory.rightUnitor us
      exact aux0 (schemeStackOver (constOverProd Psch 0)) hB0
  | succ r ih =>
      rw [List.replicate_succ]
      let Qsch : Over S := constOverProd Psch r
      let Qst : StackOver S := schemeStackOver Qsch
      let Pst : StackOver S := schemeStackOver Psch
      have hP : Pst = projStack K n := by
        dsimp only [Pst]
        rw [schemeStackOver_def]
        rfl
      have hsucc : constOverProd Psch (r + 1) = overProd Psch Qsch := constOverProd_succ Psch r
      obtain ⟨ihE, hihE, ⟨σih⟩⟩ := ih
      have auxStep : ∀ (C : Over S), C = overProd Psch Qsch →
          ∃ e : StackOver.Hom
            (StackOver.twoFibreProduct (toBaseHomL (schemeStackOver C)) (toBaseHomL X))
            (projProductIter K (n :: List.replicate r n) X),
            e.left.IsFiberwiseEquiv ∧
            Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
              (e.left.vcomp (projProductIter_proj K (n :: List.replicate r n) X).left)
              (StackOver.twoFibreProductSnd (toBaseHomL (schemeStackOver C))
                (toBaseHomL X)).left) := by
        intro C hC
        subst hC
        obtain ⟨p1, hp1⟩ := exists_schemeStackOverPullbackMap Psch Qsch
        obtain ⟨a1, ha1, -, ⟨σ1⟩⟩ := exists_twoFibreProduct_replace_fst (Y := X) p1 hp1
        have auxP : ∀ (P' : StackOver S), P' = projStack K n →
            ∀ (a1 : StackOver.Hom
                (StackOver.twoFibreProduct (toBaseHomL (schemeStackOver (overProd Psch Qsch)))
                  (toBaseHomL X))
                (StackOver.twoFibreProduct
                  (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL P') (toBaseHomL Qst)))
                  (toBaseHomL X))),
              a1.left.IsFiberwiseEquiv →
              Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
                (a1.left.vcomp (StackOver.twoFibreProductSnd
                  (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL P') (toBaseHomL Qst)))
                  (toBaseHomL X)).left)
                (StackOver.twoFibreProductSnd
                  (toBaseHomL (schemeStackOver (overProd Psch Qsch))) (toBaseHomL X)).left) →
            ∃ e : StackOver.Hom
              (StackOver.twoFibreProduct (toBaseHomL (schemeStackOver (overProd Psch Qsch)))
                (toBaseHomL X))
              (projProductIter K (n :: List.replicate r n) X),
              e.left.IsFiberwiseEquiv ∧
              Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
                (e.left.vcomp (projProductIter_proj K (n :: List.replicate r n) X).left)
                (StackOver.twoFibreProductSnd
                  (toBaseHomL (schemeStackOver (overProd Psch Qsch))) (toBaseHomL X)).left) := by
          intro P' hP' a1' ha1' ⟨σ1'⟩
          subst hP'
          obtain ⟨a2, ha2, ⟨σ2⟩⟩ :=
            exists_twoFibreProduct_rebracket (projStack K n) Qst X
          obtain ⟨a3, ha3, -, ⟨σ3⟩⟩ :=
            exists_twoFibreProduct_replace_snd (X := projStack K n) ihE hihE
          obtain ⟨a4, ha4, ⟨σ4⟩⟩ :=
            projProductIter_proj_cons_equiv K n (List.replicate r n) X
          let e : StackOver.Hom
              (StackOver.twoFibreProduct (toBaseHomL (schemeStackOver (overProd Psch Qsch)))
                (toBaseHomL X))
              (projProductIter K (n :: List.replicate r n) X) :=
            StackOver.Hom.mk' (((a1'.left.vcomp a2.left).vcomp a3.left).vcomp a4.left) (fun T x =>
              (StackOver.Hom.str_app a4 T _).trans
                ((StackOver.Hom.str_app a3 T _).trans
                  ((StackOver.Hom.str_app a2 T _).trans
                    (StackOver.Hom.str_app a1' T x))))
          refine ⟨e, ((ha1'.comp ha2).comp ha3).comp ha4, ⟨?_⟩⟩
          let paste5 : ∀ {A B C D E Y Z W : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
              (u1 : A ⟶ B) (u2 : B ⟶ C) (u3 : C ⟶ D) (u4 : D ⟶ E)
              (pCons : E ⟶ W) (sProdIter : D ⟶ Y) (pTail : Y ⟶ W)
              (sProdQX : C ⟶ Z) (uih : Z ⟶ Y) (sQX : Z ⟶ W)
              (sBrack : B ⟶ W) (sOrig : A ⟶ W),
              (u4 ≫ pCons ≅ sProdIter ≫ pTail) →
              (u3 ≫ sProdIter ≅ sProdQX ≫ uih) →
              (uih ≫ pTail ≅ sQX) →
              (u2 ≫ (sProdQX ≫ sQX) ≅ sBrack) →
              (u1 ≫ sBrack ≅ sOrig) →
              ((((u1 ≫ u2) ≫ u3) ≫ u4) ≫ pCons ≅ sOrig) :=
            fun u1 u2 u3 u4 pCons sProdIter pTail sProdQX uih sQX sBrack sOrig
                hσ4 hσ3 hσih hσ2 hσ1 =>
              Bicategory.associator ((u1 ≫ u2) ≫ u3) u4 pCons ≪≫
                Bicategory.whiskerLeftIso ((u1 ≫ u2) ≫ u3) hσ4 ≪≫
                Bicategory.associator (u1 ≫ u2) u3 (sProdIter ≫ pTail) ≪≫
                Bicategory.whiskerLeftIso (u1 ≫ u2)
                  ((Bicategory.associator u3 sProdIter pTail).symm ≪≫
                    Bicategory.whiskerRightIso hσ3 pTail ≪≫
                    Bicategory.associator sProdQX uih pTail ≪≫
                    Bicategory.whiskerLeftIso sProdQX hσih) ≪≫
                Bicategory.associator u1 u2 (sProdQX ≫ sQX) ≪≫
                Bicategory.whiskerLeftIso u1 hσ2 ≪≫
                hσ1
          exact paste5 a1'.left a2.left a3.left a4.left
            (projProductIter_proj K (n :: List.replicate r n) X).left
            (StackOver.twoFibreProductSnd (toBaseHomL (projStack K n))
              (toBaseHomL (projProductIter K (List.replicate r n) X))).left
            (projProductIter_proj K (List.replicate r n) X).left
            (StackOver.twoFibreProductSnd (toBaseHomL (projStack K n))
              (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL Qst) (toBaseHomL X)))).left
            ihE.left
            (StackOver.twoFibreProductSnd (toBaseHomL Qst) (toBaseHomL X)).left
            (StackOver.twoFibreProductSnd
              (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL (projStack K n))
                (toBaseHomL Qst)))
              (toBaseHomL X)).left
            (StackOver.twoFibreProductSnd
              (toBaseHomL (schemeStackOver (overProd Psch Qsch))) (toBaseHomL X)).left
            σ4 σ3 σih σ2 σ1'
        exact auxP Pst hP a1 ha1 ⟨σ1⟩
      exact auxStep (constOverProd Psch (r + 1)) hsucc

/-- For the trivial split-torus action on a separated finite-type DM stack `F` over a field `k`,
the mixed space of any Edidin–Graham stable pair `a` whose quotient scheme is isomorphic over
`Spec k` to the `r`-fold product of `ULift (Fin m)`-indexed projective spaces (`0 < m`) admits
a fibrewise equivalence to `projProductIter k (List.replicate r (m - 1)) F` compatible up to
2-isomorphism with the projection to `F`. -/
theorem exists_trivialActionMixed_projProductIter_equiv_of_quotientIso
    {k : Type u} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation
      (𝟙 (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F F
      (trivialCoherentAction
        (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
      (𝟙 _) desc)
    {v dF : ℤ} (a : EdidinGrahamStablePair (K := k) r v dF)
    (m : ℕ) (hm : 0 < m)
    (hQuot : Nonempty (a.pair.quotient ≅
      ∏ᶜ fun _ : ULift.{u} (Fin r) =>
        Over.mk (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin m)) k) ≫
          Spec.map (CommRingCat.ofHom
            (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin m)) k).symm.toRingHom)))) :
    let Tgrp := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let q := stackActionQuotientForget Tgrp F (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)
    let Fst := StackOver.ofSlice F.val F.property.1 F.property.2
    ∃ e : StackOver.Hom (a.mixed q)
        (projProductIter k (List.replicate r (m - 1)) Fst),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (projProductIter_proj k (List.replicate r (m - 1)) Fst).left)
        (trivialActionMixedProjection r F hdesc a).left) := by
  intro Tgrp q Fst
  let S := Spec (CommRingCat.of k)
  let Bst : StackOver S :=
    StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))
  have hBst_eq : Bst = schemeStackOver a.pair.quotient := by
    rw [schemeStackOver_def]
    rfl
  -- Step 1: 2-Cartesian identification `a.mixed q ⟶ Fst × Bst` compatible with projection to `Fst`.
  have hcart := (trivialActionMixedStageProjection r F hF hdesc a).1
  rw [← toBaseHomL_left Fst, ← toBaseHomL_left Bst] at hcart
  have hcell : IsTwoCartesian
      (StackOver.twoFibreProductFst (toBaseHomL Fst) (toBaseHomL Bst)).left
      (StackOver.twoFibreProductSnd (toBaseHomL Fst) (toBaseHomL Bst)).left
      (toBaseHomL Fst).left (toBaseHomL Bst).left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian (toBaseHomL Fst).left (toBaseHomL Bst).left
  obtain ⟨e1Raw, he1Raw, -, ⟨j1, hj1⟩⟩ := exists_apex_equivalence_both_edges hcart hcell
  let ue1 : (a.mixed q).X.toSchPseudofunctor ⟶
      (StackOver.twoFibreProduct (toBaseHomL Fst) (toBaseHomL Bst)).X.toSchPseudofunctor := e1Raw
  let ufst : (StackOver.twoFibreProduct (toBaseHomL Fst) (toBaseHomL Bst)).X.toSchPseudofunctor ⟶
      Fst.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductFst (toBaseHomL Fst) (toBaseHomL Bst)).left
  let uF : Fst.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor := Fst.toBase
  let upMix : (a.mixed q).X.toSchPseudofunctor ⟶ Fst.X.toSchPseudofunctor :=
    (trivialActionMixedProjection r F hdesc a).left
  let σ1 : ue1 ≫ ufst ≅ upMix :=
    Pseudofunctor.StrongTrans.isoMk
      (fun U => @asIso _ _ _ _ (j1.app U) (hj1 U)) (fun g => j1.naturality g)
  let τ1 : ue1 ≫ (ufst ≫ uF) ≅ (a.mixed q).toBase :=
    (Bicategory.associator ue1 ufst uF).symm ≪≫
      Bicategory.whiskerRightIso σ1 uF ≪≫
      eqToIso (Over.w (trivialActionMixedProjection r F hdesc a))
  let e1 : StackOver.Hom (a.mixed q)
      (StackOver.twoFibreProduct (toBaseHomL Fst) (toBaseHomL Bst)) :=
    Over.homMk e1Raw (HodgeAtoms.hom_schemeStack_eq_of_iso τ1)
  have he1 : e1.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e1Raw).mpr fun T => he1Raw (op T)
  -- Step 2: Swap `Fst × Bst ⟶ Bst × Fst`.
  obtain ⟨e2, he2, -, ⟨σ2⟩⟩ := exists_twoFibreProduct_swap Fst Bst
  -- Step 3: Scheme isomorphism `a.pair.quotient ≅ constOverProd Psch r`.
  let Psch : Over S := Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec (m - 1) k)
  obtain ⟨eQuot⟩ := hQuot
  let eFactors : (∏ᶜ fun _ : ULift.{u} (Fin r) =>
      Over.mk (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin m)) k) ≫
        Spec.map (CommRingCat.ofHom
          (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin m)) k).symm.toRingHom))) ≅
      (∏ᶜ fun _ : ULift.{u} (Fin r) => Psch) :=
    Pi.mapIso (fun _ => standardProjOverIso k m hm)
  let eSch : a.pair.quotient ≅ constOverProd Psch r :=
    eQuot ≪≫ eFactors ≪≫ piConstFinIso Psch r
  obtain ⟨φB, hφB⟩ := schemeStackOver_iso_hom eSch
  have hφB' : ∃ φ : StackOver.Hom Bst (schemeStackOver (constOverProd Psch r)),
      φ.left.IsFiberwiseEquiv := by
    rw [hBst_eq]
    exact ⟨φB, hφB⟩
  obtain ⟨φ, hφ⟩ := hφB'
  obtain ⟨e3, he3, -, ⟨σ3⟩⟩ := exists_twoFibreProduct_replace_fst (Y := Fst) φ hφ
  -- Step 4: Inductive bridge `schemeStackOver (constOverProd Psch r) × Fst ⟶ projProductIter`.
  obtain ⟨e4, he4, ⟨σ4⟩⟩ := exists_constOverProd_projProductIter_equiv k (m - 1) Fst r
  -- Compose all four steps.
  let e : StackOver.Hom (a.mixed q) (projProductIter k (List.replicate r (m - 1)) Fst) :=
    StackOver.Hom.mk' (((e1.left.vcomp e2.left).vcomp e3.left).vcomp e4.left) (fun T x =>
      (StackOver.Hom.str_app e4 T _).trans
        ((StackOver.Hom.str_app e3 T _).trans
          ((StackOver.Hom.str_app e2 T _).trans
            (StackOver.Hom.str_app e1 T x))))
  refine ⟨e, ((he1.comp he2).comp he3).comp he4, ⟨?_⟩⟩
  let paste4 : ∀ {A B C D E W : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (u1 : A ⟶ B) (u2 : B ⟶ C) (u3 : C ⟶ D) (u4 : D ⟶ E)
      (pIter : E ⟶ W) (sConstF : D ⟶ W) (sBF : C ⟶ W) (fFB : B ⟶ W) (pMix : A ⟶ W),
      (u4 ≫ pIter ≅ sConstF) →
      (u3 ≫ sConstF ≅ sBF) →
      (u2 ≫ sBF ≅ fFB) →
      (u1 ≫ fFB ≅ pMix) →
      ((((u1 ≫ u2) ≫ u3) ≫ u4) ≫ pIter ≅ pMix) :=
    fun u1 u2 u3 u4 pIter sConstF sBF fFB pMix hσ4 hσ3 hσ2 hσ1 =>
      Bicategory.associator ((u1 ≫ u2) ≫ u3) u4 pIter ≪≫
        Bicategory.whiskerLeftIso ((u1 ≫ u2) ≫ u3) hσ4 ≪≫
        Bicategory.associator (u1 ≫ u2) u3 sConstF ≪≫
        Bicategory.whiskerLeftIso (u1 ≫ u2) hσ3 ≪≫
        Bicategory.associator u1 u2 sBF ≪≫
        Bicategory.whiskerLeftIso u1 hσ2 ≪≫
        hσ1
  exact paste4 e1.left e2.left e3.left e4.left
    (projProductIter_proj k (List.replicate r (m - 1)) Fst).left
    (StackOver.twoFibreProductSnd (toBaseHomL (schemeStackOver (constOverProd Psch r)))
      (toBaseHomL Fst)).left
    (StackOver.twoFibreProductSnd (toBaseHomL Bst) (toBaseHomL Fst)).left
    (StackOver.twoFibreProductFst (toBaseHomL Fst) (toBaseHomL Bst)).left
    (trivialActionMixedProjection r F hdesc a).left
    σ4 σ3 σ2 σ1

/-- For the trivial split-torus action on a separated finite-type DM stack `F` over a field `k`,
the mixed space of the standard Edidin–Graham stable pair `mkStandardStablePair v dimF c hc`
admits a fibrewise equivalence to `projProductIter k (List.replicate r (max c 1 - 1)) F`
compatible up to 2-isomorphism with the projection to `F`. -/
theorem exists_trivialActionMixed_projProductIter_equiv
    {k : Type u} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation
      (𝟙 (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F F
      (trivialCoherentAction
        (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
      (𝟙 _) desc)
    (v : ℤ) (c : ℕ)
    (hc : (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension - v < (c : ℤ)) :
    let Tgrp := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let q := stackActionQuotientForget Tgrp F (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)
    let Fst := StackOver.ofSlice F.val F.property.1 F.property.2
    let a := mkStandardStablePair (k := k) (r := r) v Fst.chowDimension c hc
    ∃ e : StackOver.Hom (a.mixed q)
        (projProductIter k (List.replicate r (max c 1 - 1)) Fst),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (projProductIter_proj k (List.replicate r (max c 1 - 1)) Fst).left)
        (trivialActionMixedProjection r F hdesc a).left) :=
  exists_trivialActionMixed_projProductIter_equiv_of_quotientIso F hF hdesc
    (mkStandardStablePair (k := k) (r := r) v
      (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension c hc)
    (max c 1) (by omega)
    (mkStandardStablePair_quotient_iso (k := k) (r := r) v
      (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension c hc)

end HodgeAtoms.Stack
