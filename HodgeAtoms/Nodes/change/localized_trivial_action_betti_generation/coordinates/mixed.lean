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
theorem trivialActionMixed_equiv_both
    {k : Type u} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation
      (𝟙 (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F F
      (trivialCoherentAction
        (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
      (𝟙 _) desc)
    {v dF : ℤ} (a : EdidinGrahamStablePair (K := k) r v dF) :
    let Tgrp := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let q := stackActionQuotientForget Tgrp F (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)
    let Fst := StackOver.ofSlice F.val F.property.1 F.property.2
    let Bst : StackOver (Spec (CommRingCat.of k)) :=
      StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))
    ∃ e : StackOver.Hom (a.mixed q) (StackOver.twoFibreProduct (toBaseHomL Bst) (toBaseHomL Fst)),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (StackOver.twoFibreProductSnd (toBaseHomL Bst) (toBaseHomL Fst)).left)
        (trivialActionMixedProjection r F hdesc a).left) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (StackOver.twoFibreProductFst (toBaseHomL Bst) (toBaseHomL Fst)).left)
        (StackOver.twoFibreProductSnd q a.classifying).left) := by
  intro Tgrp q Fst Bst
  let S := Spec (CommRingCat.of k)
  -- Step 1: 2-Cartesian identification `a.mixed q ⟶ Fst × Bst` compatible with projection to `Fst`.
  have hcart := (trivialActionMixedStageProjection r F hF hdesc a).1
  rw [← toBaseHomL_left Fst, ← toBaseHomL_left Bst] at hcart
  have hcell : IsTwoCartesian
      (StackOver.twoFibreProductFst (toBaseHomL Fst) (toBaseHomL Bst)).left
      (StackOver.twoFibreProductSnd (toBaseHomL Fst) (toBaseHomL Bst)).left
      (toBaseHomL Fst).left (toBaseHomL Bst).left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian (toBaseHomL Fst).left (toBaseHomL Bst).left
  obtain ⟨e1Raw, he1Raw, ⟨i1, hi1⟩, ⟨j1, hj1⟩⟩ := exists_apex_equivalence_both_edges hcart hcell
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
  obtain ⟨e2, he2, ⟨σB⟩, ⟨σ2⟩⟩ := exists_twoFibreProduct_swap Fst Bst
  let V := StackOver.twoFibreProduct (toBaseHomL Bst) (toBaseHomL Fst)
  let e : StackOver.Hom (a.mixed q) V := (show (a.mixed q).toOver ⟶ V.toOver from e1 ≫ e2)
  have σQ : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (e1.left.vcomp (StackOver.twoFibreProductSnd (toBaseHomL Fst) (toBaseHomL Bst)).left)
      (StackOver.twoFibreProductSnd q a.classifying).left :=
    Pseudofunctor.StrongTrans.isoMk
      (fun U => @asIso _ _ _ _ (i1.app U) (hi1 U)) (fun g => i1.naturality g)
  let paste : ∀ {A B C D : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u+1}}
      (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ D) (b : B ⟶ D) (a : A ⟶ D),
      (v ≫ w ≅ b) → (u ≫ b ≅ a) → ((u ≫ v) ≫ w ≅ a) :=
    fun u v w b a h g => Bicategory.associator u v w ≪≫ Bicategory.whiskerLeftIso u h ≪≫ g
  exact ⟨e, he1.comp he2,
    ⟨paste e1.left e2.left _ _ _ σ2 σ1⟩,
    ⟨paste e1.left e2.left _ _ _ σB σQ⟩⟩

end HodgeAtoms.Stack
