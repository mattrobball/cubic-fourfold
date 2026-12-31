module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.RingTheory.HopkinsLevitzki

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_coarse_factorisation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_stabilizer_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_scheme_repr_etale_surj
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.FieldExtensionDescent.Basic
import StacksFrontier.AlgebraicGeometry.Descent.SurjectiveEtaleDescent
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_pullback_finrank_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.global_sections_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.coarse_generic_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.finite_of_finite_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Single-chart identity: for a representable etale chart `a : U -> Y` of an
integral closed substack `Y`, compatible with the coarse map through a dominant
`s : U -> A` to a dense open `A` of the selected coarse space, the generic rank
of `s` times the generic stabilizer order `e(Y)` equals the finite point fibre
degree of `a` at any generic field-valued point of `Y`. Both sides are zero when
the generic fibre has infinitely many components. -/
@[blueprint "generic_chart_rank_mul_stabilizer"]
theorem genericChart_rank_mul_stabilizer {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (Y : IntegralClosedSubstack X) (U A : Scheme.{u}) (s : U ⟶ A)
    (a : StackInGroupoids.Hom (schemeStack U) Y.W.toStack)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (j : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen X Y).1.left.obj)
    (hj : (@IsOpenImmersion).presheaf j) (hdj : DenseRange (Points.map j))
    (hco : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map s ≫ j))))
    (hU : AlgebraicGeometry.IsReduced U) (hA : AlgebraicGeometry.IsIntegral A) (hds : IsDominant s)
    (F : Type u) [Field F]
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.W.toStack)
    (hgen : closure {StackPoints.ofScheme r (IsLocalRing.closedPoint F)} = Set.univ) :
    (letI : Algebra A.functionField
            ((Limits.pullback (s) (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso A.functionField).inv ≫
              (Limits.pullback.snd (s) (A.fromSpecStalk (genericPoint A))).appTop).hom.toAlgebra;
      Module.finrank A.functionField
        ((Limits.pullback (s) (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))) *
      genericStabilizerOrder X Y =
    finitePointFiberDegree a r := by
  classical
  obtain ⟨φ, hφ, hφmod⟩ := genericChart_coarse_factorisation Y A j hj hdj hA F r hgen
  obtain ⟨hredη, hlqfη, -⟩ :=
    coarseGenericChart_geometry X Y F r hgen U A s hU hA j hj hdj a ha hco
  have hbase := genericPullback_finrank_baseChange s hA F φ hφ hredη hlqfη
  by_cases hSqc : CompactSpace ↥(Limits.pullback s φ)
  · obtain ⟨R, T, e, k, _hkfst, hk_eq, hkfin, hkflat, hkdom, hredS, hlqfS, hrank⟩ :=
      genericChart_fibre_stabilizerRank Y U A s a ha j hj hdj hco hU hA hds F r hgen
        φ hφ hSqc hφmod
    letI : IsFinite k := hkfin
    letI : Flat k := hkflat
    letI : IsDominant k := hkdom
    letI : AlgebraicGeometry.IsReduced (Limits.pullback s φ) := hredS
    letI : LocallyQuasiFinite (Limits.pullback.snd s φ) := hlqfS
    have hrankmul := finiteFlat_globalSections_rank k (Limits.pullback.snd s φ)
      (k ≫ Limits.pullback.snd s φ) rfl hrank
    by_cases hfin : IsFinite (yoneda.preimage (e.hom ≫ R.toBase))
    · have hdeg := finitePointFiberDegree_eq_of_finiteSpaceRep a r R T e hfin
      rw [hk_eq] at hdeg
      letI : Algebra F (T.presheaf.obj (op ⊤)) :=
        ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫
          (k ≫ Limits.pullback.snd s φ).appTop).hom.toAlgebra
      haveI : IsFinite (k ≫ Limits.pullback.snd s φ) := by
        rw [← hk_eq]; exact hfin
      have hfinrankT : (k ≫ Limits.pullback.snd s φ).finrank
          (IsLocalRing.closedPoint F) =
          Module.finrank F (T.presheaf.obj (op ⊤)) :=
        Scheme.Hom.finrank_eq_finrank_of_field (k ≫ Limits.pullback.snd s φ) rfl
          (IsLocalRing.closedPoint F)
      rw [hdeg, hfinrankT, hrankmul, hbase, mul_comm]
    · have hdeg0 : finitePointFiberDegree a r = 0 := by
        by_contra hne
        obtain ⟨R₀, T₀, e₀, hfin₀, -⟩ :=
          exists_nonempty_finite_fiber_of_ne_zero a r hne
        obtain ⟨ε, hε⟩ := space_representation_iso_over_base R₀ R
        let g : T ⟶ Spec (CommRingCat.of F) := yoneda.preimage (e.hom ≫ R.toBase)
        let g₀ : T₀ ⟶ Spec (CommRingCat.of F) :=
          yoneda.preimage (e₀.hom ≫ R₀.toBase)
        have he₀ : e₀.hom ≫ R₀.toBase = yoneda.map g₀ := by
          dsimp [g₀]; simp
        have he : e.hom ≫ R.toBase = yoneda.map g := by
          dsimp [g]; simp
        let eY : yoneda.obj T₀ ≅ yoneda.obj T := e₀ ≪≫ ε ≪≫ e.symm
        let eT : T₀ ≅ T := yoneda.preimageIso eY
        have heY : eY.hom ≫ yoneda.map g = yoneda.map g₀ := by
          calc eY.hom ≫ yoneda.map g = e₀.hom ≫ ε.hom ≫ e.symm.hom ≫ yoneda.map g := rfl
            _ = e₀.hom ≫ ε.hom ≫ R.toBase := by rw [← he]; simp
            _ = e₀.hom ≫ R₀.toBase := by simp [Category.assoc, hε]
            _ = yoneda.map g₀ := he₀
        have heT : eT.hom ≫ g = g₀ := by
          apply yoneda.map_injective
          simpa [eT, heY] using (show yoneda.map (eT.hom ≫ g) = yoneda.map g₀ by simp)
        have hg : g = eT.inv ≫ g₀ := by
          rw [← heT]; simp
        apply hfin
        change IsFinite g
        rw [hg]
        haveI : IsFinite g₀ := hfin₀
        infer_instance
      letI : Algebra F ((Limits.pullback s φ).presheaf.obj (op ⊤)) :=
        ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫
          (Limits.pullback.snd s φ).appTop).hom.toAlgebra
      have hS0 : Module.finrank F ((Limits.pullback s φ).presheaf.obj (op ⊤)) = 0 := by
        by_contra hne
        haveI : Module.Finite F ((Limits.pullback s φ).presheaf.obj (op ⊤)) :=
          Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hne)
        have hgfin : IsFinite (Limits.pullback.snd s φ) :=
          isFinite_of_locallyQuasiFinite_of_finite_sections
            (Limits.pullback.snd s φ) rfl
        haveI : IsFinite (Limits.pullback.snd s φ) := hgfin
        apply hfin
        rw [hk_eq]
        infer_instance
      rw [hdeg0, ← hbase, hS0]
      simp
  · obtain ⟨R, T, e, k, _hkfst, hk_eq, hkEt, hkSurj, hkEtComp⟩ :=
      genericChartFibre_schemeReprEtaleSurj Y U A s a ha j hj hdj hco hU hA F r hgen
        φ hφ hφmod
    haveI : Etale k := hkEt
    haveI : Surjective k := hkSurj
    haveI : Etale (k ≫ Limits.pullback.snd s φ) := hkEtComp
    haveI : Etale (Limits.pullback.snd s φ) :=
      Stacks.Etale.etale_of_comp_surjective_etale k (Limits.pullback.snd s φ)
    by_cases hfin : IsFinite (yoneda.preimage (e.hom ≫ R.toBase))
    · exfalso
      haveI : IsFinite (k ≫ Limits.pullback.snd s φ) := by
        rw [← hk_eq]; exact hfin
      haveI : CompactSpace T := by
        rw [← quasiCompact_iff_compactSpace (k ≫ Limits.pullback.snd s φ)]
        infer_instance
      exact hSqc (Stacks.AlgebraicGeometry.compactSpace_of_surjective k)
    · have hdeg0 : finitePointFiberDegree a r = 0 := by
        by_contra hne
        obtain ⟨R₀, T₀, e₀, hfin₀, -⟩ :=
          exists_nonempty_finite_fiber_of_ne_zero a r hne
        obtain ⟨ε, hε⟩ := space_representation_iso_over_base R₀ R
        let g : T ⟶ Spec (CommRingCat.of F) := yoneda.preimage (e.hom ≫ R.toBase)
        let g₀ : T₀ ⟶ Spec (CommRingCat.of F) :=
          yoneda.preimage (e₀.hom ≫ R₀.toBase)
        have he₀ : e₀.hom ≫ R₀.toBase = yoneda.map g₀ := by
          dsimp [g₀]; simp
        have he : e.hom ≫ R.toBase = yoneda.map g := by
          dsimp [g]; simp
        let eY : yoneda.obj T₀ ≅ yoneda.obj T := e₀ ≪≫ ε ≪≫ e.symm
        let eT : T₀ ≅ T := yoneda.preimageIso eY
        have heY : eY.hom ≫ yoneda.map g = yoneda.map g₀ := by
          calc eY.hom ≫ yoneda.map g = e₀.hom ≫ ε.hom ≫ e.symm.hom ≫ yoneda.map g := rfl
            _ = e₀.hom ≫ ε.hom ≫ R.toBase := by rw [← he]; simp
            _ = e₀.hom ≫ R₀.toBase := by simp [Category.assoc, hε]
            _ = yoneda.map g₀ := he₀
        have heT : eT.hom ≫ g = g₀ := by
          apply yoneda.map_injective
          simpa [eT, heY] using (show yoneda.map (eT.hom ≫ g) = yoneda.map g₀ by simp)
        have hg : g = eT.inv ≫ g₀ := by
          rw [← heT]; simp
        apply hfin
        change IsFinite g
        rw [hg]
        haveI : IsFinite g₀ := hfin₀
        infer_instance
      letI : Algebra F ((Limits.pullback s φ).presheaf.obj (op ⊤)) :=
        ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫
          (Limits.pullback.snd s φ).appTop).hom.toAlgebra
      have hS0 : Module.finrank F ((Limits.pullback s φ).presheaf.obj (op ⊤)) = 0 := by
        by_contra hne
        haveI : Module.Finite F ((Limits.pullback s φ).presheaf.obj (op ⊤)) :=
          Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hne)
        have hgfin : IsFinite (Limits.pullback.snd s φ) :=
          isFinite_of_locallyQuasiFinite_of_finite_sections
            (Limits.pullback.snd s φ) rfl
        haveI : IsFinite (Limits.pullback.snd s φ) := hgfin
        have hSc : CompactSpace ↥(Limits.pullback s φ) := by
          rw [← quasiCompact_iff_compactSpace (Limits.pullback.snd s φ)]
          infer_instance
        exact hSqc hSc
      rw [hdeg0, ← hbase, hS0]
      simp

end HodgeAtoms.Stack
