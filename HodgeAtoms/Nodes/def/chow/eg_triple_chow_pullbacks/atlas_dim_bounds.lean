module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
public import Mathlib.Analysis.Normed.Order.Lattice
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.flat_local_dimension_formula_on_open
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.ClosedPointBound
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.KrullDimension.FiniteType

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SplitTorusAndTorsorDimension

/-- The Laurent group algebra `K[Multiplicative (σ →₀ ℤ)]` is the localization of
`MvPolynomial σ K` away from the product `∏ i, X i`. -/
private lemma splitTorus_isLocalization_away {K : Type u} [Field K] {σ : Type u} [Fintype σ] :
    let g : MvPolynomial σ K := ∏ i : σ, MvPolynomial.X i
    let φ : MvPolynomial σ K →+* MonoidAlgebra K (Multiplicative (σ →₀ ℤ)) :=
      (MvPolynomial.aeval (R := K) (fun i : σ =>
        MonoidAlgebra.single (R := K) (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) (1 : K))).toRingHom
    let _ : Algebra (MvPolynomial σ K) (MonoidAlgebra K (Multiplicative (σ →₀ ℤ))) :=
      φ.toAlgebra
    IsLocalization.Away g (MonoidAlgebra K (Multiplicative (σ →₀ ℤ))) := by
  intro g φ
  classical
  let _ : Algebra (MvPolynomial σ K) (MonoidAlgebra K (Multiplicative (σ →₀ ℤ))) :=
    φ.toAlgebra
  have hφ_X : ∀ i : σ, φ (MvPolynomial.X i) =
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) (1 : K) := fun i =>
    MvPolynomial.aeval_X _ i
  have hφ_monomial : ∀ (m : σ →₀ ℕ) (c : K),
      φ (MvPolynomial.monomial m c) =
        MonoidAlgebra.single (Multiplicative.ofAdd (m.mapRange (Nat.cast : ℕ → ℤ) rfl)) c := by
    intro m c
    rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
    simp_rw [map_pow]
    have hC : φ (MvPolynomial.C c) = MonoidAlgebra.single (1 : Multiplicative (σ →₀ ℤ)) c := by
      change (MvPolynomial.aeval _ (MvPolynomial.C c)) = _
      rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      simp [MonoidAlgebra.one_def, MonoidAlgebra.smul_single]
    rw [hC]
    have hprod : ∏ i ∈ m.support, φ (MvPolynomial.X i) ^ m i =
        MonoidAlgebra.single (Multiplicative.ofAdd (m.mapRange (Nat.cast : ℕ → ℤ) rfl)) (1 : K) := by
      have hterm : ∀ i : σ, φ (MvPolynomial.X i) ^ m i =
          MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i (m i : ℤ))) (1 : K) := by
        intro i
        rw [hφ_X i, MonoidAlgebra.single_pow, one_pow]
        congr 1
        rw [← ofAdd_nsmul, Finsupp.smul_single, nsmul_eq_mul, mul_one]
      simp_rw [hterm]
      have hfin : ∀ (s : Finset σ),
          ∏ i ∈ s, MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i (m i : ℤ))) (1 : K) =
          MonoidAlgebra.single (Multiplicative.ofAdd (∑ i ∈ s, Finsupp.single i (m i : ℤ))) (1 : K) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [MonoidAlgebra.one_def]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, MonoidAlgebra.single_mul_single, one_mul,
            Finset.sum_insert ha, ofAdd_add]
      rw [hfin]
      congr 2
      ext i
      rw [Finsupp.finsetSum_apply, Finsupp.mapRange_apply]
      simp only [Finsupp.single_apply]
      by_cases hi : i ∈ m.support
      · rw [Finset.sum_ite_eq' m.support i]; simp only [hi, ite_true]
      · rw [Finset.sum_ite_eq' m.support i]; simp only [hi, ite_false]
        have h0 : m i = 0 := Finsupp.notMem_support_iff.mp hi
        simp [h0]
    rw [hprod, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  have hφ_g : φ g =
      MonoidAlgebra.single (Multiplicative.ofAdd (∑ i : σ, Finsupp.single i (1 : ℤ))) (1 : K) := by
    have hfin : ∀ (s : Finset σ),
        ∏ i ∈ s, φ (MvPolynomial.X i) =
        MonoidAlgebra.single (Multiplicative.ofAdd (∑ i ∈ s, Finsupp.single i (1 : ℤ))) (1 : K) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MonoidAlgebra.one_def]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, hφ_X a, ih, MonoidAlgebra.single_mul_single, one_mul,
          Finset.sum_insert ha, ofAdd_add]
    change φ (∏ i : σ, MvPolynomial.X i) = _
    rw [map_prod]
    exact hfin Finset.univ
  have hφ_inj : Function.Injective φ := by
    have hcoeff : ∀ (p : MvPolynomial σ K) (m : σ →₀ ℕ),
        (φ p).coeff (Multiplicative.ofAdd (m.mapRange (Nat.cast : ℕ → ℤ) rfl)) =
          p.coeff m := by
      intro p m
      induction p using MvPolynomial.induction_on' with
      | monomial d c =>
        rw [hφ_monomial d c, MonoidAlgebra.coeff_single, MvPolynomial.coeff_monomial]
        have heq : Multiplicative.ofAdd (d.mapRange (Nat.cast : ℕ → ℤ) rfl) =
            Multiplicative.ofAdd (m.mapRange (Nat.cast : ℕ → ℤ) rfl) ↔ d = m := by
          constructor
          · intro h
            have h' := Multiplicative.ofAdd.injective h
            ext i
            exact Nat.cast_injective (DFunLike.congr_fun h' i)
          · rintro rfl; rfl
        by_cases hdm : d = m
        · subst hdm; simp
        · have hne : Multiplicative.ofAdd (d.mapRange (Nat.cast : ℕ → ℤ) rfl) ≠
              Multiplicative.ofAdd (m.mapRange (Nat.cast : ℕ → ℤ) rfl) := fun h => hdm (heq.mp h)
          simp [hdm, hne]
      | add f₁ f₂ ih₁ ih₂ =>
        rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    intro p₁ p₂ hp
    apply AddMonoidAlgebra.ext
    ext m
    rw [← hcoeff p₁ m, ← hcoeff p₂ m, hp]
  refine IsLocalization.Away.mk g ?_ ?_ ?_
  · refine isUnit_iff_exists_inv.mpr ⟨MonoidAlgebra.single
      (Multiplicative.ofAdd (- ∑ i : σ, Finsupp.single i (1 : ℤ))) (1 : K), ?_⟩
    change φ g * _ = 1
    rw [hφ_g, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero]
    rfl
  · intro y
    let N : ℕ := y.coeff.support.sup fun a => Finset.univ.sup fun i : σ => (-(Multiplicative.toAdd a i)).toNat
    have hN : ∀ a ∈ y.coeff.support, ∀ i : σ, 0 ≤ Multiplicative.toAdd a i + (N : ℤ) := by
      intro a ha i
      have h1 : (-(Multiplicative.toAdd a i)).toNat ≤ N :=
        le_trans (Finset.le_sup (f := fun i : σ => (-(Multiplicative.toAdd a i)).toNat)
          (Finset.mem_univ i)) (Finset.le_sup (f := fun a => Finset.univ.sup fun i : σ =>
            (-(Multiplicative.toAdd a i)).toNat) ha)
      omega
    let mkPos : (a : Multiplicative (σ →₀ ℤ)) → (σ →₀ ℕ) := fun a =>
      Finsupp.equivFunOnFinite.symm fun i => (Multiplicative.toAdd a i + (N : ℤ)).toNat
    let p : MvPolynomial σ K := ∑ a ∈ y.coeff.support, MvPolynomial.monomial (mkPos a) (y.coeff a)
    refine ⟨N, p, ?_⟩
    change y * (φ g) ^ N = φ p
    rw [hφ_g, MonoidAlgebra.single_pow, one_pow]
    have hy_sum : y = ∑ a ∈ y.coeff.support, MonoidAlgebra.single a (y.coeff a) := by
      apply MonoidAlgebra.ext
      ext m
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hm : m ∈ y.coeff.support
      · rw [Finset.sum_ite_eq' y.coeff.support m]; simp only [hm, ite_true]
      · rw [Finset.sum_ite_eq' y.coeff.support m]; simp only [hm, ite_false]
        exact Finsupp.notMem_support_iff.mp hm
    conv_lhs => rw [hy_sum]
    rw [Finset.sum_mul]
    conv_rhs => dsimp only [p]; rw [map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [MonoidAlgebra.single_mul_single, mul_one, hφ_monomial]
    congr 1
    rw [← ofAdd_nsmul, ← ofAdd_toAdd a, ← ofAdd_add]
    congr 1
    ext i
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.mapRange_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul,
      mul_one, ofAdd_toAdd]
    have hmk : mkPos a i = (Multiplicative.toAdd a i + (N : ℤ)).toNat :=
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply
        (fun j => (Multiplicative.toAdd a j + (N : ℤ)).toNat)) i
    rw [hmk]
    have hnonneg := hN a ha i
    omega
  · intro x₁ x₂ h
    exact ⟨0, by rw [pow_zero, one_mul, one_mul, hφ_inj h]⟩

/-- The rank-`t` split torus over a field `K` has topological Krull dimension `t`. -/
theorem splitTorus_topologicalKrullDim {K : Type u} [Field K] (t : ℕ) :
    topologicalKrullDim (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin t))).X.left =
      ((t : ℕ∞) : WithBot ℕ∞) := by
  rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_X_left,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec]
  change ringKrullDim (MonoidAlgebra K (Multiplicative (ULift.{u} (Fin t) →₀ ℤ))) = _
  let g : MvPolynomial (ULift.{u} (Fin t)) K := ∏ i : ULift.{u} (Fin t), MvPolynomial.X i
  let φ : MvPolynomial (ULift.{u} (Fin t)) K →+*
      MonoidAlgebra K (Multiplicative (ULift.{u} (Fin t) →₀ ℤ)) :=
    (MvPolynomial.aeval (R := K) (fun i : ULift.{u} (Fin t) =>
      MonoidAlgebra.single (R := K) (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) (1 : K))).toRingHom
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin t)) K)
      (MonoidAlgebra K (Multiplicative (ULift.{u} (Fin t) →₀ ℤ))) := φ.toAlgebra
  have : IsLocalization.Away g
      (MonoidAlgebra K (Multiplicative (ULift.{u} (Fin t) →₀ ℤ))) :=
    splitTorus_isLocalization_away
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i
  rw [TauCeti.ringKrullDim_localization_away K (f := g) hg,
    ← TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin t)) K)),
    TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec_mvPolynomial,
    ringKrullDim_eq_zero_of_isField (Field.toIsField K),
    Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin]
  simp

/-- Pulling back a scheme along an fppf torsor for the rank-`t` split torus raises topological
Krull dimension by at least `t`. -/
theorem fppfTorsor_baseChange_krullDim_ge {K : Type u} [Field K] (t : ℕ)
    {B E : Over (Spec (CommRingCat.of K))}
    [ModObj (M := (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin t))).X) E]
    (π : E ⟶ B) [hTors : IsFppfGTorsor (G := (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin t))).X) π]
    {U' : Scheme.{u}} (f : U' ⟶ B.left) :
    topologicalKrullDim U' + ((t : ℕ∞) : WithBot ℕ∞) ≤
      topologicalKrullDim (pullback f π.left : Scheme.{u}) := by
  let S := Spec (CommRingCat.of K)
  let Tgrp := TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin t))
  let g : (pullback f π.left : Scheme.{u}) ⟶ U' := pullback.fst f π.left
  have : Flat π.left := hTors.isFlat
  have : Surjective π.left := hTors.isSurjective
  have : LocallyOfFinitePresentation π.left := hTors.locallyOfFinitePresentation
  have : Flat g := inferInstance
  have : Surjective g := inferInstance
  have : LocallyOfFiniteType g := inferInstance
  have hgen : GeneralizingMap g := AlgebraicGeometry.Flat.generalizingMap g
  refine HodgeAtoms.SmoothArtin.topologicalKrullDim_add_le_of_generalizingMap g g.continuous hgen t ?_
  intro u'
  -- The set-theoretic fibre `g ⁻¹' {u'}` is homeomorphic to `g.fiber u'`
  rw [← (g.fiberHomeo u').isHomeomorph.topologicalKrullDim_eq]
  -- `g.fiber u'` is isomorphic to `pullback π.left (U'.fromSpecResidueField u' ≫ f)`
  let y : Spec (U'.residueField u') ⟶ B.left := U'.fromSpecResidueField u' ≫ f
  let F : Scheme.{u} := pullback g (U'.fromSpecResidueField u')
  have hFsnd_surj : Surjective (pullback.snd g (U'.fromSpecResidueField u')) := inferInstance
  obtain ⟨eF, _⟩ := hFsnd_surj.surj (IsLocalRing.closedPoint (U'.residueField u'))
  let κe := F.residueField eF
  let eToE : Spec κe ⟶ E.left :=
    F.fromSpecResidueField eF ≫ pullback.fst g (U'.fromSpecResidueField u') ≫ pullback.snd f π.left
  let eToL : Spec κe ⟶ Spec (U'.residueField u') :=
    F.fromSpecResidueField eF ≫ pullback.snd g (U'.fromSpecResidueField u')
  have he_comm : eToE ≫ π.left = eToL ≫ y := by
    dsimp [eToE, eToL, y]
    rw [Category.assoc, Category.assoc, ← pullback.condition,
      ← Category.assoc (pullback.fst g _), pullback.condition, Category.assoc, Category.assoc]
  let F_ext : Scheme.{u} := pullback (pullback.snd g (U'.fromSpecResidueField u')) eToL
  have hdim_F_ext : topologicalKrullDim F_ext = topologicalKrullDim F := by
    obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = eToL := ⟨_, Spec.map_preimage _⟩
    let _ : Algebra (U'.residueField u') κe := φ.hom.toAlgebra
    have hEq : eToL = Spec.map (CommRingCat.ofHom (algebraMap (U'.residueField u') κe)) :=
      hφ.symm
    change topologicalKrullDim (pullback (pullback.snd g (U'.fromSpecResidueField u')) eToL : Scheme.{u}) = _
    rw [hEq]
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field
      (K := U'.residueField u') (L := κe) (pullback.snd g (U'.fromSpecResidueField u'))
  have hF_ext_iso_EB : F_ext ≅ pullback π.left (eToE ≫ π.left) := by
    let fwd : F_ext ⟶ pullback π.left (eToE ≫ π.left) :=
      pullback.lift
        (pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.snd f π.left)
        (pullback.snd _ _)
        (by
          rw [Category.assoc, Category.assoc, ← pullback.condition,
            ← Category.assoc (pullback.fst g _), pullback.condition,
            ← Category.assoc, ← Category.assoc, pullback.condition, Category.assoc, he_comm,
            Category.assoc])
    let bwd : pullback π.left (eToE ≫ π.left) ⟶ F_ext :=
      pullback.lift
        (pullback.lift
          (pullback.lift
            (pullback.snd _ _ ≫ eToL ≫ U'.fromSpecResidueField u')
            (pullback.fst _ _)
            (by
              calc (pullback.snd π.left (eToE ≫ π.left) ≫ eToL ≫ U'.fromSpecResidueField u') ≫ f
                  = pullback.snd π.left (eToE ≫ π.left) ≫ (eToL ≫ y) := by
                    simp only [Category.assoc, y]
                _ = pullback.snd π.left (eToE ≫ π.left) ≫ (eToE ≫ π.left) := by rw [he_comm]
                _ = pullback.fst π.left (eToE ≫ π.left) ≫ π.left := pullback.condition.symm))
          (pullback.snd _ _ ≫ eToL)
          (by simp [g]))
        (pullback.snd _ _)
        (by simp)
    exact
      { hom := fwd
        inv := bwd
        hom_inv_id := by
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · apply pullback.hom_ext
              · simp only [Category.assoc, fwd, bwd, pullback.lift_fst,
                  pullback.lift_snd_assoc, Category.id_comp]
                rw [← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc]
                congr 1
                exact (pullback.condition (f := g) (g := U'.fromSpecResidueField u')).symm
              · simp [fwd, bwd]
            · simp only [Category.assoc, fwd, bwd, pullback.lift_fst,
                pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
              exact pullback.condition.symm
          · simp [fwd, bwd]
        inv_hom_id := by
          apply pullback.hom_ext <;> simp [fwd, bwd] }
  let e_prod : (pullback Tgrp.X.hom E.hom : Scheme.{u}) ≅ (Tgrp.X ⊗ E).left :=
    let P_O : Over S := Over.mk (pullback.fst Tgrp.X.hom E.hom ≫ Tgrp.X.hom)
    let p1 : P_O ⟶ Tgrp.X := Over.homMk (pullback.fst Tgrp.X.hom E.hom) rfl
    let p2 : P_O ⟶ E := Over.homMk (pullback.snd Tgrp.X.hom E.hom) pullback.condition.symm
    { hom := (lift p1 p2).left
      inv := pullback.lift (fst Tgrp.X E).left (snd Tgrp.X E).left
        (by rw [Over.w (fst Tgrp.X E), Over.w (snd Tgrp.X E)])
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Over.comp_left, lift_fst]; rfl
        · rw [Category.assoc, pullback.lift_snd, ← Over.comp_left, lift_snd]; rfl
      inv_hom_id := by
        let m : Tgrp.X ⊗ E ⟶ P_O :=
          Over.homMk (pullback.lift (fst Tgrp.X E).left (snd Tgrp.X E).left
            (by rw [Over.w (fst Tgrp.X E), Over.w (snd Tgrp.X E)])) (by
              dsimp [P_O]; rw [← Category.assoc, pullback.lift_fst])
        have h1 : m ≫ lift p1 p2 = 𝟙 (Tgrp.X ⊗ E) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst, Category.id_comp]
            apply Over.OverMorphism.ext; simp [m, p1]
          · rw [Category.assoc, lift_snd, Category.id_comp]
            apply Over.OverMorphism.ext; simp [m, p2]
        exact congrArg CommaMorphism.left h1 }
  have he_prod_snd : e_prod.hom ≫ (snd Tgrp.X E).left = pullback.snd Tgrp.X.hom E.hom := by
    dsimp only [e_prod]
    rw [← Over.comp_left, lift_snd]; rfl
  let e_tors : (pullback Tgrp.X.hom E.hom : Scheme.{u}) ≅ (pullback π.left π.left : Scheme.{u}) :=
    let _ : IsIso (fppfTorsorMap π hTors.actOver) := hTors.isTorsorIso
    e_prod ≪≫ asIso (fppfTorsorMap π hTors.actOver)
  have hT_ext_iso_EB : (pullback Tgrp.X.hom (eToE ≫ E.hom) : Scheme.{u}) ≅
      (pullback π.left (eToE ≫ π.left) : Scheme.{u}) := by
    have hcomp_snd : e_tors.hom ≫ pullback.snd π.left π.left = pullback.snd Tgrp.X.hom E.hom := by
      dsimp only [e_tors, Iso.trans_hom, asIso_hom]
      rw [Category.assoc, fppfTorsorMap, pullback.lift_snd]
      exact he_prod_snd
    let L_fwd : (pullback Tgrp.X.hom (eToE ≫ E.hom) : Scheme.{u}) ⟶
        (pullback Tgrp.X.hom E.hom : Scheme.{u}) :=
      pullback.lift (pullback.fst Tgrp.X.hom (eToE ≫ E.hom))
        (pullback.snd Tgrp.X.hom (eToE ≫ E.hom) ≫ eToE)
        ((pullback.condition).trans (Category.assoc _ _ _).symm)
    let L_bwd : (pullback π.left (eToE ≫ π.left) : Scheme.{u}) ⟶
        (pullback π.left π.left : Scheme.{u}) :=
      pullback.lift (pullback.fst π.left (eToE ≫ π.left))
        (pullback.snd π.left (eToE ≫ π.left) ≫ eToE)
        ((pullback.condition).trans (Category.assoc _ _ _).symm)
    have hinv_snd : e_tors.inv ≫ pullback.snd Tgrp.X.hom E.hom = pullback.snd π.left π.left := by
      rw [← hcomp_snd, Iso.inv_hom_id_assoc]
    let fwd : (pullback Tgrp.X.hom (eToE ≫ E.hom) : Scheme.{u}) ⟶
        (pullback π.left (eToE ≫ π.left) : Scheme.{u}) :=
      pullback.lift (L_fwd ≫ e_tors.hom ≫ pullback.fst π.left π.left) (pullback.snd _ _)
        (by
          calc (L_fwd ≫ e_tors.hom ≫ pullback.fst π.left π.left) ≫ π.left
              = L_fwd ≫ e_tors.hom ≫ pullback.fst π.left π.left ≫ π.left := by simp only [Category.assoc]
            _ = L_fwd ≫ e_tors.hom ≫ pullback.snd π.left π.left ≫ π.left := by rw [pullback.condition]
            _ = L_fwd ≫ (e_tors.hom ≫ pullback.snd π.left π.left) ≫ π.left := by simp only [Category.assoc]
            _ = L_fwd ≫ pullback.snd Tgrp.X.hom E.hom ≫ π.left := by rw [hcomp_snd]
            _ = (L_fwd ≫ pullback.snd Tgrp.X.hom E.hom) ≫ π.left := by simp only [Category.assoc]
            _ = (pullback.snd Tgrp.X.hom (eToE ≫ E.hom) ≫ eToE) ≫ π.left := by rw [pullback.lift_snd]
            _ = pullback.snd Tgrp.X.hom (eToE ≫ E.hom) ≫ eToE ≫ π.left := Category.assoc _ _ _)
    let bwd : (pullback π.left (eToE ≫ π.left) : Scheme.{u}) ⟶
        (pullback Tgrp.X.hom (eToE ≫ E.hom) : Scheme.{u}) :=
      pullback.lift (L_bwd ≫ e_tors.inv ≫ pullback.fst Tgrp.X.hom E.hom) (pullback.snd _ _)
        (by
          calc (L_bwd ≫ e_tors.inv ≫ pullback.fst Tgrp.X.hom E.hom) ≫ Tgrp.X.hom
              = L_bwd ≫ e_tors.inv ≫ pullback.fst Tgrp.X.hom E.hom ≫ Tgrp.X.hom := by simp only [Category.assoc]
            _ = L_bwd ≫ e_tors.inv ≫ pullback.snd Tgrp.X.hom E.hom ≫ E.hom := by rw [pullback.condition]
            _ = L_bwd ≫ (e_tors.inv ≫ pullback.snd Tgrp.X.hom E.hom) ≫ E.hom := by simp only [Category.assoc]
            _ = L_bwd ≫ pullback.snd π.left π.left ≫ E.hom := by rw [hinv_snd]
            _ = (L_bwd ≫ pullback.snd π.left π.left) ≫ E.hom := by simp only [Category.assoc]
            _ = (pullback.snd π.left (eToE ≫ π.left) ≫ eToE) ≫ E.hom := by rw [pullback.lift_snd]
            _ = pullback.snd π.left (eToE ≫ π.left) ≫ eToE ≫ E.hom := Category.assoc _ _ _)
    exact
      { hom := fwd
        inv := bwd
        hom_inv_id := by
          apply pullback.hom_ext
          · have h1 : fwd ≫ L_bwd = L_fwd ≫ e_tors.hom := by
              apply pullback.hom_ext
              · simp [fwd, L_bwd]
              · simp [fwd, L_bwd, L_fwd, Category.assoc, hcomp_snd]
            calc (fwd ≫ bwd) ≫ pullback.fst Tgrp.X.hom (eToE ≫ E.hom)
                = fwd ≫ L_bwd ≫ e_tors.inv ≫ pullback.fst Tgrp.X.hom E.hom := by
                  simp [bwd]
              _ = (fwd ≫ L_bwd) ≫ e_tors.inv ≫ pullback.fst Tgrp.X.hom E.hom := by
                  simp only [Category.assoc]
              _ = L_fwd ≫ (e_tors.hom ≫ e_tors.inv) ≫ pullback.fst Tgrp.X.hom E.hom := by
                  rw [h1]; simp only [Category.assoc]
              _ = L_fwd ≫ pullback.fst Tgrp.X.hom E.hom := by rw [Iso.hom_inv_id, Category.id_comp]
              _ = 𝟙 _ ≫ pullback.fst Tgrp.X.hom (eToE ≫ E.hom) := by
                  rw [Category.id_comp]; exact pullback.lift_fst _ _ _
          · simp [fwd, bwd]
        inv_hom_id := by
          apply pullback.hom_ext
          · have h1 : bwd ≫ L_fwd = L_bwd ≫ e_tors.inv := by
              apply pullback.hom_ext
              · simp [bwd, L_fwd]
              · simp [bwd, L_fwd, L_bwd, Category.assoc, hinv_snd]
            calc (bwd ≫ fwd) ≫ pullback.fst π.left (eToE ≫ π.left)
                = bwd ≫ L_fwd ≫ e_tors.hom ≫ pullback.fst π.left π.left := by
                  simp [fwd]
              _ = (bwd ≫ L_fwd) ≫ e_tors.hom ≫ pullback.fst π.left π.left := by
                  simp only [Category.assoc]
              _ = L_bwd ≫ (e_tors.inv ≫ e_tors.hom) ≫ pullback.fst π.left π.left := by
                  rw [h1]; simp only [Category.assoc]
              _ = L_bwd ≫ pullback.fst π.left π.left := by rw [Iso.inv_hom_id, Category.id_comp]
              _ = 𝟙 _ ≫ pullback.fst π.left (eToE ≫ π.left) := by
                  rw [Category.id_comp]; exact pullback.lift_fst _ _ _
          · simp [fwd, bwd] }
  have hdim_T_ext : topologicalKrullDim (pullback Tgrp.X.hom (eToE ≫ E.hom) : Scheme.{u}) =
      ((t : ℕ∞) : WithBot ℕ∞) := by
    obtain ⟨ψ, hψ⟩ : ∃ ψ, Spec.map ψ = eToE ≫ E.hom := ⟨_, Spec.map_preimage _⟩
    let _ : Algebra K κe := ψ.hom.toAlgebra
    have hEq : eToE ≫ E.hom = Spec.map (CommRingCat.ofHom (algebraMap K κe)) := hψ.symm
    have : LocallyOfFiniteType Tgrp.X.hom :=
      TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme K _
    rw [hEq]
    exact (TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field
      (K := K) (L := κe) Tgrp.X.hom).trans (splitTorus_topologicalKrullDim t)
  have heq : topologicalKrullDim F = ((t : ℕ∞) : WithBot ℕ∞) := by
    rw [← hdim_F_ext, (Scheme.homeoOfIso (hF_ext_iso_EB ≪≫ hT_ext_iso_EB.symm)).isHomeomorph.topologicalKrullDim_eq,
      hdim_T_ext]
  exact le_of_eq heq.symm

end SplitTorusAndTorsorDimension

end HodgeAtoms.Stack
