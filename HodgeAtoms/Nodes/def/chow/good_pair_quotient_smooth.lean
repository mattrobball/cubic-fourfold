module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_smooth
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_self_pullback_smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import StacksFrontier.AlgebraicGeometry.Variety.AffineSpaceDimension
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] (r : ℕ)

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

theorem splitTorusRing_isStandardSmooth : ∀ (n : ℕ),
    Algebra.IsStandardSmoothOfRelativeDimension n k
      (MonoidAlgebra k (Multiplicative (ULift.{u, 0} (Fin n) →₀ ℤ))) := by
  intro n
  induction n with
  | zero =>
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 0
      (MonoidAlgebra.uniqueAlgEquiv (R := k) (A := k) (M := Multiplicative (ULift.{u, 0} (Fin 0) →₀ ℤ))).symm
  | succ n ih =>
    have hL : Algebra.IsStandardSmoothOfRelativeDimension 1 k (LaurentPolynomial k) := by
      have h1 : Algebra.IsStandardSmoothOfRelativeDimension 1 k (Polynomial k) := by
        have hp : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card (ULift.{u, 0} (Fin 1))) k
            (MvPolynomial (ULift.{u, 0} (Fin 1)) k) :=
          Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k _
        rw [Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin] at hp
        exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
          (MvPolynomial.uniqueAlgEquiv k (ULift.{u, 0} (Fin 1)))
      let : IsScalarTower k (Polynomial k) (LaurentPolynomial k) :=
        IsScalarTower.of_algebraMap_eq fun x => by
          simp [LaurentPolynomial.algebraMap_apply]
      have h0 : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial k)
          (LaurentPolynomial k) :=
        Algebra.IsStandardSmoothOfRelativeDimension.localization_away Polynomial.X
      haveI := h1
      exact Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 k (Polynomial k)
        (LaurentPolynomial k)
    haveI := ih
    haveI := hL
    haveI hL' : Algebra.IsStandardSmoothOfRelativeDimension 1 k
        (MonoidAlgebra k (Multiplicative ℤ)) := Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k ℤ)
    haveI htens : Algebra.IsStandardSmoothOfRelativeDimension (n + 1) k
        (MonoidAlgebra k (Multiplicative (ULift.{u, 0} (Fin n) →₀ ℤ)) ⊗[k]
          MonoidAlgebra k (Multiplicative ℤ)) := by
      have h := Algebra.IsStandardSmoothOfRelativeDimension.trans n 1 k
        (MonoidAlgebra k (Multiplicative (ULift.{u, 0} (Fin n) →₀ ℤ)))
        (MonoidAlgebra k (Multiplicative (ULift.{u, 0} (Fin n) →₀ ℤ)) ⊗[k]
          MonoidAlgebra k (Multiplicative ℤ))
      rwa [Nat.add_comm 1 n] at h
    let eIdx : ULift.{u, 0} (Fin (n + 1)) ≃ ULift.{u, 0} (Fin n) ⊕ PUnit.{u + 1} :=
      (Equiv.ulift.trans (finSuccEquiv n)).trans
        ((Equiv.optionEquivSumPUnit (Fin n)).trans
          (Equiv.sumCongr Equiv.ulift.symm (Equiv.refl _)))
    let eUnit : (PUnit.{u + 1} →₀ ℤ) ≃+ ℤ :=
      { toFun := fun f => f PUnit.unit
        invFun := fun m => Finsupp.single PUnit.unit m
        left_inv := by
          intro f
          ext x
          cases x
          exact Finsupp.single_eq_same
        right_inv := by
          intro m
          simp
        map_add' := by
          intro f g
          simp [Finsupp.add_apply] }
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n + 1)
      (((((MonoidAlgebra.domCongr k k
        (Finsupp.domCongr eIdx).toMultiplicative).trans
      (MonoidAlgebra.domCongr k k
        Finsupp.sumFinsuppAddEquivProdFinsupp.toMultiplicative)).trans
      (MonoidAlgebra.domCongr k k
        (MulEquiv.prodMultiplicative _ _))).trans
      (MonoidAlgebra.domCongr k k
        (MulEquiv.prodCongr (MulEquiv.refl _) eUnit.toMultiplicative))).trans
      ((TauCeti.MonoidAlgebra.prodTensorBialgEquiv k).toAlgEquiv)).symm

theorem splitTorusGroup_smoothOfRelativeDimension :
    SmoothOfRelativeDimension r (Grp.X Tgrp).hom := by
  have hcoord : Algebra.IsStandardSmoothOfRelativeDimension r k
      (MonoidAlgebra k (Multiplicative (ULift.{u, 0} (Fin r) →₀ ℤ))) :=
    splitTorusRing_isStandardSmooth r
  unfold TauCeti.SplitTorus.groupScheme
  rw [TauCeti.DiagonalizableGroup.groupScheme_def k
    (TauCeti.SplitTorus.characterGroup (ULift.{u, 0} (Fin r)))]
  rw [TauCeti.morphismProperty_hopfSpec_obj_X_hom_iff (P := @SmoothOfRelativeDimension r) k
    (TauCeti.DiagonalizableGroup.coordinateRing k
      (TauCeti.SplitTorus.characterGroup (ULift.{u, 0} (Fin r)))).obj]
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension r)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact hcoord

open CartesianMonoidalCategory in
theorem fppfTorsor_smoothOfRelativeDimension {S : Scheme.{u}} {G T E : Over S}
    [GrpObj G] [ModObj G E] (π : E ⟶ T) [IsFppfGTorsor (G := G) π] {d : ℕ}
    [SmoothOfRelativeDimension d G.hom] : SmoothOfRelativeDimension d π.left := by
  haveI : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension d) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @SmoothOfRelativeDimension d)
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d))
  haveI : MorphismProperty.DescendsAlong (@SmoothOfRelativeDimension d)
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation _
  have hsm : SmoothOfRelativeDimension d (pullback.snd π.left π.left) := by
    have hπ : γ[G, E] ≫ π = snd G E ≫ π := IsFppfGTorsor.actOver
    haveI : IsIso (fppfTorsorMap π hπ) := IsFppfGTorsor.isTorsorIso
    have h2 := fppfTorsorMap_snd π hπ
    have heq : pullback.snd π.left π.left =
        inv (fppfTorsorMap π hπ) ≫ (snd G E).left := by
      rw [← h2]
      simp
    haveI : SmoothOfRelativeDimension d (pullback.snd G.hom E.hom) := inferInstance
    haveI : SmoothOfRelativeDimension d (snd G E).left := by
      have h : (snd G E).left = pullback.snd G.hom E.hom := rfl
      rw [h]
      infer_instance
    haveI : IsOpenImmersion (inv (fppfTorsorMap π hπ)) := inferInstance
    haveI : SmoothOfRelativeDimension 0 (inv (fppfTorsorMap π hπ)) := inferInstance
    rw [heq]
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d)
      (inv (fppfTorsorMap π hπ) ≫ (snd G E).left))
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @SmoothOfRelativeDimension d)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (f := π.left) (g := π.left) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hsm

theorem pair_openTorsor_isEmpty_of_dimension_lt {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) (h : a.pair.dimension < r) :
    IsEmpty ↥(@QuotientStackObj.E _ _ _ _ _ a.pair.action a.pair.openTorsor).left := by
  letI := a.pair.action
  haveI : SmoothOfRelativeDimension r (Grp.X Tgrp).hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := k) (r := r)
  have hπsm : SmoothOfRelativeDimension r a.pair.openTorsor.π.left :=
    fppfTorsor_smoothOfRelativeDimension (G := Grp.X Tgrp) (d := r) a.pair.openTorsor.π
  haveI : PureRelativeDimension r a.pair.openTorsor.π.left :=
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      a.pair.openTorsor.π.left).mp hπsm |>.2
  refine ⟨fun u => ?_⟩
  have hFpure : TauCeti.IsPureDimensional r
      ↥(a.pair.openTorsor.π.left.fiber (a.pair.openTorsor.π.left.base u)) :=
    (a.pair.openTorsor.π.left.fiberHomeo _).isPureDimensional_iff.mpr
      (PureRelativeDimension.isPureDimensional_preimage _)
  have hpt : Nonempty
      ↥(a.pair.openTorsor.π.left.fiber (a.pair.openTorsor.π.left.base u)) :=
    ⟨(a.pair.openTorsor.π.left.fiberHomeo _).symm ⟨u, rfl⟩⟩
  obtain ⟨pt⟩ := hpt
  have hdimC : topologicalKrullDim (irreducibleComponent pt) =
      (r : WithBot ℕ∞) :=
    TauCeti.isPureDimensional_iff.mp hFpure _ (irreducibleComponent_mem_irreducibleComponents pt)
  have hrle : (r : WithBot ℕ∞) ≤
      topologicalKrullDim
        ↥(a.pair.openTorsor.π.left.fiber (a.pair.openTorsor.π.left.base u)) := by
    rw [← hdimC]
    exact topologicalKrullDim_subspace_le _ _
  have hle : topologicalKrullDim
        ↥(a.pair.openTorsor.π.left.fiber (a.pair.openTorsor.π.left.base u)) ≤
      (a.pair.dimension : WithBot ℕ∞) := by
    haveI := a.pair.isOpen
    have hpre : IsPreimmersion
        ((a.pair.openTorsor.π.left.fiberι (a.pair.openTorsor.π.left.base u)) ≫ a.pair.openTorsor.eps.left) :=
      inferInstance
    have h2 := topologicalKrullDim_range_of_isPreimmersion
      ((a.pair.openTorsor.π.left.fiberι (a.pair.openTorsor.π.left.base u)) ≫ a.pair.openTorsor.eps.left)
    have h1 : topologicalKrullDim
          (Set.range ((a.pair.openTorsor.π.left.fiberι (a.pair.openTorsor.π.left.base u)) ≫ a.pair.openTorsor.eps.left)) ≤
        topologicalKrullDim (AffineSpace (ULift.{u} (Fin a.pair.dimension))
          (Spec (CommRingCat.of k))) :=
      topologicalKrullDim_subspace_le _ _
    rw [Stacks.AlgebraicGeometry.topologicalKrullDim_affineSpace_fin] at h1
    exact h2.symm.le.trans h1
  exact (Nat.not_le.mpr h) (by exact_mod_cast hrle.trans hle)


theorem pair_quotient_smoothOfRelativeDimension {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) :
    SmoothOfRelativeDimension (a.pair.dimension - r) a.pair.quotient.hom := by
  letI := a.pair.action
  have hπsm : SmoothOfRelativeDimension r a.pair.openTorsor.π.left := by
    letI := a.pair.action
    haveI : SmoothOfRelativeDimension r (Grp.X Tgrp).hom :=
      splitTorusGroup_smoothOfRelativeDimension (k := k) (r := r)
    exact fppfTorsor_smoothOfRelativeDimension (G := Grp.X Tgrp) (d := r)
      a.pair.openTorsor.π
  have hUsm : SmoothOfRelativeDimension a.pair.dimension
      (a.pair.openTorsor.π.left ≫ a.pair.quotient.hom) := by
    letI := a.pair.action
    haveI := a.pair.isOpen
    haveI : SmoothOfRelativeDimension a.pair.dimension
        (AffineSpace (ULift.{u} (Fin a.pair.dimension)) (Spec (CommRingCat.of k)) ↘
          Spec (CommRingCat.of k)) :=
      AffineSpace.smoothOfRelativeDimension_fin _
    have h2 : a.pair.openTorsor.π.left ≫ a.pair.quotient.hom =
        a.pair.openTorsor.eps.left ≫
          (AffineSpace (ULift.{u} (Fin a.pair.dimension)) (Spec (CommRingCat.of k)) ↘
            Spec (CommRingCat.of k)) := by
      exact a.pair.openTorsor.π.w.trans a.pair.openTorsor.eps.w.symm
    haveI : SmoothOfRelativeDimension 0 a.pair.openTorsor.eps.left := inferInstance
    rw [h2]
    have hcomp : SmoothOfRelativeDimension (0 + a.pair.dimension)
        (a.pair.openTorsor.eps.left ≫
          (AffineSpace (ULift.{u} (Fin a.pair.dimension)) (Spec (CommRingCat.of k)) ↘
            Spec (CommRingCat.of k))) :=
      smoothOfRelativeDimension_comp 0 a.pair.dimension a.pair.openTorsor.eps.left (AffineSpace (ULift.{u} (Fin a.pair.dimension)) (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))
    convert hcomp using 2
    exact (Nat.zero_add _).symm
  haveI : LocallyOfFinitePresentation a.pair.quotient.hom := by
    haveI := a.pair.finiteType
    infer_instance
  have hBsm : SmoothOfRelativeDimension (a.pair.dimension - r)
      a.pair.quotient.hom := by
    by_cases hr : r ≤ a.pair.dimension
    · haveI : SmoothOfRelativeDimension (r + (a.pair.dimension - r))
          (a.pair.openTorsor.π.left ≫ a.pair.quotient.hom) :=
        (Nat.add_sub_cancel' hr).symm ▸ hUsm
      exact SmoothOfRelativeDimension.of_comp_surjective (m := r)
        (n := a.pair.dimension - r) a.pair.openTorsor.π.left a.pair.quotient.hom
    · have hlt : a.pair.dimension < r := Nat.lt_of_not_le hr
      have hemptyU := pair_openTorsor_isEmpty_of_dimension_lt (r := r) a hlt
      have hemptyB : IsEmpty ↥a.pair.quotient.left := by
        refine ⟨fun b => ?_⟩
        have hsurj : Surjective a.pair.openTorsor.π.left :=
          a.pair.openTorsor.isTorsor.isSurjective
        obtain ⟨u, _hu⟩ := hsurj.surj b
        exact (hemptyU.false u).elim
      exact ⟨fun x => (hemptyB.false x).elim⟩
  exact hBsm

end HodgeAtoms.Stack
