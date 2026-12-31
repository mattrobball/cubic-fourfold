module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_good_pair
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.block_torsor
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.block_map
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.block_complement_dimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.CategoryTheory.Limits.MorphismProperty
import StacksFrontier.Topology.Dimension.UnionDimension

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u

/-- The blockwise scaling representation of a split torus gives a good pair whose quotient is
the product of the projective spaces of the blocks. -/
theorem exists_edidinGrahamStandardPair (K : Type u) [Field K] (t m : ℕ) :
    let S := Spec (CommRingCat.of K)
    let T : Over S := (SplitTorus.groupScheme K (ULift.{u} (Fin t))).X
    let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin m)) K
    let P : Over S := Over.mk (Proj.toSpecZero A ≫ Spec.map
      (CommRingCat.ofHom (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin m)) K).symm.toRingHom))
    let factors : ULift.{u} (Fin t) → Over S := fun _ => P
    ∃ a : EdidinGrahamGoodPair T m,
      letI := a.action
      ∃ (e : a.quotient ≅ ∏ᶜ factors)
        (coords : ULift.{u} (Fin a.dimension) ≃ ULift.{u} (Fin t) × ULift.{u} (Fin m)),
        a.dimension = t * m ∧
        (∀ (R : Type u) [CommRing R] [Algebra K R]
            (g : (Spec (CommRingCat.of R)).asOver S ⟶ T)
            (v : (Spec (CommRingCat.of R)).asOver S ⟶
              Over.mk ((AffineSpace (ULift.{u} (Fin a.dimension)) S) ↘ S))
            (i : ULift.{u} (Fin t)) (j : ULift.{u} (Fin m)),
          let x := AffineSpace.coord S (coords.symm (i, j))
          let gi : R := ↑(SplitTorus.schemePointsMulEquiv (R := K) (A := R) g i)
          let gi' : Γ(((Spec (CommRingCat.of R)).asOver S).left, ⊤) :=
            (Scheme.ΓSpecIso (CommRingCat.of R)).inv gi
          (lift g v ≫ γ[T, Over.mk ((AffineSpace (ULift.{u} (Fin a.dimension)) S) ↘ S)]).left.appTop
            x = gi' * v.left.appTop x) ∧
        (∀ p : AffineSpace (ULift.{u} (Fin a.dimension)) S,
          p ∈ Set.range a.openTorsor.eps.left ↔
            ∀ i : ULift.{u} (Fin t), ∃ j : ULift.{u} (Fin m),
              p ∈ (AffineSpace (ULift.{u} (Fin a.dimension)) S).basicOpen
                (AffineSpace.coord S (coords.symm (i, j)))) ∧
        ∀ (R : Type u) [CommRing R] [Algebra K R]
            (w : (Spec (CommRingCat.of R)).asOver S ⟶ a.openTorsor.E)
            (i : ULift.{u} (Fin t)),
          let base := ((Spec (CommRingCat.of R)).asOver S).hom
          let f := MvPolynomial.eval₂Hom
            (base.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
            (fun j : ULift.{u} (Fin m) =>
              (w ≫ a.openTorsor.eps).left.appTop (AffineSpace.coord S (coords.symm (i, j))))
          ∃ hf : (HomogeneousIdeal.irrelevant A).toIdeal.map f = ⊤,
            (w ≫ a.openTorsor.π ≫ e.hom ≫ Pi.π factors i).left =
              Proj.fromOfGlobalSections A f hf := by
  intro S T A P factors
  let e : ULift.{u} (Fin (t * m)) ≃ ULift.{u} (Fin t) × ULift.{u} (Fin m) :=
    (Equiv.ulift.trans finProdFinEquiv.symm).trans
      (Equiv.prodCongr Equiv.ulift.symm Equiv.ulift.symm)
  obtain ⟨act, hlin, Y, hopen, ⟨χ, hχaff, hact⟩, hrange, hpoint⟩ :=
    exists_blockTorsor (K := K) e
  letI := act
  -- the quotient is proper over the base
  have hP : P.hom = Proj.toSpecCoeff A := by
    rw [Proj.toSpecCoeff_def]
    rfl
  have : Algebra.IsIntegral K (A 0) := by
    refine Algebra.isIntegral_of_surjective fun a => ?_
    refine ⟨ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin m)) K a, ?_⟩
    exact (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin m)) K).symm_apply_apply a
  have hproper : IsProper P.hom := by
    rw [hP]
    infer_instance
  have key : ∀ (Q : MorphismProperty Scheme.{u}) [Q.IsMultiplicative]
      [Q.IsStableUnderBaseChange], Q P.hom → Q (∏ᶜ factors).hom := by
    intro Q _ _ h
    have : (MorphismProperty.overObj (X := S) Q).IsClosedUnderLimitsOfShape
        (Discrete (ULift.{u} (Fin t))) := by
      have : (MorphismProperty.overObj (X := S) Q).IsClosedUnderLimitsOfShape
          (Discrete (Fin t)) := inferInstance
      exact ObjectProperty.IsClosedUnderLimitsOfShape.of_equivalence
        (Discrete.equivalence Equiv.ulift.symm)
    exact ObjectProperty.prop_limit (P := MorphismProperty.overObj (X := S) Q)
      (Discrete.functor factors) fun _ => h
  have hsep : IsSeparated (∏ᶜ factors).hom := key @IsSeparated (inferInstance : IsSeparated P.hom)
  have hft : LocallyOfFiniteType (∏ᶜ factors).hom :=
    key @LocallyOfFiniteType (inferInstance : LocallyOfFiniteType P.hom)
  have hqc : QuasiCompact (∏ᶜ factors).hom :=
    key @QuasiCompact (inferInstance : QuasiCompact P.hom)
  -- codimension of the complement of the locus of nonzero blocks
  have hcodim : topologicalKrullDim
      ((Set.range Y.eps.left)ᶜ : Set (AffineSpace (ULift.{u} (Fin (t * m))) S)) +
      (m : WithBot ℕ∞) ≤ ((t * m : ℕ) : WithBot ℕ∞) := by
    let Z (i : ULift.{u} (Fin t)) : Set (AffineSpace (ULift.{u} (Fin (t * m))) S) :=
      ⋂ j, ((AffineSpace (ULift.{u} (Fin (t * m))) S).basicOpen
        (AffineSpace.coord S (e.symm (i, j))) :
          Set (AffineSpace (ULift.{u} (Fin (t * m))) S))ᶜ
    have hcompl : (Set.range Y.eps.left)ᶜ = ⋃ i ∈ Finset.univ, Z i := by
      ext p
      simp only [Z, Set.mem_compl_iff, hrange, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion,
        Set.mem_iInter, not_forall, not_exists, SetLike.mem_coe]
      exact Iff.rfl
    have hclosed : ∀ i, IsClosed (Z i) := fun i =>
      isClosed_iInter fun j => (Scheme.basicOpen _ _).2.isClosed_compl
    rw [hcompl]
    rcases Nat.eq_zero_or_pos t with ht | ht
    · have : IsEmpty (ULift.{u} (Fin t)) := by
        subst ht
        infer_instance
      have h0 := Stacks.topologicalKrullDim_biUnion_le Finset.univ hclosed (c := ⊥)
        (fun i => isEmptyElim i)
      rw [le_bot_iff] at h0
      rw [h0, WithBot.bot_add]
      exact bot_le
    · have h1 := Stacks.topologicalKrullDim_biUnion_le Finset.univ hclosed
        (c := ((t * m - m : ℕ) : WithBot ℕ∞)) (fun i _ => by
          have h2 := topologicalKrullDim_coordinate_vanishing_le (K := K)
            (n := ULift.{u} (Fin (t * m))) (κ := ULift.{u} (Fin m)) (fun j => e.symm (i, j))
            (fun _ _ h => congrArg Prod.snd (e.symm.injective h))
          simpa only [Nat.card_ulift, Nat.card_fin] using h2)
      refine (add_le_add_left h1 _).trans ?_
      rw [← Nat.cast_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m ht)]
  let a : EdidinGrahamGoodPair T m :=
    { dimension := t * m
      action := act
      linear := hlin
      quotient := ∏ᶜ factors
      separated := hsep
      finiteType := hft
      quasiCompact := hqc
      openTorsor := Y
      isOpen := hopen
      codimension := hcodim }
  refine ⟨a, Iso.refl _, e, rfl, ?_, hrange, ?_⟩
  · intro R _ _ g v i j x gi gi'
    refine (hact _ g v (e.symm (i, j))).trans ?_
    rw [Equiv.apply_symm_apply, hχaff]
  · intro R _ _ w i base f
    obtain ⟨hcover, hblock⟩ := hpoint _ w i
    let s (j : ULift.{u} (Fin m)) :=
      (w ≫ Y.eps).left.appTop (AffineSpace.coord S (e.symm (i, j)))
    have hf : (HomogeneousIdeal.irrelevant A).toIdeal.map f = ⊤ := by
      have h1 : f ∘ MvPolynomial.X = s := funext fun j => MvPolynomial.eval₂Hom_X' _ _ j
      rw [MvPolynomial.irrelevant_eq_span_X, Ideal.map_span, ← Set.range_comp, h1]
      have : IsAffine ((Spec (CommRingCat.of R)).asOver S).left :=
        inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
      refine ((isAffineOpen_top _).iSup_basicOpen_eq_self_iff (s := Set.range s)).mp ?_
      rw [iSup_range' (fun g => ((Spec (CommRingCat.of R)).asOver S).left.basicOpen g) s]
      exact hcover
    refine ⟨hf, ?_⟩
    have h2 := (isBlockMap_fromOfGlobalSections _ s hf).unique hcover hblock
    change (w ≫ Y.π ≫ 𝟙 _ ≫ Pi.π factors i).left = _
    rw [Category.id_comp]
    exact h2.symm

end HodgeAtoms.Stack
