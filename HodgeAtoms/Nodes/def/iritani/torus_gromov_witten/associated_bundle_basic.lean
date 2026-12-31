module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
public import HodgeAtoms.Nodes.over_tensor_is_pullback
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.good_pair_nonempty
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
public import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Smoothness
public import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Topological
public import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Reduced
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GenericQuotientFlat

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor" r => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

private lemma stdPair_E_nonempty_zero (r : ℕ) (v d : ℤ) (hc : d - v < ((0 : ℕ) : ℤ)) :
    Nonempty (Stack.mkStandardStablePair (k := ℂ) (r := r) v d 0 hc).pair.torsorObject.E.left := by
  classical
  let h := Stack.edidinGrahamStandardPair_geometry (K := ℂ) r (max 0 1) (by omega)
  let a₀ : Stack.EdidinGrahamGoodPair (GTor r).X (max 0 1) := Classical.choose h
  letI : ModObj (M := (GTor r).X)
      (Over.mk ((AffineSpace (ULift.{0} (Fin a₀.dimension)) S) ↘ S)) := a₀.action
  change Nonempty a₀.openTorsor.E.left
  have hspec := Classical.choose_spec h
  obtain ⟨classifying, hclass, e, coords, hdim, hact, hrange, hproj, hline⟩ := hspec
  let n : Type := ULift.{0} (Fin a₀.dimension)
  let X : Over S := Over.mk ((AffineSpace n S) ↘ S)
  let z : ComplexPoint X :=
    (AlgebraicGeometry.ComplexPoint.affineSpaceEquiv n).symm (fun _ => (1 : ℂ))
  have hcoord : ∀ k : n, z.underlying ∈ (AffineSpace n S).basicOpen (AffineSpace.coord S k) := by
    intro k
    have hz_top : z ∈ AlgebraicGeometry.Point.overOpen (⊤ : X.left.Opens) := trivial
    have hmem := AlgebraicGeometry.Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero
      (X := X) (U := ⊤) (AffineSpace.coord S k) z hz_top
    refine hmem.mpr ?_
    rw [AlgebraicGeometry.ComplexPoint.evaluate_top_eq_appTop]
    have hzapply : (AlgebraicGeometry.ComplexPoint.affineSpaceEquiv n z) k = (1 : ℂ) := by
      dsimp only [z]
      rw [Equiv.apply_symm_apply]
    have happ := AlgebraicGeometry.ComplexPoint.affineSpaceEquiv_apply n z k
    rw [hzapply] at happ
    exact happ.symm ▸ one_ne_zero
  have hzrange : z.underlying ∈ Set.range a₀.openTorsor.eps.left := by
    rw [hrange]
    intro i
    let j : ULift.{0} (Fin (max 0 1)) := ⟨⟨0, by decide⟩⟩
    refine ⟨j, ?_⟩
    exact hcoord (coords.symm (i, j))
  obtain ⟨p, hp⟩ := hzrange
  exact ⟨p⟩

private lemma stdPair_E_nonempty {r : ℕ} (v d : ℤ) (c : ℕ)
    (hc : d - v < (c : ℤ)) :
    Nonempty (Stack.mkStandardStablePair (k := ℂ) (r := r) v d c hc).pair.torsorObject.E.left := by
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · subst c
    exact stdPair_E_nonempty_zero r v d hc
  · have h := Stack.edidinGrahamGoodPair_openTorsor_nonempty (K := ℂ) (t := r) hcpos
      (Stack.mkStandardStablePair (k := ℂ) (r := r) v d c hc).pair
    simpa [Stack.EdidinGrahamGoodPair.torsorObject] using h

/-- For an algebraic associated bundle `Y → B` for a smooth projective complex `V` and the
standard stable pair, `Y → B` is smooth and proper, `Y` is locally noetherian, and `Y` is
locally of finite type over `ℂ`. -/
theorem torusBorelAssociatedBundle_basic_properties
    {r : ℕ} (V : SmoothProjectiveComplexVariety)
    [ModObj (GTor r).X V.over]
    {v d : ℤ} {c : ℕ} (hc : d - v < (c : ℤ))
    (a : Stack.EdidinGrahamStablePair (K := ℂ) r v d)
    (ha : a = Stack.mkStandardStablePair (k := ℂ) (r := r) v d c hc)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ V.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hY : IsAlgebraicAssociatedBundle
      (ModObj.smul (M := (GTor r).X) (X := a.pair.torsorObject.E))
      (ModObj.smul (M := (GTor r).X) (X := V.over))
      a.pair.torsorObject.π Y cover) :
    Smooth Y.hom ∧
    AlgebraicGeometry.IsProper Y.hom ∧
    AlgebraicGeometry.IsLocallyNoetherian Y.left ∧
    LocallyOfFiniteType ((Over.map a.pair.quotient.hom).obj Y).hom := by
  let B := a.pair.quotient
  let U := a.pair.torsorObject.E
  let π := a.pair.torsorObject.π
  have hT : Stack.IsFppfGTorsor (G := (GTor r).X) π := a.pair.torsorObject.isTorsor
  obtain ⟨hpbOver, -⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hY
  have hpb : IsPullback cover.left (fst U V.over).left Y.hom π.left :=
    hpbOver.map (Over.forget S)
  have hpbTensor : IsPullback (fst U V.over).left (snd U V.over).left U.hom V.over.hom :=
    isPullback_overTensor U V.over
  have hSmoothFst : Smooth (fst U V.over).left :=
    MorphismProperty.of_isPullback (P := @Smooth) hpbTensor.flip inferInstance
  have hProperFst : AlgebraicGeometry.IsProper (fst U V.over).left :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsProper) hpbTensor.flip inferInstance
  have hSmoothPull : Smooth (pullback.snd Y.hom π.left) := by
    rw [← hpb.isoPullback_inv_snd]
    infer_instance
  have hProperPull : AlgebraicGeometry.IsProper (pullback.snd Y.hom π.left) := by
    rw [← hpb.isoPullback_inv_snd]
    infer_instance
  have hR : Presieve.singleton π.left ∈ Scheme.fppfPrecoverage B.left :=
    Scheme.Hom.singleton_mem_fppfPrecoverage π.left
  have hSmooth : Smooth Y.hom := by
    refine (CategoryTheory.MorphismProperty.IsLocalAtTarget.iff_of_forall_pullbackSnd
      (P := @Smooth) hR).2 ?_
    intro U' g inst hg
    cases hg
    exact hSmoothPull
  have hProper : AlgebraicGeometry.IsProper Y.hom := by
    refine (CategoryTheory.MorphismProperty.IsLocalAtTarget.iff_of_forall_pullbackSnd
      (P := @AlgebraicGeometry.IsProper) hR).2 ?_
    intro U' g inst hg
    cases hg
    exact hProperPull
  have hLfpY : LocallyOfFinitePresentation Y.hom :=
    @AlgebraicGeometry.instLocallyOfFinitePresentationOfSmooth _ _ Y.hom hSmooth
  have hLftY : LocallyOfFiniteType Y.hom :=
    @AlgebraicGeometry.instLocallyOfFiniteTypeOfLocallyOfFinitePresentation _ _ Y.hom hLfpY
  have hLftB : LocallyOfFiniteType a.pair.quotient.hom := a.pair.finiteType
  haveI : LocallyOfFiniteType Y.hom := hLftY
  haveI : LocallyOfFiniteType a.pair.quotient.hom := hLftB
  have hLocB : AlgebraicGeometry.IsLocallyNoetherian a.pair.quotient.left :=
    LocallyOfFiniteType.isLocallyNoetherian a.pair.quotient.hom
  have hLocY : AlgebraicGeometry.IsLocallyNoetherian Y.left :=
    LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have hComp : LocallyOfFiniteType ((Over.map a.pair.quotient.hom).obj Y).hom := by
    change LocallyOfFiniteType (Y.hom ≫ a.pair.quotient.hom)
    infer_instance
  exact ⟨hSmooth, hProper, hLocY, hComp⟩

/-- For an algebraic associated bundle `Y → B` for a smooth projective complex `V` and the
standard stable pair, `Y` is integral. -/
theorem torusBorelAssociatedBundle_isIntegral
    {r : ℕ} (V : SmoothProjectiveComplexVariety)
    [ModObj (GTor r).X V.over]
    {v d : ℤ} {c : ℕ} (hc : d - v < (c : ℤ))
    (a : Stack.EdidinGrahamStablePair (K := ℂ) r v d)
    (ha : a = Stack.mkStandardStablePair (k := ℂ) (r := r) v d c hc)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ V.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hY : IsAlgebraicAssociatedBundle
      (ModObj.smul (M := (GTor r).X) (X := a.pair.torsorObject.E))
      (ModObj.smul (M := (GTor r).X) (X := V.over))
      a.pair.torsorObject.π Y cover) :
    AlgebraicGeometry.IsIntegral Y.left := by
  letI : ModObj (M := (GTor r).X)
      (Over.mk ((AffineSpace (ULift.{0} (Fin a.pair.dimension)) S) ↘ S)) := a.pair.action
  let U := a.pair.torsorObject.E
  let π := a.pair.torsorObject.π
  have hT : Stack.IsFppfGTorsor (G := (GTor r).X) π := a.pair.torsorObject.isTorsor
  obtain ⟨hpbOver, -⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hY
  have hpb : IsPullback cover.left (fst U V.over).left Y.hom π.left :=
    hpbOver.map (Over.forget S)
  have hU_nonempty : Nonempty U.left := by
    change Nonempty a.pair.openTorsor.E.left
    rw [ha]
    exact stdPair_E_nonempty v d c hc
  haveI : Nonempty a.pair.openTorsor.E.left := by
    change Nonempty U.left
    exact hU_nonempty
  have hU_int : IsIntegral U.left := by
    change IsIntegral a.pair.openTorsor.E.left
    haveI : IsIntegral (Over.mk
        ((AffineSpace (ULift.{0} (Fin a.pair.dimension)) S) ↘ S)).left := by
      change IsIntegral (AffineSpace (ULift.{0} (Fin a.pair.dimension)) S)
      infer_instance
    haveI : IsOpenImmersion a.pair.openTorsor.eps.left := a.pair.isOpen
    exact AlgebraicGeometry.isIntegral_of_isOpenImmersion a.pair.openTorsor.eps.left
  have hV_int : IsIntegral V.over.left := V.isIntegral
  let fU : U.left ⟶ S := U.hom
  let fV : V.over.left ⟶ S := V.over.hom
  have hUV_int : IsIntegral (U ⊗ V.over).left := by
    have hpbTensor : IsPullback (fst U V.over).left (snd U V.over).left U.hom V.over.hom :=
      isPullback_overTensor U V.over
    haveI : IsIntegral (pullback fU fV) :=
      Stacks.AlgebraicGeometry.GenericQuotientFlat.isIntegral_pullback_of_isAlgClosed fU fV
    exact AlgebraicGeometry.IsIntegral.of_isIso hpbTensor.isoPullback.symm.hom
  have hFlatCover : Flat cover.left :=
    MorphismProperty.of_isPullback (P := @Flat) hpb.flip hT.isFlat
  have hSurjCover : Surjective cover.left :=
    MorphismProperty.of_isPullback (P := @Surjective) hpb.flip hT.isSurjective
  have hRed : IsReduced Y.left :=
    Stacks.AlgebraicGeometry.isReduced_of_flat_of_surjective cover.left
  have hIrred : IrreducibleSpace Y.left := by
    have hcont : Continuous cover.left := cover.left.continuous
    have hsurj : Function.Surjective cover.left := hSurjCover.surj
    exact hsurj.irreducibleSpace hcont
  exact AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced Y.left

end HodgeAtoms
