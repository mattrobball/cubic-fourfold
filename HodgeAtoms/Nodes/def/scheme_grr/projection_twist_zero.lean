module

public meta import HodgeAtoms.Blueprint.Attr

public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistByInvertible
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.PullbackPushforwardAdjunction

import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.TwistedInverseImageStructureSheaf
import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentSinglePushforwardSpelling
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaPerfect
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaLocalStrictlyPerfect
import StacksFrontier.AlgebraicGeometry.DerivedQCoh.StructureSheafAsADerivedUnit
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AssociatedSheafComparison
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceProper
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver derivedPushforwardModules)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open Stacks.Cohomology.PerfectComplexes (IsPerfect)

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Projection formula at twist zero on projective space**: for `π : ℙⁿ_T ⟶ T` and
perfect `E ∈ D(𝒪_T)`, `Rπ_*(Lπ^*E ⊗^𝐋 𝒪(0)[0]) ≅ E`. The derived pushforward of
`𝒪(0)[0]` is `𝒪_T[0]` for every `n`, the projection formula (Stacks 0B54) moves `E`
outside, and the left unit law for `⊗^𝐋` cancels `𝒪_T[0]`. -/
@[blueprint "def.scheme_grr.projection_twist_zero"]
theorem projectionTwistZero (T : Scheme.{u}) (n : ℕ) (E : DerivedCategory T.Modules)
    (hE : IsPerfect (X := T.toRingedSpace) E) :
    let π := projectiveSpaceOver n T ↘ T
    Nonempty ((derivedPushforwardModules π).obj
      (derivedTwist ((derivedPullback π.toLRSHom.toShHom).obj E) (twistOver n T 0)) ≅ E) := by
  -- Sheafification instances for the two underlying ringed spaces.
  haveI : HasSheafify (Opens.grothendieckTopology (projectiveSpaceOver n T).toRingedSpace.carrier)
      AddCommGrpCat.{u} :=
    Stacks.AssociatedSheaf.hasModuleSheafify _
  haveI : (Opens.grothendieckTopology (projectiveSpaceOver n T).toRingedSpace.carrier).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
    Stacks.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective _
  haveI : HasSheafify (Opens.grothendieckTopology T.toRingedSpace.carrier) AddCommGrpCat.{u} :=
    Stacks.AssociatedSheaf.hasModuleSheafify _
  haveI : (Opens.grothendieckTopology T.toRingedSpace.carrier).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
    Stacks.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective _
  -- `Rπ_*(𝒪(0)[0]) ≅ 𝒪_T[0]` at the standard model, for every `n`: for `n = m + 1`
  -- this is the any-model statement at the standard universe; for `n = 0` it is the
  -- homology computation for the structure sheaf along the isomorphism `ℙ⁰_T ⟶ T`,
  -- read at the standard model, precomposed with `𝒪(0) ≅ 𝒪`.
  have hRfDual :
      (Stacks.Duality.derivedPushforward (projectiveSpaceOver n T ↘ T)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (twistOver n T 0)) ≅
        (DerivedCategory.singleFunctor T.Modules 0).obj (SheafOfModules.unit T.ringCatSheaf) := by
    cases n with
    | zero =>
      have ht := Stacks.Duality.nonempty_homology_derivedPushforward_iso_rightDerived.{u + 1}
        (projectiveSpaceOver 0 T ↘ T)
        (SheafOfModules.unit (projectiveSpaceOver 0 T).ringCatSheaf)
      have hK : ∀ j : ℤ, j ≠ 0 → IsZero ((DerivedCategory.homologyFunctor T.Modules j).obj
          ((Stacks.Duality.derivedPushforward (projectiveSpaceOver 0 T ↘ T)).obj
            ((DerivedCategory.singleFunctor _ 0).obj
              (SheafOfModules.unit (projectiveSpaceOver 0 T).ringCatSheaf)))) := by
        intro j hj
        rcases lt_or_gt_of_ne hj with hj | hj
        · exact Stacks.Duality.isZero_homology_derivedPushforward_of_neg _ _ j hj
        · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj.le
          obtain ⟨t⟩ := ht k
          exact IsZero.of_iso
            (Stacks.Cohomology.Affine.HigherDirectImage.isZero_rightDerivedNat_pushforward_of_isAffineHom
              _ _ k (by exact_mod_cast hj)) t
      have wUnit0 :
          Nonempty ((Stacks.Duality.derivedPushforward (projectiveSpaceOver 0 T ↘ T)).obj
              ((DerivedCategory.singleFunctor _ 0).obj
                (SheafOfModules.unit (projectiveSpaceOver 0 T).ringCatSheaf)) ≅
            (DerivedCategory.singleFunctor T.Modules 0).obj
              (SheafOfModules.unit T.ringCatSheaf)) := by
        obtain ⟨e⟩ := DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero _ 0 hK
        obtain ⟨t⟩ := ht 0
        exact ⟨e ≪≫ (DerivedCategory.singleFunctor T.Modules 0).mapIso (t ≪≫
          (Stacks.AlgebraicGeometry.DerivedPushforward.pushforwardRightDerivedZeroIso _).app _ ≪≫
            Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.pushforwardUnitIso 0 T)⟩
      exact (Stacks.Duality.derivedPushforward _).mapIso
          ((DerivedCategory.singleFunctor _ 0).mapIso
            (Stacks.AlgebraicGeometry.ProjTwistTensorPow.twistZeroIsoUnit 0 T)) ≪≫ wUnit0.some
    | succ m =>
      exact (Stacks.Duality.ProjectiveSpace.nonempty_derivedPushforward_twistOver_zero_iso m T).some
  have hRf :
      (derivedPushforwardModules (projectiveSpaceOver n T ↘ T)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (twistOver n T 0)) ≅
        (DerivedCategory.singleFunctor T.Modules 0).obj (SheafOfModules.unit T.ringCatSheaf) :=
    hRfDual
  have hRfCoh :
      (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
          (projectiveSpaceOver n T ↘ T).toLRSHom.toShHom).obj
          ((DerivedCategory.singleFunctor _ 0).obj (twistOver n T 0)) ≅
        (DerivedCategory.singleFunctor T.Modules 0).obj (SheafOfModules.unit T.ringCatSheaf) :=
    hRfDual
  -- The projection formula at `𝒪(0)[0]` and the perfect complex `E`.
  have hE' : AlgebraicGeometry.RingedSpace.IsPerfect E := hE
  have hPF :
      CategoryTheory.IsIso (Stacks.Cohomology.DerivedProjectionFormula.projectionFormulaMap
        (projectiveSpaceOver n T ↘ T).toLRSHom.toShHom
        ((DerivedCategory.singleFunctor _ 0).obj (twistOver n T 0)) E) :=
    Stacks.Cohomology.ProjectionFormulaPerfect.isIso_projectionFormulaMap_of_isPerfect _ _ _ hE'
  -- Symmetry of the derived tensor product on projective space.
  have hBraid :
      ((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
          (projectiveSpaceOver n T).toRingedSpace.sheaf).obj
          ((DerivedCategory.singleFunctor _ 0).obj (twistOver n T 0))).obj
          ((derivedPullback (projectiveSpaceOver n T ↘ T).toLRSHom.toShHom).obj E) ≅
        ((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
          (projectiveSpaceOver n T).toRingedSpace.sheaf).obj
          ((derivedPullback (projectiveSpaceOver n T ↘ T).toLRSHom.toShHom).obj E)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (twistOver n T 0)) :=
    Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.braidingIso
      (Stacks.RingedSpace.toRingedSite (projectiveSpaceOver n T).toRingedSpace)
      (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
        (projectiveSpaceOver n T).toRingedSpace.sheaf) _ _
  -- Assemble: symmetry, projection formula, `Rπ_*𝒪(0)[0] ≅ 𝒪_T[0]`, left unit law.
  refine ⟨?_⟩
  exact (derivedPushforwardModules (projectiveSpaceOver n T ↘ T)).mapIso hBraid.symm ≪≫
    (CategoryTheory.asIso (Stacks.Cohomology.DerivedProjectionFormula.projectionFormulaMap
      (projectiveSpaceOver n T ↘ T).toLRSHom.toShHom
      ((DerivedCategory.singleFunctor _ 0).obj (twistOver n T 0)) E)).symm ≪≫
    ((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
      T.toRingedSpace.sheaf).mapIso hRfCoh).app E ≪≫
    Stacks.RingedSpace.derivedTensorLeftUnitIso T.toRingedSpace E

end HodgeAtoms.SchemeGRR
