module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.difference_class_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pair_endpoints
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.identity_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_pair_surjective
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p
set_option hygiene false in
set_option quotPrecheck false in
local notation "Fst" q:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
set_option hygiene false in
set_option quotPrecheck false in
local notation "Snd" q:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

open CategoryTheory.Limits
open HodgeAtoms.Nodes.«def».c.square_zero_thickening

/-- Realize any degree-zero map on the relative cotangent of a base change
as a diagonal difference starting at a specified section. -/
theorem affineObstruction_diagonal_witness
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h') :
    let Y := twoFibreProductStack (X := X) (Y := S) (Z := schemeStack T') p h'
    let q : StackInGroupoids.Hom Y (schemeStack T') :=
      TauCeti.Stack.twoFiberProduct.snd.{u+1,u} p h'
    let t := (squareZeroBaseChangedPoint i p g h' γ).1
    let D := twoFibreProductStack q q
    let hY := (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1
    let hq := (squareZeroBaseChange_isDeligneMumford hX hS p hp h').2
    ∀ (r : Rep T' ⟶ Y.toSchPseudofunctor), (t ≅ schemeStackMap i ≫ r) →
      (r ≫ q ≅ 𝟙 (Rep T')) →
      ∀ (hD : IsDeligneMumford D)
      (A : RelativeDmCotangentPresentation (X := Y) (S := D) (StackDiagonal q))
      (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
      [HasDerivedCategory.{u+1} (ModuleSheaves Y)]
      [HasDerivedCategory.{u+1} (ModuleSheaves (schemeStack T))],
      let F := dmStackDerivedPullback t hY (SchemeDM T)
      let K := F.obj (dmEtaleCotangentComplex q hY (SchemeDM T'))
      let J := cotangentKernelInQuotientRing.{u+1} (EtaleStructureMap i)
      ∀ (hK : K.IsLE 0)
        (hΔ : (F.obj (dmEtaleCotangentComplex (X := Y) (S := D) (StackDiagonal q) hY hD)).IsLE (-1))
        (b : (dmStackDerivedPullback (schemeStackMap (𝟙 T)) (SchemeDM T) (SchemeDM T)).obj K ⟶
          (DerivedCategory.singleFunctor _ 0).obj J),
        ∃ (k : Rep T' ⟶ D.toSchPseudofunctor) (σ : t ≫ StackDiagonal q ≅ schemeStackMap i ≫ k),
          Nonempty (k ≫ Fst q ≅ r) ∧
          squareZeroEtaleHomRestriction hi hi (IsPushout.id_vert i).w.symm (Iso.refl _) 0
            (derivedCotangentDifferenceTransport K _ hK hΔ
              (dmEtaleTestDiagonalHomologyIso hY (SchemeDM T') q hq hD t) J
              (dmSquareZeroCotangentMap (X := Y) (S := D) hY hD i (StackDiagonal q) t k σ A B ≫
                (DerivedCategory.TStructure.t.truncGEπ (-1)).app
                  (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
                (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
                  (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom)) = b := by
  intro Y q t D hY hq r hr hs hD A B _ _ F K J hK hΔ b
  obtain ⟨d, hd⟩ := affineObstruction_identity_transport hi K hK b
  let E := derivedCotangentDifferenceTransport K _ hK hΔ
    (dmEtaleTestDiagonalHomologyIso hY (SchemeDM T') q hq hD t) J
  obtain ⟨y, hy⟩ := affineObstruction_pair_endpoints i p g h' γ r hr hs
  obtain ⟨x, hx⟩ := exists_squareZeroLiftPair_cotangentMap_eq hX hS i hi p hp g h' γ hD A B y (E.symm d)
  let H := squareZeroBaseChangedLiftPairSquare_exists i p g h' γ y x
  refine ⟨H.choose, H.choose_spec.choose, hy x, ?_⟩
  exact (congrArg (squareZeroEtaleHomRestriction hi hi (IsPushout.id_vert i).w.symm
    (K := K) (Iso.refl _) 0) ((congrArg E hx).trans (E.apply_symm_apply d))).trans hd

end HodgeAtoms.Stack
