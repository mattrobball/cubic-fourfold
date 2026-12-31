module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.difference_class_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.diagonal_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.cotangent_map_ring_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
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


set_option backward.isDefEq.respectTransparency false in
/-- On an étale test point the diagonal difference is the second projection
minus the first, evaluated in the ring of the thickening. -/
theorem traceKernel_etale_diagonal_generator
    {W V : StackInGroupoids.{u}} (hW : IsDeligneMumford W) (hV : IsDeligneMumford V)
    (q : StackInGroupoids.Hom W V) (hq : HasSeparatedUnramifiedDiagonal q)
    (hD : IsDeligneMumford (twoFibreProductStack q q))
    {T T' : Scheme.{u}} (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (t : Rep T ⟶ W.toSchPseudofunctor)
    (k : Rep T' ⟶ (twoFibreProductStack q q).toSchPseudofunctor)
    (σ : t ≫ StackDiagonal q ≅ schemeStackMap i ≫ k)
    (A : RelativeDmCotangentPresentation (X := W) (S := twoFibreProductStack q q) (StackDiagonal q))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (ModuleSheaves W)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))] :
    let D := twoFibreProductStack q q
    let δ : StackInGroupoids.Hom W D := StackDiagonal q
    let idW : W.toSchPseudofunctor ⟶ W.toSchPseudofunctor := 𝟙 _
    let H := (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u})
      (F := W.toSchPseudofunctor) (G := V.toSchPseudofunctor) (H := W.toSchPseudofunctor)
      q q W.toSchPseudofunctor).1 idW idW (Iso.refl (idW ≫ q))
    let l := dmEtaleStructureSection hW hD δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q)
      H.choose_spec.choose
    let r := dmEtaleStructureSection hW hD δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q)
      H.choose_spec.choose_spec.choose
    let f := inducedEtaleRingedToposMorphism q hV hW
    let φ := f.structureMap
    let g := inducedEtaleRingedToposMorphism t hW (SchemeDM T)
    let I := schemeMapToEtaleRingedTopos i
    let sq := (ringedToposIsoSymm (etaleRingedToposCompositionIso δ t hD hW (SchemeDM T))).trans
      ((etaleRingedToposTwoCellIso hD (SchemeDM T) σ).trans
        (etaleRingedToposCompositionIso k (schemeStackMap i) hD (SchemeDM T') (SchemeDM T)))
    let base := RingedToposMorphism.squareBaseRingMap
      (inducedEtaleRingedToposMorphism δ hD hW) I
      (inducedEtaleRingedToposMorphism k hD (SchemeDM T')) g sq
    let Q := cotangentKernelInQuotientRing.{u+1} I.structureMap
    let hs := (squareZeroEtaleQuotient i hi).1
    let hz := (squareZeroEtaleQuotient i hi).2
    let m := (cotangentSquareZeroKernel_existsUnique I.structureMap hs hz).exists.choose
    let L := cotangentCochainComplexOfSheafMap.{u+1} φ
    let F := (DerivedCategory.homologyFunctorFactors _ 0).app L
    let P₀ := derivedPullbackTopHomologyIso g (dmEtaleCotangentComplex q hW hV) 0
      (ringedToposCotangentComplex_isLE f)
    let h₀ := (derivedPullbackTopHomology_isIso g (dmEtaleCotangentComplex q hW hV) 0
      (ringedToposCotangentComplex_isLE f)).choose
    let h₁ := (derivedPullbackTopHomology_isIso g (dmEtaleCotangentComplex δ hW hD) (-1)
      (dmEtaleDiagonalCotangent_isLE hW q hq hD)).choose
    let diff := derivedCotangentDifferenceTransport _ _ h₀ h₁
      (dmEtaleTestDiagonalHomologyIso hW hV q hq hD t) Q
      (dmSquareZeroCotangentMap hW hD i δ t k σ A B ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app (dmEtaleCotangentComplex (schemeStackMap i)
          (SchemeDM T) (SchemeDM T')) ≫ (cotangentSquareZeroQuotientTruncation I.structureMap hs hz).hom)
    let v := P₀.inv ≫ homologyToSingleAddEquiv _ 0 h₀ Q diff
    ∀ {Z U} (p : (g.geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj Z))).obj.obj (op U))
      (b : (structureSheafCommRing W.toSchPseudofunctor).obj.obj (op Z)),
    ∃ z : (L.cycles 0).val.obj (op Z),
      (L.iCycles 0).val.app (op Z) z =
        (((AlgebraicTopology.alternatingFaceMapComplex (ModuleSheaves W)).obj
          (cotangentSimplicialModuleOfSheafMap.{u+1} φ)).extendXIso ComplexShape.embeddingDownNat
            (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv.val.app (op Z)
              (cotangentSheafGenerator φ 0 Z (MvPolynomial.X b)) ∧
      (m.val.app (op U)).hom ((v.val.app (op U)).hom (modulePullbackPointValue g _ p
        ((F.inv.val.app (op Z)).hom (((L.homologyπ 0).val.app (op Z)).hom z)))) =
        cotangentPulledBackRingSections g.geometric base.1 p (r.hom.app (op Z) b) -
          cotangentPulledBackRingSections g.geometric base.1 p (l.hom.app (op Z) b) := by
  intro D δ idW H l r f φ g I sq base Q hs hz m L F P₀ h₀ h₁ diff v Z U p b
  dsimp only [v, diff]
  rw [dmSquareZeroCotangentMap_eq_ringedToposCotangentBaseChange,
    ringedToposCotangentBaseChange_def, dmEtaleTestDiagonalHomologyIso_def]
  dsimp only
  rw [dmEtaleDiagonalHomologyIso_def]
  exact traceKernel_diagonal_generator φ l r (inducedEtaleRingedToposMorphism δ hD hW).structureMap
    (dmEtaleStructureSection_comp_structureMap hW hD δ _ _)
    (dmEtaleStructureSection_comp_structureMap hW hD δ _ _)
    I.structureMap g base.1 base.2 _ (dmEtaleDiagonalHomology_existsUnique hW hV q hq hD).exists.choose_spec
    (ringedToposCotangentComplex_isLE f) (dmEtaleDiagonalCotangent_isLE hW q hq hD)
    hs hz (cotangentSquareZeroQuotient_isLE_neg_one _ hs hz) p b

end HodgeAtoms.Stack
