module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.difference_class_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.relative_diagonal_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pair_cube
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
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

/-- For evaluation over a change of base, the target difference class is the
source difference precomposed with cotangent descent on the test point. -/
theorem traceKernel_target_difference_factor
    {W₁ W₂ : StackInGroupoids.{u}} {S T T' : Scheme.{u}} {i : T ⟶ T'}
    (hi : IsSquareZeroThickening i)
    (hW₁ : IsDeligneMumford W₁) (hW₂ : IsDeligneMumford W₂)
    (q₁ : StackInGroupoids.Hom W₁ (schemeStack S)) (hq₁ : HasSeparatedUnramifiedDiagonal q₁)
    (hD₁ : IsDeligneMumford (twoFibreProductStack q₁ q₁))
    (q₂ : StackInGroupoids.Hom W₂ (schemeStack T')) (hq₂ : HasSeparatedUnramifiedDiagonal q₂)
    (hD₂ : IsDeligneMumford (twoFibreProductStack q₂ q₂))
    (m : W₂.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor)
    (v : Rep T' ⟶ Rep S) (e : m ≫ q₁ ≅ q₂ ≫ v)
    (t : Rep T ⟶ W₁.toSchPseudofunctor) (k₁ : Rep T' ⟶ (twoFibreProductStack q₁ q₁).toSchPseudofunctor)
    (σ₁ : t ≫ StackDiagonal q₁ ≅ schemeStackMap i ≫ k₁)
    (s : Rep T ⟶ W₂.toSchPseudofunctor) (k₂ : Rep T' ⟶ (twoFibreProductStack q₂ q₂).toSchPseudofunctor)
    (σ₂ : s ≫ StackDiagonal q₂ ≅ schemeStackMap i ≫ k₂)
    (Θ : s ≫ m ≅ schemeStackMap (𝟙 T) ≫ t)
    (ht : ∀ (x y : Rep T ⟶ W₁.toSchPseudofunctor) (μ ν : x ⟶ y), μ = ν)
    (hf : (k₂ ≫ Fst q₂) ≫ m ≅ schemeStackMap (𝟙 T') ≫ k₁ ≫ Fst q₁)
    (hs : (k₂ ≫ Snd q₂) ≫ m ≅ schemeStackMap (𝟙 T') ≫ k₁ ≫ Snd q₁)
    (C₁ : RelativeDmCotangentPresentation (X := W₁) (S := schemeStack S) q₁)
    (C₂ : RelativeDmCotangentPresentation (X := W₂) (S := schemeStack T') q₂)
    (A₁ : RelativeDmCotangentPresentation (X := W₁) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁))
    (A₂ : RelativeDmCotangentPresentation (X := W₂) (S := twoFibreProductStack q₂ q₂) (StackDiagonal q₂))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (ModuleSheaves W₁)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves W₂)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    :
    let hS := SchemeDM S
    let hV := SchemeDM T'
    let L := dmEtaleCotangentComplex q₁ hW₁ hS
    let L' := dmEtaleCotangentComplex q₂ hW₂ hV
    let K := (dmStackDerivedPullback t hW₁ (SchemeDM T)).obj L
    let K' := (dmStackDerivedPullback s hW₂ (SchemeDM T)).obj L'
    let J := cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i)
    let a := 𝟙 T
    let f :=
        (dmDerivedPullbackCompIso (X := W₁) (Y := schemeStack T) (Z := schemeStack T) t (schemeStackMap a) hW₁ (SchemeDM T) (SchemeDM T)).inv.app
          (dmEtaleCotangentComplex q₁ hW₁ hS) ≫
        (dmEtaleDerivedTwoMorphism (X := W₁) (Y := schemeStack T) hW₁ (SchemeDM T) Θ).inv.app (dmEtaleCotangentComplex q₁ hW₁ hS) ≫
        (dmDerivedPullbackCompIso (X := W₁) (Y := W₂) (Z := schemeStack T) m s hW₁ hW₂ (SchemeDM T)).hom.app
          (dmEtaleCotangentComplex q₁ hW₁ hS) ≫
        (dmStackDerivedPullback (X := W₂) (X' := schemeStack T) s hW₂ (SchemeDM T)).map
          ((dmStackDerivedPullback m hW₁ hW₂).map (dmCotangentPresentationIso (X := W₁) (S := (schemeStack S)) hW₁ hS q₁ C₁).hom ≫
            (RelativeDmCotangentDescent (X := W₁) (S := (schemeStack S)) (X' := W₂) (S' := (schemeStack T')) hW₁ hW₂ hS.isAlgebraicStack hV.isAlgebraicStack
              q₁ q₂ m v e C₁ C₂).val ≫ (dmCotangentPresentationIso (X := W₂) (S := (schemeStack T')) hW₂ hV q₂ C₂).inv)
    ∀ (hK : K.IsLE 0)
      (hΔ : ((dmStackDerivedPullback t hW₁ (SchemeDM T)).obj
        (dmEtaleCotangentComplex (X := W₁) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁) hW₁ hD₁)).IsLE (-1)),
      ∀ (hK' : K'.IsLE 0)
        (hΔ' : ((dmStackDerivedPullback s hW₂ (SchemeDM T)).obj
          (dmEtaleCotangentComplex (X := W₂) (S := twoFibreProductStack q₂ q₂) (StackDiagonal q₂) hW₂ hD₂)).IsLE (-1)),
      squareZeroEtaleHomRestriction hi hi (IsPushout.id_vert i).w.symm (Iso.refl _) 0
        (derivedCotangentDifferenceTransport K _ hK hΔ
          (dmEtaleTestDiagonalHomologyIso hW₁ hS q₁ hq₁ hD₁ t) J
          (dmSquareZeroCotangentMap (X := W₁) (S := twoFibreProductStack q₁ q₁) hW₁ hD₁ i (StackDiagonal q₁) t k₁ σ₁ A₁ B ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
          (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
            (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom))
          = f ≫ derivedCotangentDifferenceTransport K' _ hK' hΔ'
          (dmEtaleTestDiagonalHomologyIso hW₂ hV q₂ hq₂ hD₂ s) J
          (dmSquareZeroCotangentMap (X := W₂) (S := twoFibreProductStack q₂ q₂) hW₂ hD₂ i (StackDiagonal q₂) s k₂ σ₂ A₂ B ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
          (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
            (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom) := by
  intro hS hV L L' K K' J a f hK hΔ hK' hΔ'
  let w := (IsPushout.id_vert i).w.symm
  have ew : (schemeStackMap (𝟙 T) ≫ schemeStackMap i : Rep T ⟶ Rep T') =
      schemeStackMap i ≫ schemeStackMap (𝟙 T') :=
    (schemeStackMap_comp_eq _ _).symm.trans
      ((congrArg (fun k : T ⟶ T' => schemeStackMap k) w).trans (schemeStackMap_comp_eq _ _))
  obtain ⟨n,c,c',εq,H,H'⟩ := exists_relativeDiagonalSquare q₁ q₂ m v e
  obtain ⟨β,hβ⟩ := affineObstruction_pair_cube q₁ ht εq (eqToIso ew) σ₁ σ₂ Θ
    ((α_ k₂ n _) ≪≫ Bicategory.whiskerLeftIso k₂ c ≪≫ (α_ k₂ _ m).symm ≪≫ hf ≪≫ (α_ _ k₁ _).symm)
    ((α_ k₂ n _) ≪≫ Bicategory.whiskerLeftIso k₂ c' ≪≫ (α_ k₂ _ m).symm ≪≫ hs ≪≫ (α_ _ k₁ _).symm)
  have hP := (derivedPullbackTopHomology_isIso (schemeMapToEtaleRingedTopos (𝟙 T)) K 0 hK).choose
  refine affineObstruction_difference_factor hW₁ hS hW₂ hV q₁ hq₁ hD₁ q₂ hq₂ hD₂ m v e
    n c c' εq H H' hi hi w ew t k₁ σ₁ s k₂ σ₂ Θ β hβ C₁ C₂ A₁ A₂ B B hK hP hK'
    f (𝟙 K) (𝟙 K') (Iso.refl _) ?_ hΔ hΔ'
    (dmEtaleTestDiagonalHomologyIso hW₁ hS q₁ hq₁ hD₁ t) ?_
    (dmEtaleTestDiagonalHomologyIso hW₂ hV q₂ hq₂ hD₂ s) ?_
  · erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · erw [CategoryTheory.Functor.map_id, Category.id_comp]
  · erw [CategoryTheory.Functor.map_id, Category.id_comp]

end HodgeAtoms.Stack
