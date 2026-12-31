module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.target_pointwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.diagonal_of_scheme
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

open HodgeAtoms.SchemeEtaleZariski
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W


open TauCeti.AlgebraicGeometry.Spaces
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

/-- A factorization of a chart differential by a diagonal difference class. -/
def traceKernel_target_comparison
    {Y S T T' : Scheme.{u}} (z : Y ⟶ S) {i : T ⟶ T'}
    (hi : IsSquareZeroThickening i)
    (u₀ : T ⟶ Y) (g₁ g₂ : T' ⟶ Y)
    (θ : (modulePullback _ _ (schemeMapToEtaleRingedTopos u₀)).obj
      (sheafDifferentialPair (EtaleStructureMap z)).1 ⟶ cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i)) : Prop :=
    let q₁ := schemeStackMap z
    ∀ R : Prop, (∀ (W₂ : StackInGroupoids.{u}) (hW₂ : IsDeligneMumford W₂)
    (q₂ : StackInGroupoids.Hom W₂ (schemeStack T')) (hq₂ : HasSeparatedUnramifiedDiagonal q₂)
    (hD₂ : IsDeligneMumford (twoFibreProductStack q₂ q₂))
    (m : W₂.toSchPseudofunctor ⟶ Rep Y)
    (v : Rep T' ⟶ Rep S) (e : m ≫ q₁ ≅ q₂ ≫ v)
    (s : Rep T ⟶ W₂.toSchPseudofunctor) (k₂ : Rep T' ⟶ (twoFibreProductStack q₂ q₂).toSchPseudofunctor)
    (σ₂ : s ≫ StackDiagonal q₂ ≅ schemeStackMap i ≫ k₂)
    (Θ : s ≫ m ≅ schemeStackMap (𝟙 T) ≫ schemeStackMap u₀)
    (C₁ : RelativeDmCotangentPresentation (X := (schemeStack Y)) (S := schemeStack S) q₁)
    (C₂ : RelativeDmCotangentPresentation (X := W₂) (S := schemeStack T') q₂)
    (A₁ : RelativeDmCotangentPresentation (X := (schemeStack Y)) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁))
    (A₂ : RelativeDmCotangentPresentation (X := W₂) (S := twoFibreProductStack q₂ q₂) (StackDiagonal q₂))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i)),
    (k₂ ≫ Fst q₂) ≫ m = schemeStackMap g₁ →
    (k₂ ≫ Snd q₂) ≫ m = schemeStackMap g₂ →
    let hW₁ : IsDeligneMumford (schemeStack Y) := SchemeDM Y
    let t : Rep T ⟶ Rep Y := schemeStackMap u₀
    let hS := SchemeDM S
    let hV := SchemeDM T'
    let L := dmEtaleCotangentComplex q₁ hW₁ hS
    let L' := dmEtaleCotangentComplex q₂ hW₂ hV
    let K := (dmStackDerivedPullback t hW₁ (SchemeDM T)).obj L
    let K' := (dmStackDerivedPullback s hW₂ (SchemeDM T)).obj L'
    let J := cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i)
    let a := 𝟙 T
    let f :=
        (dmDerivedPullbackCompIso (X := schemeStack Y) (Y := schemeStack T) (Z := schemeStack T) t (schemeStackMap a) hW₁ (SchemeDM T) (SchemeDM T)).inv.app
          (dmEtaleCotangentComplex q₁ hW₁ hS) ≫
        (dmEtaleDerivedTwoMorphism (X := schemeStack Y) (Y := schemeStack T) hW₁ (SchemeDM T) Θ).inv.app (dmEtaleCotangentComplex q₁ hW₁ hS) ≫
        (dmDerivedPullbackCompIso (X := schemeStack Y) (Y := W₂) (Z := schemeStack T) m s hW₁ hW₂ (SchemeDM T)).hom.app
          (dmEtaleCotangentComplex q₁ hW₁ hS) ≫
        (dmStackDerivedPullback (X := W₂) (X' := schemeStack T) s hW₂ (SchemeDM T)).map
          ((dmStackDerivedPullback m hW₁ hW₂).map (dmCotangentPresentationIso (X := schemeStack Y) (S := (schemeStack S)) hW₁ hS q₁ C₁).hom ≫
            (RelativeDmCotangentDescent (X := schemeStack Y) (S := (schemeStack S)) (X' := W₂) (S' := (schemeStack T')) hW₁ hW₂ hS.isAlgebraicStack hV.isAlgebraicStack
              q₁ q₂ m v e C₁ C₂).val ≫ (dmCotangentPresentationIso (X := W₂) (S := (schemeStack T')) hW₂ hV q₂ C₂).inv)
  let hT := SDM T
  let idCell : Cell(schemeStack T, schemeStack T;
      Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor,
      schemeStackMap (𝟙 T)) :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapId
      (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj T))).symm ≪≫
      eqToIso (congrArg algebraicSpaceStackMap (CategoryTheory.Functor.map_id AlgSpace.ofScheme T).symm)
    let ι := (dmDerivedPullbackIdentityIso (schemeStack T) hT).inv.app K ≫
      (dmEtaleDerivedTwoMorphism (X := schemeStack T) (Y := schemeStack T) hT hT idCell).hom.app K
    let φ := (inducedEtaleRingedToposMorphism q₁ hS hW₁).structureMap
    let g := inducedEtaleRingedToposMorphism t hW₁ (SchemeDM T)
    let I := schemeMapToEtaleRingedTopos i
    let Ω := (sheafDifferentialPair φ).1
    let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ).choose
    let G := ringedToposTotalLeftPullback _ _ g
      ∀ (hK' : K'.IsLE 0)
        (hΔ' : ((dmStackDerivedPullback s hW₂ (SchemeDM T)).obj
          (dmEtaleCotangentComplex (X := W₂) (S := twoFibreProductStack q₂ q₂) (StackDiagonal q₂) hW₂ hD₂)).IsLE (-1)),
      ι ≫ f ≫ derivedCotangentDifferenceTransport K' _ hK' hΔ'
          (dmEtaleTestDiagonalHomologyIso hW₂ hV q₂ hq₂ hD₂ s) J
          (dmSquareZeroCotangentMap (X := W₂) (S := twoFibreProductStack q₂ q₂) hW₂ hD₂ i (StackDiagonal q₂) s k₂ σ₂ A₂ B ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
          (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
            (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom) =
        (G.map α ≫ ringedToposSinglePullbackComparison g 0 Ω) ≫
          (DerivedCategory.singleFunctor _ 0).map θ → R) → R


theorem traceKernel_target_comparison_pointwise
    {Y S T T' : Scheme.{u}} (z : Y ⟶ S) {i : T ⟶ T'}
    (hi : IsSquareZeroThickening i)
    (u₀ : T ⟶ Y) (g₁ g₂ : T' ⟶ Y)
    (θ : (modulePullback _ _ (schemeMapToEtaleRingedTopos u₀)).obj
      (sheafDifferentialPair (EtaleStructureMap z)).1 ⟶ cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i))
    (hg₁ : i ≫ g₁ = u₀) (hg₂ : i ≫ g₂ = u₀) (hbase : g₁ ≫ z = g₂ ≫ z)
    (H : traceKernel_target_comparison z hi u₀ g₁ g₂ θ) :
    let hW₁ := SchemeDM Y
    let φ := EtaleStructureMap z
    let g := schemeMapToEtaleRingedTopos u₀
    let I := schemeMapToEtaleRingedTopos i
    let incl := (cotangentSquareZeroKernel_existsUnique I.structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose
    let Ω := (sheafDifferentialPair φ).1
    let P := inducedEtaleRingedToposMorphism (schemeStackMap g₁) hW₁ (SchemeDM T')
    let R := inducedEtaleRingedToposMorphism (schemeStackMap g₂) hW₁ (SchemeDM T')
      ∀ (W : Y.Opens) (x : Γ(Y,W)) (_hg : ⊤ ≤ g₁ ⁻¹ᵁ W) (_hk : ⊤ ≤ g₂ ⁻¹ᵁ W),
      let Z := OpenAt Y W
      let U := OpenAt T ⊤
      let U' := OpenAt T' ⊤
      let j := (exists_chartPullbackPoint i ⊤).choose
      let εY := etaleZariskiRingedToposMorphism Y
      let ringMapY := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
        εY.geometric).homEquiv _ _ εY.structureMap
      let b := ((Sheaf.moduleDirectImageRingMap εY).hom.app
        (op (AsSmall.equiv.functor.obj W))).hom (ULift.up x)
      ∀ (p : (g.geometric.L.obj
        ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj Z))).obj.obj (op U))
        (p₁ : (P.geometric.L.obj
          ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj Z))).obj.obj (op U'))
        (p₂ : (R.geometric.L.obj
          ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj Z))).obj.obj (op U')),
        (incl.val.app (op U)).hom ((θ.val.app (op U)).hom (modulePullbackPointValue g Ω p
          ((sheafDifferentialPair φ).2.d
            (ringMapY.hom.app (op (AsSmall.equiv.functor.obj W)) (ULift.up x))))) =
          cotangentPulledBackRingSections I.geometric (𝟙 _) j
            (cotangentPulledBackRingSections R.geometric R.structureMap p₂ b) -
          cotangentPulledBackRingSections I.geometric (𝟙 _) j
            (cotangentPulledBackRingSections P.geometric P.structureMap p₁ b) := by
  unfold traceKernel_target_comparison at H
  refine H _ ?_
  refine fun W₂ hW₂ q₂ hq₂ hD₂ m v e s k₂ σ₂ Θ C₁ C₂ A₁ A₂ B hf hs hK hΔ hθ => ?_
  exact
    traceKernel_target_pointwise (Y := Y) (S := S) (i := i) hi hW₂ (schemeStackMap z)
      (hasSeparatedUnramifiedDiagonal_schemeStack (S := schemeStack S) (schemeStackMap z) (SDM S).isAlgebraicStack)
      (dmRelativeSelfProduct_isDeligneMumford (SDM Y) (SDM S) (schemeStackMap z))
      q₂ hq₂ hD₂ m v e u₀ g₁ g₂ hg₁ hg₂ z rfl hbase s k₂ σ₂ Θ hf hs C₁ C₂ A₁ A₂ B
      hK hΔ θ hθ

end HodgeAtoms.Stack
