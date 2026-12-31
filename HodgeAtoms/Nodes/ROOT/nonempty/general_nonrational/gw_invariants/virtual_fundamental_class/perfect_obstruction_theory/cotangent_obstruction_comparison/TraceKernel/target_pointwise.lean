module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.difference_class_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.relative_diagonal_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pair_cube
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.scheme_pointwise_of_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.identity_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.target_difference_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.scheme_pair_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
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

theorem traceKernel_target_pointwise
    {W₂ : StackInGroupoids.{u}} {Y S T T' : Scheme.{u}} {i : T ⟶ T'}
    (hi : IsSquareZeroThickening i)
    (hW₂ : IsDeligneMumford W₂)
    (q₁ : StackInGroupoids.Hom (schemeStack Y) (schemeStack S)) (hq₁ : HasSeparatedUnramifiedDiagonal q₁)
    (hD₁ : IsDeligneMumford (twoFibreProductStack q₁ q₁))
    (q₂ : StackInGroupoids.Hom W₂ (schemeStack T')) (hq₂ : HasSeparatedUnramifiedDiagonal q₂)
    (hD₂ : IsDeligneMumford (twoFibreProductStack q₂ q₂))
    (m : W₂.toSchPseudofunctor ⟶ Rep Y)
    (v : Rep T' ⟶ Rep S) (e : m ≫ q₁ ≅ q₂ ≫ v)
    (u₀ : T ⟶ Y) (g₁ g₂ : T' ⟶ Y)
    (hg₁ : i ≫ g₁ = u₀) (hg₂ : i ≫ g₂ = u₀)
    (z : Y ⟶ S) (eq : q₁ = schemeStackMap z) (hbase : g₁ ≫ z = g₂ ≫ z)
    (s : Rep T ⟶ W₂.toSchPseudofunctor) (k₂ : Rep T' ⟶ (twoFibreProductStack q₂ q₂).toSchPseudofunctor)
    (σ₂ : s ≫ StackDiagonal q₂ ≅ schemeStackMap i ≫ k₂)
    (Θ : s ≫ m ≅ schemeStackMap (𝟙 T) ≫ schemeStackMap u₀)
    (hf : (k₂ ≫ Fst q₂) ≫ m = schemeStackMap g₁)
    (hs : (k₂ ≫ Snd q₂) ≫ m = schemeStackMap g₂)
    (C₁ : RelativeDmCotangentPresentation (X := (schemeStack Y)) (S := schemeStack S) q₁)
    (C₂ : RelativeDmCotangentPresentation (X := W₂) (S := schemeStack T') q₂)
    (A₁ : RelativeDmCotangentPresentation (X := (schemeStack Y)) (S := twoFibreProductStack q₁ q₁) (StackDiagonal q₁))
    (A₂ : RelativeDmCotangentPresentation (X := W₂) (S := twoFibreProductStack q₂ q₂) (StackDiagonal q₂))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
    :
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
    let incl := (cotangentSquareZeroKernel_existsUnique I.structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose
    let Ω := (sheafDifferentialPair φ).1
    let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ).choose
    let G := ringedToposTotalLeftPullback _ _ g
    let P := inducedEtaleRingedToposMorphism (schemeStackMap g₁) hW₁ (SchemeDM T')
    let R := inducedEtaleRingedToposMorphism (schemeStackMap g₂) hW₁ (SchemeDM T')
      ∀ (hK' : K'.IsLE 0)
        (hΔ' : ((dmStackDerivedPullback s hW₂ (SchemeDM T)).obj
          (dmEtaleCotangentComplex (X := W₂) (S := twoFibreProductStack q₂ q₂) (StackDiagonal q₂) hW₂ hD₂)).IsLE (-1)),
    ∀ (θ : (modulePullback _ _ g).obj Ω ⟶ J),
      ι ≫ f ≫ derivedCotangentDifferenceTransport K' _ hK' hΔ'
          (dmEtaleTestDiagonalHomologyIso hW₂ hV q₂ hq₂ hD₂ s) J
          (dmSquareZeroCotangentMap (X := W₂) (S := twoFibreProductStack q₂ q₂) hW₂ hD₂ i (StackDiagonal q₂) s k₂ σ₂ A₂ B ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
          (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
            (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom) =
        (G.map α ≫ ringedToposSinglePullbackComparison g 0 Ω) ≫
          (DerivedCategory.singleFunctor _ 0).map θ →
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
  subst q₁
  refine fun hK' hΔ' θ H => ?_
  obtain ⟨k₁,σ₁,⟨em⟩,⟨en⟩,⟨ef⟩,⟨es⟩⟩ := traceKernel_scheme_pair_square i z u₀ g₁ g₂ hg₁ hg₂ hbase
  refine traceKernel_scheme_pointwise_of_map (V := schemeStack S) (SchemeDM S) (schemeStackMap z) hq₁ hD₁ i hi
    (schemeStackMap u₀) k₁ σ₁ g₁ g₂ em en
    (eqToIso ((congrArg schemeStackMap hg₁.symm).trans (schemeStackMap_comp_eq i g₁)))
    (eqToIso ((congrArg schemeStackMap hg₂.symm).trans (schemeStackMap_comp_eq i g₂)))
    A₁ B θ ?_
  have ht : ∀ (x y : Rep T ⟶ Rep Y) (μ ν : x ⟶ y), μ = ν := by
    intro x y μ ν
    exact (subsingleton_strongTrans_hom_schemeStack _ _).elim μ ν
  have E := traceKernel_target_difference_factor (W₁ := schemeStack Y) hi (SchemeDM Y) hW₂ (schemeStackMap z)
    hq₁ hD₁ q₂ hq₂ hD₂ m v e (schemeStackMap u₀) k₁ σ₁ s k₂ σ₂ Θ ht
    (eqToIso hf ≪≫ ef) (eqToIso hs ≪≫ es) C₁ C₂ A₁ A₂ B
  refine (traceKernel_identity_restriction hi _ 0 _).symm.trans ?_
  let hY : IsDeligneMumford (schemeStack Y) := SchemeDM Y
  let hS : IsDeligneMumford (schemeStack S) := SchemeDM S
  let hT : IsDeligneMumford (schemeStack T) := SchemeDM T
  let g := inducedEtaleRingedToposMorphism (schemeStackMap u₀) hY hT
  let hK := (derivedPullbackTopHomology_isIso g (dmEtaleCotangentComplex (schemeStackMap z) hY hS) 0
    (ringedToposCotangentComplex_isLE (inducedEtaleRingedToposMorphism (schemeStackMap z) hS hY))).choose
  let hΔ := (derivedPullbackTopHomology_isIso g (dmEtaleCotangentComplex (StackDiagonal (schemeStackMap z)) hY hD₁) (-1)
    (dmEtaleDiagonalCotangent_isLE hY (schemeStackMap z) hq₁ hD₁)).choose
  refine Eq.trans (congrArg (fun x => _ ≫ _ ≫ x) (E hK hΔ hK' hΔ')) ?_
  exact (Category.assoc _ _ _).symm.trans H

end HodgeAtoms.Stack
