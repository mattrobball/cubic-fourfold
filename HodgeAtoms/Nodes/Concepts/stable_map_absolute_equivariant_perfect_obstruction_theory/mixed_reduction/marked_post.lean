module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smul_cube
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.image_descent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_cube
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.product_cube
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.faces
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cotangent_image
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.image_tensor
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.post_cube
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.factored_descent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.strict_tower
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.to_base
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.smooth_factor
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.resolved_image
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_differential
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local irreducible] instCategoryDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "π[" x "," y "]" => TauCeti.Stack.twoFiberProduct.fst.{1,0} x y
local notation "ρ[" x "," y "]" => TauCeti.Stack.twoFiberProduct.snd.{1,0} x y
local notation "U[" x "," y "," m "]" => (⟨twoFibreProductStack x y, (π[x,y]).vcomp (StackOver.toBase m)⟩ : StackOver _)
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
variable {S Y : Scheme.{0}} (T : Grp (Over S)) [Flat T.X.hom]
    {M : StackOver S} {B C : StackInGroupoids.{0}}
    {g p : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) g p}
    {a : DmStackGroupAction (G := T.X) M.X M.toBase}
    {hi : a.smul.vcomp p = (pr[T.X,M]).vcomp p}
    (K : TwoFiberProductActionPackage g p q ψ a hi)
    {y : Y ⟶ S} [Smooth y] {baseDim : ℤ}
    {lift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom (twoFibreProductStack g q) (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := twoFibreProductStack g q) y baseDim M g q π[g,q] ρ[g,q]
      (twoFibreProductComm g q) lift)
    {b : DmStackGroupAction (G := T.X) B D.b}
    (r : EquivariantDmStackMorphism M.X B M.toBase D.b p a b)
    (t : DmStackGroupAction (G := T.X) C D.h)
    (ht : t.smul = pr[T.X,⟨C,D.h⟩])
    {actY : DmStackGroupAction (G := T.X) (schemeStack Y) (schemeStackMap y)}
    (mF : EquivariantDmStackMorphism (twoFibreProductStack g q) (schemeStack Y)
      ((π[g,q]).vcomp M.toBase) (schemeStackMap y) D.F K.action actY)
    (hGM : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
    (hGB : IsAlgebraicStack (groupSchemeActionProduct T.X ⟨B,D.b⟩).X)
    (hW : IsDeligneMumford (tripDom (G := T.X) M.toBase))
    (P' : RelativeDmCotangentPresentation r.onProduct)
    (dL : EquivariantActionGroupoidDescent S T.X D.hM a
      (D.pot.presentation.cotangentObject D.hM D.hB) hGM
      (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (hm : dL.descentIso.hom ≫ (RelativeDmCotangentDescent D.hM hGM D.hB hGB g r.onProduct
      a.smul pr[T.X,⟨B,D.b⟩] (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a.smul ψ ≪≫
      eqToIso (hi.trans r.onProduct_snd.symm)) D.pot.presentation P').val =
    (RelativeDmCotangentDescent D.hM hGM D.hB hGB g r.onProduct pr[T.X,M] pr[T.X,⟨B,D.b⟩]
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) pr[T.X,M] ψ ≪≫
      eqToIso r.onProduct_snd.symm) D.pot.presentation P').val)
attribute [local irreducible] TauCeti.Stack.twoFiberProduct.fst TauCeti.Stack.twoFiberProduct.snd

open CategoryTheory.Sheaf MonoidalCategory TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local irreducible] RelativeDmCotangentPresentation.ofSmoothAtlas inducedEtaleRingedToposMorphism
attribute [local instance high] smallEtaleHasDerivedCategory
attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
local notation "SDM" X => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
local notation "Modules" X => DifferentialStackModules X

/-- A factorization through the target cotangent map with the action pulled back from
the target and transported to the coefficient object. -/
def IsTargetPullbackAction {W Z L : StackOver S}
    {F : StackInGroupoids.Hom W.X Z.X} {i : StackInGroupoids.Hom W.X L.X}
    {b₀ : DmStackGroupAction (G := T.X) W.X W.toBase}
    {b₁ : DmStackGroupAction (G := T.X) Z.X Z.toBase}
    {b₂ : DmStackGroupAction (G := T.X) (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor)}
    (m : EquivariantDmStackMorphism W.X Z.X W.toBase Z.toBase F b₀ b₁)
    (pY : EquivariantDmStackMorphism Z.X (schemeStack S) Z.toBase
      (𝟙 (schemeStack S).toSchPseudofunctor) Z.toBase b₁ b₂)
    (P' : RelativeDmCotangentPresentation pY.onProduct)
    (hW₀ : IsDeligneMumford W.X) (hY : IsDeligneMumford Z.X)
    (hL : IsAlgebraicStack L.X) (hS : IsAlgebraicStack (schemeStack S))
    (hGW : IsDeligneMumford (groupSchemeActionProduct T.X W).X)
    (hGY : IsDeligneMumford (groupSchemeActionProduct T.X Z).X)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct T.X ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩).X)
    (hZ : IsDeligneMumford (tripDom (G := T.X) W.toBase))
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := W.X.toSchPseudofunctor)
      (G := (schemeStack S).toSchPseudofunctor)) (F.vcomp Z.toBase) (i.vcomp L.toBase))
    (P : RelativeDmCotangentPresentation Z.toBase) (R : RelativeDmCotangentPresentation i)
    {A : DerivedCategory (DifferentialStackModules W.X)}
    (d : A ⟶ R.cotangentObject hW₀ hL)
    (dA : EquivariantActionGroupoidDescent S T.X hW₀ b₀ A hGW
      (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _)) : Prop :=
    ∃ (j : A ≅ (dmStackDerivedPullback F hY hW₀).obj (P.cotangentObject hY hS))
      (dP : EquivariantActionGroupoidDescent S T.X hW₀ b₀
        ((dmStackDerivedPullback F hY hW₀).obj (P.cotangentObject hY hS)) hGW
        (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _)),
      j.hom ≫ (RelativeDmCotangentDescent hY hW₀ hS hL Z.toBase i F L.toBase e P R).val = d ∧
      dP.descentIso = fixedObstructionDescentIso F m.onProduct (pr[T.X,Z]) b₁.smul
        (pr[T.X,W]) b₀.smul (eqc m.onProduct_snd.symm) (eqc m.smul_hom)
        hY hW₀ hGY hGW (P.cotangentObject hY hS)
        (dmCotangentTorusLinearization (X := Z) (Y := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩) pY hY hS hGY hGS P P' inferInstance) ∧
      IsEquivariantDerivedHom hW₀ b₀ dP dA j.inv

set_option backward.isDefEq.respectTransparency true in
/-- The source uses pullback from the equivariant target followed by the marked
direct image along the universal curve and its given resolution. -/
def IsMarkedPostcompositionSource {W : StackInGroupoids.{0}}
    {π₁ : StackInGroupoids.Hom W M.X} {ρ₁ : StackInGroupoids.Hom W C}
    {e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := W.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π₁.vcomp g) (ρ₁.vcomp q)}
    {lift₁ : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom W (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := W) y baseDim M g q π₁ ρ₁ e lift₁)
    {u : StackInGroupoids.Hom W (schemeStack S)}
    {aU : DmStackGroupAction (G := T.X) W u}
    (mπ : EquivariantDmStackMorphism W M.X u M.toBase π₁ aU a)
    (mF : EquivariantDmStackMorphism W (schemeStack Y) u (schemeStackMap y) D.F aU actY)
    (dE : EquivariantActionGroupoidDescent S T.X D.hM a (DerivedCategory.Q.obj D.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _)) : Prop :=
    let Z : StackOver S := ⟨schemeStack Y, schemeStackMap y⟩
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hY := SDM Y
    let hS := SDM S
    let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := Z.toBase) hY hS.isAlgebraicStack D.aS
    ∃ A : DerivedCategory.{1} (DifferentialStackModules W),
    let traceData := (D.system.descent π₁ D.hU D.hM D.hc).data
    let H := (DerivedCategory.singleFunctor (Modules W) (-1)).obj traceData.line
    let E := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π₁ D.hM D.hU)).obj (A ⊗ H)

    let I := D.pot.presentation
    let Iρ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₁) D.hU D.hC D.a'
    let c := (RelativeDmCotangentDescent D.hM D.hU D.hB D.hC g ρ₁ π₁ q e I Iρ).val
    ∃ (hGU : IsDeligneMumford (groupSchemeActionProduct T.X (⟨W,u⟩ : StackOver S)).X)
      (hGY : IsDeligneMumford (groupSchemeActionProduct T.X Z).X)
      (hGS : IsAlgebraicStack (groupSchemeActionProduct T.X base).X)
      (hZ : IsDeligneMumford (tripDom (G := T.X) (⟨W,u⟩ : StackOver S).toBase))
      (sY : DmStackGroupAction (G := T.X) base.X base.toBase)
      (_hs : sY.smul = pr[T.X,base])
      (pY : EquivariantDmStackMorphism Z.X base.X Z.toBase base.toBase Z.toBase actY sY)
      (P' : RelativeDmCotangentPresentation pY.onProduct)
      (dA : EquivariantActionGroupoidDescent S T.X D.hU aU A hGU
        (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _))
      (sq : DmActionCartesianSquares (C := (⟨W,u⟩ : StackOver S)) (M := M) mπ)
      (d : A ⟶ Iρ.cotangentObject D.hU D.hC)
      (φ : E ⟶ I.cotangentObject D.hM D.hB)
      (eE : DerivedCategory.Q.obj D.pot.resolution ≅ E),
      IsTargetPullbackAction (A := A) (i := ρ₁) (F := D.F) (b₀ := aU) (b₁ := actY) (b₂ := sY) (W := (⟨W,u⟩ : StackOver S)) (Z := Z) (L := ⟨C,D.h⟩) T mF pY P'
        D.hU hY D.hC hS.isAlgebraicStack hGU hGY hGS hZ D.eF P Iρ d dA ∧
      eE.hom ≫ φ = D.pot.morphism ∧
      UniversalCotangentMorphismBaseChange π₁ D.hU D.hM g q ρ₁ e
        D.hB D.hC I Iρ D.system D.hc A d c φ ∧
      IsResolvedCotangentImage (U := W) (M := M.X) (π := π₁) (actU := aU) (actM := a) mπ D.hU D.hM hGU hGM sq hZ hW D.system D.hc A dA eE dE

include ht hm mF in
theorem markedPostcompositionSource :
    ∃ dE : EquivariantActionGroupoidDescent S T.X D.hM a (DerivedCategory.Q.obj D.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _),
      IsEquivariantDerivedHom D.hM a dE dL D.pot.morphism ∧
      IsMarkedPostcompositionSource T hGM hW D K.projection mF dE := by
  let U := U[g,q,M]
  let Z : StackOver S := ⟨schemeStack Y, schemeStackMap y⟩
  let C' : StackOver S := ⟨C,D.h⟩
  let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
  have hqb : q.vcomp D.b = D.h := hom_schemeStack_eq_of_iso (Classical.choice D.valid.2.1)
  have hρ : (ρ[g,q]).vcomp D.h = U.toBase :=
    (hom_schemeStack_eq_of_iso D.eF).symm.trans mF.overBase
  obtain ⟨s, hs, _, v, k, _⟩ := strictInvariantTower (X := U) (B := C') ρ[g,q] K.action t ht hρ K.smul_rho
  obtain ⟨sY, hsY, ⟨pY⟩⟩ := equivariantDmToBase Z actY
  have hY := schemeStack_isDeligneMumford Y
  have hS := schemeStack_isDeligneMumford S
  have hGU := groupSchemeActionProduct_isDeligneMumford T U D.hU
  have hGY := groupSchemeActionProduct_isDeligneMumford T Z hY
  have hGS := (groupSchemeActionProduct_isDeligneMumford T base hS).isAlgebraicStack
  have hGC : IsAlgebraicStack (groupSchemeActionProduct T.X C').X :=
    twoFibreProduct_isAlgebraicStack (schemeOverStack T.X).toBase D.h
      (schemeStack_isDeligneMumford T.X.left).isAlgebraicStack hS.isAlgebraicStack D.hC
  have hZ : IsDeligneMumford (tripDom (G := T.X) U.toBase) :=
    dmStackFibreProduct_isDeligneMumford (gSqToS (G := T.X)) U.toBase
      (gSq_isDeligneMumford T) hS D.hU
  have hV : IsDeligneMumford (tripDom (G := T.X) Z.toBase) :=
    dmStackFibreProduct_isDeligneMumford (gSqToS (G := T.X)) Z.toBase
      (gSq_isDeligneMumford T) hS hY
  let R := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ[g,q]) D.hU D.hC D.a'
  let R' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := v.onProduct) hGU hGC hGC.nonempty_smoothAtlas.some
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := Z.toBase) hY hS.isAlgebraicStack D.aS
  let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pY.onProduct) hGY hGS hGS.nonempty_smoothAtlas.some
  obtain ⟨j,hj⟩ := smoothTargetRelativeDifferential_factor y hY hS D.aS D.hU D.hC
    ρ[g,q] D.hρ D.a' D.h D.F D.eF
  have fact := markedFactoredDifferentialDescent (U := U) (Y := Z) (C := C') mF v pY k (hs.trans hsY.symm)
    D.hU hY D.hC hS.isAlgebraicStack hGU hGY hGC hGS hZ hV inferInstance D.eF A R A' R' j
  obtain ⟨dA, hd, dP, hp, hi⟩ := fact _ hj
  obtain ⟨sq⟩ := dmActionCartesianSquaresExist (C := U) (M := M) K.projection
  have cube := postcompositionCube (M := M) (B := ⟨B,D.b⟩) (C := C') K r v ht hqb
    D.hM D.hU hGM hGU D.hB D.hC hGB hGC hZ hW inferInstance D.pot.presentation P' R R' dL hm sq
  have bc := stableMapPOT_baseChangeData (U := twoFibreProductStack g q) (B := B) (C := C) y baseDim M g q π[g,q] ρ[g,q]
    (twoFibreProductComm g q) D
  refine bc.2.elim fun φ h => h.elim fun eE he => ?_
  have heE := he.1
  have hφ := he.2
  have hq := bc.1
  have src := markedResolvedCotangentImage (U := twoFibreProductStack g q) (M := M.X) (B := B) (C := C) K.projection D.hU D.hM hGU hGM sq hZ hW
    g q ρ[g,q] (twoFibreProductComm g q) D.hB D.hC D.pot.presentation R D.system D.hc
  have ready := src _ _ _ φ hφ dL dA _ hd eE D.pot.morphism heE
  obtain ⟨dE, hf, hmE⟩ := ready cube hq
  exact ⟨dE, hf, _, hGU, hGY, hGS, hZ, sY, hsY, pY, A', dA, sq, _, φ, eE,
    ⟨j, dP, hj, hp, hi⟩, heE, hφ, hmE⟩
end HodgeAtoms
