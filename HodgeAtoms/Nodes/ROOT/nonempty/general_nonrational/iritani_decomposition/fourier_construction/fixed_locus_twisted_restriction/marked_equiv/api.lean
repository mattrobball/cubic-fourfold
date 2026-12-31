module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_post
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_post
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.resolved_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_equiv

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

namespace HodgeAtoms.Stack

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

include ht hm mF in
/-- The relative obstruction arrow is equivariant for the specified marked
descent and a relative cotangent action with the stated face comparisons. -/
theorem bigJFixed_marked_equiv
    (dE : EquivariantActionGroupoidDescent S T.X D.hM a (DerivedCategory.Q.obj D.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (src : IsMarkedPostcompositionSource T hGM hW D K.projection mF dE) :
    IsEquivariantDerivedHom D.hM a dE dL D.pot.morphism := by
  obtain ⟨A₀,hGU,hGY,hGS,hZ,sY,hsY,pY,A',dA,sq,d,φ,eE,hA,heE,hφ,hmE⟩ := src
  obtain ⟨j,dP,hj,hp,hj'⟩ := hA
  let U := U[g,q,M]
  let Z : StackOver S := ⟨schemeStack Y, schemeStackMap y⟩
  let C' : StackOver S := ⟨C,D.h⟩
  let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
  have hqb : q.vcomp D.b = D.h := hom_schemeStack_eq_of_iso (Classical.choice D.valid.2.1)
  have hρ : (ρ[g,q]).vcomp D.h = U.toBase :=
    (hom_schemeStack_eq_of_iso D.eF).symm.trans mF.overBase
  obtain ⟨s, hs, _, v, k, _⟩ := strictInvariantTower (X := U) (B := C') ρ[g,q] K.action t ht hρ K.smul_rho
  have hY := schemeStack_isDeligneMumford Y
  have hS := schemeStack_isDeligneMumford S
  have hGC : IsAlgebraicStack (groupSchemeActionProduct T.X C').X :=
    twoFibreProduct_isAlgebraicStack (schemeOverStack T.X).toBase D.h
      (schemeStack_isDeligneMumford T.X.left).isAlgebraicStack hS.isAlgebraicStack D.hC
  have hV : IsDeligneMumford (tripDom (G := T.X) Z.toBase) :=
    dmStackFibreProduct_isDeligneMumford (gSqToS (G := T.X)) Z.toBase
      (gSq_isDeligneMumford T) hS hY
  let R := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ[g,q]) D.hU D.hC D.a'
  let R' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := v.onProduct) hGU hGC hGC.nonempty_smoothAtlas.some
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := Z.toBase) hY hS.isAlgebraicStack D.aS
  have hd := bigJFixed_target_equiv (U := U) (Y := Z) (C := C') mF v pY k (hs.trans hsY.symm)
    D.hU hY D.hC hS.isAlgebraicStack hGU hGY hGC hGS hZ hV inferInstance D.eF A R A' R' j d hj dA dP hp hj'
  have cube := postcompositionCube (M := M) (B := ⟨B,D.b⟩) (C := C') K r v ht hqb
    D.hM D.hU hGM hGU D.hB D.hC hGB hGC hZ hW inferInstance D.pot.presentation P' R R' dL hm sq
  have src := bigJFixed_resolved_equiv (U := twoFibreProductStack g q) (M := M.X) (B := B) (C := C) K.projection D.hU D.hM hGU hGM sq hZ hW
    g q ρ[g,q] (twoFibreProductComm g q) D.hB D.hC D.pot.presentation R D.system D.hc
  have ready := src _ _ _ φ hφ dL dA _ hd eE D.pot.morphism heE
  exact ready cube dE hmE
end HodgeAtoms.Stack
