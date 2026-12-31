module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_equiv.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.invariant_cotangent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.faces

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
    (t : DmStackGroupAction (G := T.X) C D.h)
    (ht : t.smul = pr[T.X,⟨C,D.h⟩])
    {actY : DmStackGroupAction (G := T.X) (schemeStack Y) (schemeStackMap y)}
    (mF : EquivariantDmStackMorphism (twoFibreProductStack g q) (schemeStack Y)
      ((π[g,q]).vcomp M.toBase) (schemeStackMap y) D.F K.action actY)
    (hGM : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
    (hW : IsDeligneMumford (tripDom (G := T.X) M.toBase))
    (hb : b.smul = pr[T.X,⟨B,D.b⟩])
include ht hb mF in
/-- The marked relative obstruction theory admits a compatible cotangent
descent with the projection and action faces prescribed over the prestable base. -/
theorem bigJFixed_relative_faces (hf : M.toBase = g.vcomp D.b)
    (dE : EquivariantActionGroupoidDescent S T.X D.hM a (DerivedCategory.Q.obj D.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (src : IsMarkedPostcompositionSource T hGM hW D K.projection mF dE) :
    ∃ (hGB : IsAlgebraicStack (groupSchemeActionProduct T.X ⟨B,D.b⟩).X)
      (r : EquivariantDmStackMorphism M.X B M.toBase D.b p a b)
    (P' : RelativeDmCotangentPresentation r.onProduct)
    (dL : EquivariantActionGroupoidDescent S T.X D.hM a
      (D.pot.presentation.cotangentObject D.hM D.hB) hGM
      (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
,
      IsEquivariantDerivedHom D.hM a dE dL D.pot.morphism ∧
       dL.descentIso.hom ≫ (RelativeDmCotangentDescent D.hM hGM D.hB hGB g r.onProduct
      a.smul pr[T.X,⟨B,D.b⟩] (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a.smul ψ ≪≫
      eqToIso (hi.trans r.onProduct_snd.symm)) D.pot.presentation P').val =
    (RelativeDmCotangentDescent D.hM hGM D.hB hGB g r.onProduct pr[T.X,M] pr[T.X,⟨B,D.b⟩]
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) pr[T.X,M] ψ ≪≫
      eqToIso r.onProduct_snd.symm) D.pot.presentation P').val := by
  let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
  have hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
  have hGY := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
  let B' : StackOver S := ⟨B, D.b⟩
  have hGB : IsAlgebraicStack (groupSchemeActionProduct T.X B').X :=
    twoFibreProduct_isAlgebraicStack (schemeOverStack T.X).toBase D.b
      (schemeStack_isDeligneMumford T.X.left).isAlgebraicStack hS D.hB
  obtain ⟨s, hs, m, r, P, P', dL, _, he, hc⟩ :=
    equivariantCotangentForInvariant (X := M) (B := B') g p a b hb
      ψ hf hi D.hM D.hB hS hGM hGB hGY inferInstance hW D.pot.presentation
  have hm := cotangentInvariantFaces (X := M) (B := B') r D.hM D.hB hGM hGB P P'
    inferInstance hb hi hW ψ D.pot.presentation dL he
  refine ⟨hGB, r, P', dL, ?_, hm⟩
  exact bigJFixed_marked_equiv (M := M) T K D r t ht mF hGM hGB hW P' dL hm dE src
end HodgeAtoms.Stack
