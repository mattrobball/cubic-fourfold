module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_section_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_arrows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open scoped MonObj
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

variable {S : Scheme.{0}}  (F : FppfSliceStack S)
    {X TX : StackInGroupoids.{0}} (i : StackInGroupoids.Hom (OnBase F).X X)
    (p a : StackInGroupoids.Hom TX X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford (OnBase F).X)
    (hTX : IsDeligneMumford TX)
    (K L : D[X])
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
    (ε : (dmStackDerivedPullback p hX hTX).obj L ≅ (dmStackDerivedPullback a hX hTX).obj L)
    (f : K ⟶ L)

/-- Simultaneous separation of a pair of translated arrows at a specified point. -/
abbrev ArmActionResult {T : Over S} (fstX : StackInGroupoids.Hom TX (schemeStack T.left))
    (ρ : (splitTorusOver S (ULift.{0} (Fin 1))).X ⟶ T)
    (t : Over.mk (𝟙 S) ⟶ (splitTorusOver S (ULift.{0} (Fin 1))).X)
    (π : (dmStackDerivedPullback i hX hF).obj K ⟶ (dmStackDerivedPullback i hX hF).obj K) : Prop :=
    ∃ (l : StackInGroupoids.Hom (OnBase F).X TX)
      (ep : Cell((OnBase F).X,X;l.vcomp p,i))
      (ea : Cell((OnBase F).X,X;l.vcomp a,i)),
    l.vcomp fstX = (OnBase F).toBase.vcomp (schemeStackMap (t.left ≫ ρ.left)) ∧
    let θ := dmEtaleDerivedTriangleComparison (X := TX) (S := X) (T := (OnBase F).X) p l i ep hTX hX hF
    let θ₂ := dmEtaleDerivedTriangleComparison (X := TX) (S := X) (T := (OnBase F).X) a l i ea hTX hX hF
    let u := θ.inv.app K ≫ (dmStackDerivedPullback l hTX hF).map δ.hom ≫ θ₂.hom.app K
    let v := θ.inv.app L ≫ (dmStackDerivedPullback l hTX hF).map ε.hom ≫ θ₂.hom.app L
    let H := dmStackDerivedPullback i hX hF
    ∃ (R : D[(OnBase F).X]) (P : Retract R (H.obj L)),
      π ≫ (u - 𝟙 _) = 0 ∧ (u - 𝟙 _) ≫ π = 0 ∧ IsIso (u - 𝟙 _ + π) ∧ π ≫ π = π ∧
      P.i ≫ (v - 𝟙 _) = 0 ∧ (v - 𝟙 _) ≫ P.r = 0 ∧ IsIso (v - 𝟙 _ + P.r ≫ P.i) ∧
      u ≫ H.map f = H.map f ≫ v
end HodgeAtoms.Stack
