module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
/-- A module in degree `n`, and the comparison with its derived pullback. -/
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M
/-- The two ways of pulling back along a triangle of maps. -/
local notation "tri(" hX "," hY "," hZ "," a "," b "," α "," M ")" =>
  Iso.hom (dmModulePullbackCompIso hX hY hZ a b M).symm ≫ (dmModulePullbackTwoIso hX hZ α M).hom

/-- The complex of a coincidence locus. Let `W ⟶ D` have an obstruction theory `E` and two maps
`t₁, t₂` to a scheme `Y` over `S` whose cotangent complex is the module `Ω`, and let `Q` map to `W` by
`g`, with `t₁` and `t₂` equal to `u` on `Q`. A complex `G` on `Q` is of this kind when the two
differentials lift to `E` and `G` is the cone of the difference of the two lifts on `Q`. -/
structure CoincidenceTriangle {Q W D S : StackInGroupoids.{u}} {Y : Scheme.{u}}
    {hW : IsDeligneMumford W} (hQ : IsDeligneMumford Q) {hD : IsAlgebraicStack D}
    (hS : IsAlgebraicStack S) {p : StackInGroupoids.Hom W D}
    (E : RelativePerfectObstructionTheory p hW hD) (G : DerivedCategory Mod[Q])
    (t₁ t₂ : StackInGroupoids.Hom W (schemeStack Y)) (y : StackInGroupoids.Hom (schemeStack Y) S)
    (d : StackInGroupoids.Hom D S) (g : StackInGroupoids.Hom Q W)
    (u : StackInGroupoids.Hom Q (schemeStack Y))
    (ε₁ : Cell(Q, schemeStack Y; g.vcomp t₁, u)) (ε₂ : Cell(Q, schemeStack Y; g.vcomp t₂, u))
    (d₁ : Cell(W, S; t₁.vcomp y, p.vcomp d)) (d₂ : Cell(W, S; t₂.vcomp y, p.vcomp d))
    (A : RelativeDmCotangentPresentation y) {Ω : Mod[schemeStack Y]}
    (φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS) where
  /-- The first differential, lifted to the theory of `W`. -/
  σ₁ : (deg(W,0)).obj (dmModulePullbackObj (SDM Y) hW t₁ Ω) ⟶ DerivedCategory.Q.obj E.resolution
  /-- The second differential, lifted to the theory of `W`. -/
  σ₂ : (deg(W,0)).obj (dmModulePullbackObj (SDM Y) hW t₂ Ω) ⟶ DerivedCategory.Q.obj E.resolution
  lift₁ : single(t₁,(SDM Y),hW,0,Ω) ≫ σ₁ ≫ E.morphism =
    (dmStackDerivedPullback t₁ (SDM Y) hW).map φ.hom ≫
      (RelativeDmCotangentDescent (SDM Y) hW hS hD y p t₁ d d₁ A E.presentation).val
  lift₂ : single(t₂,(SDM Y),hW,0,Ω) ≫ σ₂ ≫ E.morphism =
    (dmStackDerivedPullback t₂ (SDM Y) hW).map φ.hom ≫
      (RelativeDmCotangentDescent (SDM Y) hW hS hD y p t₂ d d₂ A E.presentation).val
  /-- The first lift on `Q`. -/
  ω₁ : (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω) ⟶
    (dmStackDerivedPullback g hW hQ).obj (DerivedCategory.Q.obj E.resolution)
  /-- The second lift on `Q`. -/
  ω₂ : (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω) ⟶
    (dmStackDerivedPullback g hW hQ).obj (DerivedCategory.Q.obj E.resolution)
  restrict₁ : single(g,hW,hQ,0,(dmModulePullbackObj (SDM Y) hW t₁ Ω)) ≫
    (deg(Q,0)).map tri((SDM Y),hW,hQ,t₁,g,ε₁,Ω) ≫ ω₁ = (dmStackDerivedPullback g hW hQ).map σ₁
  restrict₂ : single(g,hW,hQ,0,(dmModulePullbackObj (SDM Y) hW t₂ Ω)) ≫
    (deg(Q,0)).map tri((SDM Y),hW,hQ,t₂,g,ε₂,Ω) ≫ ω₂ = (dmStackDerivedPullback g hW hQ).map σ₂
  /-- The map from the theory of `W` to the complex `G`. -/
  j : (dmStackDerivedPullback g hW hQ).obj (DerivedCategory.Q.obj E.resolution) ⟶ G
  /-- The connecting map. -/
  δ : G ⟶ ((deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω))⟦(1 : ℤ)⟧
  triangle : Triangle.mk (ω₁ - ω₂) j δ ∈ distTriang _

end HodgeAtoms.Stack
