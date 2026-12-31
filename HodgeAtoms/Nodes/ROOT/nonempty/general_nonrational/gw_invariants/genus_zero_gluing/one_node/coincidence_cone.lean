module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cone_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.raised_along
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M

local notation "tri(" hX "," hY "," hZ "," a "," b "," α "," M ")" =>
  Iso.hom (dmModulePullbackCompIso hX hY hZ a b M).symm ≫ (dmModulePullbackTwoIso hX hZ α M).hom

/-- The comparison of two ways to pull back a vector bundle placed in degree zero is an isomorphism. -/
theorem isIso_single_comp_tri {Q W : StackInGroupoids.{0}} {Y : Scheme.{0}} (hQ : IsDeligneMumford Q)
    (hW : IsDeligneMumford W) (g : StackInGroupoids.Hom Q W) (t : StackInGroupoids.Hom W (schemeStack Y))
    (u : StackInGroupoids.Hom Q (schemeStack Y)) (ε : Cell(Q, schemeStack Y; g.vcomp t, u))
    (Ω : Mod[schemeStack Y])
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Ω) :
    IsIso (single(g,hW,hQ,0,(dmModulePullbackObj (SDM Y) hW t Ω)) ≫
      (deg(Q,0)).map tri((SDM Y),hW,hQ,t,g,ε,Ω)) := by
  have h₁ : IsIso (single(g,hW,hQ,0,(dmModulePullbackObj (SDM Y) hW t Ω))) :=
    singlePullbackIsIsoOfFiniteLocallyFree _ _ (inducedEtaleRingedToposMorphism g hW hQ) _
      (isFiniteLocallyFree_dmModulePullbackObj t (SDM Y) hW Ω hΩ)
  have h₂ : IsIso tri((SDM Y),hW,hQ,t,g,ε,Ω) := inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ (Functor.map_isIso _ _)

/-- **The complex of the twice raised theory on the coincidence locus.** Raise `E` along `t₁` and then
along `t₂`. On the locus `Q` where the two maps agree, the resulting complex `C` is the cone of the second
lift into the complex `G` of `Q`. -/
theorem CoincidenceTriangle.nonempty_iso_cone {Q W D S : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {hW : IsDeligneMumford W} {hQ : IsDeligneMumford Q} {hD : IsAlgebraicStack D}
    {hS : IsAlgebraicStack S} {p : StackInGroupoids.Hom W D}
    {E : RelativePerfectObstructionTheory p hW hD} {G : DerivedCategory Mod[Q]}
    {t₁ t₂ : StackInGroupoids.Hom W (schemeStack Y)} {y : StackInGroupoids.Hom (schemeStack Y) S}
    {d : StackInGroupoids.Hom D S} {g : StackInGroupoids.Hom Q W}
    {u : StackInGroupoids.Hom Q (schemeStack Y)}
    {ε₁ : Cell(Q, schemeStack Y; g.vcomp t₁, u)} {ε₂ : Cell(Q, schemeStack Y; g.vcomp t₂, u)}
    {d₁ : Cell(W, S; t₁.vcomp y, p.vcomp d)} {d₂ : Cell(W, S; t₂.vcomp y, p.vcomp d)}
    {A : RelativeDmCotangentPresentation y} {Ω : Mod[schemeStack Y]}
    {φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS}
    (tri : CoincidenceTriangle hQ hS E G t₁ t₂ y d g u ε₁ ε₂ d₁ d₂ A φ)
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Ω)
    {E₁ C : DerivedCategory Mod[W]} {x₁ : DerivedCategory.Q.obj E.resolution ⟶ E₁}
    {w₁ : E₁ ⟶ ((deg(W,0)).obj (dmModulePullbackObj (SDM Y) hW t₁ Ω))⟦(1 : ℤ)⟧}
    (hT₁ : Triangle.mk tri.σ₁ x₁ w₁ ∈ distTriang _) {x₂ : E₁ ⟶ C}
    {w₂ : C ⟶ ((deg(W,0)).obj (dmModulePullbackObj (SDM Y) hW t₂ Ω))⟦(1 : ℤ)⟧}
    (hT₂ : Triangle.mk (tri.σ₂ ≫ x₁) x₂ w₂ ∈ distTriang _)
    {F : DerivedCategory Mod[Q]} {x : G ⟶ F}
    {w : F ⟶ ((deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω))⟦(1 : ℤ)⟧}
    (hF : Triangle.mk (tri.ω₂ ≫ tri.j) x w ∈ distTriang _) :
    Nonempty ((dmStackDerivedPullback g hW hQ).obj C ≅ F) := by
  obtain ⟨⟨h₁, h₂⟩, -⟩ := dmStackDerivedPullback_isTriangulated_isLE g hW hQ
  have i₁ := isIso_single_comp_tri hQ hW g t₁ u ε₁ Ω hΩ
  have i₂ := isIso_single_comp_tri hQ hW g t₂ u ε₂ Ω hΩ
  exact nonempty_iso_map_cone_of_difference (dmStackDerivedPullback g hW hQ) hT₁ hT₂ _ _
    ((Category.assoc _ _ _).trans tri.restrict₁) ((Category.assoc _ _ _).trans tri.restrict₂)
    tri.triangle hF

end HodgeAtoms.Stack
