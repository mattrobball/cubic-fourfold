module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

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

/-- Two 2-cells between maps to the stack of a scheme are equal. -/
theorem schemeStack_cell_eq {X : StackInGroupoids.{0}} {S : Scheme.{0}}
    {f g : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor} (a b : f ≅ g) : a = b := by
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro V
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext z
  exact HodgeAtoms.schemeStack_hom_subsingleton _ _ _

/-- After raising, the differential of a second map to a scheme lifts to the raised theory. -/
theorem descent_raised {X B D : StackInGroupoids.{0}} {Y S : Scheme.{0}} (hX : IsDeligneMumford X)
    (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D) (hS : IsAlgebraicStack (schemeStack S))
    {q : X.toSchPseudofunctor ⟶ D.toSchPseudofunctor} {p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {π : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (e : (𝟙 X.toSchPseudofunctor) ≫ q ≅ p ≫ π)
    {t : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor}
    {y : (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {dD : D.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {dB : B.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (hc : π ≫ dD ≅ dB) (dt : t ≫ y ≅ q ≫ dD) (dt' : t ≫ y ≅ p ≫ dB)
    (A : RelativeDmCotangentPresentation y) (E : RelativeDmCotangentPresentation q)
    (F : RelativeDmCotangentPresentation p) :
    (RelativeDmCotangentDescent (SDM Y) hX hS hD y q t dD dt A E).val ≫
        (dmDerivedPullbackIdentityIso X hX).inv.app (E.cotangentObject hX hD) ≫
        (RelativeDmCotangentDescent hX hX hD hB q p (𝟙 X.toSchPseudofunctor) π e E F).val =
      (RelativeDmCotangentDescent (SDM Y) hX hS hB y p t dB dt' A F).val := by
  have h := relativeDmCotangentDescent_comp_rightId (SDM Y) hX hS hD hB (e := dt) (e' := e) (A := A)
    (B := E) (C := F)
  refine h.trans ?_
  exact (relativeDmCotangentDescent_val_transport (SDM Y) hX hS hB (e₂ := dt')
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t) hc (schemeStack_cell_eq _ _)).symm

end HodgeAtoms.Stack
