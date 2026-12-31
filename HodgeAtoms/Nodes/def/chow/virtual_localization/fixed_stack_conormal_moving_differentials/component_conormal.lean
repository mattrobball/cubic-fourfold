module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedInclusion
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedStack_isDM
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.component_factor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.moving

/-!
# The conormal sheaf of a fixed component is the moving part of the differentials
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.EquivariantFixedComponentData

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" G "," F ")" => trivialCoherentAction (yonedaGrp.obj G) (F).val
/-- The split torus of rank `r` over `k`. -/
local notation "Tor(" k ", " r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
/-- The action of the coordinate torus on the ambient stack. -/
local notation "CoordAct(" D ", " k ", " r ")" =>
  (((EquivariantDMStack.action (space D)).restrictGroup (yonedaGrp.map (isogeny D))).restrictGroup
    (yonedaGrp.map (Iso.hom (splitTorusOverSpecIso k (ULift.{0} (Fin r))))))

/-- Let `F` be a connected component of the stack of torus fixed points of `X`. For every
equivariant structure on the inclusion of `F`, the conormal differential identifies the conormal
module of `F` with the moving part of the restricted differentials of `X`. -/
theorem conormal_moving_of_equivariant {k : Type} [Field k] {r : ℕ}
    (D : EquivariantFixedComponentData k r)
    (α : (BaseAct(Tor(k, r), D.inclusion.stack)).action ⟶ (CoordAct(D, k, r)).action)
    (hi : Stack.IsClosedImmersion D.fixedInclusion.left)
    (hGF : IsDeligneMumford (groupSchemeActionProduct Tor(k, r).X (OnBase D.inclusion.stack)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct Tor(k, r).X (OnBase D.space.stack)).X)
    (hGGF : IsDeligneMumford (tripDom (G := Tor(k, r).X) (OnBase D.inclusion.stack).toBase)) :
    ∀ e vertical,
    let N := coherentFixedConormalDifferential (X := D.space.stack) (F := D.inclusion.stack)
      (CoordAct(D, k, r)) α D.fixedInclusion e vertical hi D.fixedStack_isDM.1 D.space.isDM.1
      hGF hGX hGGF
    ∃ (qc : SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (OnBase D.inclusion.stack).X.toSchPseudofunctor))
        N.differentials)
      (u : N.conormal ≅ moduleMovingSubsheaf r D.inclusion.stack D.fixedStack_isDM.1
        N.differentials qc N.differentialsLinearization),
      u.hom ≫ moduleMovingSubsheafInclusion r D.inclusion.stack D.fixedStack_isDM.1
        N.differentials qc N.differentialsLinearization = N.differential := by
  intro e vertical
  exact coherentFixedConormal_moving_of_fixedCharts (F := D.inclusion.stack) (X := D.space.stack)
    (CoordAct(D, k, r)) α D.fixedInclusion e vertical hi D.fixedStack_isDM.1 D.space.isDM.1
    D.space.isDM.2.1 hGF hGX hGGF
    fun c hc _ T x hx hr => D.exists_chart_factor_of_iso c hc T x hx hr

end HodgeAtoms.EquivariantFixedComponentData
