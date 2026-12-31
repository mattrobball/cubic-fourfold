module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_configuration_fibres.presheaf_open_immersion_of_etale_atlas

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A monomorphism `k : G ⟶ F` of algebraic spaces over a scheme `T` which is locally of finite
presentation over `T` on some étale presentation and has the infinitesimal lifting property along
affine first-order thickenings is an open immersion of presheaves, provided `F` admits an étale
atlas `a : h_E ⟶ F` pulled back from an étale surjection `u : U ⟶ T` with `q : E ⟶ U` locally of
finite type. -/
@[blueprint "presheaf_open_immersion_of_lfp_formally_etale_mono"]
theorem presheafOpenImmersion_of_lfp_formallyEtale_mono
    {T : Scheme.{u}} {F G : SchemePresheaf.{u}} (pF : F ⟶ yoneda.obj T)
    (hF : IsAlgebraicSpace F) (hG : IsAlgebraicSpace G)
    {E U : Scheme.{u}} (q : E ⟶ U) [LocallyOfFiniteType q]
    (u : U ⟶ T) [Etale u] [Surjective u]
    (a : yoneda.obj E ⟶ F) (ha_atlas : EtaleAtlas a)
    (ha_pb : IsPullback a (yoneda.map q) pF (yoneda.map u))
    (k : G ⟶ F) [Mono k]
    (hLfp : HoldsViaSome @LocallyOfFinitePresentation (k ≫ pF))
    (hLift : ∀ {T₀ T' : Scheme.{u}} [IsAffine T'] (i : T₀ ⟶ T') [IsFirstOrderThickening i]
      (v : yoneda.obj T' ⟶ F),
      (∃ g : yoneda.obj T₀ ⟶ G, g ≫ k = yoneda.map i ≫ v) →
      ∃ l : yoneda.obj T' ⟶ G, l ≫ k = v) :
    (@IsOpenImmersion).presheaf k := by
  exact presheafOpenImmersion_of_mono_of_etaleAtlas pF hF hG a ha_atlas (q ≫ u)
    (ha_pb.w.trans (yoneda.map_comp q u).symm) k hLfp hLift

end HodgeAtoms.Stack
