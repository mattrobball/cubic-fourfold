module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_etale_projective_charts.hyps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_etale_projective_charts.site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_etale_projective_charts.affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_etale_projective_charts.proj

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "NodalComplex[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "DualizingLine[" f "]" =>
  schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

/-- Every point of the base of a connected nodal family over a quasi-compact
quasi-separated base has an étale neighbourhood by an affine scheme over which the pulled-back
family embeds as a closed subscheme of a projective space over that affine scheme. -/
@[blueprint "nodal_etale_projective_charts"]
theorem nodalEtaleProjectiveCharts {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S]
    [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
    (s : S) :
    ∃ (R : CommRingCat.{u}) (a : Spec R ⟶ S) (v : Spec R), Etale a ∧ a v = s ∧
      ∃ c : ℕ, ∃ i : Limits.pullback f a ⟶
          Proj (homogeneousSubmodule R (ULift.{u} (Fin (c + 2)) → R)),
        IsClosedImmersion i ∧
          i ≫ projToSpec R (ULift.{u} (Fin (c + 2)) → R) = Limits.pullback.snd f a := by
  obtain ⟨hflat, hlfp, hproper, hfib⟩ := nodalEtaleHyps f
  haveI : Flat f := hflat
  haveI : LocallyOfFinitePresentation f := hlfp
  haveI : IsProper f := hproper
  obtain ⟨U, a, u, haet, hu, hproj⟩ := nodalEtaleSite f hfib s
  haveI : Etale a := haet
  obtain ⟨R, a', v, ha'et, hv, hproj'⟩ := nodalEtaleAffine f a u hproj
  obtain ⟨n, i, hi, hiover⟩ := hproj'
  haveI := hi
  obtain ⟨c, j, hjclosed, hjover⟩ := nodalEtaleProj (Limits.pullback.snd f a') i hiover
  exact ⟨R, a', v, ha'et, hv.trans hu, c, j, hjclosed, hjover⟩

end HodgeAtoms
