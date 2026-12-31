module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Regular.RegularSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.unpack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.assemble

public section

open CategoryTheory

namespace HodgeAtoms

universe u

/-- At each localization at a power of `g`, some power of `g` annihilates the
difference of the two families' values. Route (from muse-1216-8ffi / lead-wf-m480):
unpack the spec via `weaklyRegularTopExtLocalizedFamily_unpack_spec`; compare quotient θquot via
`weaklyRegularTopExtLocalizedFamily_thetaTargetEqual` (uses spanning);
build `eB` via `weaklyRegularTopExtLocalizedFamily_localTrivialization`;
get θg equality via `weaklyRegularTopExtLocalizedFamily_thetaEqOfSpecNat`;
show target maps agree by `weaklyRegularTopExtLocalizedFamily_targetMapEqual`;
descend with `weaklyRegularTopExtLocalizedFamily_localizedEqZero`. -/
theorem weaklyRegularTopExtLocalizedFamily_powKillsDiff
    {A : Type u} [CommRing A] [IsNoetherianRing A] {c : ℕ} (f : Fin c → A)
    (Fam Gam : KoszulTopExtFamily f)
    (hFam : weaklyRegularTopExtLocalizationSpec f Fam)
    (hGam : weaklyRegularTopExtLocalizationSpec f Gam)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (P : Type u) [AddCommGroup P]
      [Module (A ⧸ Ideal.ofList (List.ofFn f)) P] [Module A P]
      [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
      [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P]
    (x : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c)
    (φ : P →ₗ[A ⧸ Ideal.ofList (List.ofFn f)] A ⧸ Ideal.ofList (List.ofFn f))
    (p : P) (g : A)
    (hg : Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) g = φ p) :
    ∃ k : ℕ, g ^ k • (Fam.toFun L P x + (-1 : A) • Gam.toFun L P x) = 0 :=
  weaklyRegularTopExtLocalizedFamily_assemble f Fam Gam L P x g
    (weaklyRegularTopExtLocalizedFamily_assemble_key f Fam Gam L P x g
      (weaklyRegularTopExtLocalizedFamily_assemble_eq f Fam Gam L P φ p g hg
        (weaklyRegularTopExtLocalizedFamily_unpack_spec f Fam hFam L g P)
        (weaklyRegularTopExtLocalizedFamily_unpack_spec f Gam hGam L g P)))

end HodgeAtoms
