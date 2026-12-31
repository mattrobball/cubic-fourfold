module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.scheme_conormal_lift
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.scheme_conormal_lift
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open AlgebraicGeometry.Scheme

namespace HodgeAtoms

universe u

/-- The scheme pullback square comparison is the composite-pullback comparison of the commuting
square. -/
theorem schemeModulePullbackSquare_eq_pullbackCompIsoOfCommSq {A B C D : Scheme.{u}}
    (a : A ⟶ B) (b : B ⟶ D) (c : A ⟶ C) (d : C ⟶ D) (w : a ≫ b = c ≫ d)
    (M : D.Modules) :
    schemeModulePullbackSquare a b c d w M =
      (Scheme.Modules.pullbackCompIsoOfCommSq ⟨w⟩).hom.app M := by
  rfl

/-- The map `schemeConormalBeta` evaluated on a global section is the composite of the pulled-back
inclusion of the ideal sheaf and the canonical identification of the pullback of the structure
sheaf with the structure sheaf. -/
lemma schemeConormalBeta_apply {U UF W : Scheme.{u}} (j : UF ⟶ U) [IsClosedImmersion j]
    (π : W ⟶ U) (W1 : W.Opens)
    (s : Γ((Scheme.Modules.pullback (W1.ι ≫ π)).obj j.ker.sheaf, ⊤)) :
    schemeConormalBeta j π W1 s =
      ((Scheme.Modules.pullback (W1.ι ≫ π)).map j.ker.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso (W1.ι ≫ π)).hom).app ⊤ s := by
  rfl

end HodgeAtoms
