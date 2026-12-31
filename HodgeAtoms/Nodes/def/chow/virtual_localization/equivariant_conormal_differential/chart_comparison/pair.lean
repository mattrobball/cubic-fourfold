module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.dmChartMap
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map

/-!
# The local relation between conormal classes and conormal sections on a chart

A section of the restriction of the conormal module to the étale site of a chart is related to a
section of the conormal sheaf when both are built from one section of the ideal sheaf on a chart of
the target.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)

/-- The class `y` and the conormal section `n` over an étale scheme `T` of the source chart come
from one section `s` of the ideal sheaf on a chart `W` of the target: a section pair `a` into `W`
over the restricted chart square, and a section of the kernel of `i⁻¹ O_X ⟶ O_F` equal to the
pull back of the function of `s`. -/
@[blueprint "HodgeAtoms.IsDmConormalLocalPair"]
def IsDmConormalLocalPair (c : Chart) [IsClosedImmersion c.schemeMap] (T : c.site)
    (y : (dmConormalModule i hX hF).val.obj (op (c.inStack T)))
    (n : Γ((Scheme.Modules.pullback (dmChartMap c T)).obj c.schemeMap.conormal.obj, ⊤)) : Prop :=
  ∃ (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (π : W.object ⟶ c.target.object)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack T)))
    (s : Γ((Scheme.Modules.pullback (dmEtaleChartMap π)).obj c.schemeMap.ker.sheaf, ⊤))
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op (c.inStack T))),
    ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T)) a =
        dmChartRestrictedSquare c T ∧
      dmConormalKernelInclusion i hX hF _ x =
        dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
          (dmChartFunction W
            (((Scheme.Modules.pullback (dmEtaleChartMap π)).map c.schemeMap.ker.sheafι ≫
              (Scheme.Modules.pullbackObjUnitIso (dmEtaleChartMap π)).hom).app ⊤ s)) ∧
      dmConormalClass i hX hF _ x = y ∧
      ∀ w : dmChartPairMap c T W a ≫ dmEtaleChartMap π = dmChartMap c T ≫ c.schemeMap,
        ((Scheme.Modules.pullback (dmChartMap c T)).map
          c.schemeMap.conormalObjIsoPullbackKer.inv).app ⊤
          ((schemeModulePullbackSquare _ _ _ _ w c.schemeMap.ker.sheaf).app ⊤
            (Scheme.Hom.pullbackSections (dmChartPairMap c T W a) _ ⊤ s)) = n

end HodgeAtoms
