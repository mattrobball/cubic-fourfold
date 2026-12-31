module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair

/-! # Unfolding of the local relation between conormal classes and conormal sections -/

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

/-- The local relation between a conormal class and a conormal section, unfolded. -/
@[blueprint "HodgeAtoms.isDmConormalLocalPair_iff"]
theorem isDmConormalLocalPair_iff (c : Chart) [IsClosedImmersion c.schemeMap] (T : c.site)
    (y : (dmConormalModule i hX hF).val.obj (op (c.inStack T)))
    (n : Γ((Scheme.Modules.pullback (dmChartMap c T)).obj c.schemeMap.conormal.obj, ⊤)) :
    IsDmConormalLocalPair c T y n ↔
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
                (Scheme.Hom.pullbackSections (dmChartPairMap c T W a) _ ⊤ s)) = n := by
  rfl

end HodgeAtoms
