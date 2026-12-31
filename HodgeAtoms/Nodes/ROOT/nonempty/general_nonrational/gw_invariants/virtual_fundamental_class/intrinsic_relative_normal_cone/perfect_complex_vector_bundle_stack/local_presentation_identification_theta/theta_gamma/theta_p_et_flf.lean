module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts.canonical.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {hStk : F.IsStack (Scheme.fppfTopology.over S)}
  {site : @StackBigFlatSite S F (fun T => hF (op T))}
  {hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X}

/-- `chartEtaleRealizationFlf_of_canonical` for chart comparison maps given up to equality. -/
private theorem flf_of_chartMap
    (v : Sheaf.RingedToposMorphism (thetaR (F := F)) (thetaT (F := F) (site := site)))
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hX v)
    (d : v.geometric.R ⋙ sheafToPresheaf (etaleTopology (sliceExtension F)) (Type 1) ⋙
        (Functor.whiskeringLeft _ _ _).obj (thetaP (F := F)).op ≅
      sheafToPresheaf (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
        site.siteTopology)) (Type 1) ⋙
        (Functor.whiskeringLeft _ _ _).obj (thetaQ (F := F)).op)
    (t : ∀ Z : thetaCharts (F := F),
      v.geometric.L.obj ((presheafToSheaf (etaleTopology (sliceExtension F)) (Type 1)).obj
          (yoneda.obj ((thetaP (F := F)).obj Z))) ⟶
        (presheafToSheaf ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
          site.siteTopology) (Type 1)).obj (yoneda.obj ((thetaQ (F := F)).obj Z)))
    (ht : ∀ Z, t Z = geometricChartComparison (thetaP (F := F)) (thetaQ (F := F)) v.geometric d Z)
    (dat : ∀ Z : thetaCharts (F := F), ChartSliceData (thetaR (F := F))
      (thetaT (F := F) (site := site)) v ((thetaP (F := F)).obj Z) ((thetaQ (F := F)).obj Z) (t Z))
    (Z : thetaCharts (F := F)) (M : FiniteLocallyFreeSheaf (thetaV Z)) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (thetaREt Z))
      ((Sheaf.moduleDirectImage (dat Z).vA).obj ((thetaPFl (site := site) Z).obj M)) := by
  obtain rfl : t = fun Z => geometricChartComparison (thetaP (F := F)) (thetaQ (F := F))
    v.geometric d Z := funext ht
  exact chartEtaleRealizationFlf_of_canonical F hF hStk site hX v hv d Z dat M

/-- The étale realization of a finite locally free sheaf on a chart scheme is finite locally free. -/
theorem thetaPEt_isFiniteLocallyFree
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F))
    (M : FiniteLocallyFreeSheaf (thetaV Z)) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (thetaREt Z))
      ((thetaPEt (site := site) hStk hX Z).obj M) := by
  rw [thetaPEt_eq, thetaVZ_eq_dat]
  exact flf_of_chartMap (thetaVmap (site := site) hStk hX) (thetaVmap_isCanonical hStk hX)
    (thetaD (site := site) hStk hX) (thetaChartMap (site := site) hStk hX)
    (thetaChartMap_eq (site := site) hStk hX) (thetaDat (site := site) hStk hX) Z M

end HodgeAtoms.Stack
