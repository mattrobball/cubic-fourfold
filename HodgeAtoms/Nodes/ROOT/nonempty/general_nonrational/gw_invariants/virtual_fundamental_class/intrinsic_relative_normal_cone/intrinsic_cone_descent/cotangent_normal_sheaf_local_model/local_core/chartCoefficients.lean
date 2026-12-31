module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_translation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalAction

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal


attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed ambient cotangent coefficients and conormal arrow on a chart. -/
theorem chartCoefficients {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) :
    letI := c.isClosedImmersion
    ∃ (G : QuasicoherentSheaf c.U),
    ∃ (d : c.i.conormal ⟶ G),
    Scheme.Modules.isFiniteLocallyFree c.U G.obj ∧
      IsChartCotangentDifferential hS a c G.obj d.hom :=
  letI := c.isClosedImmersion
  let pack {V : c.U.Modules} {d : c.i.conormal.obj ⟶ V}
      (hc : IsChartCotangentDifferential hS a c V d)
      :
      ∃ (H : QuasicoherentSheaf c.U),
      ∃ (f : c.i.conormal ⟶ H),
      Scheme.Modules.isFiniteLocallyFree c.U H.obj ∧
        IsChartCotangentDifferential hS a c H.obj f.hom :=
    let hV := isFiniteLocallyFree_of_isChartCotangentDifferential hS a c V d hc
    ⟨⟨V, Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hV⟩, ⟨d⟩, hV, hc⟩
  pack (chartCotangentModel hS a c)

end CotangentLocal
end HodgeAtoms.Stack
