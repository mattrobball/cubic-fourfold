module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc.eval_public.chartInc
import TauCeti.AlgebraicGeometry.Chow.Basic

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra









lemma isOpenImmersion_away_chartInc {r s a b : Fin 6}
    (g : Localization.Away (chartMinor r s a b)) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (Localization.Away (chartMinor r s a b)) (Localization.Away g))) ≫ chartInc r s a b) := by
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (Localization.Away (chartMinor r s a b)) (Localization.Away g)))) :=
    IsOpenImmersion.of_isLocalization g
  infer_instance

end HodgeAtoms.IncidenceChowClass

end
