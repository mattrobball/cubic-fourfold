module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.SmoothAtPoint
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Stacks.InfinitesimalLifting

/-- A nonsmooth point remains nonsmooth on a common étale chart, including
an étale change of the model base. -/
theorem not_smoothAt_model_of_etaleChart {C S D T U : Scheme.{u}}
    (f : C ⟶ S) [LocallyOfFinitePresentation f] (d : D ⟶ T)
    (b : T ⟶ S) (t : U ⟶ C) (g : U ⟶ D) [Etale b] [Etale t] [Etale g]
    (hw : t ≫ f = g ≫ d ≫ b) (u : U) (hn : t u ∉ f.smoothLocus) :
    ¬ SmoothAt d (g u) := by
  intro h
  obtain ⟨V, hv, hs⟩ :=
    Stacks.AlgebraicGeometry.smoothAt_has_smooth_open_neighborhood d (g u) h
  have hc : SmoothAt (d ≫ b) (g u) := by
    apply smoothAt_of_smooth_ι_comp _ hv
    rw [← Category.assoc]
    infer_instance
  have hu := smoothAt_comp_of_etale g (d ≫ b) u hc
  rw [← hw, smoothAt_comp_iff_of_etale] at hu
  obtain ⟨W, hw', hW⟩ :=
    Stacks.AlgebraicGeometry.smoothAt_has_smooth_open_neighborhood f (t u) hu
  exact hn ((f.smooth_ι_comp_iff_le_smoothLocus W).mp hW hw')

end HodgeAtoms.Stack
