module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import StacksFrontier.AlgebraicGeometry.Smooth.SmoothAtSpec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.not_smooth_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_bundle_vanishing
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

open Stacks.InfinitesimalLifting

/-- The inverse image of a finitely presented ideal sheaf along a flat morphism is finitely
presented. -/
theorem idealSheaf_comap_isFinitePresentation {X Y : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    (I : X.IdealSheafData) [I.sheaf.IsFinitePresentation] :
    (I.comap f).sheaf.IsFinitePresentation := by
  let e := asIso (I.pullbackSheafHom f)
  exact (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso
    e (Scheme.Modules.isFinitePresentation_pullback f I.sheaf)

/-- Smoothness of the expansion at the points where the tautological quotient vanishes on the
second summand can be checked on a second curve with a common étale chart. -/
theorem expansionSheaf_mark_smooth_of_common_chart {C D U S T W : Scheme.{u}}
    (f : C ⟶ S) (d : D ⟶ T) (base : T ⟶ S) (a : U ⟶ C) (g : U ⟶ D)
    [Etale base] [Etale a] [Etale g] (hw : a ≫ f = g ≫ d ≫ base)
    (I J : C.IdealSheafData) [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (K L : D.IdealSheafData) [K.sheaf.IsFinitePresentation] [L.sheaf.IsFinitePresentation]
    (hI : I.comap a = K.comap g) (hJ : J.comap a = L.comap g)
    [LocallyOfFinitePresentation (projectiveBundle.projection C (expansionSheaf C I J) ≫ f)]
    (hD : ∀ z : W ⟶ projectiveBundle D (expansionSheaf D K L),
      (Scheme.Modules.pullback (z)).map ((Scheme.Modules.pullback
          (projectiveBundle.projection D (expansionSheaf D K L))).map
        (biprod.inr ≫ cokernel.π (expansionSheafMap D K L) ≫
          eqToHom (expansionSheaf_def D K L).symm) ≫
        projectiveBundle.universalQuotient D (expansionSheaf D K L)) = 0 →
      ∀ x : W, SmoothAt (projectiveBundle.projection D (expansionSheaf D K L) ≫ d) (z x))
    (w : W ⟶ U) (t : W ⟶ projectiveBundle C (expansionSheaf C I J))
    (ht : t ≫ projectiveBundle.projection C (expansionSheaf C I J) = w ≫ a)
    (h0 : (Scheme.Modules.pullback (t)).map ((Scheme.Modules.pullback
          (projectiveBundle.projection C (expansionSheaf C I J))).map
        (biprod.inr ≫ cokernel.π (expansionSheafMap C I J) ≫
          eqToHom (expansionSheaf_def C I J).symm) ≫
        projectiveBundle.universalQuotient C (expansionSheaf C I J)) = 0) (x : W) :
    t x ∈ (projectiveBundle.projection C (expansionSheaf C I J) ≫ f).smoothLocus := by
  have := idealSheaf_comap_isFinitePresentation a I
  have := idealSheaf_comap_isFinitePresentation a J
  obtain ⟨q, hq, hqv⟩ := expansionSheaf_projectiveBundle_vanishing a I J (I.comap a)
    (J.comap a) rfl rfl
  obtain ⟨q', hq', hqv'⟩ := expansionSheaf_projectiveBundle_vanishing g K L (I.comap a)
    (J.comap a) hI.symm hJ.symm
  have : Etale q := MorphismProperty.of_isPullback (P := @Etale) hq.flip inferInstance
  have : Etale q' := MorphismProperty.of_isPullback (P := @Etale) hq'.flip inferInstance
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ ≫ q = t := ⟨hq.lift t w ht, hq.lift_fst _ _ _⟩
  subst hζ
  have hs := hD (ζ ≫ q') ((hqv' ζ).mp ((hqv ζ).mpr h0)) x
  by_contra hn
  refine not_smoothAt_model_of_etaleChart
    (projectiveBundle.projection C (expansionSheaf C I J) ≫ f)
    (projectiveBundle.projection D (expansionSheaf D K L) ≫ d) base q q' ?_ (ζ x) hn hs
  rw [← Category.assoc, hq.w, Category.assoc, hw, Category.assoc, ← Category.assoc q',
    hq'.w, Category.assoc]

end HodgeAtoms.Stack
