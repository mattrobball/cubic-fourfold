module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_bundle_pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Pullback.Carrier

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- A common étale neighbourhood of two pairs of ideals gives a nodal chart on
the first expansion whenever the second expansion is nodal over the model base. -/
theorem expansionSheaf_etaleModel {C D U S T : Scheme.{u}}
    (f : C ⟶ S) (d : D ⟶ T) (base : T ⟶ S)
    (t : U ⟶ C) (g : U ⟶ D) [Etale t] [Etale g]
    (hw : t ≫ f = g ≫ d ≫ base)
    (I J : C.IdealSheafData) [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (K L : D.IdealSheafData) [K.sheaf.IsFinitePresentation] [L.sheaf.IsFinitePresentation]
    (hI : I.comap t = K.comap g) (hJ : J.comap t = L.comap g)
    (hn : AtWorstNodalOfRelativeDimensionOne
      (projectiveBundle.projection D (expansionSheaf D K L) ≫ d)) :
    let p := projectiveBundle.projection C (expansionSheaf C I J)
    ∃ (W : Scheme.{u}) (e : W ⟶ projectiveBundle C (expansionSheaf C I J)) (v : W ⟶ T),
      Etale e ∧ Set.range e = p ⁻¹' Set.range t ∧ e ≫ p ≫ f = v ≫ base ∧
      AtWorstNodalOfRelativeDimensionOne v := by
  have fp (M : C.IdealSheafData) [M.sheaf.IsFinitePresentation] :
      (M.comap t).sheaf.IsFinitePresentation := by
    let e := asIso (M.pullbackSheafHom t)
    exact (SheafOfModules.isFinitePresentation U.ringCatSheaf).prop_of_iso
      e (Scheme.Modules.isFinitePresentation_pullback t M.sheaf)
  have := fp I
  have := fp J
  obtain ⟨e, he⟩ := expansionSheaf_projectiveBundle_isPullback t I J
    (I.comap t) (J.comap t) rfl rfl
  obtain ⟨k, hk⟩ := expansionSheaf_projectiveBundle_isPullback g K L
    (I.comap t) (J.comap t) hI.symm hJ.symm
  have : Etale e := MorphismProperty.of_isPullback (P := @Etale) he.flip inferInstance
  have : Etale k := MorphismProperty.of_isPullback (P := @Etale) hk.flip inferInstance
  refine ⟨_, e, k ≫ projectiveBundle.projection D (expansionSheaf D K L) ≫ d,
    inferInstance, Scheme.Pullback.range_fst_of_isPullback he, ?_, hn.comp_of_etale k⟩
  rw [← Category.assoc, he.w, Category.assoc, hw, Category.assoc, Category.assoc,
    hk.w_assoc]

end HodgeAtoms.Stack
