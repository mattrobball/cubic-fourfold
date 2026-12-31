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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_shifted_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack
universe u

/-- Pull the smooth polynomial chart through an étale comparison of the two
expansion ideals, keeping both projection identities and the actual lifted marking. -/
theorem forgettingCartier_common_chart {C D U S H : Scheme.{u}}
    (t : U ⟶ C) (g : U ⟶ D) [Etale t] [Etale g]
    (I J : C.IdealSheafData) [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (K L : D.IdealSheafData) [K.sheaf.IsFinitePresentation] [L.sheaf.IsFinitePresentation]
    (hI : I.comap t = K.comap g) (hJ : J.comap t = L.comap g)
    (m : S ⟶ U) (b : S ⟶ projectiveBundle C (expansionSheaf C I J))
    (hb : b ≫ projectiveBundle.projection C (expansionSheaf C I J) = m ≫ t)
    (j : H ⟶ projectiveBundle D (expansionSheaf D K L)) [IsOpenImmersion j]
    (z : S ⟶ H)
    (hz : ∀ y : S ⟶ projectiveBundle D (expansionSheaf D K L),
      y ≫ projectiveBundle.projection D (expansionSheaf D K L) = m ≫ g → z ≫ j = y) :
    ∃ (W : Scheme.{u}) (e : W ⟶ projectiveBundle C (expansionSheaf C I J))
      (v : W ⟶ H) (r : W ⟶ U) (l : S ⟶ W),
      Etale e ∧ Etale v ∧
      e ≫ projectiveBundle.projection C (expansionSheaf C I J) = r ≫ t ∧
      r ≫ g = v ≫ j ≫ projectiveBundle.projection D (expansionSheaf D K L) ∧
      l ≫ e = b ∧ l ≫ v = z ∧ l ≫ r = m := by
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
  let q := projectiveBundle.projection U (expansionSheaf U (I.comap t) (J.comap t))
  let x := he.lift b m hb
  have hxe : x ≫ e = b := he.lift_fst _ _ _
  have hxq : x ≫ q = m := he.lift_snd _ _ _
  have hy : z ≫ j = x ≫ k := by
    apply hz
    rw [Category.assoc, hk.w, ← Category.assoc, hxq]
  let u := pullback.fst k j
  let v := pullback.snd k j
  let l := pullback.lift x z hy.symm
  have hu : IsOpenImmersion u := by unfold u; infer_instance
  have hv : Etale v := by unfold v; infer_instance
  refine ⟨_, u ≫ e, v, u ≫ q, l, inferInstance, hv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, he.w, Category.assoc]
  · rw [Category.assoc, show q ≫ g = _ from hk.w.symm, ← Category.assoc,
      show u ≫ k = v ≫ j from pullback.condition, Category.assoc]
  · rw [← Category.assoc, show l ≫ u = x from pullback.lift_fst _ _ _, hxe]
  · exact pullback.lift_snd _ _ _
  · rw [← Category.assoc, show l ≫ u = x from pullback.lift_fst _ _ _, hxq]

end HodgeAtoms.Stack
