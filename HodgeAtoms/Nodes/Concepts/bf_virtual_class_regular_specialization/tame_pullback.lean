module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.kresch_boundary
import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm.coheight_one

public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (IsNormalScheme)
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms

universe u

variable {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]

/-- A commuting map of branch closures identifies pullback of residues
in the two component function fields with the map on stalks. -/
theorem regularSpecialization_branchFieldMap (p : X ⟶ Y) (x : X)
    (q : cycleComponent X x ⟶ cycleComponent Y (p x)) [IsDominant q]
    (hq : q ≫ cycleComponentι Y (p x) = cycleComponentι X x ≫ p)
    (a : Y.presheaf.stalk (p x)) :
    q.functionFieldMap (cycleComponentFunctionFieldEquiv (p x) (Y.residue (p x) a)) =
      cycleComponentFunctionFieldEquiv x (X.residue x (p.stalkMap x a)) := by
  obtain ⟨U, hU, s, rfl⟩ := Y.presheaf.exists_germ_eq a
  let i := cycleComponentι Y (p x)
  let j := cycleComponentι X x
  have hn : Nonempty (i ⁻¹ᵁ U) := by
    refine ⟨⟨genericPoint _, ?_⟩⟩
    change cycleComponentι Y (p x) (genericPoint _) ∈ U
    have hgen : cycleComponentι Y (p x) (genericPoint _) = p x :=
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton _
    rwa [hgen]
  rw [p.germ_stalkMap_apply, cycleComponentFunctionFieldEquiv_residue_germ hU,
    cycleComponentFunctionFieldEquiv_residue_germ (show x ∈ p ⁻¹ᵁ U from hU)]
  refine (ConcreteCategory.congr_hom (q.germToFunctionField_functionFieldMap (i ⁻¹ᵁ U))
    (i.app U s)).trans ?_
  have he : ∀ (f g : cycleComponent X x ⟶ Y) (h : f = g)
      [Nonempty (f ⁻¹ᵁ U)] [Nonempty (g ⁻¹ᵁ U)],
      (cycleComponent X x).germToFunctionField (f ⁻¹ᵁ U) (f.app U s) =
        (cycleComponent X x).germToFunctionField (g ⁻¹ᵁ U) (g.app U s) := by
    rintro f _ rfl _ _
    rfl
  have hn' : Nonempty ((j ≫ p) ⁻¹ᵁ U) := by
    rw [show j ≫ p = q ≫ i from hq.symm]
    exact inferInstanceAs (Nonempty (q ⁻¹ᵁ (i ⁻¹ᵁ U)))
  exact @he (q ≫ i) (j ≫ p) hq (inferInstanceAs (Nonempty (q ⁻¹ᵁ (i ⁻¹ᵁ U)))) hn'

/-- Along a refinement preserving both parameter orders, the common-branch
unit in the Kresch boundary pulls back to the corresponding unit upstairs. -/
theorem regularSpecialization_tamePullback
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsNormalScheme X] [IsNormalScheme Y]
    (p : X ⟶ Y) [IsDominant p] (x : X) (hx : Order.coheight x = 1)
    (hy : Order.coheight (p x) = 1)
    (q : cycleComponent X x ⟶ cycleComponent Y (p x)) [IsDominant q]
    (hq : q ≫ cycleComponentι Y (p x) = cycleComponentι X x ≫ p)
    (f g : Y.functionFieldˣ)
    (hf : X.ord (p.functionFieldMap f.val) x = Y.ord f.val (p x))
    (hg : X.ord (p.functionFieldMap g.val) x = Y.ord g.val (p x)) :
    Units.map q.functionFieldMap.hom.toMonoidHom (tameResidue Y (p x) hy f g) =
      tameResidue X x hx (Units.map p.functionFieldMap.hom.toMonoidHom f)
        (Units.map p.functionFieldMap.hom.toMonoidHom g) := by
  classical
  let r := g ^ Y.ord f.val (p x) / f ^ Y.ord g.val (p x)
  have hr : Y.ord r.val (p x) = 0 := by
    simp only [r, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val]
    rw [Scheme.ord_div _ (zpow_ne_zero _ g.ne_zero) (zpow_ne_zero _ f.ne_zero),
      Scheme.ord_zpow, Scheme.ord_zpow, mul_comm, sub_self]
  obtain ⟨v, hv⟩ := exists_branchUnits_of_ord_zero r {p x} (by simpa using hy)
  let u := v ⟨p x, by simp⟩
  have hu : algebraMap (Y.presheaf.stalk (p x)) Y.functionField u.val =
      g.val ^ Y.ord f.val (p x) / f.val ^ Y.ord g.val (p x) := by
    simpa only [r, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val] using
      hv ⟨p x, by simp⟩ hr
  have dx : IsDiscreteValuationRing (X.presheaf.stalk x) :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.isDiscreteValuationRing_stalk x hx
  have dy : IsDiscreteValuationRing (Y.presheaf.stalk (p x)) :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.isDiscreteValuationRing_stalk (p x) hy
  let w := Units.map (p.stalkMap x).hom.toMonoidHom u
  rw [tameResidue_eq_of_eq Y (p x) hy f g u (by
    rwa [← AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac _ hy _ f.ne_zero,
         ← AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac _ hy _ g.ne_zero])]
  rw [tameResidue_eq_of_eq X x hx _ _ w]
  · exact Units.ext (regularSpecialization_branchFieldMap p x q hq u.val)
  · have hf' := (Units.map p.functionFieldMap.hom.toMonoidHom f).ne_zero
    have hg' := (Units.map p.functionFieldMap.hom.toMonoidHom g).ne_zero
    rw [← AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac _ hx _ hf',
        ← AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac _ hx _ hg']
    change algebraMap (X.presheaf.stalk x) X.functionField (p.stalkMap x u.val) =
      p.functionFieldMap.hom g.val ^ X.ord (p.functionFieldMap f.val) x /
        p.functionFieldMap.hom f.val ^ X.ord (p.functionFieldMap g.val) x
    rw [← p.functionFieldMap_algebraMap_stalk, hu, map_div₀, map_zpow₀, map_zpow₀, hf, hg]

end HodgeAtoms
