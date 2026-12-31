module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.injective_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_rigidity

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Use the old curve as target so no stability condition is needed on the old markings. -/
theorem exists_unique_prestableExpansion_up_to_iso {S : Scheme.{u}} {n : ℕ}
    (Q : PointedPrestableFamily S n) (hQ : GenusZero Q.toBase)
    (δ : S ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 S) :
    let G : PrestableMap Q.toBase n := ⟨Q, 𝟙 _, Category.id_comp _⟩
    ∃ (F : PrestableMap Q.toBase (n+1)) (r : F.curve.total ⟶ Q.total)
      (hr : r ≫ Q.toBase = F.curve.toBase),
      F.map = r ∧ GenusZero F.curve.toBase ∧ F.IsStableMap ∧
      F.curve.marking 0 ≫ r = δ ∧
      (∀ j : Fin n, F.curve.marking j.succ ≫ r = Q.marking j) ∧
      IsForgottenMarkFiberContraction F G 0 r hr ∧
      extraMarkFiberDescription (Nat.succ_pos n)
        (PrestableMap.const (q := 𝟙 S) F.curve (𝟙 S) (by simp))
        (PrestableMap.const (q := 𝟙 S) Q (𝟙 S) (by simp)) (Iso.refl S) r hr δ hδ ∧
      ∀ (F' : PrestableMap Q.toBase (n+1)) (r' : F'.curve.total ⟶ Q.total)
        (hr' : r' ≫ Q.toBase = F'.curve.toBase),
        F'.map = r' → GenusZero F'.curve.toBase → F'.IsStableMap →
        F'.curve.marking 0 ≫ r' = δ →
        (∀ j : Fin n, F'.curve.marking j.succ ≫ r' = Q.marking j) →
        IsForgottenMarkFiberContraction F' G 0 r' hr' →
        ∃! e : F.curve.total ≅ F'.curve.total, e.hom ≫ r' = r ∧
          e.hom ≫ F'.curve.toBase = F.curve.toBase ∧
          ∀ j, F.curve.marking j ≫ e.hom = F'.curve.marking j := by
  intro G
  have hG : G.IsStableMap := isStableMap_of_universallyInjective G
    (show UniversallyInjective (𝟙 Q.total) from inferInstance)
  obtain ⟨F, r, hr, genus, hmap, marks, hzero, hc, extra⟩ :=
    exists_sectionExpansion Q.toBase n G hQ δ hδ
  have hF := isStableMap_of_extraMarkFiberDescription (Nat.succ_pos n) F G genus hQ hG
    r hr δ hδ extra
  have hm : F.map = r := hmap.symm.trans (Category.comp_id r)
  refine ⟨F, r, hr, hm, genus, hF, hzero.symm, marks, hc hG, ?_, ?_⟩
  · obtain ⟨-, -, h0, hs, hgeo⟩ :=
      (extraMarkFiberDescription_iff _ F G _ r hr δ hδ).mp extra
    refine (extraMarkFiberDescription_iff _ _ _ _ _ _ _ _).mpr
      ⟨Category.id_comp _, ?_, h0, hs, hgeo⟩
    change r ≫ (Q.toBase ≫ 𝟙 S) ≫ 𝟙 S = F.curve.toBase ≫ 𝟙 S
    simpa only [Category.comp_id] using hr
  · intro F' r' hr' hm' genus' hF' h0' marks' hc'
    have hmap' : r' ≫ G.map = F'.map := (Category.comp_id r').trans hm'.symm
    obtain ⟨e, he, hb, hj, -⟩ := HodgeAtoms.qstab2ExpansionUniqueness
      (hc hG) hc' hmap hmap' marks marks' δ hδ hzero.symm h0' genus genus' hQ hF hF'
    refine ⟨e, ⟨he, hb, hj⟩, ?_⟩
    rintro a ⟨ha, -, hj'⟩
    have hrig : a.hom ≫ e.inv = 𝟙 _ := by
      refine HodgeAtoms.hom_eq_id_of_isForgottenMarkFiberContraction
        (hc hG) genus hQ (a ≪≫ e.symm) ?_ ?_
      · change (a.hom ≫ e.inv) ≫ r = r
        rw [Category.assoc, (Iso.inv_comp_eq e).mpr he.symm, ha]
      · intro j
        change F.curve.marking j ≫ a.hom ≫ e.inv = F.curve.marking j
        rw [← Category.assoc, hj' j]
        exact ((Iso.eq_comp_inv e).mpr (hj j)).symm
    apply Iso.ext
    exact ((Iso.eq_comp_inv e).mp hrig.symm).symm.trans (Category.id_comp _)

end HodgeAtoms.Stack
