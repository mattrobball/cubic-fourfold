module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.fibre_criterion

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

theorem newMarkingLine_fibre_criterion {T G X U : Scheme.{0}}
    (π : T ⟶ X) (q : G ⟶ X) [PrestableFamily π] [PrestableFamily q]
    (r : T ⟶ G) (hr : r ≫ q = π) (i : U ⟶ X)
    (hf : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ U),
      IsIso (pullback.map π (s ≫ i) q (s ≫ i) r (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, hr]) (by simp))) :
    IsIso (pullback.map π i q i r (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hr]) (by simp)) := by
  let R := pullback.map π i q i r (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hr]) (by simp)
  let Q := pullback.snd q i
  have hR : R ≫ Q = pullback.snd π i := by simp [R, Q]
  have hcart : IsPullback (pullback.fst π i) R r (pullback.fst q i) := by
    apply IsPullback.of_bot _ (by simp [R]) (IsPullback.of_hasPullback q i)
    rw [hr, show R ≫ pullback.snd q i = _ from hR]
    exact IsPullback.of_hasPullback π i
  have : IsProper (R ≫ Q) := by rw [hR]; infer_instance
  have : Flat (R ≫ Q) := by rw [hR]; infer_instance
  have : LocallyOfFinitePresentation (R ≫ Q) := by rw [hR]; infer_instance
  have : IsSeparated Q := by unfold Q; infer_instance
  have : LocallyOfFiniteType Q := by unfold Q; infer_instance
  apply isIso_of_isIso_geometric_fibres R Q
  intro K _ _ s
  let t := s ≫ i
  let a := pullback.fst Q s
  let b := pullback.snd Q s
  let l := pullback.fst R a
  let k := pullback.snd R a
  have hY : IsPullback (a ≫ pullback.fst q i) b q t :=
    (IsPullback.of_hasPullback Q s).paste_horiz (IsPullback.of_hasPullback q i)
  have hT : IsPullback (l ≫ pullback.fst π i) (k ≫ b) π t := by
    have h := ((IsPullback.of_hasPullback R a).paste_horiz hcart).paste_vert hY
    rwa [hr] at h
  let u := pullback.map π t q t r (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hr]) (by simp)
  have : IsIso u := hf K s
  have he : k ≫ hY.isoPullback.hom = hT.isoPullback.hom ≫ u := by
    apply pullback.hom_ext
    · have hc : l ≫ R = k ≫ a := pullback.condition
      have hu : u ≫ pullback.fst q t = pullback.fst π t ≫ r := by simp [u]
      rw [Category.assoc, hY.isoPullback_hom_fst, Category.assoc, hu,
        ← Category.assoc hT.isoPullback.hom, hT.isoPullback_hom_fst, Category.assoc, hcart.w,
        ← Category.assoc k, ← hc, Category.assoc]
    · simp [u]
  have hk : k = hT.isoPullback.hom ≫ u ≫ hY.isoPullback.inv := by
    rw [← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change IsIso k
  rw [hk]
  infer_instance

end HodgeAtoms.Stack
