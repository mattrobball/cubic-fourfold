module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_degree.fibre_degree_off_point

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
local notation "Pt" => Spec (CommRingCat.of ℂ)

/-- A retraction collapsing the other piece of a closed pushout is an isomorphism
away from the attaching section. -/
@[blueprint "HodgeAtoms.seidelClutchRetraction"]
theorem seidelClutchRetraction {S X Y P : Scheme.{0}} {i : S ⟶ X} {j : S ⟶ Y}
    {a : X ⟶ P} {b : Y ⟶ P} [IsClosedImmersion i] [IsClosedImmersion j]
    (h : IsPushout i j a b) (r : P ⟶ X) (q : Y ⟶ S)
    (ha : a ≫ r = 𝟙 X) (hb : b ≫ r = q ≫ i) :
    ∃ U : X.Opens, (U : Set X) = (Set.range i)ᶜ ∧ IsIso (pullback.snd r U.ι) := by
  let U : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  refine ⟨U, rfl, ?_⟩
  have : IsClosedImmersion a := (pushoutBasic_A4 (S := S) h).1
  have he : b ⁻¹ᵁ (r ⁻¹ᵁ U) = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    change r (b x) ∉ Set.range i at hx
    exact hx ⟨q x, (Scheme.Hom.comp_apply q i x).symm.trans
      ((congrArg (fun l : Y ⟶ X => l x) hb.symm).trans (Scheme.Hom.comp_apply b r x))⟩
  have hia : IsIso (a ∣_ (r ⁻¹ᵁ U)) :=
    Stacks.AlgebraicGeometry.isIso_morphismRestrict_of_isPushout_of_preimage_eq_bot h _ he
  have his : IsIso ((a ≫ r) ∣_ U) := by
    rw [ha, morphismRestrict_id]
    exact inferInstanceAs (IsIso (𝟙 U.toScheme))
  have : IsIso (r ∣_ U) := @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ hia his (morphismRestrict_comp a r U).symm
  rw [← (isPullback_morphismRestrict r U).flip.isoPullback_inv_snd]
  infer_instance

/-- Extend one piece by the constant node value on the opposite piece.
Its intrinsic degree is unchanged by the extension. -/
theorem seidelClutchRetractedDegree (Y : Over Pt) {m n l : ℕ}
    (F : MarkedMapObject Y.hom (𝟙 Pt) (m+1))
    (Q : PointedPrestableFamily Pt (n+1))
    (P : PointedPrestableFamily Pt l) (hz : GenusZero P.toBase)
    (a : F.of.obj.curve.total ⟶ P.total) (b : Q.total ⟶ P.total)
    (ha : a ≫ P.toBase = F.of.obj.curve.toBase) (hb : b ≫ P.toBase = Q.toBase)
    (h : IsPushout (F.of.obj.curve.marking (Fin.last m)) (Q.marking (Fin.last n)) a b) :
    ∃ (g : P.total ⟶ pullback Y.hom (𝟙 Pt)) (hg : g ≫ pullback.snd Y.hom (𝟙 Pt) = P.toBase),
      a ≫ g = F.of.obj.map ∧ b ≫ g = Q.toBase ≫ F.of.obj.ev (Fin.last m) ∧
      markedMapFibreDegree Y.left Y.hom l ⟨⟨⟨P, g, hg⟩, hz⟩⟩ =
        markedMapFibreDegree Y.left Y.hom (m+1) F := by
  let A := F.of.obj.curve
  let i := A.marking (Fin.last m)
  have e : i ≫ 𝟙 A.total = Q.marking (Fin.last n) ≫ Q.toBase ≫ i := by
    rw [← Category.assoc, Q.marking_comp_toBase, Category.id_comp, Category.comp_id]
  let r := h.desc (𝟙 A.total) (Q.toBase ≫ i) e
  have hr : a ≫ r = 𝟙 A.total := h.inl_desc _ _ _
  have hs : b ≫ r = Q.toBase ≫ i := h.inr_desc _ _ _
  have hw : r ≫ A.toBase = P.toBase := by
    apply h.hom_ext
    · rw [← Category.assoc, hr, Category.id_comp, ha]
    · rw [← Category.assoc, hs, Category.assoc, show i ≫ A.toBase = 𝟙 Pt from
        A.marking_comp_toBase _, Category.comp_id, hb]
  have hg : (r ≫ F.of.obj.map) ≫ pullback.snd Y.hom (𝟙 Pt) = P.toBase := by
    rw [Category.assoc, F.of.obj.w]; exact hw
  refine ⟨r ≫ F.of.obj.map, hg, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hr, Category.id_comp]
  · rw [← Category.assoc, hs, Category.assoc]
    exact congrArg (Q.toBase ≫ ·) (F.of.obj.marking_comp_map _)
  · obtain ⟨U, hU, hu⟩ := seidelClutchRetraction h r Q.toBase hr hs
    exact markedMapFibreDegree_eq_of_isIso_off_point Y.left Y.hom l (m+1)
      (η := ⟨⟨⟨P, r ≫ F.of.obj.map, hg⟩, hz⟩⟩) (η' := F)
      r hw (Category.assoc _ _ _).symm i (A.marking_comp_toBase _) U hU hu

end HodgeAtoms
