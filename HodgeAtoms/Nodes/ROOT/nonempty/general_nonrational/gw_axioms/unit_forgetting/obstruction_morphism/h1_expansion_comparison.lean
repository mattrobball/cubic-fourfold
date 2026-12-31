module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_rigidity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_retarget

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Over an old stable map and a specified image of the extra section, a
geometric expansion of the underlying curves agrees uniquely with a stable
map contraction. Only the contraction and the markings enter uniqueness. -/
theorem forgettingExpansionComparison {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase)
    (sF : F.IsStableMap) (sG : G.IsStableMap)
    (r : F.curve.total ⟶ G.curve.total) (hr : r ≫ G.curve.toBase = F.curve.toBase)
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hm : r ≫ G.map = F.map)
    (hs : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (h0 : F.curve.marking 0 ≫ r = δ)
    (P : PointedPrestableFamily S (n + 1)) (hP : GenusZero P.toBase)
    (c : P.total ⟶ G.curve.total) (hc : c ≫ G.curve.toBase = P.toBase)
    (hx : extraMarkFiberDescription (Nat.succ_pos n)
      (PrestableMap.const (q := 𝟙 S) P (𝟙 S) (by simp))
      (PrestableMap.const (q := 𝟙 S) G.curve (𝟙 S) (by simp)) (Iso.refl S) c hc δ hδ) :
    ∃! e : F.curve.total ≅ P.total,
      e.hom ≫ c = r ∧ ∀ i, F.curve.marking i ≫ e.hom = P.marking i := by
  let A : PrestableMap q (n + 1) := ⟨P, c ≫ G.map, by rw [Category.assoc, G.w, hc]⟩
  have ha : extraMarkFiberDescription (Nat.succ_pos n) A G (Iso.refl V) c hc δ hδ :=
    extraMarkFiberDescription_retarget (q := q) (n := n)
      (PrestableMap.const (q := 𝟙 S) P (𝟙 S) (by simp))
      (PrestableMap.const (q := 𝟙 S) G.curve (𝟙 S) (by simp)) c hc δ hδ hx G.map G.w
  have sa := isStableMap_of_extraMarkFiberDescription (Nat.succ_pos n) A G hP hG sG c hc δ hδ ha
  have hca := isForgottenMarkFiberContraction_of_extraMarkFiberDescription
    A G hP hG sG c hc δ hδ ha
  obtain ⟨-, -, hz, ht, -⟩ :=
    (extraMarkFiberDescription_iff (Nat.succ_pos n) A G (Iso.refl V) c hc δ hδ).mp ha
  obtain ⟨e, he, -, hemark, -⟩ := qstab2ExpansionUniqueness hfib hca hm rfl hs ht δ hδ
    h0 hz hF hP hG sF sa
  refine ⟨e, ⟨he, hemark⟩, ?_⟩
  rintro d ⟨hd, hdmark⟩
  have hinv : e.inv ≫ r = c := by rw [← he, Iso.inv_hom_id_assoc]
  have hrigid : (d ≪≫ e.symm).hom = 𝟙 _ := by
    refine hom_eq_id_of_isForgottenMarkFiberContraction hfib hF hG (d ≪≫ e.symm) ?_ ?_
    · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hinv, hd]
    · intro i
      rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hdmark]
      have h : F.curve.marking i ≫ e.hom = P.marking i := hemark i
      rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply Iso.ext
  have h := congrArg (fun f : F.curve.total ⟶ F.curve.total => f ≫ e.hom) hrigid
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp] using h

end HodgeAtoms.Stack
