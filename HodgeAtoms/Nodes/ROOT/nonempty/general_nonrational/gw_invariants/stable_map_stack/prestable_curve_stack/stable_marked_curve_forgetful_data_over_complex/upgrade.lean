module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkGeometricFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Separated

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- The exceptional component contracts scheme-theoretically since it is reduced.
Its intersections with other components are necessarily nonsmooth points. -/
@[blueprint "HodgeAtoms.Stack.extraMarkGeometric_upgrade"]
theorem extraMarkGeometric_upgrade {K : Type u} [Field K] {m n : ℕ}
    {P : PointedPrestableFamily (Spec (.of K)) m}
    {Q : PointedPrestableFamily (Spec (.of K)) n}
    {r : P.total ⟶ Q.total} {δ : Spec (.of K) ⟶ Q.total}
    {i : Fin m} {s : Fin n → Fin m}
    {extra : Set P.total → {Z : Scheme.{u}} → (Z ⟶ P.total) → Set P.total → Prop}
    (hr : r ≫ Q.toBase = P.toBase) (hδ : δ ≫ Q.toBase = 𝟙 _)
    (h : ExtraMarkGeometricFiberDescription P Q r δ i s extra) :
    ExtraMarkGeometricFiberDescription P Q r δ i s (fun _ {_Z} e A =>
      e ≫ r = e ≫ P.toBase ≫ δ ∧
      (δ (IsLocalRing.closedPoint K) ∉ Q.toBase.smoothLocus →
        ∃ x y, x ≠ y ∧ A = {x,y} ∧ x ∉ P.toBase.smoothLocus ∧ y ∉ P.toBase.smoothLocus)) := by
  refine ⟨h.isIso_of_smooth_unmarked, ?_⟩
  intro k p hbad
  obtain ⟨E,hE,hp,hL,hi,hpre,hoff,hm,hn,-⟩ := h.exceptional hbad
  refine ⟨E,hE,hp,hL,hi,hpre,hoff,hm,hn,?_,?_⟩
  · have : IsLocallyNoetherian P.total := LocallyOfFiniteType.isLocallyNoetherian P.toBase
    have : CompactSpace P.total := QuasiCompact.compactSpace_of_compactSpace P.toBase
    have : IsNoetherian P.total := {}
    let e := P.total.irreducibleComponentι E hE
    have : IsClosedImmersion (δ ≫ Q.toBase) := by rw [hδ]; infer_instance
    have : IsClosedImmersion δ := IsClosedImmersion.of_comp δ Q.toBase
    let t := pullback.fst (e ≫ r) δ
    have : Surjective t := by
      constructor
      intro x
      have hx : e x ∈ E := x.2
      have hpx : e x ∈ r ⁻¹' ({p} : Set Q.total) := Set.ext_iff.mp hpre (e x) |>.mpr hx
      obtain ⟨z,hz,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := e ≫ r) (g := δ)
        x k (by rw [Scheme.Hom.comp_apply]; exact hpx)
      exact ⟨z,hz⟩
    obtain ⟨u,-⟩ := hL
    have : IsReduced (P.total.irreducibleComponent E hE) := isReduced_of_isOpenImmersion u.hom
    have : IsIso t := isIso_of_isClosedImmersion_of_surjective t
    apply (cancel_epi t).mp
    have adj : t ≫ e ≫ r = pullback.snd (e ≫ r) δ ≫ δ := pullback.condition
    have aux := congrArg (fun a => a ≫ Q.toBase) adj
    simp only [Category.assoc, hr, hδ, Category.comp_id] at aux
    change t ≫ e ≫ r = t ≫ e ≫ P.toBase ≫ δ
    rw [adj, ← Category.assoc e, ← Category.assoc]
    rw [aux]
  · intro hnode
    obtain ⟨x,y,hxy,ha⟩ := Set.ncard_eq_two.mp (hn hnode)
    have ns (z : P.total) (hz : z ∈ ({x,y} : Set P.total)) : z ∉ P.toBase.smoothLocus := by
      rw [← ha] at hz
      obtain ⟨hz, hz'⟩ := hz
      obtain ⟨Z,hZ⟩ := Set.mem_iUnion.mp hz'
      intro hs
      exact Z.2.2 (eq_of_mem_smoothLocus_irreducibleComponents P.toBase hs Z.2.1 hE hZ hz)
    exact ⟨x,y,hxy,ha,ns x (by simp),ns y (by simp)⟩

end HodgeAtoms.Stack
