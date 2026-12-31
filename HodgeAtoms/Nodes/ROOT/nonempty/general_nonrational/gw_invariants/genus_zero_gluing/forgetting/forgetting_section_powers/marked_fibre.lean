module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.valuative_uniqueness.component_smooth_interior
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- A component of a genus-zero curve with a single attachment and precisely two
markings has three special points. -/
theorem specialPointCount_two_marks_one_attachment
    {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
    (C : PointedPrestableFamily (Spec (.of K)) n)
    [AlgebraicGeometry.IsNoetherian C.total]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit C.total.ringCatSheaf) 1))
    {E : Set C.total} (hE : E ∈ irreducibleComponents C.total)
    (a b : Fin n) (hab : a ≠ b)
    (hmarks : ∀ i, C.marking i (IsLocalRing.closedPoint K) ∈ E ↔ i = a ∨ i = b)
    (hatt : (E ∩ ⋃ Z : {Z : Set C.total // Z ∈ irreducibleComponents C.total ∧ Z ≠ E},
      Z.1).ncard = 1) :
    specialPointCount C hE.1.genericPoint = 3 := by
  classical
  let k := IsLocalRing.closedPoint K
  let J := {Z : Set C.total // Z ∈ irreducibleComponents C.total ∧ Z ≠ E}
  let other := ⋃ Z : J, Z.1
  have : Finite J := by
    have : Finite (irreducibleComponents C.total) :=
      AlgebraicGeometry.finite_irreducibleComponents_of_isNoetherian
    exact Finite.of_injective (fun Z : J => (⟨Z.1, Z.2.1⟩ : irreducibleComponents C.total))
      (fun _ _ e => Subtype.ext (congrArg (fun z : irreducibleComponents C.total => z.val) e))
  have hclosed : IsClosed other :=
    isClosed_iUnion_of_finite (fun Z : J => isClosed_of_mem_irreducibleComponents _ Z.2.1)
  have hsub : otherᶜ ⊆ E := by
    intro z hz
    have hz' : z ∈ ⋃₀ irreducibleComponents C.total := by
      rw [sUnion_irreducibleComponents]
      trivial
    obtain ⟨W, hW, hzw⟩ := Set.mem_sUnion.mp hz'
    by_cases he : W = E
    · rwa [he] at hzw
    exact (hz (Set.mem_iUnion.mpr ⟨⟨W,hW,he⟩,hzw⟩)).elim
  have hsing (z : C.total) (hz : z ∈ E) : z ∉ C.toBase.smoothLocus ↔ z ∈ other := by
    constructor
    · intro hn
      by_contra h
      exact hn (interior_subset_smoothLocus_of_mem_irreducibleComponents K C.toBase hX hE
        (interior_maximal hsub hclosed.isOpen_compl h))
    · intro h hs
      obtain ⟨Z, hZ⟩ := Set.mem_iUnion.mp h
      exact Z.2.2 (eq_of_mem_smoothLocus_irreducibleComponents C.toBase hs Z.2.1 hE hZ hz)
  have hnot (i : Fin n) : C.marking i k ∉ E ∩ other :=
    fun h => (hsing _ h.1).mpr h.2 (C.range_marking_subset_smoothLocus i ⟨k,rfl⟩)
  have heq : {z : C.total | z ∈ E ∧ (z ∉ C.toBase.smoothLocus ∨
        ∃ i, z ∈ Set.range (C.marking i))} =
      insert (C.marking a k) (insert (C.marking b k) (E ∩ other)) := by
    ext z
    constructor
    · rintro ⟨hz, hn | ⟨i, t, rfl⟩⟩
      · exact Or.inr (Or.inr ⟨hz, (hsing _ hz).mp hn⟩)
      · have ht : t = k := Subsingleton.elim _ _
        subst t
        rcases (hmarks i).mp hz with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | ⟨hz, h⟩)
      · exact ⟨(hmarks a).mpr (.inl rfl), .inr ⟨a,k,rfl⟩⟩
      · exact ⟨(hmarks b).mpr (.inr rfl), .inr ⟨b,k,rfl⟩⟩
      · exact ⟨hz, .inl ((hsing _ hz).mpr h)⟩
  have hc : (E ∩ other).ncard = 1 := hatt
  have hfin : (E ∩ other).Finite := Set.finite_of_ncard_pos (by rw [hc]; decide)
  have ha : C.marking a k ∉ insert (C.marking b k) (E ∩ other) :=
    fun h => h.elim (C.marking_apply_ne hab k) (hnot a)
  rw [specialPointCount_eq_ncard_of_component hX hE, heq,
    Set.ncard_insert_of_notMem ha (hfin.insert _), Set.ncard_insert_of_notMem (hnot b) hfin, hc]

/-- When the extra point is an old marking, the geometric description forces
the forgotten-mark contraction criterion without assuming stability of either map. -/
theorem isForgottenMarkFiberContraction_of_extra_at_marking
    {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hF : GenusZero F.curve.toBase) (r : F.curve.total ⟶ G.curve.total)
    (hr : r ≫ G.curve.toBase = F.curve.toBase) (i : Fin n)
    (h0 : F.curve.marking 0 ≫ r = G.curve.marking i)
    (hExtra : extraMarkFiberDescription (Nat.le_add_left 1 n) F G (Iso.refl _) r hr
      (F.curve.marking 0 ≫ r) (by rw [Category.assoc, hr, F.curve.marking_comp_toBase])) :
    IsForgottenMarkFiberContraction F G 0 r hr := by
  rw [HodgeAtoms.isForgottenMarkFiberContraction_iff]
  intro K _ _ t
  have hδ : (F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 S := by
    rw [Category.assoc, hr, F.curve.marking_comp_toBase]
  obtain ⟨_, hmap, hzero, hsucc, hgeo⟩ :=
    (extraMarkFiberDescription_iff (Nat.le_add_left 1 n) F G (Iso.refl _) r hr _ hδ).mp hExtra
  let P := F.pullback t
  let Q := G.pullback t
  let R : P.curve.total ⟶ Q.curve.total :=
    pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, hr]) (by simp)
  let k : Spec (.of K) := IsLocalRing.closedPoint K
  let δ := pullback.lift (t ≫ F.curve.marking 0 ≫ r) (𝟙 _)
    (show (t ≫ F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 _ ≫ t by
      rw [Category.assoc t, hδ, Category.comp_id, Category.id_comp])
  let p : Q.curve.total := δ k
  have hs : ∀ j : Fin n, F.curve.marking j.succ ≫ r = G.curve.marking j := hsucc
  obtain ⟨h0t, hst⟩ := pullbackMarking_comp_pullbackMap F.curve G.curve t hr hδ
    (forgotten := 0) (remaining := Fin.succ) rfl hs
  have hp : Q.curve.marking i k = p := by
    have h : Q.curve.marking i = δ := by
      unfold δ
      apply pullback.hom_ext
      · rw [pullback.lift_fst, h0]
        exact PointedPrestableFamily.pullback_marking_fst _ _ _
      · rw [pullback.lift_snd]
        exact Q.curve.marking_comp_toBase i
    exact congrArg (fun l : Spec (.of K) ⟶ Q.curve.total => l k) h
  have hst' : ∀ j : Fin n, R (P.curve.marking j.succ k) = Q.curve.marking j k := by
    intro j
    rw [← Scheme.Hom.comp_apply, show P.curve.marking j.succ ≫ R = Q.curve.marking j from hst j]
  have h0' : R (P.curve.marking 0 k) = p := by
    rw [← Scheme.Hom.comp_apply, show P.curve.marking 0 ≫ R = δ from h0t]
    rfl
  have hno : ¬ IsIso R := by
    intro hi
    exact P.curve.marking_apply_ne (Fin.succ_ne_zero i) k
      ((Scheme.homeoOfIso (asIso R)).injective ((hst' i).trans (hp.trans h0'.symm)))
  obtain ⟨E, hE, hclosed, hbody⟩ :=
    (hgeo K t).exceptional (.inr ⟨i, hp⟩)
  obtain ⟨_, hm, hpre, hiso, hmarks, _⟩ := hbody
  have hR : R ≫ Q.map = P.map := by
    have hm' : r ≫ G.map = F.map := by simpa using hmap
    have snd : ∀ {m : ℕ} (L : PrestableMap q m),
        (L.pullback t).map ≫ pullback.snd q t = pullback.snd L.curve.toBase t :=
      fun L => pullback.lift_snd _ _ _
    let R' := pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, hr]) (by simp)
    have fr : R' ≫ pullback.fst G.curve.toBase t ≫ G.map =
        pullback.fst F.curve.toBase t ≫ F.map := by
      unfold R'
      rw [← Category.assoc, Stacks.CategoryTheory.Limits.pullback.map_fst,
        Category.assoc, hm']
    have sr : R' ≫ pullback.snd G.curve.toBase t = pullback.snd F.curve.toBase t := by
      unfold R'
      rw [Stacks.CategoryTheory.Limits.pullback.map_snd, Category.comp_id]
    apply pullback.hom_ext
    · exact (Category.assoc R Q.map _).trans ((congrArg (R ≫ ·)
        (PrestableMap.pullback_map_fst G t)).trans (fr.trans
          (PrestableMap.pullback_map_fst F t).symm))
    · exact (Category.assoc R Q.map _).trans ((congrArg (R ≫ ·)
        (snd G)).trans (sr.trans (snd F).symm))
  have he : ∀ z : P.curve.total, z ∈ E ↔ R z = p := by
    intro z
    rw [← hpre]
    rfl
  have hc : P.IsContractedComponent E := by
    refine (PrestableMap.isContractedComponent_iff P).mpr ⟨hE, ?_⟩
    apply Set.subsingleton_of_subset_singleton (a := Q.map p)
    rintro _ ⟨z,hz,rfl⟩
    rw [← hR, Scheme.Hom.comp_apply, (he z).mp hz]
    exact Set.mem_singleton _
  have hmark (j : Fin (n+1)) : P.curve.marking j k ∈ E ↔ j = 0 ∨ j = i.succ := by
    cases j using Fin.cases with
    | zero => exact iff_of_true hm (.inl rfl)
    | succ j =>
      rw [he, hst', ← hp]
      constructor
      · intro h
        exact Or.inr (congrArg Fin.succ (Classical.byContradiction fun hne =>
          Q.curve.marking_apply_ne hne k h))
      · rintro (h | h)
        · exact (Fin.succ_ne_zero j h).elim
        · rw [Fin.succ_injective _ h]
  have : AlgebraicGeometry.IsNoetherian P.curve.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K P.curve.toBase
  have hcount := specialPointCount_two_marks_one_attachment P.curve (hF K t) hE
    0 i.succ (Fin.succ_ne_zero i).symm hmark (hmarks i hp).2
  refine ⟨.inr ⟨E,hc,Set.singleton_subset_iff.mpr hm,hcount⟩,
    ⟨fun _ => hno, fun _ => ⟨E,hc,Set.singleton_subset_iff.mpr hm,hcount⟩⟩, ?_⟩
  intro Z hZ hz _
  have hzE := eq_of_mem_smoothLocus_irreducibleComponents P.curve.toBase
    (P.curve.range_marking_subset_smoothLocus 0 ⟨k,rfl⟩)
    hZ.mem_irreducibleComponents hE (Set.singleton_subset_iff.mp hz) hm
  subst Z
  refine ⟨p,hclosed,hpre,?_,hiso⟩
  exact Set.subsingleton_of_subset_singleton (show R '' E ⊆ {p} from by
    rintro _ ⟨z,hz,rfl⟩
    exact (he z).mp hz)

end HodgeAtoms.Stack
