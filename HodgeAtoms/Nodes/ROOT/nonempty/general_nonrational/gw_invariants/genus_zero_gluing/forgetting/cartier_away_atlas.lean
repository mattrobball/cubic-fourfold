module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_away
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_mark_polynomial
import StacksFrontier.AlgebraicGeometry.Spaces.FittingClosedSubspaces

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem forgettingCartier_away_atlas {S V : Scheme.{0}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase)
    (sF : F.IsStableMap) (sG : G.IsStableMap)
    (ρ : F.curve.total ⟶ G.curve.total) (hr : ρ ≫ G.curve.toBase = F.curve.toBase)
    (hfib : IsForgottenMarkFiberContraction F G 0 ρ hr)
    (hm : ρ ≫ G.map = F.map)
    (hs : ∀ i : Fin n, F.curve.marking i.succ ≫ ρ = G.curve.marking i)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (hzero : F.curve.marking 0 ≫ ρ = δ)
    (i : Fin n)
    (s : S) (hne : δ s ≠ G.curve.marking i s) :
    ∃ (A : Type) (_ : CommRing A) (b : Spec (.of A) ⟶ S) (_ : Etale b) (a : A),
      let X := Spec (CommRingCat.of (Polynomial A))
      let σ (x : A) := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x))
      s ∈ Set.range b.base ∧ Function.Injective (fun y => y * (Scheme.ΓSpecIso (.of A)).inv.hom a) ∧
      (∀ {T : Scheme.{0}} (z : T ⟶ Spec (.of A)), z ≫ b ≫ δ = z ≫ b ≫ G.curve.marking i ↔
        z.appTop ((Scheme.ΓSpecIso (.of A)).inv.hom a) = 0) ∧
      ∃ (U W : Scheme.{0}) (t : U ⟶ G.curve.total) (g : U ⟶ X)
        (e : W ⟶ F.curve.total)
        (v : W ⟶ X) (r : W ⟶ U) (l : Spec (.of A) ⟶ W)
        (h : Polynomial A →ₐ[A] Polynomial A),
        Etale t ∧ Etale g ∧ Etale e ∧ Etale v ∧
        t ≫ G.curve.toBase = g ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) ≫ b ∧
        e ≫ ρ = r ≫ t ∧ r ≫ g = v ≫ Spec.map (CommRingCat.ofHom h.toRingHom) ∧
        h Polynomial.X = algebraMap A (Polynomial A) a * Polynomial.X ∧
        l ≫ e = b ≫ F.curve.marking i.succ ∧ l ≫ v = σ 0 := by
  obtain ⟨O, D, e, l, hsO, he, hea, hl, hsep⟩ :=
    forgettingCartier_away F G hF hG sF sG ρ hr hfib hm hs δ hδ hzero i s hne
  let P := F.curve.pullback O.ι
  let x : O.toScheme := ⟨s, hsO⟩
  let μ := P.marking i.succ
  have : PrestableFamily P.toBase := P.prestableFamily
  have hμ : μ ≫ P.toBase = 𝟙 _ := P.marking_comp_toBase _
  obtain ⟨A, c, b, hb, _, hcov, U, t, g, _, m, ht, hg, hw, _, _, hm', _, _, _, qm⟩ :=
    exists_etale_markedPolynomialChart_section hμ hμ inferInstance inferInstance x rfl
      (P.range_marking_subset_smoothLocus i.succ ⟨x, rfl⟩)
  let π := pullback.fst F.curve.toBase O.ι
  let w := t ≫ π
  have hwF : w ≫ F.curve.toBase =
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) ≫ b ≫ O.ι := by
    have hp : π ≫ F.curve.toBase = P.toBase ≫ O.ι := pullback.condition
    rw [show w = t ≫ π from rfl, Category.assoc, hp, ← Category.assoc, hw,
      Category.assoc, Category.assoc]
  have hmw : m ≫ w = b ≫ O.ι ≫ F.curve.marking i.succ := by
    have hπ : μ ≫ π = O.ι ≫ F.curve.marking i.succ := F.curve.pullback_marking_fst _ _
    rw [show w = t ≫ π from rfl, ← Category.assoc, hm', Category.assoc, hπ]
  have hml : m ≫ w = (b ≫ l) ≫ e := by rw [hmw, Category.assoc, hl]
  let W := pullback w e
  let j := pullback.fst w e
  let k := pullback.snd w e
  let L := pullback.lift m (b ≫ l) hml
  let H := AlgHom.id A (Polynomial A)
  have hw' : Etale w := by unfold w π; infer_instance
  have hj : Etale j := by unfold j; infer_instance
  have hk : Etale k := by unfold k; infer_instance
  refine ⟨A, c, b ≫ O.ι, inferInstance, 1, ?_, ?_, ?_, W, W, k ≫ e ≫ ρ, j ≫ g,
    k ≫ e, j ≫ g, 𝟙 W, L, H, ?_, inferInstance, inferInstance, inferInstance,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hcov
    exact ⟨y, congrArg O.ι hy⟩
  · simp only [map_one, mul_one]
    exact (Function.injective_id : Function.Injective
      (fun y : Γ(Spec (.of A), ⊤) => y))
  · intro T z
    rw [map_one, map_one]
    constructor
    · intro hz
      have : IsEmpty T := by
        by_contra! hn
        exact hsep (z ≫ b) (by simpa only [Category.assoc] using hz)
      have eq : (⊤ : T.Opens) = ⊥ := by ext y; exact isEmptyElim y
      have : Subsingleton Γ(T, ⊤) := by rw [eq]; infer_instance
      exact Subsingleton.elim _ _
    · intro hz
      have : IsEmpty T := Stacks.AlgebraicGeometry.Scheme.isEmpty_of_one_eq_zero hz
      exact isInitialOfIsEmpty.hom_ext _ _
  · have : Etale (e ≫ ρ) := inferInstance
    infer_instance
  · have hkw : k ≫ e = j ≫ w := pullback.condition.symm
    rw [Category.assoc, Category.assoc, hr, ← Category.assoc k, hkw, Category.assoc, hwF,
      Category.assoc]
  · rw [Category.id_comp, Category.assoc]
  · have hH : CommRingCat.ofHom H.toRingHom = 𝟙 (CommRingCat.of (Polynomial A)) := rfl
    rw [hH, Spec.map_id, Category.comp_id, Category.id_comp]
  · rw [map_one, one_mul]
    rfl
  · have hL : L ≫ k = b ≫ l := pullback.lift_snd _ _ _
    rw [← Category.assoc, hL, Category.assoc, hl, Category.assoc]
  · have hL : L ≫ j = m := pullback.lift_fst _ _ _
    rw [← Category.assoc, hL, qm.w, Category.id_comp]

end HodgeAtoms.Stack
