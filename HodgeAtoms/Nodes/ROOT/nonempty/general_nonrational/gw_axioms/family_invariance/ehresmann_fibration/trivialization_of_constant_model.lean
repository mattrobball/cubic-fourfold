module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.family_invariance.ehresmann_fibration.trivialization_of_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.family_invariance.ehresmann_fibration.point_pullback_embedding

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Analytic local triviality from a constant scheme model on a Zariski open. -/
@[blueprint "trivialization_of_constant_model"]
theorem trivialization_of_constant_model {Y S : Over (Spec ↧ℂ)} (p : Y ⟶ S)
    (s : Point ℂ S) {U : S.left.Opens} (hsU : s.underlying ∈ U)
    {D A : Scheme} (a : D ⟶ Y.left) (b : D ⟶ U.toScheme)
    (a₀ : D ⟶ A) (p₀ : A ⟶ Spec ↧ℂ)
    (h : IsPullback a b p.left U.ι) (h₀ : IsPullback a₀ b p₀ (U.ι ≫ S.hom)) :
    ∃ V : Set (Point ℂ S), IsOpen V ∧ s ∈ V ∧
      ∃ e : ↥(Point.continuousMap p ⁻¹' V) ≃ₜ (↥V × ↥(Point.continuousMap p ⁻¹' {s})),
        ∀ y, (e y).1.val = Point.continuousMap p y.val := by
  let T := ComplexPoint.openScheme S U
  let i := ComplexPoint.openInclusion S U
  let Z := Over.mk (b ≫ U.ι ≫ S.hom)
  let Y0 := Over.mk p₀
  let S0 := Over.mk (𝟙 (Spec ↧ℂ))
  let p0 : Y0 ⟶ S0 := Over.homMk p₀ (Category.comp_id _)
  let q : T ⟶ S0 := Over.homMk T.hom (Category.comp_id _)
  let l : Z ⟶ Y := Over.homMk a (by
    change a ≫ Y.hom = b ≫ U.ι ≫ S.hom
    rw [← Over.w p, ← Category.assoc, h.w, Category.assoc])
  let m : Z ⟶ T := Over.homMk b rfl
  let l0 : Z ⟶ Y0 := Over.homMk a₀ h₀.w
  have h1 : IsPullback l.left m.left p.left i.left := h
  have h2 : IsPullback l0.left m.left p0.left q.left := h₀
  have hab : l ≫ p = m ≫ i := Over.OverMorphism.ext h.w
  have hab0 : l0 ≫ p0 = m ≫ q := Over.OverMorphism.ext h₀.w
  let t := ComplexPoint.asOpenPoint S U s hsU
  have hs : Point.map i t = s := (ComplexPoint.openEquiv S U).apply_symm_apply ⟨s, hsU⟩ |>
    congrArg Subtype.val
  let : Subsingleton (Point ℂ S0) := ⟨fun x y ↦ by
    apply Over.OverMorphism.ext
    have hx : x.left ≫ 𝟙 _ = 𝟙 _ := Over.w x
    have hy : y.left ≫ 𝟙 _ = 𝟙 _ := Over.w y
    simpa using hx.trans hy.symm⟩
  let s0 := Point.map q t
  have hopen : IsOpen ({s0} : Set (Point ℂ S0)) := by
    rw [Set.eq_univ_of_forall (fun x ↦ show x ∈ ({s0} : Set (Point ℂ S0)) from
      Subsingleton.elim x s0)]
    exact isOpen_univ
  let : Unique ↥({s0} : Set (Point ℂ S0)) := ⟨⟨⟨s0, rfl⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
  have key := exists_trivialization_of_squares (p := Point.map p) (i := Point.map i)
    (p0 := Point.map p0) (q := Point.map q)
    (Point.continuous_map p) (ComplexPoint.isOpenEmbedding_map_open S U) (Point.continuous_map q)
    (isEmbedding_point_pair_of_isPullback h1)
    (fun z => (Point.map_comp_apply l p z).symm.trans
      ((congrArg (fun g => Point.map g z) hab).trans (Point.map_comp_apply m i z)))
    (exists_point_of_isPullback h1)
    (isEmbedding_point_pair_of_isPullback h2)
    (fun z => (Point.map_comp_apply l0 p0 z).symm.trans
      ((congrArg (fun g => Point.map g z) hab0).trans (Point.map_comp_apply m q z)))
    (exists_point_of_isPullback h2) t hopen rfl (Homeomorph.uniqueProd _ _).symm
    (fun _ ↦ Subsingleton.elim _ _)
  rw [hs] at key
  exact key

end HodgeAtoms
