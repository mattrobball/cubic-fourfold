module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_markings.api
import Mathlib.Logic.Equiv.Fin.Basic

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- Two families of genus-zero prestable curves that are schemes glue at one mark of each. -/
theorem oneNodeCurveGlued_ofPointed {T : Scheme.{u}} {n₁ n₂ k : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂)
    (e : OneNodeMarks i₁ i₂ ≃ Fin k) (P₁ : PointedPrestableFamily T n₁)
    (P₂ : PointedPrestableFamily T n₂) (h₁ : Stack.GenusZero P₁.toBase)
    (h₂ : Stack.GenusZero P₂.toBase) :
    ∃ P : PointedPrestableFamily T k, Stack.GenusZero P.toBase ∧
      Nonempty (OneNodeCurveGlued i₁ i₂ e (MarkedCurveFamily.ofPointed P₁)
        (MarkedCurveFamily.ofPointed P₂) (MarkedCurveFamily.ofPointed P)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.isLt).ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.lt_of_le_of_lt (Nat.zero_le _) i₂.isLt).ne'
  -- Renumber the marks of `P₁` and `P₂` so that `i₁` and `i₂` are last.
  let σ₁ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap i₁ (Fin.last m)
  let σ₂ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap i₂ (Fin.last n)
  let P₁' : PointedPrestableFamily T (m + 1) := P₁.reindex σ₁.toEmbedding
  let P₂' : PointedPrestableFamily T (n + 1) := P₂.reindex σ₂.toEmbedding
  have hσ₁_last : σ₁ (Fin.last m) = i₁ := Equiv.swap_apply_right i₁ (Fin.last m)
  have hσ₂_last : σ₂ (Fin.last n) = i₂ := Equiv.swap_apply_right i₂ (Fin.last n)
  have hσ₁_i₁ : σ₁ i₁ = Fin.last m := Equiv.swap_apply_left i₁ (Fin.last m)
  have hσ₂_i₂ : σ₂ i₂ = Fin.last n := Equiv.swap_apply_left i₂ (Fin.last n)
  have h₁mark : P₁'.marking (Fin.last m) = P₁.marking i₁ :=
    calc P₁'.marking (Fin.last m) = P₁.marking (σ₁ (Fin.last m)) :=
          PointedPrestableFamily.reindex_marking P₁ σ₁.toEmbedding (Fin.last m)
      _ = P₁.marking i₁ := congrArg P₁.marking hσ₁_last
  have h₂mark : P₂'.marking (Fin.last n) = P₂.marking i₂ :=
    calc P₂'.marking (Fin.last n) = P₂.marking (σ₂ (Fin.last n)) :=
          PointedPrestableFamily.reindex_marking P₂ σ₂.toEmbedding (Fin.last n)
      _ = P₂.marking i₂ := congrArg P₂.marking hσ₂_last
  have hσ₁inv : ∀ x : Fin (m + 1), σ₁ (σ₁ x) = x := by
    intro x
    by_cases hx1 : x = i₁
    · subst hx1
      rw [hσ₁_i₁, hσ₁_last]
    · by_cases hx2 : x = Fin.last m
      · subst hx2
        rw [hσ₁_last, hσ₁_i₁]
      · have hx : σ₁ x = x := Equiv.swap_apply_of_ne_of_ne hx1 hx2
        rw [hx, hx]
  have hσ₂inv : ∀ x : Fin (n + 1), σ₂ (σ₂ x) = x := by
    intro x
    by_cases hx1 : x = i₂
    · subst hx1
      rw [hσ₂_i₂, hσ₂_last]
    · by_cases hx2 : x = Fin.last n
      · subst hx2
        rw [hσ₂_last, hσ₂_i₂]
      · have hx : σ₂ x = x := Equiv.swap_apply_of_ne_of_ne hx1 hx2
        rw [hx, hx]
  -- The remaining marks, as elements of `Fin m` and `Fin n`.
  let β₁ : {t : Fin (m + 1) // t ≠ i₁} ≃ Fin m :=
    (Equiv.subtypeEquiv σ₁ (fun x => by
      constructor
      · intro hx htop
        apply hx
        apply σ₁.injective
        rw [htop]
        exact hσ₁_i₁.symm
      · intro hx hxi
        apply hx
        rw [hxi]
        exact hσ₁_i₁)).trans (finSuccAboveEquiv (Fin.last m)).symm
  let β₂ : {t : Fin (n + 1) // t ≠ i₂} ≃ Fin n :=
    (Equiv.subtypeEquiv σ₂ (fun x => by
      constructor
      · intro hx htop
        apply hx
        apply σ₂.injective
        rw [htop]
        exact hσ₂_i₂.symm
      · intro hx hxi
        apply hx
        rw [hxi]
        exact hσ₂_i₂)).trans (finSuccAboveEquiv (Fin.last n)).symm
  have hβ₁ : ∀ t : {t : Fin (m + 1) // t ≠ i₁}, (β₁ t).castSucc = σ₁ t.1 := by
    intro t
    have hne : σ₁ t.1 ≠ Fin.last m := by
      intro heq
      apply t.2
      apply σ₁.injective
      rw [heq]
      exact hσ₁_i₁.symm
    have h2 : β₁ t = (finSuccAboveEquiv (Fin.last m)).symm ⟨σ₁ t.1, hne⟩ := rfl
    rw [h2, finSuccAboveEquiv_symm_apply_last]
    exact Fin.ext rfl
  have hβ₂ : ∀ t : {t : Fin (n + 1) // t ≠ i₂}, (β₂ t).castSucc = σ₂ t.1 := by
    intro t
    have hne : σ₂ t.1 ≠ Fin.last n := by
      intro heq
      apply t.2
      apply σ₂.injective
      rw [heq]
      exact hσ₂_i₂.symm
    have h2 : β₂ t = (finSuccAboveEquiv (Fin.last n)).symm ⟨σ₂ t.1, hne⟩ := rfl
    rw [h2, finSuccAboveEquiv_symm_apply_last]
    exact Fin.ext rfl
  -- Glue the renumbered families and renumber the result by `e`.
  let φ : Fin k ≃ Fin (m + n) :=
    e.symm.trans ((Equiv.sumCongr β₁ β₂).trans finSumFinEquiv)
  let G : PointedPrestableFamily T (m + n) := sectionGluingFamily P₁' P₂'
  let Pf : PointedPrestableFamily T k := G.reindex φ.toEmbedding
  haveI : HasPushout (P₁'.marking (Fin.last m)) (P₂'.marking (Fin.last n)) :=
    hasPushout_of_isClosedImmersion _ _
  let a : P₁.total ⟶ Pf.total := pushout.inl _ _
  let b : P₂.total ⟶ Pf.total := pushout.inr _ _
  have hmarkL : ∀ t : {t : Fin (m + 1) // t ≠ i₁},
      P₁.marking t.1 ≫ a = Pf.marking (e (.inl t)) := by
    intro t
    have h1 : Pf.marking (e (.inl t)) = G.marking (Fin.castAdd n (β₁ t)) := by
      show G.marking (φ (e (.inl t))) = G.marking (Fin.castAdd n (β₁ t))
      congr 1
      show e.symm.trans ((Equiv.sumCongr β₁ β₂).trans finSumFinEquiv) (e (.inl t)) =
        Fin.castAdd n (β₁ t)
      simp [finSumFinEquiv_apply_left]
    calc P₁.marking t.1 ≫ a = P₁.marking (σ₁ (β₁ t).castSucc) ≫ a := by
          rw [hβ₁ t, hσ₁inv]
      _ = P₁'.marking (β₁ t).castSucc ≫ a :=
          congrArg (· ≫ a) (show P₁.marking (σ₁ (β₁ t).castSucc) =
            P₁'.marking (β₁ t).castSucc from
            (PointedPrestableFamily.reindex_marking P₁ σ₁.toEmbedding
              (β₁ t).castSucc).symm)
      _ = G.marking (Fin.castAdd n (β₁ t)) :=
          (sectionGluingMarkings_castAdd P₁' P₂' (β₁ t)).symm
      _ = Pf.marking (e (.inl t)) := h1.symm
  have hmarkR : ∀ t : {t : Fin (n + 1) // t ≠ i₂},
      P₂.marking t.1 ≫ b = Pf.marking (e (.inr t)) := by
    intro t
    have h1 : Pf.marking (e (.inr t)) = G.marking (Fin.natAdd m (β₂ t)) := by
      show G.marking (φ (e (.inr t))) = G.marking (Fin.natAdd m (β₂ t))
      congr 1
      show e.symm.trans ((Equiv.sumCongr β₁ β₂).trans finSumFinEquiv) (e (.inr t)) =
        Fin.natAdd m (β₂ t)
      simp [finSumFinEquiv_apply_right]
    calc P₂.marking t.1 ≫ b = P₂.marking (σ₂ (β₂ t).castSucc) ≫ b := by
          rw [hβ₂ t, hσ₂inv]
      _ = P₂'.marking (β₂ t).castSucc ≫ b :=
          congrArg (· ≫ b) (show P₂.marking (σ₂ (β₂ t).castSucc) =
            P₂'.marking (β₂ t).castSucc from
            (PointedPrestableFamily.reindex_marking P₂ σ₂.toEmbedding
              (β₂ t).castSucc).symm)
      _ = G.marking (Fin.natAdd m (β₂ t)) :=
          (sectionGluingMarkings_natAdd P₁' P₂' (β₂ t)).symm
      _ = Pf.marking (e (.inr t)) := h1.symm
  have hgenus : Stack.GenusZero Pf.toBase := by
    show Stack.GenusZero G.toBase
    exact genusZero_sectionGluingFamily P₁' P₂' h₁ h₂
  have hpo : IsPushout (P₁.marking i₁) (P₂.marking i₂) a b := by
    have h := (sectionGluing_pushout P₁' P₂').1
    exact h₁mark ▸ h₂mark ▸ h
  let leftO : (MarkedCurveFamily.ofPointed P₁).space ⟶
      (MarkedCurveFamily.ofPointed Pf).space :=
    Over.homMk (AlgSpace.ofScheme.map a) (by
      show AlgSpace.ofScheme.map a ≫ AlgSpace.ofScheme.map G.toBase =
        AlgSpace.ofScheme.map P₁.toBase
      rw [← CategoryTheory.Functor.map_comp]
      congr 1
      show a ≫ G.toBase = P₁.toBase
      exact pushout.inl_desc _ _ _)
  let rightO : (MarkedCurveFamily.ofPointed P₂).space ⟶
      (MarkedCurveFamily.ofPointed Pf).space :=
    Over.homMk (AlgSpace.ofScheme.map b) (by
      show AlgSpace.ofScheme.map b ≫ AlgSpace.ofScheme.map G.toBase =
        AlgSpace.ofScheme.map P₂.toBase
      rw [← CategoryTheory.Functor.map_comp]
      congr 1
      show b ≫ G.toBase = P₂.toBase
      exact pushout.inr_desc _ _ _)
  have hleft_mark : ∀ t : {t : Fin (m + 1) // t ≠ i₁},
      (MarkedCurveFamily.ofPointed P₁).marking t.1 ≫ leftO.left =
        (MarkedCurveFamily.ofPointed Pf).marking (e (.inl t)) := by
    intro t
    show AlgSpace.ofScheme.map (P₁.marking t.1) ≫ AlgSpace.ofScheme.map a =
      AlgSpace.ofScheme.map (Pf.marking (e (.inl t)))
    rw [← CategoryTheory.Functor.map_comp, hmarkL t]
  have hright_mark : ∀ t : {t : Fin (n + 1) // t ≠ i₂},
      (MarkedCurveFamily.ofPointed P₂).marking t.1 ≫ rightO.left =
        (MarkedCurveFamily.ofPointed Pf).marking (e (.inr t)) := by
    intro t
    show AlgSpace.ofScheme.map (P₂.marking t.1) ≫ AlgSpace.ofScheme.map b =
      AlgSpace.ofScheme.map (Pf.marking (e (.inr t)))
    rw [← CategoryTheory.Functor.map_comp, hmarkR t]
  refine ⟨Pf, hgenus, ⟨leftO, rightO, hleft_mark, hright_mark, ?_⟩⟩
  -- Étale-locally the gluing is seen on the trivial cover: the charts are
  -- the pullbacks along the identity, and the chart maps are `a` and `b`.
  refine ⟨Scheme.Cover.mkOfCovers (P := @Etale) PUnit (fun _ => T) (fun _ => 𝟙 T)
    (fun t => ⟨PUnit.unit, t, rfl⟩) (fun _ => inferInstance), fun i => ?_⟩
  let c₁ : pullback (yoneda.map P₁.toBase) (yoneda.map (𝟙 T)) ≅ yoneda.obj P₁.total :=
    asIso (pullback.fst _ _)
  let c₂ : pullback (yoneda.map P₂.toBase) (yoneda.map (𝟙 T)) ≅ yoneda.obj P₂.total :=
    asIso (pullback.fst _ _)
  let c : pullback (yoneda.map Pf.toBase) (yoneda.map (𝟙 T)) ≅ yoneda.obj Pf.total :=
    asIso (pullback.fst _ _)
  have hc₁ : IsCurveChart (MarkedCurveFamily.ofPointed P₁) (𝟙 T) P₁ c₁ := by
    refine ⟨?_, ?_⟩
    · change pullback.fst _ _ ≫ yoneda.map P₁.toBase = pullback.snd _ _
      simpa using pullback.condition (f := yoneda.map P₁.toBase) (g := yoneda.map (𝟙 T))
    · intro j
      change yoneda.map (P₁.marking j) ≫ c₁.inv ≫ c₁.hom =
        yoneda.map (𝟙 T) ≫ yoneda.map (P₁.marking j)
      simp
  have hc₂ : IsCurveChart (MarkedCurveFamily.ofPointed P₂) (𝟙 T) P₂ c₂ := by
    refine ⟨?_, ?_⟩
    · change pullback.fst _ _ ≫ yoneda.map P₂.toBase = pullback.snd _ _
      simpa using pullback.condition (f := yoneda.map P₂.toBase) (g := yoneda.map (𝟙 T))
    · intro j
      change yoneda.map (P₂.marking j) ≫ c₂.inv ≫ c₂.hom =
        yoneda.map (𝟙 T) ≫ yoneda.map (P₂.marking j)
      simp
  have hc : IsCurveChart (MarkedCurveFamily.ofPointed Pf) (𝟙 T) Pf c := by
    refine ⟨?_, ?_⟩
    · change pullback.fst _ _ ≫ yoneda.map Pf.toBase = pullback.snd _ _
      simpa using pullback.condition (f := yoneda.map Pf.toBase) (g := yoneda.map (𝟙 T))
    · intro j
      change yoneda.map (Pf.marking j) ≫ c.inv ≫ c.hom =
        yoneda.map (𝟙 T) ≫ yoneda.map (Pf.marking j)
      simp
  refine ⟨P₁, P₂, Pf, c₁, c₂, c, a, b, ⟨hc₁, hc₂, hc⟩, hpo, ?_, ?_,
    hc₁.map_inv_snd hc a (pushout.inl_desc _ _ _), hc₂.map_inv_snd hc b (pushout.inr_desc _ _ _)⟩
  · change yoneda.map a ≫ c.inv ≫ c.hom = c₁.inv ≫ c₁.hom ≫ yoneda.map a
    simp
  · change yoneda.map b ≫ c.inv ≫ c.hom = c₂.inv ≫ c₂.hom ≫ yoneda.map b
    simp

end HodgeAtoms
