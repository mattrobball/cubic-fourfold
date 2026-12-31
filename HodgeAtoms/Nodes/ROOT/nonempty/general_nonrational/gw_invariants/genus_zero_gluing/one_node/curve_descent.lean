module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_map_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FppfEtaleComparison.Situation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_descent_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_descent_mark

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- A family of marked curves is glued from two others if this is so over the members of an étale
cover of the base, with gluing maps that commute with all arrows. -/
theorem OneNodeCurveGlued.exists_descent {T : Scheme.{u}}
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T) (S : Sieve T)
    (hS : S = Sieve.ofArrows 𝒰.X 𝒰.f) {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {X₁ : Family n₁ T} {X₂ : Family n₂ T} {X₀ : Family k T}
    (Y₁ : ∀ h : S.arrows.category, Family n₁ h.obj.left)
    (c₁ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₁ h) : CoGrothendieck (markedCurveStack.{u} n₁)) ⟶
      CoGrothendieck.mk T X₁)
    (φ₁ : ∀ {h h' : S.arrows.category}, (h ⟶ h') → ((CoGrothendieck.mk h.obj.left (Y₁ h) :
      CoGrothendieck (markedCurveStack.{u} n₁)) ⟶ CoGrothendieck.mk h'.obj.left (Y₁ h')))
    (b₁ : ∀ h : S.arrows.category, (c₁ h).base = h.obj.hom)
    (p₁ : ∀ {h h' : S.arrows.category} (f : h ⟶ h'), (φ₁ f).base = f.hom.left ∧ φ₁ f ≫ c₁ h' = c₁ h)
    (Y₂ : ∀ h : S.arrows.category, Family n₂ h.obj.left)
    (c₂ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₂ h) : CoGrothendieck (markedCurveStack.{u} n₂)) ⟶
      CoGrothendieck.mk T X₂)
    (φ₂ : ∀ {h h' : S.arrows.category}, (h ⟶ h') → ((CoGrothendieck.mk h.obj.left (Y₂ h) :
      CoGrothendieck (markedCurveStack.{u} n₂)) ⟶ CoGrothendieck.mk h'.obj.left (Y₂ h')))
    (b₂ : ∀ h : S.arrows.category, (c₂ h).base = h.obj.hom)
    (p₂ : ∀ {h h' : S.arrows.category} (f : h ⟶ h'), (φ₂ f).base = f.hom.left ∧ φ₂ f ≫ c₂ h' = c₂ h)
    (Y₀ : ∀ h : S.arrows.category, Family k h.obj.left)
    (c₀ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₀ h) : CoGrothendieck (markedCurveStack.{u} k)) ⟶
      CoGrothendieck.mk T X₀)
    (φ₀ : ∀ {h h' : S.arrows.category}, (h ⟶ h') → ((CoGrothendieck.mk h.obj.left (Y₀ h) :
      CoGrothendieck (markedCurveStack.{u} k)) ⟶ CoGrothendieck.mk h'.obj.left (Y₀ h')))
    (b₀ : ∀ h : S.arrows.category, (c₀ h).base = h.obj.hom)
    (p₀ : ∀ {h h' : S.arrows.category} (f : h ⟶ h'), (φ₀ f).base = f.hom.left ∧ φ₀ f ≫ c₀ h' = c₀ h)
    (g : ∀ h : S.arrows.category, OneNodeCurveGlued i₁ i₂ e (familyOf (Y₁ h)) (familyOf (Y₂ h)) (familyOf (Y₀ h)))
    (hl : ∀ {h h' : S.arrows.category} (f : h ⟶ h'), (g h).left.left.hom ≫ markedCurveTotalMap (φ₀ f) =
      markedCurveTotalMap (φ₁ f) ≫ (g h').left.left.hom)
    (hr : ∀ {h h' : S.arrows.category} (f : h ⟶ h'), (g h).right.left.hom ≫ markedCurveTotalMap (φ₀ f) =
      markedCurveTotalMap (φ₂ f) ≫ (g h').right.left.hom) :
    Nonempty (OneNodeCurveGlued i₁ i₂ e (familyOf X₁) (familyOf X₂) (familyOf X₀)) := by
  have hcov : S ∈ Scheme.fppfTopology T := by
    rw [hS]
    exact cover_sieve_mem_fppf 𝒰
  obtain ⟨t₁, ht₁⟩ := exists_descended_totalMap S hcov Y₁ c₁ φ₁ b₁ p₁ Y₀ c₀ φ₀ b₀ p₀
    (fun h => (g h).left.left.hom)
    (fun h => congrArg InducedCategory.Hom.hom (Over.w (g h).left))
    (fun f => hl f)
  obtain ⟨t₂, ht₂⟩ := exists_descended_totalMap S hcov Y₂ c₂ φ₂ b₂ p₂ Y₀ c₀ φ₀ b₀ p₀
    (fun h => (g h).right.left.hom)
    (fun h => congrArg InducedCategory.Hom.hom (Over.w (g h).right))
    (fun f => hr f)
  refine ⟨⟨t₁, t₂, ?_, ?_, ?_⟩⟩
  · intro t
    ext1
    change ((familyOf X₁).marking t.1).hom ≫ t₁.left.hom =
      ((familyOf X₀).marking (e (.inl t))).hom
    exact marking_comp_eq_of_descended 𝒰 S hS Y₁ c₁ b₁ Y₀ c₀ b₀
      (fun h => (g h).left.left.hom)
      (fun h => congrArg InducedCategory.Hom.hom ((g h).left_mark t)) t₁ ht₁
  · intro t
    ext1
    change ((familyOf X₂).marking t.1).hom ≫ t₂.left.hom =
      ((familyOf X₀).marking (e (.inr t))).hom
    exact marking_comp_eq_of_descended 𝒰 S hS Y₂ c₂ b₂ Y₀ c₀ b₀
      (fun h => (g h).right.left.hom)
      (fun h => congrArg InducedCategory.Hom.hom ((g h).right_mark t)) t₂ ht₂
  · let hi : ∀ i : 𝒰.I₀, S.arrows.category := fun i => S.arrows.categoryMk (𝒰.f i) (by
      rw [hS]
      exact (Sieve.mem_ofArrows_iff 𝒰.X 𝒰.f (𝒰.f i)).2 ⟨i, 𝟙 _, (Category.id_comp _).symm⟩)
    have key : ∀ i : 𝒰.I₀, ∃ 𝒱 : Scheme.Cover.{u} Scheme.etalePrecoverage (𝒰.X i),
        ∀ j : 𝒱.I₀, ∃ (P₁ : PointedPrestableFamily (𝒱.X j) n₁)
          (P₂ : PointedPrestableFamily (𝒱.X j) n₂) (P : PointedPrestableFamily (𝒱.X j) k)
          (c₁' : pullback (Over.hom (familyOf (Y₁ (hi i))).space).hom (yoneda.map (𝒱.f j)) ≅
            yoneda.obj P₁.total)
          (c₂' : pullback (Over.hom (familyOf (Y₂ (hi i))).space).hom (yoneda.map (𝒱.f j)) ≅
            yoneda.obj P₂.total)
          (c' : pullback (Over.hom (familyOf (Y₀ (hi i))).space).hom (yoneda.map (𝒱.f j)) ≅
            yoneda.obj P.total) (a : P₁.total ⟶ P.total) (b : P₂.total ⟶ P.total),
          (IsCurveChart (familyOf (Y₁ (hi i))) (𝒱.f j) P₁ c₁' ∧
            IsCurveChart (familyOf (Y₂ (hi i))) (𝒱.f j) P₂ c₂' ∧
            IsCurveChart (familyOf (Y₀ (hi i))) (𝒱.f j) P c') ∧
          IsPushout (P₁.marking i₁) (P₂.marking i₂) a b ∧
          yoneda.map a ≫ c'.inv ≫ pullback.fst _ _ =
            c₁'.inv ≫ pullback.fst _ _ ≫ (g (hi i)).left.left.hom ∧
          yoneda.map b ≫ c'.inv ≫ pullback.fst _ _ =
            c₂'.inv ≫ pullback.fst _ _ ≫ (g (hi i)).right.left.hom ∧
          yoneda.map a ≫ c'.inv ≫ pullback.snd _ _ = c₁'.inv ≫ pullback.snd _ _ ∧
          yoneda.map b ≫ c'.inv ≫ pullback.snd _ _ = c₂'.inv ≫ pullback.snd _ _ :=
      fun i => (g (hi i)).etaleLocally
    choose 𝒱 h𝒱 using key
    refine ⟨𝒰.bind 𝒱, fun idx => ?_⟩
    obtain ⟨i, j⟩ := idx
    obtain ⟨P₁, P₂, P, c₁', c₂', c', a, b, hch, hpo, ha, hb, sa, sb⟩ := h𝒱 i j
    have hpb₁ := (markedCurveTotalMap_cartesian (c₁ (hi i))).1
    rw [b₁ (hi i)] at hpb₁
    have hpb₂ := (markedCurveTotalMap_cartesian (c₂ (hi i))).1
    rw [b₂ (hi i)] at hpb₂
    have hpb₀ := (markedCurveTotalMap_cartesian (c₀ (hi i))).1
    rw [b₀ (hi i)] at hpb₀
    have hm₁ : ∀ j, ((familyOf (Y₁ (hi i))).marking j).hom ≫
        markedCurveTotalMap (c₁ (hi i)) =
        yoneda.map (hi i).obj.hom ≫ ((familyOf X₁).marking j).hom := by
      intro j
      rw [← b₁ (hi i)]
      exact (markedCurveTotalMap_cartesian (c₁ (hi i))).2 j
    have hm₂ : ∀ j, ((familyOf (Y₂ (hi i))).marking j).hom ≫
        markedCurveTotalMap (c₂ (hi i)) =
        yoneda.map (hi i).obj.hom ≫ ((familyOf X₂).marking j).hom := by
      intro j
      rw [← b₂ (hi i)]
      exact (markedCurveTotalMap_cartesian (c₂ (hi i))).2 j
    have hm₀ : ∀ j, ((familyOf (Y₀ (hi i))).marking j).hom ≫
        markedCurveTotalMap (c₀ (hi i)) =
        yoneda.map (hi i).obj.hom ≫ ((familyOf X₀).marking j).hom := by
      intro j
      rw [← b₀ (hi i)]
      exact (markedCurveTotalMap_cartesian (c₀ (hi i))).2 j
    obtain ⟨c₁'', hc₁'', hc₁eq⟩ := isCurveChart_of_cartesian hch.1 hpb₁ hm₁
    obtain ⟨c₂'', hc₂'', hc₂eq⟩ := isCurveChart_of_cartesian hch.2.1 hpb₂ hm₂
    obtain ⟨c'', hc'', hc0eq⟩ := isCurveChart_of_cartesian hch.2.2 hpb₀ hm₀
    have ha' : yoneda.map a ≫ c'.inv ≫
        pullback.fst (familyOf (Y₀ (hi i))).space.hom.hom (yoneda.map ((𝒱 i).f j)) =
        c₁'.inv ≫ pullback.fst (familyOf (Y₁ (hi i))).space.hom.hom
          (yoneda.map ((𝒱 i).f j)) ≫ (g (hi i)).left.left.hom := ha
    have hb' : yoneda.map b ≫ c'.inv ≫
        pullback.fst (familyOf (Y₀ (hi i))).space.hom.hom (yoneda.map ((𝒱 i).f j)) =
        c₂'.inv ≫ pullback.fst (familyOf (Y₂ (hi i))).space.hom.hom
          (yoneda.map ((𝒱 i).f j)) ≫ (g (hi i)).right.left.hom := hb
    refine ⟨P₁, P₂, P, c₁'', c₂'', c'', a, b, ⟨hc₁'', hc₂'', hc''⟩, hpo, ?_, ?_,
      hc₁''.map_inv_snd hc'' a (hch.1.map_toBase hch.2.2 a sa),
      hc₂''.map_inv_snd hc'' b (hch.2.1.map_toBase hch.2.2 b sb)⟩
    · show yoneda.map a ≫ c''.inv ≫
          pullback.fst (familyOf (CoGrothendieck.mk T X₀).fiber).space.hom.hom
            (yoneda.map ((𝒱 i).f j ≫ (hi i).obj.hom)) =
        c₁''.inv ≫
          pullback.fst (familyOf (CoGrothendieck.mk T X₁).fiber).space.hom.hom
            (yoneda.map ((𝒱 i).f j ≫ (hi i).obj.hom)) ≫ t₁.left.hom
      rw [hc0eq, ← Category.assoc c₁''.inv _ t₁.left.hom, hc₁eq,
        ← Category.assoc c'.inv _ (markedCurveTotalMap (c₀ (hi i))),
        ← Category.assoc (yoneda.map a) _ (markedCurveTotalMap (c₀ (hi i))), ha']
      simp only [Category.assoc, ht₁ (hi i)]
    · show yoneda.map b ≫ c''.inv ≫
          pullback.fst (familyOf (CoGrothendieck.mk T X₀).fiber).space.hom.hom
            (yoneda.map ((𝒱 i).f j ≫ (hi i).obj.hom)) =
        c₂''.inv ≫
          pullback.fst (familyOf (CoGrothendieck.mk T X₂).fiber).space.hom.hom
            (yoneda.map ((𝒱 i).f j ≫ (hi i).obj.hom)) ≫ t₂.left.hom
      rw [hc0eq, ← Category.assoc c₂''.inv _ t₂.left.hom, hc₂eq,
        ← Category.assoc c'.inv _ (markedCurveTotalMap (c₀ (hi i))),
        ← Category.assoc (yoneda.map b) _ (markedCurveTotalMap (c₀ (hi i))), hb']
      simp only [Category.assoc, ht₂ (hi i)]

end HodgeAtoms
