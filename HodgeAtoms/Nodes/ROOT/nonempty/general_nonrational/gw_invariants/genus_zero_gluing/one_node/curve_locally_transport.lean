module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

set_option quotPrecheck false in
/-- The restriction of the total space of a family of curves to a chart of its base. -/
local notation "Chart(" A "," f ")" =>
  pullback (Over.hom (MarkedCurveFamily.space A)).hom (yoneda.map f)

/-- A chart of a marked family transports along an isomorphism of marked families over the
same base: the new chart is the old chart composed with the induced isomorphism of chart
pullbacks, and its inverse composed with the first projection is the old one composed with
the first projection and the inverse isomorphism. -/
theorem IsCurveChart.of_iso {T V : Scheme.{u}} {n : ℕ}
    {A B : MarkedCurveFamily T n} {f : V ⟶ T} {P : PointedPrestableFamily V n}
    {c : Chart(A, f) ≅ yoneda.obj P.total} (h : IsCurveChart A f P c) (μ : B ≅ A) :
    ∃ c' : Chart(B, f) ≅ yoneda.obj P.total, IsCurveChart B f P c' ∧
      c'.inv ≫ pullback.fst (Over.hom B.space).hom (yoneda.map f) =
        c.inv ≫ pullback.fst (Over.hom A.space).hom (yoneda.map f) ≫
          μ.inv.1.left.hom := by
  have hμover : μ.hom.1.left.hom ≫ A.space.hom.hom = B.space.hom.hom :=
    congrArg (·.hom) (Over.w μ.hom.1)
  have hμover' : μ.inv.1.left.hom ≫ B.space.hom.hom = A.space.hom.hom :=
    congrArg (·.hom) (Over.w μ.inv.1)
  have htotal : μ.hom.1.left.hom ≫ μ.inv.1.left.hom = 𝟙 B.space.left.obj := by
    have hh := congrArg (fun φ : B ⟶ B => φ.1.left.hom) μ.hom_inv_id
    simpa only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] using hh
  have htotal' : μ.inv.1.left.hom ≫ μ.hom.1.left.hom = 𝟙 A.space.left.obj := by
    have hh := congrArg (fun φ : A ⟶ A => φ.1.left.hom) μ.inv_hom_id
    simpa only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] using hh
  have hμ2 : ∀ j, (A.marking j).hom ≫ μ.inv.1.left.hom = (B.marking j).hom :=
    fun j => congrArg InducedCategory.Hom.hom (μ.inv.2 j)
  let eμ : Chart(B, f) ≅ Chart(A, f) :=
    { hom := pullback.map (Over.hom B.space).hom (yoneda.map f) (Over.hom A.space).hom
        (yoneda.map f) μ.hom.1.left.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]; exact hμover.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      inv := pullback.map (Over.hom A.space).hom (yoneda.map f) (Over.hom B.space).hom
        (yoneda.map f) μ.inv.1.left.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]; exact hμover'.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      hom_inv_id := by apply pullback.hom_ext <;> simp [pullback.map, htotal]
      inv_hom_id := by apply pullback.hom_ext <;> simp [pullback.map, htotal'] }
  have hsnd : eμ.hom ≫ pullback.snd (Over.hom A.space).hom (yoneda.map f) =
      pullback.snd (Over.hom B.space).hom (yoneda.map f) := by
    rw [show eμ.hom = pullback.map (Over.hom B.space).hom (yoneda.map f)
        (Over.hom A.space).hom (yoneda.map f) μ.hom.1.left.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]; exact hμover.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) from rfl]
    simp [pullback.map]
  have hfst : eμ.inv ≫ pullback.fst (Over.hom B.space).hom (yoneda.map f) =
      pullback.fst (Over.hom A.space).hom (yoneda.map f) ≫ μ.inv.1.left.hom := by
    rw [show eμ.inv = pullback.map (Over.hom A.space).hom (yoneda.map f)
        (Over.hom B.space).hom (yoneda.map f) μ.inv.1.left.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]; exact hμover'.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) from rfl]
    simp [pullback.map]
  refine ⟨eμ ≪≫ c, ⟨?_, ?_⟩, ?_⟩
  · calc (eμ ≪≫ c).hom ≫ yoneda.map P.toBase
        = eμ.hom ≫ (c.hom ≫ yoneda.map P.toBase) := rfl
      _ = eμ.hom ≫ pullback.snd (Over.hom A.space).hom (yoneda.map f) := by rw [h.toBase]
      _ = pullback.snd (Over.hom B.space).hom (yoneda.map f) := hsnd
  · intro j
    calc yoneda.map (P.marking j) ≫ (eμ ≪≫ c).inv ≫
          pullback.fst (Over.hom B.space).hom (yoneda.map f)
        = yoneda.map (P.marking j) ≫ (c.inv ≫ pullback.fst (Over.hom A.space).hom
            (yoneda.map f) ≫ μ.inv.1.left.hom) := by
          congr 1
          calc (eμ ≪≫ c).inv ≫ pullback.fst (Over.hom B.space).hom (yoneda.map f)
              = c.inv ≫ eμ.inv ≫ pullback.fst (Over.hom B.space).hom (yoneda.map f) := rfl
            _ = c.inv ≫ (pullback.fst (Over.hom A.space).hom (yoneda.map f) ≫
                  μ.inv.1.left.hom) := by rw [hfst]
            _ = c.inv ≫ pullback.fst (Over.hom A.space).hom (yoneda.map f) ≫
                  μ.inv.1.left.hom := rfl
      _ = (yoneda.map (P.marking j) ≫ c.inv ≫
            pullback.fst (Over.hom A.space).hom (yoneda.map f)) ≫ μ.inv.1.left.hom := by
          simp only [Category.assoc]
      _ = (yoneda.map f ≫ (A.marking j).hom) ≫ μ.inv.1.left.hom :=
          congrArg (· ≫ μ.inv.1.left.hom) (h.marking j)
      _ = yoneda.map f ≫ (B.marking j).hom := by rw [Category.assoc, hμ2]
  · calc (eμ ≪≫ c).inv ≫ pullback.fst (Over.hom B.space).hom (yoneda.map f)
        = c.inv ≫ eμ.inv ≫ pullback.fst (Over.hom B.space).hom (yoneda.map f) := rfl
      _ = c.inv ≫ (pullback.fst (Over.hom A.space).hom (yoneda.map f) ≫
            μ.inv.1.left.hom) := by rw [hfst]
      _ = c.inv ≫ pullback.fst (Over.hom A.space).hom (yoneda.map f) ≫
            μ.inv.1.left.hom := rfl

/-- A glued family of marked curves can have its first piece replaced by an isomorphic one. -/
noncomputable def OneNodeCurveGlued.transportFirst {T : Scheme.{u}} {n₁ n₂ k : ℕ}
    (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k)
    {A₁ A₁' : MarkedCurveFamily T n₁} {A₂ : MarkedCurveFamily T n₂}
    {A : MarkedCurveFamily T k}
    (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A) (μ : A₁' ≅ A₁) :
    OneNodeCurveGlued i₁ i₂ e A₁' A₂ A := by
  have htotal' : μ.inv.1.left.hom ≫ μ.hom.1.left.hom = 𝟙 A₁.space.left.obj := by
    have hh := congrArg (fun φ : A₁ ⟶ A₁ => φ.1.left.hom) μ.inv_hom_id
    simpa only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] using hh
  refine ⟨μ.hom.1 ≫ G.left, G.right, ?_, G.right_mark, ?_⟩
  · intro t
    have h' : (A₁.marking t.1).hom ≫ G.left.left.hom = (A.marking (e (.inl t))).hom :=
      congrArg InducedCategory.Hom.hom (G.left_mark t)
    have hμ : ∀ j, (A₁'.marking j).hom ≫ μ.hom.1.left.hom = (A₁.marking j).hom :=
      fun j => congrArg InducedCategory.Hom.hom (μ.hom.2 j)
    ext1
    change (A₁'.marking t.1).hom ≫ μ.hom.1.left.hom ≫ G.left.left.hom =
      (A.marking (e (.inl t))).hom
    rw [← Category.assoc, hμ, h']
  · obtain ⟨𝒰, h𝒰⟩ := G.etaleLocally
    refine ⟨𝒰, fun i => ?_⟩
    obtain ⟨P₁, P₂, P, c₁, c₂, c, a, b, ⟨hch1, hch2, hch⟩, hpo, ha, hb, sa, sb⟩ := h𝒰 i
    obtain ⟨c₁', hc₁', hc₁'eq⟩ := hch1.of_iso μ
    refine ⟨P₁, P₂, P, c₁', c₂, c, a, b, ⟨hc₁', hch2, hch⟩, hpo, ?_, hb,
      hc₁'.map_inv_snd hch a (hch1.map_toBase hch a sa), sb⟩
    calc yoneda.map a ≫ c.inv ≫
          pullback.fst (Over.hom A.space).hom (yoneda.map (𝒰.f i))
        = c₁.inv ≫ pullback.fst (Over.hom A₁.space).hom (yoneda.map (𝒰.f i)) ≫
            G.left.left.hom := ha
      _ = (c₁.inv ≫ pullback.fst (Over.hom A₁.space).hom (yoneda.map (𝒰.f i)) ≫
            μ.inv.1.left.hom ≫ μ.hom.1.left.hom) ≫ G.left.left.hom := by
          simpa only [Category.assoc, Category.comp_id, Category.id_comp] using
            congrArg (fun t => (c₁.inv ≫
              pullback.fst (Over.hom A₁.space).hom (yoneda.map (𝒰.f i)) ≫ t) ≫
              G.left.left.hom) htotal'.symm
      _ = (c₁'.inv ≫ pullback.fst (Over.hom A₁'.space).hom (yoneda.map (𝒰.f i)) ≫
            μ.hom.1.left.hom) ≫ G.left.left.hom :=
          congrArg (fun t => (t ≫ μ.hom.1.left.hom) ≫ G.left.left.hom) hc₁'eq.symm
      _ = c₁'.inv ≫ pullback.fst (Over.hom A₁'.space).hom (yoneda.map (𝒰.f i)) ≫
            (μ.hom.1 ≫ G.left).left.hom := by
          change (c₁'.inv ≫ pullback.fst (Over.hom A₁'.space).hom (yoneda.map (𝒰.f i)) ≫
              μ.hom.1.left.hom) ≫ G.left.left.hom =
            c₁'.inv ≫ pullback.fst (Over.hom A₁'.space).hom (yoneda.map (𝒰.f i)) ≫
              (μ.hom.1.left.hom ≫ G.left.left.hom)
          simp only [Category.assoc]

/-- A glued family of marked curves can have its second piece replaced by an isomorphic one. -/
noncomputable def OneNodeCurveGlued.transportSecond {T : Scheme.{u}} {n₁ n₂ k : ℕ}
    (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k)
    {A₁ : MarkedCurveFamily T n₁} {A₂ A₂' : MarkedCurveFamily T n₂}
    {A : MarkedCurveFamily T k}
    (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A) (μ : A₂' ≅ A₂) :
    OneNodeCurveGlued i₁ i₂ e A₁ A₂' A := by
  have htotal' : μ.inv.1.left.hom ≫ μ.hom.1.left.hom = 𝟙 A₂.space.left.obj := by
    have hh := congrArg (fun φ : A₂ ⟶ A₂ => φ.1.left.hom) μ.inv_hom_id
    simpa only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] using hh
  refine ⟨G.left, μ.hom.1 ≫ G.right, G.left_mark, ?_, ?_⟩
  · intro t
    have h' : (A₂.marking t.1).hom ≫ G.right.left.hom = (A.marking (e (.inr t))).hom :=
      congrArg InducedCategory.Hom.hom (G.right_mark t)
    have hμ : ∀ j, (A₂'.marking j).hom ≫ μ.hom.1.left.hom = (A₂.marking j).hom :=
      fun j => congrArg InducedCategory.Hom.hom (μ.hom.2 j)
    ext1
    change (A₂'.marking t.1).hom ≫ μ.hom.1.left.hom ≫ G.right.left.hom =
      (A.marking (e (.inr t))).hom
    rw [← Category.assoc, hμ, h']
  · obtain ⟨𝒰, h𝒰⟩ := G.etaleLocally
    refine ⟨𝒰, fun i => ?_⟩
    obtain ⟨P₁, P₂, P, c₁, c₂, c, a, b, ⟨hch1, hch2, hch⟩, hpo, ha, hb, sa, sb⟩ := h𝒰 i
    obtain ⟨c₂', hc₂', hc₂'eq⟩ := hch2.of_iso μ
    refine ⟨P₁, P₂, P, c₁, c₂', c, a, b, ⟨hch1, hc₂', hch⟩, hpo, ha, ?_, sa,
      hc₂'.map_inv_snd hch b (hch2.map_toBase hch b sb)⟩
    calc yoneda.map b ≫ c.inv ≫
          pullback.fst (Over.hom A.space).hom (yoneda.map (𝒰.f i))
        = c₂.inv ≫ pullback.fst (Over.hom A₂.space).hom (yoneda.map (𝒰.f i)) ≫
            G.right.left.hom := hb
      _ = (c₂.inv ≫ pullback.fst (Over.hom A₂.space).hom (yoneda.map (𝒰.f i)) ≫
            μ.inv.1.left.hom ≫ μ.hom.1.left.hom) ≫ G.right.left.hom := by
          simpa only [Category.assoc, Category.comp_id, Category.id_comp] using
            congrArg (fun t => (c₂.inv ≫
              pullback.fst (Over.hom A₂.space).hom (yoneda.map (𝒰.f i)) ≫ t) ≫
              G.right.left.hom) htotal'.symm
      _ = (c₂'.inv ≫ pullback.fst (Over.hom A₂'.space).hom (yoneda.map (𝒰.f i)) ≫
            μ.hom.1.left.hom) ≫ G.right.left.hom :=
          congrArg (fun t => (t ≫ μ.hom.1.left.hom) ≫ G.right.left.hom) hc₂'eq.symm
      _ = c₂'.inv ≫ pullback.fst (Over.hom A₂'.space).hom (yoneda.map (𝒰.f i)) ≫
            (μ.hom.1 ≫ G.right).left.hom := by
          change (c₂'.inv ≫ pullback.fst (Over.hom A₂'.space).hom (yoneda.map (𝒰.f i)) ≫
              μ.hom.1.left.hom) ≫ G.right.left.hom =
            c₂'.inv ≫ pullback.fst (Over.hom A₂'.space).hom (yoneda.map (𝒰.f i)) ≫
              (μ.hom.1.left.hom ≫ G.right.left.hom)
          simp only [Category.assoc]

/-- Replacing the two input curves by isomorphic marked curves precomposes their inclusions. -/
theorem OneNodeCurveGlued.transportPieces {T : Scheme.{u}} {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {A₁ A₁' : MarkedCurveFamily T n₁} {A₂ A₂' : MarkedCurveFamily T n₂}
    {A : MarkedCurveFamily T k} (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A)
    (μ : A₁' ≅ A₁) (ν : A₂' ≅ A₂) :
    ∃ J : OneNodeCurveGlued i₁ i₂ e A₁' A₂' A,
      J.left = μ.hom.1 ≫ G.left ∧ J.right = ν.hom.1 ≫ G.right :=
  ⟨OneNodeCurveGlued.transportSecond i₁ i₂ e
    (OneNodeCurveGlued.transportFirst i₁ i₂ e G μ) ν, rfl, rfl⟩

end HodgeAtoms
