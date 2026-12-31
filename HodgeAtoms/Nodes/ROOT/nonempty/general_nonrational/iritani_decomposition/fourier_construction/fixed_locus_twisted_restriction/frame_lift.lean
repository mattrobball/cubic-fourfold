module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- Maps from the two components of a stack point into the factor charts lift together to the chart on the scheme product. -/
theorem bigJFixed_frame_lift {K : Type} [Field K]
    {X Y P A B D : StackOver (Spec (CommRingCat.of K))}
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (i : StackOver.Hom X A) (j : StackOver.Hom Y B) (k : StackOver.Hom P D)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (e : (x.left ≫ i.left : P.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅ k.left ≫ u.left)
    (f : (y.left ≫ j.left : P.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ k.left ≫ v.left)
    (C : RelativeConeEmbeddingChart i.left) (H : RelativeConeEmbeddingChart j.left) (W : RelativeConeEmbeddingChart k.left)
    (l : EmbeddingChartMorphism (g := x.left) (i := u.left) e C W)
    (r : EmbeddingChartMorphism (g := y.left) (i := v.left) f H W)
    (a : C.P ⟶ Spec (CommRingCat.of K)) (b : H.P ⟶ Spec (CommRingCat.of K))
    (ha : C.toTarget.vcomp A.toBase = schemeStackMap a)
    (hb : H.toTarget.vcomp B.toBase = schemeStackMap b)
    (hs : IsPullback l.h r.h (C.i ≫ a) (H.i ≫ b)) :
    ∀ (z : P.X.toSchPseudofunctor.CoGrothendieck)
      (σ : (Pseudofunctor.CoGrothendieck.map x.left).obj z ⟶ C.point)
      (τ : (Pseudofunctor.CoGrothendieck.map y.left).obj z ⟶ H.point),
    ∃ θ : z ⟶ W.point, (Pseudofunctor.CoGrothendieck.map x.left).map θ ≫ l.pointMap = σ ∧
      (Pseudofunctor.CoGrothendieck.map y.left).map θ ≫ r.pointMap = τ := by
  intro z σ τ
  -- The source structure maps of the factor charts are induced by `a` and `b`.
  have hCbase : C.toSource.vcomp X.toBase = schemeStackMap (C.i ≫ a) := by
    obtain ⟨a', ha', hb'⟩ := bigJFixed_chart_bases i C
    have haa : a' = a := by
      have h : schemeStackMap a' = schemeStackMap a := ha'.symm.trans ha
      have h2 := congrArg (fun φ => ((φ.app ⟨op C.P⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 C.P)))).down.as) h
      simp only [schemeStackMap_point_down_as, Category.id_comp] at h2
      exact h2
    rwa [haa] at hb'
  have hHbase : H.toSource.vcomp Y.toBase = schemeStackMap (H.i ≫ b) := by
    obtain ⟨b', hb'1, hb'2⟩ := bigJFixed_chart_bases j H
    have hbb : b' = b := by
      have h : schemeStackMap b' = schemeStackMap b := hb'1.symm.trans hb
      have h2 := congrArg (fun φ => ((φ.app ⟨op H.P⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 H.P)))).down.as) h
      simp only [schemeStackMap_point_down_as, Category.id_comp] at h2
      exact h2
    rwa [hbb] at hb'2
  -- The two base maps to the factor charts are compatible over the base scheme.
  have key : ∀ {Z : StackOver (Spec (CommRingCat.of K))}
      {w v : Z.X.toSchPseudofunctor.CoGrothendieck} (φ : w ⟶ v),
      φ.base ≫ Z.str v.fiber = Z.str w.fiber := by
    intro Z w v φ
    have h1 := ((Pseudofunctor.CoGrothendieck.map Z.toBase).map φ).fiber
    have h2 : (((Pseudofunctor.CoGrothendieck.map Z.toBase).obj w).fiber.down).as =
        ((((schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.map
          φ.base.op.toLoc).toFunctor.obj
          (((Pseudofunctor.CoGrothendieck.map Z.toBase).obj v).fiber)).down).as :=
      Discrete.eq_of_hom h1
    have e1 : (((Pseudofunctor.CoGrothendieck.map Z.toBase).obj w).fiber).down.as =
        Z.str w.fiber := by rfl
    have e2 : (((schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.map
        φ.base.op.toLoc).toFunctor.obj
        (((Pseudofunctor.CoGrothendieck.map Z.toBase).obj v).fiber)).down.as =
        φ.base ≫ Z.str v.fiber := by rfl
    rw [e1, e2] at h2
    exact h2.symm
  have hCX : X.str C.point.fiber = C.i ≫ a := by
    have h3 : (((X.toBase.app ⟨op C.U⟩).toFunctor.obj
        ((C.toSource.app ⟨op C.U⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 C.U)))))).down.as = C.i ≫ a := by
      have h4 := congrArg (fun φ => ((φ.app ⟨op C.U⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 C.U)))).down.as) hCbase
      simp only [schemeStackMap_point_down_as, Category.id_comp] at h4
      exact h4
    exact h3
  have hHY : Y.str H.point.fiber = H.i ≫ b := by
    have h3 : (((Y.toBase.app ⟨op H.U⟩).toFunctor.obj
        ((H.toSource.app ⟨op H.U⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 H.U)))))).down.as = H.i ≫ b := by
      have h4 := congrArg (fun φ => ((φ.app ⟨op H.U⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 H.U)))).down.as) hHbase
      simp only [schemeStackMap_point_down_as, Category.id_comp] at h4
      exact h4
    exact h3
  have hcompat : σ.base ≫ (C.i ≫ a) = τ.base ≫ (H.i ≫ b) := by
    have hσs : σ.base ≫ X.str C.point.fiber = P.str z.fiber := by
      rw [key σ]
      exact x.str_app z.base z.fiber
    have hτs : τ.base ≫ Y.str H.point.fiber = P.str z.fiber := by
      rw [key τ]
      exact y.str_app z.base z.fiber
    calc σ.base ≫ (C.i ≫ a) = σ.base ≫ X.str C.point.fiber := by rw [hCX]
      _ = P.str z.fiber := hσs
      _ = τ.base ≫ Y.str H.point.fiber := hτs.symm
      _ = τ.base ≫ (H.i ≫ b) := by rw [hHY]
  -- The pullback lift of the two base maps.
  let t : z.base ⟶ W.U := hs.lift σ.base τ.base hcompat
  have ht1 : t ≫ l.h = σ.base := hs.lift_fst σ.base τ.base hcompat
  have ht2 : t ≫ r.h = τ.base := hs.lift_snd σ.base τ.base hcompat
  -- The point maps of the chart morphisms have base `l.h` and `r.h`.
  have hlbase : l.pointMap.base = l.h := by
    obtain ⟨β, hβ⟩ := l.pointMap_as_pair
    have hbase : l.pointMap.base = β.base := by
      rw [hβ]
      simp
      exact Category.id_comp _
    have hβbase : β.base = l.h := by
      have e1 : (((schemeStackMap l.h).app ⟨op W.U⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 W.U)))).down.as = l.h := by
        simp [schemeStackMap_point_down_as]
      have e2 : (((schemeStack C.U).toSchPseudofunctor.map β.base.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 C.U)))).down.as = β.base ≫ 𝟙 C.U := by rfl
      have h2 : (((schemeStackMap l.h).app ⟨op W.U⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 W.U)))).down.as =
          (((schemeStack C.U).toSchPseudofunctor.map β.base.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 C.U)))).down.as :=
        Discrete.eq_of_hom β.fiber
      rw [e1, e2, Category.comp_id] at h2
      exact h2.symm
    exact hbase.trans hβbase
  have hrbase : r.pointMap.base = r.h := by
    obtain ⟨β, hβ⟩ := r.pointMap_as_pair
    have hbase : r.pointMap.base = β.base := by
      rw [hβ]
      simp
      exact Category.id_comp _
    have hβbase : β.base = r.h := by
      have e1 : (((schemeStackMap r.h).app ⟨op W.U⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 W.U)))).down.as = r.h := by
        simp [schemeStackMap_point_down_as]
      have e2 : (((schemeStack H.U).toSchPseudofunctor.map β.base.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 H.U)))).down.as = β.base ≫ 𝟙 H.U := by rfl
      have h2 : (((schemeStackMap r.h).app ⟨op W.U⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 W.U)))).down.as =
          (((schemeStack H.U).toSchPseudofunctor.map β.base.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 H.U)))).down.as :=
        Discrete.eq_of_hom β.fiber
      rw [e1, e2, Category.comp_id] at h2
      exact h2.symm
    exact hbase.trans hβbase
  -- A map to a point factors through a restriction with prescribed base map.
  have liftBase : ∀ {Z : StackInGroupoids.{0}}
      {x' z' : Z.toSchPseudofunctor.CoGrothendieck} (θ : z' ⟶ x')
      {T : Scheme.{0}} (f : T ⟶ x'.base) (h : z'.base ⟶ T) (hh : h ≫ f = θ.base),
      ∃ σ' : z' ⟶ restrictPoint x' f, σ'.base = h ∧ σ' ≫ restrictPointMap x' f = θ := by
    intro Z x' z' θ T f h hh
    obtain ⟨x, a⟩ := x'
    let h₁ : (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor).obj z' ⟶ T := h
    have : (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor).IsHomLift (h₁ ≫ f) θ := by
      rw [show h₁ ≫ f = (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor).map θ from hh]
      exact IsHomLift.map (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor) θ
    exact ((Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift
      (F := Z.toSchPseudofunctor) a f).universal_property' h₁ θ).exists.imp fun σ hσ => by
      refine ⟨?_, hσ.2⟩
      letI := hσ.1
      change (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor).map σ = h₁
      exact (IsHomLift.eq_of_isHomLift (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor) h₁ σ).symm
  obtain ⟨σ₁, hσ₁base, hσ₁⟩ := liftBase σ l.pointMap.base t (hlbase.symm ▸ ht1)
  obtain ⟨τ₁, hτ₁base, hτ₁⟩ := liftBase τ r.pointMap.base t (hrbase.symm ▸ ht2)
  -- Sections identifying the restrictions with the image points of `W.point`.
  obtain ⟨slIso, hsl1, hsl2⟩ := exists_restrictPoint_iso l.pointMap
  obtain ⟨srIso, hsr1, hsr2⟩ := exists_restrictPoint_iso r.pointMap
  -- The two assembled arrows to the image points of `W.point`.
  let α : (Pseudofunctor.CoGrothendieck.map x.left).obj z ⟶
      (Pseudofunctor.CoGrothendieck.map x.left).obj W.point := σ₁ ≫ slIso.hom
  have hαbase : α.base = t := by
    simp only [α, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, hσ₁base, hsl2,
      Category.comp_id]
  let β : (Pseudofunctor.CoGrothendieck.map y.left).obj z ⟶
      (Pseudofunctor.CoGrothendieck.map y.left).obj W.point := τ₁ ≫ srIso.hom
  have hβbase : β.base = t := by
    simp only [β, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, hτ₁base, hsr2,
      Category.comp_id]
  -- The fiber arrows over `z.base`.
  let a := α.fiber ≫
    eqToHom (congrArg (fun (b : z.base ⟶ W.U) => (X.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
      ((x.left.app ⟨op W.U⟩).toFunctor.obj W.point.fiber)) hαbase) ≫
    (x.left.naturality t.op.toLoc).inv.toNatTrans.app W.point.fiber
  let b := β.fiber ≫
    eqToHom (congrArg (fun (b : z.base ⟶ W.U) => (Y.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
      ((y.left.app ⟨op W.U⟩).toFunctor.obj W.point.fiber)) hβbase) ≫
    (y.left.naturality t.op.toLoc).inv.toNatTrans.app W.point.fiber
  -- A cell for `xy`, and the points-and-arrows description of its square.
  obtain ⟨cell, hcell⟩ := exists_twoCartesianCell xy
  obtain ⟨-, hfull, -⟩ := (isTwoCartesianWithCell_iff_points).1 hcell
  have hcompat2 : (X.toBase.app ⟨op z.base⟩).toFunctor.map a ≫
        cellAt cell.hom ⟨op z.base⟩
          ((P.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj W.point.fiber) =
      cellAt cell.hom ⟨op z.base⟩ z.fiber ≫
        (Y.toBase.app ⟨op z.base⟩).toFunctor.map b := by
    exact Discrete.hom_eq
  obtain ⟨fθ, hfθ1, hfθ2⟩ := hfull ⟨op z.base⟩ z.fiber
    ((P.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj W.point.fiber) a b hcompat2
  refine ⟨⟨t, fθ⟩, ?_, ?_⟩
  · have hmapθ : (Pseudofunctor.CoGrothendieck.map x.left).map (⟨t, fθ⟩ : z ⟶ W.point) = α := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hαbase.symm ?_
      · have ha : a = α.fiber ≫
            eqToHom (congrArg (fun (b : z.base ⟶ W.U) => (X.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
              ((x.left.app ⟨op W.U⟩).toFunctor.obj W.point.fiber)) hαbase) ≫
            (x.left.naturality t.op.toLoc).inv.toNatTrans.app W.point.fiber := rfl
        simp only [Pseudofunctor.CoGrothendieck.map_map_fiber]
        rw [hfθ1, ha]
        simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
        erw [Category.comp_id]
    rw [hmapθ]
    change (σ₁ ≫ slIso.hom) ≫ l.pointMap = σ
    rw [Category.assoc, hsl1]
    exact hσ₁
  · have hmapθ : (Pseudofunctor.CoGrothendieck.map y.left).map (⟨t, fθ⟩ : z ⟶ W.point) = β := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hβbase.symm ?_
      · have hb : b = β.fiber ≫
            eqToHom (congrArg (fun (b : z.base ⟶ W.U) => (Y.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
              ((y.left.app ⟨op W.U⟩).toFunctor.obj W.point.fiber)) hβbase) ≫
            (y.left.naturality t.op.toLoc).inv.toNatTrans.app W.point.fiber := rfl
        simp only [Pseudofunctor.CoGrothendieck.map_map_fiber]
        rw [hfθ2, hb]
        simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
        erw [Category.comp_id]
    rw [hmapθ]
    change (τ₁ ≫ srIso.hom) ≫ r.pointMap = τ
    rw [Category.assoc, hsr1]
    exact hτ₁


end HodgeAtoms
