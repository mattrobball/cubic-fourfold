module

public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.hom
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_functor

/-!
# Pointed fppf `G`-torsor trivialization and group-translation automorphisms

For any pointed fppf `G`-torsor `(q, s : U ⟶ q.E, hs : s ≫ q.π = 𝟙 U)` over `U : Over S`:
1. `pointedTorsorTrivialization`: the `G`-equivariant isomorphism `G.X ⊗ U ≅ q.E` over `U`.
2. `pointedTorsorHomOfSections`: the unique `QuotientStackHom q₁ q₂` sending `s₁` to `s₂`.
3. `pointedTorsorTranslation`: for `g : U ⟶ G.X`, the `G`-torsor automorphism `τ_g : q ⟶ q`
   sending `s` to `g • s := lift g s ≫ γ[G.X, q.E]`.
4. `pointedTorsorHom_unique_of_section` and `pointedTorsorHom_existsUnique_groupPoint`:
   every `QuotientStackHom q₁ q₂` is uniquely determined by where it sends `s₁`, and corresponds
   bijectively to the unique `g : U ⟶ G.X` with `s₁ ≫ α.u = g • s₂`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Trivialization `G.X ⊗ U ≅ q.E` of a pointed fppf `G`-torsor over `U`. -/
def pointedTorsorTrivialization {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) :
    G.X ⊗ U ≅ q.E := by
  letI := q.act
  letI := q.isTorsor
  let actOver := IsFppfGTorsor.actOver (G := G.X) (π := q.π)
  let shear := fppfTorsorMap q.π actOver
  haveI : IsIso shear := IsFppfGTorsor.isTorsorIso
  let hom : G.X ⊗ U ⟶ q.E := (𝟙 G.X ⊗ₘ s) ≫ γ[G.X, q.E]
  let diag : q.E.left ⟶ pullback q.π.left q.π.left :=
    pullback.lift (𝟙 q.E.left) (q.π.left ≫ s.left) (by
      rw [Category.id_comp, Category.assoc, ← Over.comp_left, hs, Over.id_left, Category.comp_id])
  have hshearW : inv shear ≫ (G.X ⊗ q.E).hom = pullback.fst q.π.left q.π.left ≫ q.E.hom := by
    rw [IsIso.inv_comp_eq, ← Category.assoc,
      show shear = fppfTorsorMap q.π actOver from rfl, fppfTorsorMap, pullback.lift_fst]
    exact (Over.w γ[G.X, q.E]).symm
  have hdiagInvW : (diag ≫ inv shear) ≫ (G.X ⊗ q.E).hom = q.E.hom := by
    rw [Category.assoc, hshearW, ← Category.assoc, pullback.lift_fst, Category.id_comp]
  let liftGE : q.E ⟶ G.X ⊗ q.E := Over.homMk (diag ≫ inv shear) hdiagInvW
  let invHom : q.E ⟶ G.X ⊗ U := liftGE ≫ (𝟙 G.X ⊗ₘ q.π)
  refine { hom := hom, inv := invHom, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply Over.OverMorphism.ext
    change hom.left ≫ (diag ≫ inv shear) ≫ (𝟙 G.X ⊗ₘ q.π).left = 𝟙 (G.X ⊗ U).left
    have hhom_diag : hom.left ≫ diag = (𝟙 G.X ⊗ₘ s).left ≫ shear := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc,
          show shear = fppfTorsorMap q.π actOver from rfl, fppfTorsorMap, pullback.lift_fst,
          ← Over.comp_left]
      · have hdiag_snd : diag ≫ pullback.snd q.π.left q.π.left = q.π.left ≫ s.left :=
          pullback.lift_snd _ _ _
        have hs2 : shear ≫ pullback.snd q.π.left q.π.left = (snd G.X q.E).left := by
          rw [show shear = fppfTorsorMap q.π actOver from rfl, fppfTorsorMap, pullback.lift_snd]
        have hhom_left : hom.left = (𝟙 G.X ⊗ₘ s).left ≫ γ[G.X, q.E].left :=
          Over.comp_left _ _
        have hγπ : γ[G.X, q.E].left ≫ q.π.left = (snd G.X q.E).left ≫ q.π.left := by
          rw [← Over.comp_left γ[G.X, q.E] q.π, actOver, Over.comp_left]
        have hγπ_s : γ[G.X, q.E].left ≫ q.π.left ≫ s.left =
            (snd G.X q.E).left ≫ q.π.left ≫ s.left := by
          rw [← Category.assoc γ[G.X, q.E].left q.π.left s.left, hγπ,
            Category.assoc (snd G.X q.E).left q.π.left s.left]
        have ht1 : (𝟙 G.X ⊗ₘ s).left ≫ (snd G.X q.E).left = (snd G.X U ≫ s).left := by
          rw [← Over.comp_left, tensorHom_snd]
        have ht2 : (snd G.X U ≫ s).left ≫ q.π.left ≫ s.left = (snd G.X U ≫ s).left := by
          rw [← Category.assoc (snd G.X U ≫ s).left q.π.left s.left, ← Over.comp_left,
            ← Over.comp_left, Category.assoc (snd G.X U) s q.π, hs, Category.comp_id]
        calc (hom.left ≫ diag) ≫ pullback.snd q.π.left q.π.left
            = hom.left ≫ (diag ≫ pullback.snd q.π.left q.π.left) := Category.assoc _ _ _
          _ = hom.left ≫ (q.π.left ≫ s.left) := by rw [hdiag_snd]
          _ = ((𝟙 G.X ⊗ₘ s).left ≫ γ[G.X, q.E].left) ≫ (q.π.left ≫ s.left) := by
                rw [hhom_left]
          _ = (𝟙 G.X ⊗ₘ s).left ≫ (γ[G.X, q.E].left ≫ (q.π.left ≫ s.left)) :=
                Category.assoc _ _ _
          _ = (𝟙 G.X ⊗ₘ s).left ≫ ((γ[G.X, q.E].left ≫ q.π.left) ≫ s.left) := by
                rw [← Category.assoc γ[G.X, q.E].left q.π.left s.left]
          _ = (𝟙 G.X ⊗ₘ s).left ≫ (((snd G.X q.E).left ≫ q.π.left) ≫ s.left) := by
                rw [hγπ]
          _ = (𝟙 G.X ⊗ₘ s).left ≫ ((snd G.X q.E).left ≫ (q.π.left ≫ s.left)) := by
                rw [Category.assoc (snd G.X q.E).left q.π.left s.left]
          _ = ((𝟙 G.X ⊗ₘ s).left ≫ (snd G.X q.E).left) ≫ (q.π.left ≫ s.left) :=
                (Category.assoc _ _ _).symm
          _ = (snd G.X U ≫ s).left ≫ (q.π.left ≫ s.left) := by rw [ht1]
          _ = (snd G.X U ≫ s).left := ht2
          _ = (𝟙 G.X ⊗ₘ s).left ≫ (snd G.X q.E).left := ht1.symm
          _ = (𝟙 G.X ⊗ₘ s).left ≫ (shear ≫ pullback.snd q.π.left q.π.left) := by rw [hs2]
          _ = ((𝟙 G.X ⊗ₘ s).left ≫ shear) ≫ pullback.snd q.π.left q.π.left :=
                (Category.assoc _ _ _).symm
    rw [← Category.assoc, ← Category.assoc, hhom_diag,
      Category.assoc (𝟙 G.X ⊗ₘ s).left shear (inv shear), IsIso.hom_inv_id, Category.comp_id,
      ← Over.comp_left, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hs,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Over.id_left]
  · have h_snd : liftGE ≫ snd G.X q.E = q.π ≫ s := by
      apply Over.OverMorphism.ext
      change diag ≫ inv shear ≫ (snd G.X q.E).left = (q.π ≫ s).left
      have hs2 : shear ≫ pullback.snd q.π.left q.π.left = (snd G.X q.E).left := by
        rw [show shear = fppfTorsorMap q.π actOver from rfl, fppfTorsorMap, pullback.lift_snd]
      have hdiag_snd : diag ≫ pullback.snd q.π.left q.π.left = q.π.left ≫ s.left :=
        pullback.lift_snd _ _ _
      rw [← hs2, ← Category.assoc (inv shear) shear (pullback.snd q.π.left q.π.left),
        IsIso.inv_hom_id, Category.id_comp, hdiag_snd, Over.comp_left]
    have h_idem : liftGE ≫ (𝟙 G.X ⊗ₘ (q.π ≫ s)) = liftGE := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, Category.comp_id]
      · rw [Category.assoc, tensorHom_snd, ← Category.assoc, h_snd,
          Category.assoc, ← Category.assoc s, hs, Category.id_comp]
    change (liftGE ≫ (𝟙 G.X ⊗ₘ q.π)) ≫ (𝟙 G.X ⊗ₘ s) ≫ γ[G.X, q.E] = 𝟙 q.E
    rw [Category.assoc liftGE (𝟙 G.X ⊗ₘ q.π) ((𝟙 G.X ⊗ₘ s) ≫ γ[G.X, q.E]),
      ← Category.assoc (𝟙 G.X ⊗ₘ q.π) (𝟙 G.X ⊗ₘ s) γ[G.X, q.E],
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
      ← Category.assoc liftGE (𝟙 G.X ⊗ₘ (q.π ≫ s)) γ[G.X, q.E], h_idem]
    apply Over.OverMorphism.ext
    change (diag ≫ inv shear) ≫ γ[G.X, q.E].left = 𝟙 q.E.left
    have hs1 : shear ≫ pullback.fst q.π.left q.π.left = γ[G.X, q.E].left := by
      rw [show shear = fppfTorsorMap q.π actOver from rfl, fppfTorsorMap, pullback.lift_fst]
    rw [Category.assoc, ← hs1, IsIso.inv_hom_id_assoc, pullback.lift_fst]

theorem pointedTorsorTrivialization_hom {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) :
    letI := q.act
    (pointedTorsorTrivialization G q s hs).hom = (𝟙 G.X ⊗ₘ s) ≫ γ[G.X, q.E] := by
  dsimp [pointedTorsorTrivialization]

theorem pointedTorsorTrivialization_over {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) :
    (pointedTorsorTrivialization G q s hs).hom ≫ q.π = snd G.X U := by
  letI := q.act
  letI := q.isTorsor
  rw [pointedTorsorTrivialization_hom, Category.assoc, IsFppfGTorsor.actOver,
    ← Category.assoc, tensorHom_snd, Category.assoc, hs, Category.comp_id]

theorem pointedTorsorTrivialization_equiv {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) :
    letI := q.act
    (G.X ◁ (pointedTorsorTrivialization G q s hs).hom) ≫ γ[G.X, q.E] =
      (α_ G.X G.X U).inv ≫ (μ[G.X] ▷ U) ≫ (pointedTorsorTrivialization G q s hs).hom := by
  letI := q.act
  have hnat : (G.X ◁ (𝟙 G.X ⊗ₘ s)) ≫ (α_ G.X G.X q.E).inv ≫ (μ[G.X] ▷ q.E)
      = (α_ G.X G.X U).inv ≫ (μ[G.X] ▷ U) ≫ (𝟙 G.X ⊗ₘ s) :=
  calc (G.X ◁ (𝟙 G.X ⊗ₘ s)) ≫ (α_ G.X G.X q.E).inv ≫ (μ[G.X] ▷ q.E)
      = ((G.X ◁ (𝟙 G.X ⊗ₘ s)) ≫ (α_ G.X G.X q.E).inv) ≫ (μ[G.X] ▷ q.E) :=
        (Category.assoc _ _ _).symm
    _ = ((α_ G.X G.X U).inv ≫ ((𝟙 G.X ⊗ₘ 𝟙 G.X) ⊗ₘ s)) ≫ (μ[G.X] ▷ q.E) := by
        show ((𝟙 G.X ⊗ₘ (𝟙 G.X ⊗ₘ s)) ≫ (α_ G.X G.X q.E).inv) ≫ (μ[G.X] ▷ q.E)
            = ((α_ G.X G.X U).inv ≫ ((𝟙 G.X ⊗ₘ 𝟙 G.X) ⊗ₘ s)) ≫ (μ[G.X] ▷ q.E)
        rw [MonoidalCategory.associator_inv_naturality]
    _ = (α_ G.X G.X U).inv ≫ ((μ[G.X] ▷ U) ≫ (𝟙 G.X ⊗ₘ s)) := by
        rw [Category.assoc (α_ G.X G.X U).inv ((𝟙 G.X ⊗ₘ 𝟙 G.X) ⊗ₘ s) (μ[G.X] ▷ q.E),
          MonoidalCategory.tensorHom_comp_whiskerRight, MonoidalCategory.tensorHom_id,
          MonoidalCategory.id_whiskerRight, Category.id_comp,
          MonoidalCategory.whiskerRight_comp_tensorHom, Category.comp_id]
  rw [pointedTorsorTrivialization_hom, MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.selfLeftAction_actionHomRight _ G.X (G.X ⊗ q.E) q.E γ[G.X, q.E],
    Category.assoc (G.X ◁ (𝟙 G.X ⊗ₘ s))
      (CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomRight G.X γ[G.X, q.E])
      γ[G.X, q.E],
    ModObj.assoc_flip]
  simp only [MonoidalCategory.selfLeftAction_actionAssocIso,
    MonoidalCategory.selfLeftAction_actionHomLeft]
  rw [← Category.assoc (α_ G.X G.X q.E).inv (μ[G.X] ▷ q.E) γ[G.X, q.E],
    ← Category.assoc (G.X ◁ (𝟙 G.X ⊗ₘ s)) ((α_ G.X G.X q.E).inv ≫ (μ[G.X] ▷ q.E)) γ[G.X, q.E],
    hnat,
    ← Category.assoc (α_ G.X G.X U).inv (μ[G.X] ▷ U) ((𝟙 G.X ⊗ₘ s) ≫ γ[G.X, q.E]),
    ← Category.assoc ((α_ G.X G.X U).inv ≫ (μ[G.X] ▷ U)) (𝟙 G.X ⊗ₘ s) γ[G.X, q.E],
    ← Category.assoc (α_ G.X G.X U).inv (μ[G.X] ▷ U) (𝟙 G.X ⊗ₘ s)]

/-- Translating a section `s : U ⟶ q.E` by a group point `g : U ⟶ G.X`. -/
def sectionTranslate {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (g : U ⟶ G.X) (s : U ⟶ q.E) : U ⟶ q.E :=
  letI := q.act
  lift g s ≫ γ[G.X, q.E]

theorem sectionTranslate_over {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (g : U ⟶ G.X) (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) :
    sectionTranslate G q g s ≫ q.π = 𝟙 U := by
  letI := q.act
  letI := q.isTorsor
  dsimp [sectionTranslate]
  rw [Category.assoc, IsFppfGTorsor.actOver,
    ← Category.assoc (lift g s) (snd G.X q.E) q.π, lift_snd, hs]

theorem pointedTorsorTrivialization_comp_lift {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X) :
    lift g (𝟙 U) ≫ (pointedTorsorTrivialization G q s hs).hom = sectionTranslate G q g s := by
  letI := q.act
  dsimp [sectionTranslate]
  rw [pointedTorsorTrivialization_hom, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc (lift g (𝟙 U)) (𝟙 G.X ⊗ₘ s) (fst G.X q.E), tensorHom_fst,
      Category.comp_id, lift_fst, lift_fst]
  · rw [Category.assoc (lift g (𝟙 U)) (𝟙 G.X ⊗ₘ s) (snd G.X q.E), tensorHom_snd,
      ← Category.assoc (lift g (𝟙 U)) (snd G.X U) s, lift_snd, Category.id_comp, lift_snd]

/-- The unique `QuotientStackHom q₁ q₂` between pointed `G`-torsors over `U` sending `s₁` to `s₂`. -/
def pointedTorsorHomOfSections {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q₁ q₂ : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s₁ : U ⟶ q₁.E) (hs₁ : s₁ ≫ q₁.π = 𝟙 U)
    (s₂ : U ⟶ q₂.E) (hs₂ : s₂ ≫ q₂.π = 𝟙 U) :
    QuotientStackHom q₁ q₂ := by
  letI := q₁.act
  letI := q₂.act
  let e₁ := pointedTorsorTrivialization G q₁ s₁ hs₁
  let e₂ := pointedTorsorTrivialization G q₂ s₂ hs₂
  refine
    { u := e₁.inv ≫ e₂.hom
      overT := by
        rw [Category.assoc, pointedTorsorTrivialization_over, ← pointedTorsorTrivialization_over G q₁ s₁ hs₁,
          Iso.inv_hom_id_assoc]
      isIso := inferInstance
      equivariant := ⟨by
        rw [MonoidalCategory.MonoidalLeftAction.actionHomRight_comp]
        simp only [MonoidalCategory.selfLeftAction_actionHomRight]
        rw [Category.assoc (G.X ◁ e₁.inv) (G.X ◁ e₂.hom) γ[G.X, q₂.E],
          pointedTorsorTrivialization_equiv G q₂ s₂ hs₂]
        have h1' : (G.X ◁ e₁.inv) ≫ (α_ G.X G.X U).inv ≫ (μ[G.X] ▷ U) =
            γ[G.X, q₁.E] ≫ e₁.inv := by
          have hμ : (α_ G.X G.X U).inv ≫ (μ[G.X] ▷ U) =
              ((G.X ◁ e₁.hom) ≫ γ[G.X, q₁.E]) ≫ e₁.inv := by
            rw [pointedTorsorTrivialization_equiv G q₁ s₁ hs₁,
              Category.assoc (α_ G.X G.X U).inv ((μ[G.X] ▷ U) ≫ e₁.hom) e₁.inv,
              Category.assoc (μ[G.X] ▷ U) e₁.hom e₁.inv,
              Iso.hom_inv_id, Category.comp_id]
          calc (G.X ◁ e₁.inv) ≫ (α_ G.X G.X U).inv ≫ (μ[G.X] ▷ U)
              = (G.X ◁ e₁.inv) ≫ (((G.X ◁ e₁.hom) ≫ γ[G.X, q₁.E]) ≫ e₁.inv) := by
                rw [hμ]
            _ = ((G.X ◁ e₁.inv) ≫ ((G.X ◁ e₁.hom) ≫ γ[G.X, q₁.E])) ≫ e₁.inv :=
                (Category.assoc _ _ _).symm
            _ = γ[G.X, q₁.E] ≫ e₁.inv := by
                rw [← Category.assoc (G.X ◁ e₁.inv) (G.X ◁ e₁.hom) γ[G.X, q₁.E],
                  ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
                  MonoidalCategory.whiskerLeft_id, Category.id_comp]
        rw [← Category.assoc (α_ G.X G.X U).inv (μ[G.X] ▷ U) e₂.hom,
          ← Category.assoc (G.X ◁ e₁.inv) ((α_ G.X G.X U).inv ≫ (μ[G.X] ▷ U)) e₂.hom,
          h1', Category.assoc γ[G.X, q₁.E] e₁.inv e₂.hom]⟩
      commutes := by
        have hL : ((e₁.inv ≫ e₂.hom) ≫ q₂.eps).left = q₁.E.hom := by
          have h := Over.w ((e₁.inv ≫ e₂.hom) ≫ q₂.eps)
          simpa [Over.mk_hom] using h
        have hR : q₁.eps.left = q₁.E.hom := by
          have h := Over.w q₁.eps
          simpa [Over.mk_hom] using h
        apply Over.OverMorphism.ext
        simp only [Over.comp_left]
        rw [← Over.comp_left, ← Over.comp_left, hL, hR]
    }

/-- Right translation `τ_g : q ⟶ q` of a pointed `G`-torsor sending `s` to `g • s`. -/
def pointedTorsorTranslation {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X) :
    QuotientStackHom q q :=
  pointedTorsorHomOfSections G q q s hs (sectionTranslate G q g s)
    (sectionTranslate_over G q g s hs)

/-- Uniqueness: any `G`-equivariant map `α : q₁ ⟶ q₂` over `U` is uniquely determined by
`s₁ ≫ α.u`. -/
theorem pointedTorsorHom_ext_of_section {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} {q₁ q₂ : QuotientStackObj G.X (Over.mk (𝟙 S)) U}
    (s₁ : U ⟶ q₁.E) (hs₁ : s₁ ≫ q₁.π = 𝟙 U)
    {α β : QuotientStackHom q₁ q₂}
    (h : s₁ ≫ α.u = s₁ ≫ β.u) : α = β := by
  letI := q₁.act
  letI := q₂.act
  ext1
  let e₁ := pointedTorsorTrivialization G q₁ s₁ hs₁
  have hα := IsModHom.smul_hom (self := α.equivariant)
  have hβ := IsModHom.smul_hom (self := β.equivariant)
  have key : ∀ u : q₁.E ⟶ q₂.E, (𝟙 G.X ⊗ₘ s₁) ≫ (G.X ◁ u) = 𝟙 G.X ⊗ₘ (s₁ ≫ u) :=
    fun u => MonoidalCategory.tensorHom_comp_whiskerLeft _ _ _
  rw [← cancel_epi e₁.hom, pointedTorsorTrivialization_hom, Category.assoc, Category.assoc,
    hα, hβ]
  simp only [MonoidalCategory.selfLeftAction_actionHomRight]
  rw [← Category.assoc (𝟙 G.X ⊗ₘ s₁) (G.X ◁ α.u) γ[G.X, q₂.E],
    ← Category.assoc (𝟙 G.X ⊗ₘ s₁) (G.X ◁ β.u) γ[G.X, q₂.E], key α.u, key β.u, h]

/-- Existence and uniqueness of the group point `g : U ⟶ G.X` classifying `α : q₁ ⟶ q₂`
between pointed `G`-torsors `(q₁, s₁)` and `(q₂, s₂)` over `U`. -/
theorem pointedTorsorHom_existsUnique_groupPoint {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} {q₁ q₂ : QuotientStackObj G.X (Over.mk (𝟙 S)) U}
    (s₁ : U ⟶ q₁.E) (hs₁ : s₁ ≫ q₁.π = 𝟙 U)
    (s₂ : U ⟶ q₂.E) (hs₂ : s₂ ≫ q₂.π = 𝟙 U)
    (α : QuotientStackHom q₁ q₂) :
    ∃! g : U ⟶ G.X, s₁ ≫ α.u = sectionTranslate G q₂ g s₂ := by
  let e₂ := pointedTorsorTrivialization G q₂ s₂ hs₂
  let g₀ : U ⟶ G.X := s₁ ≫ α.u ≫ e₂.inv ≫ fst G.X U
  have hSnd : s₁ ≫ α.u ≫ e₂.inv ≫ snd G.X U = 𝟙 U := by
    rw [← pointedTorsorTrivialization_over G q₂ s₂ hs₂, ← Category.assoc e₂.inv,
      Iso.inv_hom_id, Category.id_comp, α.overT, hs₁]
  have hLift : lift g₀ (𝟙 U) = s₁ ≫ α.u ≫ e₂.inv := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      show s₁ ≫ α.u ≫ e₂.inv ≫ fst G.X U = (s₁ ≫ α.u ≫ e₂.inv) ≫ fst G.X U
      simp only [Category.assoc]
    · rw [lift_snd]
      simp only [Category.assoc]
      exact hSnd.symm
  refine ⟨g₀, ?_, fun g hg => ?_⟩
  · show s₁ ≫ α.u = sectionTranslate G q₂ g₀ s₂
    rw [← pointedTorsorTrivialization_comp_lift G q₂ s₂ hs₂ g₀, hLift,
      Category.assoc s₁ (α.u ≫ e₂.inv) e₂.hom, Category.assoc α.u e₂.inv e₂.hom,
      Iso.inv_hom_id, Category.comp_id]
  · have hg' : s₁ ≫ α.u = sectionTranslate G q₂ g s₂ := hg
    rw [← pointedTorsorTrivialization_comp_lift G q₂ s₂ hs₂ g] at hg'
    have h1 : lift g (𝟙 U) = s₁ ≫ α.u ≫ e₂.inv := by
      rw [← cancel_mono e₂.hom,
        Category.assoc s₁ (α.u ≫ e₂.inv) e₂.hom, Category.assoc α.u e₂.inv e₂.hom,
        Iso.inv_hom_id, Category.comp_id, hg']
    calc g = lift g (𝟙 U) ≫ fst G.X U := (lift_fst _ _).symm
      _ = (s₁ ≫ α.u ≫ e₂.inv) ≫ fst G.X U := by rw [h1]
      _ = g₀ := by simp [g₀, Category.assoc]

end HodgeAtoms.Stack
