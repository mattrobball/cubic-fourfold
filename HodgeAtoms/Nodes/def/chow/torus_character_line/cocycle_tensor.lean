module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_line
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.torsor_cocycle
import HodgeAtoms.Nodes.«def».chow.torus_character_line.action.api
import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_map
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-! # Tensor products of line bundles given by cocycles -/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- The torsor cocycle of a sum of characters is the product of the two torsor cocycles. -/
theorem torsorCocycle_add {S : Scheme.{u}} {σ : Type u} [Finite σ] {Tgrp : Grp (Over S)}
    {W E : Over S} [ModObj Tgrp.X E] (p : E ⟶ W) [IsFppfGTorsor (G := Tgrp.X) p]
    {X : Scheme.{u}} (b : W.left ≅ X) (split : Tgrp ≅ splitTorusOver S σ) (χ ψ : σ →₀ ℤ)
    {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ E.left) (h : f₁ ≫ p.left ≫ b.hom = f₂ ≫ p.left ≫ b.hom) :
    torsorCocycle p b split (χ + ψ) f₁ f₂ h =
      torsorCocycle p b split χ f₁ f₂ h * torsorCocycle p b split ψ f₁ f₂ h := by
  have h' : f₁ ≫ p.left = f₂ ≫ p.left := by
    rw [← cancel_mono b.hom, Category.assoc, Category.assoc, h]
  have h2 : f₂ ≫ E.hom = f₁ ≫ E.hom := by
    rw [← Over.w p, reassoc_of% h']
  have hF : (Over.homMk f₂ h2 : Over.mk (f₁ ≫ E.hom) ⟶ E) ≫ p =
      (Over.homMk f₁ rfl : Over.mk (f₁ ≫ E.hom) ⟶ E) ≫ p := by
    apply Over.OverMorphism.ext
    change f₂ ≫ p.left = f₁ ≫ p.left
    exact h'.symm
  apply Units.ext
  rw [Units.val_mul, torsorCocycle_val p b split (χ + ψ) f₁ f₂ h rfl h2 hF,
    torsorCocycle_val p b split χ f₁ f₂ h rfl h2 hF,
    torsorCocycle_val p b split ψ f₁ f₂ h rfl h2 hF, ← Units.val_mul, ← charUnit_add]

/-- Trivialisations of two modules on a cover give one of their tensor product, and this is
preserved by restriction to a point of the cover. -/
theorem lineTrivAt_tensor {X P Y : Scheme.{u}} {π : P ⟶ X} {L₁ L₂ : X.Modules}
    (t₁ : (Scheme.Modules.pullback π).obj L₁ ≅ 𝟙_ P.Modules)
    (t₂ : (Scheme.Modules.pullback π).obj L₂ ≅ 𝟙_ P.Modules)
    (t : (Scheme.Modules.pullback π).obj (L₁ ⊗ L₂) ≅ 𝟙_ P.Modules)
    (ht : t.hom = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback π) L₁ L₂ ≫
      (t₁.hom ⊗ₘ t₂.hom) ≫ (λ_ (𝟙_ P.Modules)).hom)
    (f : Y ⟶ P) {q : Y ⟶ X} (hf : f ≫ π = q) :
    (lineTrivAt t f hf).hom = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback q) L₁ L₂ ≫
      ((lineTrivAt t₁ f hf).hom ⊗ₘ (lineTrivAt t₂ f hf).hom) ≫ (λ_ (𝟙_ Y.Modules)).hom := by
  subst hf
  have h0 : ∀ M : X.Modules,
      (Scheme.Modules.pullbackCongr (rfl : f ≫ π = f ≫ π)).inv.app M = 𝟙 _ := fun M => by
    simp [Scheme.Modules.pullbackCongr]
  have hδ : Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (f ≫ π)) L₁ L₂ =
      (Scheme.Modules.pullbackComp f π).inv.app (L₁ ⊗ L₂) ≫
        (Scheme.Modules.pullback f).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback π) L₁ L₂) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) _ _ ≫
        ((Scheme.Modules.pullbackComp f π).hom.app L₁ ⊗ₘ
          (Scheme.Modules.pullbackComp f π).hom.app L₂) := by
    rw [← pullbackComp_hom_app_comp_δ, Iso.inv_hom_id_app_assoc]
  have key : Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (𝟙_ P.Modules) (𝟙_ P.Modules) ≫
      ((Scheme.Modules.pullbackObjUnitIso f).hom ⊗ₘ (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
        (λ_ (𝟙_ Y.Modules)).hom =
      (Scheme.Modules.pullback f).map (λ_ (𝟙_ P.Modules)).hom ≫
        (Scheme.Modules.pullbackObjUnitIso f).hom := by
    rw [← Scheme.Modules.pullback_η f, tensorHom_def, Category.assoc, leftUnitor_naturality,
      Functor.OplaxMonoidal.left_unitality_hom_assoc]
  simp only [lineTrivAt_hom, h0, Category.id_comp]
  rw [hδ, ht]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app_assoc,
    Functor.map_comp]
  congr 2
  rw [← tensorHom_comp_tensorHom, Category.assoc, Functor.OplaxMonoidal.δ_natural_assoc, key]

/-- The tensor product of the line bundles of two cocycles is a line bundle of the product
cocycle. -/
theorem CocycleLine.exists_tensor {X P : Scheme.{u}} {π : P ⟶ X}
    {c₁ c₂ : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P), f₁ ≫ π = f₂ ≫ π → Γ(Y, ⊤)ˣ}
    (D₁ : CocycleLine π c₁) (D₂ : CocycleLine π c₂) :
    ∃ D : CocycleLine π (fun f₁ f₂ h => c₁ f₁ f₂ h * c₂ f₁ f₂ h),
      D.line = D₁.line ⊗ D₂.line := by
  let t : (Scheme.Modules.pullback π).obj (D₁.line.obj ⊗ D₂.line.obj) ≅ 𝟙_ P.Modules :=
    asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback π) D₁.line.obj D₂.line.obj) ≪≫
      tensorIso D₁.triv D₂.triv ≪≫ λ_ _
  refine ⟨⟨D₁.line ⊗ D₂.line, fun x => ?_, t, fun {Y q} f₁ f₂ hf₁ hf₂ => ?_⟩, rfl⟩
  · rw [FiniteLocallyFreeSheaf.rank_tensor_apply, D₁.rank, D₂.rank, mul_one]
  · have h : ∀ (f : Y ⟶ P) (hf : f ≫ π = q), (lineTrivAt t f hf).hom =
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback q) D₁.line.obj D₂.line.obj ≫
          ((lineTrivAt D₁.triv f hf).hom ⊗ₘ (lineTrivAt D₂.triv f hf).hom) ≫
            (λ_ (𝟙_ Y.Modules)).hom :=
      fun f hf => lineTrivAt_tensor D₁.triv D₂.triv t rfl f hf
    refine (h f₂ hf₂).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (h f₁ hf₁)).symm
    rw [D₁.compat f₁ f₂ hf₁ hf₂, D₂.compat f₁ f₂ hf₁ hf₂]
    simp only [← tensorHom_comp_tensorHom, Category.assoc]
    congr 2
    rw [Units.val_mul, mul_comm, Scheme.Modules.globalSectionsSmul_mul, tensorHom_def,
      Category.assoc, leftUnitor_naturality, unitors_equal, rightUnitor_naturality_assoc]

/-- On the base of a torsor under a split torus, the tensor product of the line bundles of two
characters is the line bundle of their sum. -/
theorem torsorCocycleLine_tensor_iso {S : Scheme.{u}} {σ : Type u} [Finite σ]
    {Tgrp : Grp (Over S)} [IsAffineHom Tgrp.X.hom] {W E : Over S} [ModObj Tgrp.X E]
    (p : E ⟶ W) [IsFppfGTorsor (G := Tgrp.X) p] {X : Scheme.{u}} (b : W.left ≅ X)
    (split : Tgrp ≅ splitTorusOver S σ) (χ ψ : σ →₀ ℤ)
    (D₁ : CocycleLine (p.left ≫ b.hom) (torsorCocycle p b split χ))
    (D₂ : CocycleLine (p.left ≫ b.hom) (torsorCocycle p b split ψ))
    (D₃ : CocycleLine (p.left ≫ b.hom) (torsorCocycle p b split (χ + ψ))) :
    Nonempty (D₁.line.obj ⊗ D₂.line.obj ≅ D₃.line.obj) := by
  have : IsAffineHom p.left := fppfTorsor_isAffineHom (G := Tgrp.X) p
  have : Flat p.left := IsFppfGTorsor.isFlat (G := Tgrp.X) (π := p)
  have : Surjective p.left := IsFppfGTorsor.isSurjective (G := Tgrp.X) (π := p)
  obtain ⟨D, hD⟩ := D₁.exists_tensor D₂
  obtain ⟨e, -⟩ := exists_cocycleLine_iso D₃ D (𝟙 _) (𝟙 _) (by simp) (fun f₁ f₂ h => by
    have key : ∀ (a c : _) (_ : a = f₁) (_ : c = f₂) h',
        torsorCocycle p b split (χ + ψ) a c h' =
          torsorCocycle p b split χ f₁ f₂ h * torsorCocycle p b split ψ f₁ f₂ h := by
      rintro a c rfl rfl h'
      exact torsorCocycle_add p b split χ ψ a c h'
    exact (congrArg Units.val (key _ _ (Category.comp_id _) (Category.comp_id _) _)).symm)
  exact ⟨eqToIso (congrArg (·.obj) hD).symm ≪≫ e.symm ≪≫
    (Scheme.Modules.pullbackId _).app D₃.line.obj⟩

end HodgeAtoms.Stack
