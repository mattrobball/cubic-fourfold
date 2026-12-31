module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.object
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic

/-! # The trivial torsor of a flat group scheme

For a group object `G` over `S`, the shear map of `G × P → P` is invertible. Hence `G × P → P` is
an fppf torsor as soon as `G` is flat and locally of finite presentation. -/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}}

/-- The torsor comparison map for the trivial torsor is invertible, with inverse
`(g₂, g₁) ↦ (g₂ * g₁⁻¹, g₁)`; this is the shear-map part of the trivial torsor, proved
with no flatness or smoothness hypothesis on `G`. -/
theorem trivialTorsor_torsorMap_isIso (G P : Over S) [GrpObj G] :
    letI : ModObj G (G ⊗ P) := TauCeti.freeModObj G P
    IsIso (fppfTorsorMap (snd G P) (by simp [Category.assoc] :
      γ[G, G ⊗ P] ≫ snd G P = snd G (G ⊗ P) ≫ snd G P)) := by
  letI : ModObj G (G ⊗ P) := TauCeti.freeModObj G P
  have hActOver : γ[G, G ⊗ P] ≫ snd G P = snd G (G ⊗ P) ≫ snd G P := by
    simp [Category.assoc]
  have hγfst : γ[G, G ⊗ P] ≫ fst G P =
      CartesianMonoidalCategory.lift (fst G (G ⊗ P)) (snd G (G ⊗ P) ≫ fst G P) ≫ μ[G] := by
    have hαfst : (α_ G G P).inv ≫ fst (G ⊗ G) P =
        CartesianMonoidalCategory.lift (fst G (G ⊗ P)) (snd G (G ⊗ P) ≫ fst G P) := by
      ext <;> simp
    simp [Category.assoc]
    rw [← Category.assoc, hαfst]
  show IsIso (fppfTorsorMap (snd G P) hActOver)
  set φ := fppfTorsorMap (snd G P) hActOver with hφ_def
  have hφfst : φ ≫ pullback.fst (snd G P).left (snd G P).left = γ[G, G ⊗ P].left := by
    simp [hφ_def, fppfTorsorMap]
  have hφsnd : φ ≫ pullback.snd (snd G P).left (snd G P).left = (snd G (G ⊗ P)).left := by
    simp [hφ_def, fppfTorsorMap]
  have hφfst' : φ ≫ pullback.fst (pullback.snd G.hom P.hom) (pullback.snd G.hom P.hom) =
      γ[G, G ⊗ P].left := by
    simpa [Over.snd_left] using hφfst
  have hφsnd' : φ ≫ pullback.snd (pullback.snd G.hom P.hom) (pullback.snd G.hom P.hom) =
      pullback.snd G.hom (G ⊗ P).hom := by
    simpa [Over.snd_left] using hφsnd
  have hγfstLcompat : pullback.fst G.hom (G ⊗ P).hom ≫ G.hom =
      (pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) ≫ G.hom := by
    calc pullback.fst G.hom (G ⊗ P).hom ≫ G.hom = (fst G (G ⊗ P)).left ≫ G.hom := by
          rw [Over.fst_left]
      _ = (G ⊗ (G ⊗ P)).hom := Over.w _
      _ = (snd G (G ⊗ P)).left ≫ (G ⊗ P).hom := (Over.w _).symm
      _ = pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom ≫ G.hom := by
          simp [Over.snd_left, ← Over.w (fst G P), Over.fst_left]
      _ = (pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) ≫ G.hom := by
          rw [Category.assoc]
  have hγfstL : γ[G, G ⊗ P].left ≫ pullback.fst G.hom P.hom =
      pullback.lift (pullback.fst G.hom (G ⊗ P).hom)
        (pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) hγfstLcompat ≫
        μ[G].left := by
    have h := congrArg Over.Hom.left hγfst
    simpa [Over.comp_left, Over.lift_left, Over.fst_left, Over.snd_left] using h
  have hγsndL : γ[G, G ⊗ P].left ≫ pullback.snd G.hom P.hom =
      pullback.snd G.hom (G ⊗ P).hom ≫ pullback.snd G.hom P.hom := by
    have h := congrArg Over.Hom.left hActOver
    simpa [Over.comp_left, Over.snd_left] using h
  -- Group identities in `Over S`, used below after taking `.left`.
  have H2 : ∀ {Z : Over S} (a₁ a₂ : Z ⟶ G),
      CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift a₁ (a₂ ≫ ι[G]) ≫ μ[G]) a₂ ≫ μ[G] = a₁ := by
    intro Z a₁ a₂
    have e1 : CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift a₁ (a₂ ≫ ι[G]) ≫ μ[G]) a₂ =
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift a₁ (a₂ ≫ ι[G])) a₂ ≫
          (μ[G] ▷ G) := by
      ext <;> simp
    have e2 : CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift a₁ (a₂ ≫ ι[G])) a₂ ≫ (α_ G G G).hom =
        CartesianMonoidalCategory.lift a₁
          (CartesianMonoidalCategory.lift (a₂ ≫ ι[G]) a₂) := by
      ext <;> simp
    have e3 : CartesianMonoidalCategory.lift a₁
          (CartesianMonoidalCategory.lift (a₂ ≫ ι[G]) a₂) ≫ (G ◁ μ[G]) =
        CartesianMonoidalCategory.lift a₁
          (CartesianMonoidalCategory.lift (a₂ ≫ ι[G]) a₂ ≫ μ[G]) := by
      ext <;> simp
    rw [e1, Category.assoc, MonObj.mul_assoc, ← Category.assoc, e2, ← Category.assoc, e3,
      GrpObj.lift_comp_inv_left, MonObj.lift_comp_one_right]
  have H3 : ∀ {Z : Over S} (a₁ a₂ : Z ⟶ G),
      CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift a₁ a₂ ≫ μ[G]) (a₂ ≫ ι[G]) ≫ μ[G] = a₁ := by
    intro Z a₁ a₂
    have e1 : CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift a₁ a₂ ≫ μ[G]) (a₂ ≫ ι[G]) =
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift a₁ a₂) (a₂ ≫ ι[G]) ≫
          (μ[G] ▷ G) := by
      ext <;> simp
    have e2 : CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift a₁ a₂) (a₂ ≫ ι[G]) ≫ (α_ G G G).hom =
        CartesianMonoidalCategory.lift a₁
          (CartesianMonoidalCategory.lift a₂ (a₂ ≫ ι[G])) := by
      ext <;> simp
    have e3 : CartesianMonoidalCategory.lift a₁
          (CartesianMonoidalCategory.lift a₂ (a₂ ≫ ι[G])) ≫ (G ◁ μ[G]) =
        CartesianMonoidalCategory.lift a₁
          (CartesianMonoidalCategory.lift a₂ (a₂ ≫ ι[G]) ≫ μ[G]) := by
      ext <;> simp
    rw [e1, Category.assoc, MonObj.mul_assoc, ← Category.assoc, e2, ← Category.assoc, e3,
      GrpObj.lift_comp_inv_right, MonObj.lift_comp_one_right]
  -- The two `G`-coordinates and the second point, as scheme maps out of `E ×_P E`.
  set a₁ : pullback (snd G P).left (snd G P).left ⟶ G.left :=
    pullback.fst _ _ ≫ pullback.fst G.hom P.hom with ha₁_def
  set a₂ : pullback (snd G P).left (snd G P).left ⟶ G.left :=
    pullback.snd _ _ ≫ pullback.fst G.hom P.hom with ha₂_def
  have ha₁hom : a₁ ≫ G.hom =
      pullback.fst (snd G P).left (snd G P).left ≫ (snd G P).left ≫ P.hom := by
    simp [ha₁_def, Over.snd_left, pullback.condition]
  have ha₂hom : a₂ ≫ G.hom =
      pullback.fst (snd G P).left (snd G P).left ≫ (snd G P).left ≫ P.hom := by
    calc a₂ ≫ G.hom = pullback.snd _ _ ≫ (snd G P).left ≫ P.hom := by
          simp [ha₂_def, Over.snd_left, pullback.condition]
      _ = pullback.fst _ _ ≫ (snd G P).left ≫ P.hom := by
          simp only [← Category.assoc, pullback.condition]
  have ha : a₁ ≫ G.hom = a₂ ≫ G.hom := ha₁hom.trans ha₂hom.symm
  have ha₁' : a₁ = pullback.fst (pullback.snd G.hom P.hom) (pullback.snd G.hom P.hom) ≫
      pullback.fst G.hom P.hom := by
    simp [ha₁_def, Over.snd_left]
  have hcompat : a₁ ≫ G.hom = (a₂ ≫ ι[G].left) ≫ G.hom := by
    have hι : (a₂ ≫ ι[G].left) ≫ G.hom = a₂ ≫ G.hom := by
      rw [Category.assoc, Over.w ι[G]]
    rw [hι]
    exact ha
  set mulPair : pullback (snd G P).left (snd G P).left ⟶ (G ⊗ G).left :=
    pullback.lift a₁ (a₂ ≫ ι[G].left) hcompat with hmulPair_def
  set gmap : pullback (snd G P).left (snd G P).left ⟶ G.left :=
    mulPair ≫ μ[G].left with hgmap_def
  have hgmapHom : gmap ≫ G.hom =
      pullback.snd (snd G P).left (snd G P).left ≫ (G ⊗ P).hom := by
    calc gmap ≫ G.hom = a₁ ≫ G.hom := by
          simp [hgmap_def, hmulPair_def, Over.w μ[G], ← Over.w (fst G G), Over.fst_left]
      _ = pullback.snd (snd G P).left (snd G P).left ≫ (G ⊗ P).hom := by
          rw [ha₁hom, ← Over.w (snd G P)]
          simp only [← Category.assoc, pullback.condition]
  set ψ : pullback (snd G P).left (snd G P).left ⟶ (G ⊗ (G ⊗ P)).left :=
    pullback.lift gmap (pullback.snd _ _) hgmapHom with hψ_def
  have hψsnd' : ψ ≫ pullback.snd G.hom (G ⊗ P).hom =
      pullback.snd (pullback.snd G.hom P.hom) (pullback.snd G.hom P.hom) := by
    simp [hψ_def, Over.snd_left]
  have hψsnd'a : ∀ {W : Scheme.{u}} (t : (G ⊗ P).left ⟶ W),
      ψ ≫ pullback.snd G.hom (G ⊗ P).hom ≫ t =
        pullback.snd (pullback.snd G.hom P.hom) (pullback.snd G.hom P.hom) ≫ t := by
    intro W t
    rw [← Category.assoc, hψsnd']
  have hφfst'a : ∀ {W : Scheme.{u}} (t : (G ⊗ P).left ⟶ W),
      φ ≫ pullback.fst (pullback.snd G.hom P.hom) (pullback.snd G.hom P.hom) ≫ t =
        γ[G, G ⊗ P].left ≫ t := by
    intro W t
    rw [← Category.assoc, hφfst']
  have hγfstLa : ∀ {W : Scheme.{u}} (t : G.left ⟶ W),
      γ[G, G ⊗ P].left ≫ pullback.fst G.hom P.hom ≫ t =
        (pullback.lift (pullback.fst G.hom (G ⊗ P).hom)
          (pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) hγfstLcompat ≫
          μ[G].left) ≫ t := by
    intro W t
    rw [← Category.assoc, hγfstL]
  have hγsndLa : ∀ {W : Scheme.{u}} (t : P.left ⟶ W),
      γ[G, G ⊗ P].left ≫ pullback.snd G.hom P.hom ≫ t =
        (pullback.snd G.hom (G ⊗ P).hom ≫ pullback.snd G.hom P.hom) ≫ t := by
    intro W t
    rw [← Category.assoc, hγsndL]
  have hcompatψ : gmap ≫ G.hom =
      (pullback.snd (snd G P).left (snd G P).left ≫ pullback.fst G.hom P.hom) ≫ G.hom := by
    rw [hgmapHom]
    have e : (pullback.snd (snd G P).left (snd G P).left ≫ pullback.fst G.hom P.hom) ≫
          G.hom =
        pullback.snd (snd G P).left (snd G P).left ≫ (G ⊗ P).hom := by
      rw [Category.assoc, ← Over.w (fst G P), Over.fst_left]
    exact e.symm
  have hψlift : ψ ≫ pullback.lift (pullback.fst G.hom (G ⊗ P).hom)
        (pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) hγfstLcompat =
      pullback.lift gmap (pullback.snd (snd G P).left (snd G P).left ≫
        pullback.fst G.hom P.hom) hcompatψ := by
    apply pullback.hom_ext <;> simp [hψ_def]
  have hψlift'a : ∀ {W : Scheme.{u}} (t : (G ⊗ G).left ⟶ W),
      ψ ≫ pullback.lift (pullback.fst G.hom (G ⊗ P).hom)
          (pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) hγfstLcompat ≫ t =
        pullback.lift gmap (pullback.snd (snd G P).left (snd G P).left ≫
          pullback.fst G.hom P.hom) hcompatψ ≫ t := by
    intro W t
    rw [← Category.assoc, hψlift]
  have hH2compat : (pullback.lift a₁ (a₂ ≫ ι[G].left) hcompat ≫ μ[G].left) ≫ G.hom =
      a₂ ≫ G.hom := by
    rw [Category.assoc, Over.w μ[G], ← Over.w (fst G G), Over.fst_left,
      pullback.lift_fst_assoc]
    exact ha
  have hH2 : pullback.lift (pullback.lift a₁ (a₂ ≫ ι[G].left) hcompat ≫ μ[G].left) a₂
        hH2compat ≫ μ[G].left = a₁ := by
    set Z0 : Over S := Over.mk
      (pullback.fst (snd G P).left (snd G P).left ≫ (snd G P).left ≫ P.hom) with hZ0_def
    have hc₁w : a₁ ≫ G.hom = Z0.hom := ha₁hom
    have hc₂w : a₂ ≫ G.hom = Z0.hom := ha₂hom
    set c₁ : Z0 ⟶ G := ⟨a₁, 𝟙 _, by simpa using hc₁w⟩ with hc₁_def
    set c₂ : Z0 ⟶ G := ⟨a₂, 𝟙 _, by simpa using hc₂w⟩ with hc₂_def
    have h := congrArg Over.Hom.left (H2 c₁ c₂)
    simp only [Over.comp_left, Over.lift_left, hc₁_def, hc₂_def] at h
    exact h
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc, Category.id_comp, Over.snd_left, hφfst'a, hγfstL, hγfstLa,
          hψlift'a, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
        rw [← ha₁']
        exact hH2
      · simp only [Category.assoc, Category.id_comp, Over.snd_left, hφfst'a, hγsndL, hγsndLa,
          hψsnd'a, pullback.lift_snd_assoc]
        rw [pullback.condition]
    · simp only [Category.assoc, Category.id_comp, Over.snd_left, hφsnd', hψsnd']
  have hcompatφ : (φ ≫ a₁) ≫ G.hom = (φ ≫ a₂ ≫ ι[G].left) ≫ G.hom := by
    have e1 : (φ ≫ a₂ ≫ ι[G].left) ≫ G.hom = φ ≫ (a₂ ≫ G.hom) := by
      simp only [Category.assoc, Over.w ι[G]]
    rw [e1, Category.assoc, ha]
  have hφmulPair : φ ≫ pullback.lift a₁ (a₂ ≫ ι[G].left) hcompat =
      pullback.lift (φ ≫ a₁) (φ ≫ a₂ ≫ ι[G].left) hcompatφ := by
    apply pullback.hom_ext <;> simp
  have hH3compat : (pullback.lift (pullback.fst G.hom (G ⊗ P).hom)
        (pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) hγfstLcompat ≫
        μ[G].left) ≫ G.hom =
      ((pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) ≫ ι[G].left) ≫ G.hom := by
    have e1 : (pullback.lift (pullback.fst G.hom (G ⊗ P).hom)
          (pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) hγfstLcompat ≫
          μ[G].left) ≫ G.hom =
        pullback.fst G.hom (G ⊗ P).hom ≫ G.hom := by
      rw [Category.assoc, Over.w μ[G], ← Over.w (fst G G), Over.fst_left,
        pullback.lift_fst_assoc]
    have e2 : ((pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) ≫
          ι[G].left) ≫ G.hom =
        pullback.fst G.hom (G ⊗ P).hom ≫ G.hom := by
      calc ((pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) ≫ ι[G].left) ≫
            G.hom =
          (pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) ≫ G.hom := by
            rw [Category.assoc, Over.w ι[G]]
        _ = (G ⊗ (G ⊗ P)).hom := by
            rw [Category.assoc, ← Over.fst_left, Over.w (fst G P), ← Over.snd_left]
            exact Over.w _
        _ = pullback.fst G.hom (G ⊗ P).hom ≫ G.hom := by
            rw [← Over.fst_left]
            exact (Over.w _).symm
    exact e1.trans e2.symm
  have hH3 : pullback.lift (pullback.lift (pullback.fst G.hom (G ⊗ P).hom)
        (pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) hγfstLcompat ≫
        μ[G].left)
        ((pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) ≫ ι[G].left)
        hH3compat ≫ μ[G].left = pullback.fst G.hom (G ⊗ P).hom := by
    have h := congrArg Over.Hom.left (H3 (fst G (G ⊗ P)) (snd G (G ⊗ P) ≫ fst G P))
    simpa [Over.comp_left, Over.lift_left, Over.fst_left, Over.snd_left] using h
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply pullback.hom_ext
    · calc (φ ≫ ψ) ≫ pullback.fst G.hom (G ⊗ P).hom = φ ≫ gmap := by
            rw [Category.assoc, hψ_def, pullback.lift_fst]
        _ = (pullback.lift (φ ≫ a₁) (φ ≫ a₂ ≫ ι[G].left) hcompatφ) ≫ μ[G].left := by
            show φ ≫ (pullback.lift a₁ (a₂ ≫ ι[G].left) hcompat ≫ μ[G].left) = _
            exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ μ[G].left) hφmulPair)
        _ = (pullback.lift (pullback.lift (pullback.fst G.hom (G ⊗ P).hom)
              (pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) hγfstLcompat ≫
              μ[G].left)
              ((pullback.snd G.hom (G ⊗ P).hom ≫ pullback.fst G.hom P.hom) ≫ ι[G].left)
              hH3compat) ≫ μ[G].left := by
            congr 1
            congr 1
            · rw [ha₁_def, ← Category.assoc, hφfst, hγfstL]
            · rw [ha₂_def, ← Category.assoc, ← Category.assoc, hφsnd, Over.snd_left]
        _ = pullback.fst G.hom (G ⊗ P).hom := hH3
        _ = (𝟙 _) ≫ pullback.fst G.hom (G ⊗ P).hom := (Category.id_comp _).symm
    · calc (φ ≫ ψ) ≫ pullback.snd G.hom (G ⊗ P).hom = φ ≫
            pullback.snd (snd G P).left (snd G P).left := by
            rw [Category.assoc, hψ_def, pullback.lift_snd]
        _ = pullback.snd G.hom (G ⊗ P).hom := by
            rw [hφsnd, Over.snd_left]
        _ = (𝟙 _) ≫ pullback.snd G.hom (G ⊗ P).hom := (Category.id_comp _).symm
  exact ⟨⟨ψ, hφψ, hψφ⟩⟩



/-- The trivial torsor `G × P → P`, with `G` acting by translation on the first factor, is an
fppf `G`-torsor when `G` is flat and locally of finite presentation over the base; no
smoothness is needed. -/
@[blueprint "trivial_torsor_of_flat_group"]
theorem trivialTorsor_isFppfGTorsor_of_flat (G P : Over S) [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] :
    @IsFppfGTorsor S G P (G ⊗ P) _ (TauCeti.freeModObj G P) (snd G P) := by
  letI : ModObj G (G ⊗ P) := TauCeti.freeModObj G P
  have hActOver : γ[G, G ⊗ P] ≫ snd G P = snd G (G ⊗ P) ≫ snd G P := by
    simp [Category.assoc]
  set s : P ⟶ G ⊗ P :=
    CartesianMonoidalCategory.lift (toUnit P ≫ η[G]) (𝟙 P) with hs_def
  have hsπ : s ≫ snd G P = 𝟙 P := by
    simp [hs_def]
  refine ⟨hActOver, ?_, ?_, ?_, trivialTorsor_torsorMap_isIso G P⟩
  · rw [Over.snd_left]
    infer_instance
  · constructor
    intro y
    refine ⟨s.left y, ?_⟩
    have hπL : s.left ≫ (snd G P).left = 𝟙 P.left := by
      rw [← Over.comp_left, hsπ]
      rfl
    have h2 : (s.left ≫ (snd G P).left) y = y := by
      rw [hπL]
      rfl
    exact h2
  · rw [Over.snd_left]
    infer_instance

end HodgeAtoms.Stack
