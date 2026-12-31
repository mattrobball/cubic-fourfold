module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_translator
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic

public section

open CategoryTheory AlgebraicGeometry Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- The trivialization `G ⊗ T ≅ E` of an fppf `G`-torsor `π : E ⟶ T` with a section
`s : T ⟶ E`: the forward map sends `(g, t)` to `g` acting on `s(t)`. -/
@[blueprint "fppf_torsor_section_trivialization"]
noncomputable def fppfTorsorSectionTrivializationIso {S : Scheme.{u}} {G E T : Over S}
    [GrpObj G] [ModObj G E] (π : E ⟶ T) [t : IsFppfGTorsor (G := G) π]
    (s : T ⟶ E) (hs : s ≫ π = 𝟙 T) :
    G ⊗ T ≅ E := by
  -- The translator on `E` itself, from the base point `s(π(e))` to `e`.
  have hπsπ : (π ≫ s) ≫ π = π := by
    rw [Category.assoc, hs, Category.comp_id]
  have hsame : (π ≫ s) ≫ π = (𝟙 E) ≫ π := by
    rw [hπsπ, Category.id_comp]
  let τ := fppfTorsorSectionTranslator (G := G) (E := E) (B := T) (V := E) π (π ≫ s) (𝟙 E) hsame
  let gE : E ⟶ G := τ.1
  have hgE : gE • (π ≫ s) = 𝟙 E := τ.2.1
  have hgE' : lift gE (π ≫ s) ≫ γ[G, E] = 𝟙 E := hgE
  -- The forward map is over `T`.
  have hΦπ : (MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ π = snd G T := by
    rw [Category.assoc, t.actOver, ← Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, hs, Category.comp_id]
  -- The composite `Ψ ≫ Φ` is the translating property of `gE`.
  have hΨΦ : lift gE π ≫ (MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) = 𝟙 E := by
    have hpair : lift gE π ≫ MonoidalCategory.whiskerLeft G s = lift gE (π ≫ s) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hpair]
    exact hgE'
  -- The other composite, by uniqueness of the translator pulled back along `Φ`.
  have hΦΨ : (MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ lift gE π = 𝟙 (G ⊗ T) := by
    have hsameA : ((MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ (π ≫ s)) ≫ π =
        (MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ π := by
      rw [Category.assoc, hπsπ]
    let τA := fppfTorsorSectionTranslator (G := G) (E := E) (B := T) (V := G ⊗ T) π
      ((MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ (π ≫ s))
      (MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) hsameA
    have huniqA := τA.2.2
    have hc1 : ((MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ gE) •
        ((MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ (π ≫ s)) =
        MonoidalCategory.whiskerLeft G s ≫ γ[G, E] := by
      have h1 : lift ((MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ gE)
            ((MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ (π ≫ s)) =
          (MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ lift gE (π ≫ s) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
      have h2 : lift ((MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ gE)
            ((MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ (π ≫ s)) ≫ γ[G, E] =
          MonoidalCategory.whiskerLeft G s ≫ γ[G, E] := by
        rw [h1, Category.assoc, hgE', Category.comp_id]
      exact h2
    have hc2 : (fst G T) •
        ((MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ (π ≫ s)) =
        MonoidalCategory.whiskerLeft G s ≫ γ[G, E] := by
      have ha0 : (MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ (π ≫ s) = snd G T ≫ s := by
        rw [← Category.assoc, hΦπ]
      have hpair2 : lift (fst G T) (snd G T ≫ s) = MonoidalCategory.whiskerLeft G s := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      have h2 : lift (fst G T)
            ((MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ (π ≫ s)) ≫ γ[G, E] =
          MonoidalCategory.whiskerLeft G s ≫ γ[G, E] := by
        rw [ha0, hpair2]
      exact h2
    have hfsteq : (MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ gE = fst G T :=
      (huniqA _ hc1).trans (huniqA _ hc2).symm
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, hfsteq, Category.id_comp]
    · rw [Category.assoc, lift_snd, hΦπ, Category.id_comp]
  exact ⟨MonoidalCategory.whiskerLeft G s ≫ γ[G, E], lift gE π, hΦΨ, hΨΦ⟩

/-- The forward map of `fppfTorsorSectionTrivializationIso` is `(g, t) ↦ g • s(t)`. -/
theorem fppfTorsorSectionTrivializationIso_hom {S : Scheme.{u}} {G E T : Over S}
    [GrpObj G] [ModObj G E] (π : E ⟶ T) [IsFppfGTorsor (G := G) π]
    (s : T ⟶ E) (hs : s ≫ π = 𝟙 T) :
    (fppfTorsorSectionTrivializationIso π s hs).hom =
      MonoidalCategory.whiskerLeft G s ≫ γ[G, E] := by
  rfl

/-- The trivialization isomorphism is over `T`: its forward map followed by `π` is the
second projection `G ⊗ T → T`. -/
theorem fppfTorsorSectionTrivializationIso_hom_over {S : Scheme.{u}} {G E T : Over S}
    [GrpObj G] [ModObj G E] (π : E ⟶ T) [t : IsFppfGTorsor (G := G) π]
    (s : T ⟶ E) (hs : s ≫ π = 𝟙 T) :
    (fppfTorsorSectionTrivializationIso π s hs).hom ≫ π = snd G T := by
  have ht : IsFppfGTorsor (G := G) π := t
  rw [fppfTorsorSectionTrivializationIso_hom, Category.assoc, ht.actOver, ← Category.assoc,
    CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, hs, Category.comp_id]

/-- The trivialization map is `G`-equivariant for the free action on the first factor
of `G ⊗ T`. -/
theorem fppfTorsorSectionTrivializationIso_isModHom {S : Scheme.{u}} {G E T : Over S}
    [GrpObj G] [ModObj G E] (π : E ⟶ T) [IsFppfGTorsor (G := G) π]
    (s : T ⟶ E) (hs : s ≫ π = 𝟙 T) :
    @IsModHom _ _ _ _ _ _ G _ (G ⊗ T) E (TauCeti.freeModObj G T) _
      (fppfTorsorSectionTrivializationIso π s hs).hom := by
  letI : ModObj G (G ⊗ T) := TauCeti.freeModObj G T
  have heq : MonoidalCategory.whiskerLeft G
        (MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ γ[G, E] =
      (MonoidalCategory.associator G G T).inv ≫
        MonoidalCategory.whiskerRight μ[G] T ≫
          (MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hA : MonoidalCategory.whiskerLeft G γ[G, E] ≫ γ[G, E] =
        (MonoidalCategory.associator G G E).inv ≫
          MonoidalCategory.whiskerRight μ[G] E ≫ γ[G, E] :=
      ModObj.assoc_flip E
    rw [hA, MonoidalCategory.associator_inv_naturality_right_assoc,
      ← MonoidalCategory.whisker_exchange_assoc]
  refine ⟨?_⟩
  rw [fppfTorsorSectionTrivializationIso_hom]
  have hγE : γ[G, G ⊗ T] = (α_ G G T).inv ≫ (μ[G] ▷ T) := TauCeti.freeMod_smul G T
  rw [hγE]
  show (α_ G G T).inv ≫ MonoidalCategory.whiskerRight μ[G] T ≫
      (MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) =
    MonoidalCategory.whiskerLeft G (MonoidalCategory.whiskerLeft G s ≫ γ[G, E]) ≫ γ[G, E]
  exact heq.symm

end HodgeAtoms.Stack
