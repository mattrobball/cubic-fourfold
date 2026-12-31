module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms.HilbertGraph

universe u v

/-- The mate of a monoidal natural transformation along monoidal adjunctions is monoidal. -/
theorem mate_isMonoidal {C D E F : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} E] [Category.{v} F] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalCategory E] [MonoidalCategory F] {L₁ : C ⥤ D} {R₁ : D ⥤ C}
    {L₂ : E ⥤ F} {R₂ : F ⥤ E} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) [L₁.Monoidal]
    [R₁.LaxMonoidal] [adj₁.IsMonoidal] [L₂.Monoidal] [R₂.LaxMonoidal]
    [adj₂.IsMonoidal] {G : C ⥤ E} {H : D ⥤ F} [G.LaxMonoidal] [H.LaxMonoidal]
    (τ : R₁ ⋙ G ⟶ H ⋙ R₂) [NatTrans.IsMonoidal τ] :
    NatTrans.IsMonoidal ((mateEquiv adj₁ adj₂).symm τ) := by
  change NatTrans.IsMonoidal ((mateEquiv adj₁ adj₂).invFun τ)
  dsimp only [mateEquiv]
  infer_instance

/-- Transport of a binary multiplication compatibility across a monoidal natural
transformation between composites of lax monoidal and strong monoidal functors. -/
theorem monoidalNatTransTensorTransport {M₁ N₁ M₂ N₂ : Type u} [Category.{v} M₁]
    [Category.{v} N₁] [Category.{v} M₂] [Category.{v} N₂] [MonoidalCategory M₁]
    [MonoidalCategory N₁] [MonoidalCategory M₂] [MonoidalCategory N₂]
    {p : M₁ ⥤ N₁} {p' : M₂ ⥤ N₂} [p.LaxMonoidal] [p'.LaxMonoidal]
    {gs : N₁ ⥤ N₂} {ks : M₁ ⥤ M₂} [gs.Monoidal] [ks.Monoidal]
    {b : p ⋙ gs ⟶ ks ⋙ p'} [NatTrans.IsMonoidal b]
    {Ai Aj Ak : N₁} {Ti Tj Tk : M₁} {Ti' Tj' Tk' : M₂}
    {mA : Ai ⊗ Aj ⟶ Ak} {t : Ti ⊗ Tj ⟶ Tk} {t' : Ti' ⊗ Tj' ⟶ Tk'}
    {ei : Ai ⟶ p.obj Ti} {ej : Aj ⟶ p.obj Tj} {ek : Ak ⟶ p.obj Tk}
    {ci : ks.obj Ti ⟶ Ti'} {cj : ks.obj Tj ⟶ Tj'} {ck : ks.obj Tk ⟶ Tk'}
    (hA : mA ≫ ek = (ei ⊗ₘ ej) ≫ Functor.LaxMonoidal.μ p Ti Tj ≫ p.map t)
    (hc : Functor.LaxMonoidal.μ ks Ti Tj ≫ ks.map t ≫ ck = (ci ⊗ₘ cj) ≫ t') :
    Functor.LaxMonoidal.μ gs Ai Aj ≫ gs.map mA ≫
        (gs.map ek ≫ b.app Tk ≫ p'.map ck) =
      ((gs.map ei ≫ b.app Ti ≫ p'.map ci) ⊗ₘ
        (gs.map ej ≫ b.app Tj ≫ p'.map cj)) ≫
        Functor.LaxMonoidal.μ p' Ti' Tj' ≫ p'.map t' := by
  calc Functor.LaxMonoidal.μ gs Ai Aj ≫ gs.map mA ≫
        (gs.map ek ≫ b.app Tk ≫ p'.map ck)
      = Functor.LaxMonoidal.μ gs Ai Aj ≫
          gs.map ((ei ⊗ₘ ej) ≫ Functor.LaxMonoidal.μ p Ti Tj ≫ p.map t) ≫
            b.app Tk ≫ p'.map ck := by
        simp only [Category.assoc, ← Functor.map_comp_assoc, hA]
    _ = (gs.map ei ⊗ₘ gs.map ej) ≫
          Functor.LaxMonoidal.μ gs (p.obj Ti) (p.obj Tj) ≫
            gs.map (Functor.LaxMonoidal.μ p Ti Tj) ≫ gs.map (p.map t) ≫
              b.app Tk ≫ p'.map ck := by
        simp only [Category.assoc, Functor.map_comp,
          ← Functor.LaxMonoidal.μ_natural_assoc]
    _ = (gs.map ei ⊗ₘ gs.map ej) ≫
          Functor.LaxMonoidal.μ gs (p.obj Ti) (p.obj Tj) ≫
            gs.map (Functor.LaxMonoidal.μ p Ti Tj) ≫ b.app (Ti ⊗ Tj) ≫
              p'.map (ks.map t) ≫ p'.map ck := by
        have hb := b.naturality t
        simp only [Functor.comp_map] at hb
        simp only [Category.assoc, reassoc_of% hb]
    _ = (gs.map ei ⊗ₘ gs.map ej) ≫ (b.app Ti ⊗ₘ b.app Tj) ≫
          Functor.LaxMonoidal.μ p' (ks.obj Ti) (ks.obj Tj) ≫
            p'.map (Functor.LaxMonoidal.μ ks Ti Tj) ≫ p'.map (ks.map t) ≫
              p'.map ck := by
        have hcompμ : Functor.LaxMonoidal.μ (p ⋙ gs) Ti Tj =
            Functor.LaxMonoidal.μ gs (p.obj Ti) (p.obj Tj) ≫
              gs.map (Functor.LaxMonoidal.μ p Ti Tj) :=
          Functor.LaxMonoidal.comp_μ p gs Ti Tj
        have hbt : Functor.LaxMonoidal.μ (p ⋙ gs) Ti Tj ≫ b.app (Ti ⊗ Tj) =
            (b.app Ti ⊗ₘ b.app Tj) ≫ Functor.LaxMonoidal.μ (ks ⋙ p') Ti Tj :=
          NatTrans.IsMonoidal.tensor Ti Tj
        simp only [Category.assoc, ← reassoc_of% hcompμ]
        simp only [reassoc_of% hbt]
        simp only [Category.assoc, Functor.LaxMonoidal.comp_μ]
    _ = (gs.map ei ⊗ₘ gs.map ej) ≫ (b.app Ti ⊗ₘ b.app Tj) ≫
          Functor.LaxMonoidal.μ p' (ks.obj Ti) (ks.obj Tj) ≫
            p'.map (Functor.LaxMonoidal.μ ks Ti Tj ≫ ks.map t ≫ ck) := by
        simp only [Category.assoc, ← Functor.map_comp]
    _ = (gs.map ei ⊗ₘ gs.map ej) ≫ (b.app Ti ⊗ₘ b.app Tj) ≫
          Functor.LaxMonoidal.μ p' (ks.obj Ti) (ks.obj Tj) ≫
            p'.map ((ci ⊗ₘ cj) ≫ t') := by
        simp only [hc]
    _ = (gs.map ei ⊗ₘ gs.map ej) ≫ (b.app Ti ⊗ₘ b.app Tj) ≫
          Functor.LaxMonoidal.μ p' (ks.obj Ti) (ks.obj Tj) ≫
            p'.map (ci ⊗ₘ cj) ≫ p'.map t' := by
        simp only [Functor.map_comp]
    _ = (gs.map ei ⊗ₘ gs.map ej) ≫ (b.app Ti ⊗ₘ b.app Tj) ≫
          ((p'.map ci ⊗ₘ p'.map cj) ≫ Functor.LaxMonoidal.μ p' Ti' Tj') ≫
            p'.map t' := by
        simp only [Category.assoc, ← Functor.LaxMonoidal.μ_natural_assoc]
    _ = ((gs.map ei ≫ b.app Ti ≫ p'.map ci) ⊗ₘ
          (gs.map ej ≫ b.app Tj ≫ p'.map cj)) ≫
          Functor.LaxMonoidal.μ p' Ti' Tj' ≫ p'.map t' := by
        simp only [Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]

/-- Transport of a unit compatibility across a monoidal natural transformation between
composites of lax monoidal and strong monoidal functors. -/
theorem monoidalNatTransUnitTransport {M₁ N₁ M₂ N₂ : Type u} [Category.{v} M₁]
    [Category.{v} N₁] [Category.{v} M₂] [Category.{v} N₂] [MonoidalCategory M₁]
    [MonoidalCategory N₁] [MonoidalCategory M₂] [MonoidalCategory N₂]
    {p : M₁ ⥤ N₁} {p' : M₂ ⥤ N₂} [p.LaxMonoidal] [p'.LaxMonoidal]
    {gs : N₁ ⥤ N₂} {ks : M₁ ⥤ M₂} [gs.Monoidal] [ks.Monoidal]
    {b : p ⋙ gs ⟶ ks ⋙ p'} [NatTrans.IsMonoidal b]
    {A0 : N₁} {mA : 𝟙_ N₁ ⟶ A0} {e0 : A0 ⟶ p.obj (𝟙_ M₁)}
    {c0 : ks.obj (𝟙_ M₁) ⟶ 𝟙_ M₂}
    (hA : mA ≫ e0 = Functor.LaxMonoidal.ε p)
    (hc : Functor.LaxMonoidal.ε ks ≫ c0 = 𝟙 (𝟙_ M₂)) :
    Functor.LaxMonoidal.ε gs ≫ gs.map mA ≫
        (gs.map e0 ≫ b.app (𝟙_ M₁) ≫ p'.map c0) =
      Functor.LaxMonoidal.ε p' := by
  calc Functor.LaxMonoidal.ε gs ≫ gs.map mA ≫
        (gs.map e0 ≫ b.app (𝟙_ M₁) ≫ p'.map c0)
      = Functor.LaxMonoidal.ε gs ≫ gs.map (Functor.LaxMonoidal.ε p) ≫
          b.app (𝟙_ M₁) ≫ p'.map c0 := by
        simp only [Category.assoc, ← Functor.map_comp_assoc, hA]
    _ = Functor.LaxMonoidal.ε p' ≫ p'.map (Functor.LaxMonoidal.ε ks) ≫
          p'.map c0 := by
        have hcompε : Functor.LaxMonoidal.ε (p ⋙ gs) =
            Functor.LaxMonoidal.ε gs ≫ gs.map (Functor.LaxMonoidal.ε p) :=
          Functor.LaxMonoidal.comp_ε p gs
        have hbu : Functor.LaxMonoidal.ε (p ⋙ gs) ≫ b.app (𝟙_ M₁) =
            Functor.LaxMonoidal.ε (ks ⋙ p') :=
          NatTrans.IsMonoidal.unit
        simp only [Category.assoc, ← reassoc_of% hcompε]
        simp only [reassoc_of% hbu]
        simp only [Category.assoc, Functor.LaxMonoidal.comp_ε]
    _ = Functor.LaxMonoidal.ε p' := by
        simp only [← Functor.map_comp, hc, Functor.map_id, Category.comp_id]

end HodgeAtoms.HilbertGraph
