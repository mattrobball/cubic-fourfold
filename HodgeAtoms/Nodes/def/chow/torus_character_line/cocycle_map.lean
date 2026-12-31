module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_line
import HodgeAtoms.Nodes.«def».chow.torus_character_line.unique
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.SectionsComplete
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism out of an iterated pullback is determined by its values on iterated pullbacks of
sections. -/
private theorem pullback_pullback_hom_ext {X P Y : Scheme.{u}} (g : P ⟶ X) (f : Y ⟶ P)
    {M : X.Modules} {N : Y.Modules}
    {a b : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ⟶ N}
    (h : ∀ (U : X.Opens) (s : Γ(M, U)),
      a.app (f ⁻¹ᵁ (g ⁻¹ᵁ U)) (f.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M)
          (g ⁻¹ᵁ U) (f ⁻¹ᵁ (g ⁻¹ᵁ U)) le_rfl
          (g.pullbackSectionsLE M U (g ⁻¹ᵁ U) le_rfl s)) =
        b.app (f ⁻¹ᵁ (g ⁻¹ᵁ U)) (f.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M)
          (g ⁻¹ᵁ U) (f ⁻¹ᵁ (g ⁻¹ᵁ U)) le_rfl
          (g.pullbackSectionsLE M U (g ⁻¹ᵁ U) le_rfl s))) :
    a = b := by
  rw [← cancel_epi ((Scheme.Modules.pullbackComp f g).inv.app M)]
  refine Scheme.Modules.pullback_hom_ext (fun U s => ?_)
  have hs := Scheme.Hom.pullbackSectionsLE_comp g M U f (g ⁻¹ᵁ U) le_rfl
    (W := f ⁻¹ᵁ (g ⁻¹ᵁ U)) le_rfl s
  have e : (f ≫ g).pullbackSections M U s =
      (f ≫ g).pullbackSectionsLE M U (f ⁻¹ᵁ (g ⁻¹ᵁ U)) le_rfl s :=
    ((f ≫ g).pullbackSectionsLE_self M U s).symm
  change a.app (f ⁻¹ᵁ (g ⁻¹ᵁ U)) (((Scheme.Modules.pullbackComp f g).inv.app M).app
      (f ⁻¹ᵁ (g ⁻¹ᵁ U)) ((f ≫ g).pullbackSections M U s)) =
    b.app (f ⁻¹ᵁ (g ⁻¹ᵁ U)) (((Scheme.Modules.pullbackComp f g).inv.app M).app
      (f ⁻¹ᵁ (g ⁻¹ᵁ U)) ((f ≫ g).pullbackSections M U s))
  rw [e, hs]
  exact h U s

/-- Pulling back a morphism of modules along two composable maps is pulling it back along the
composite. -/
private theorem pullbackComp_conj {X P Y : Scheme.{u}} (g : P ⟶ X) (f : Y ⟶ P)
    {q : Y ⟶ X} (hf : f ≫ g = q) {M N : X.Modules} (a : M ⟶ N) :
    (Scheme.Modules.pullbackCongr hf).inv.app M ≫
        (Scheme.Modules.pullbackComp f g).inv.app M ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map a) ≫
        (Scheme.Modules.pullbackComp f g).hom.app N ≫
        (Scheme.Modules.pullbackCongr hf).hom.app N =
      (Scheme.Modules.pullback q).map a := by
  subst hf
  have h1 : (Scheme.Modules.pullbackComp f g).inv.app M ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map a) ≫
      (Scheme.Modules.pullbackComp f g).hom.app N =
      (Scheme.Modules.pullback (f ≫ g)).map a := by
    have h := (Scheme.Modules.pullbackComp f g).hom.naturality a
    change (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map a) ≫
      (Scheme.Modules.pullbackComp f g).hom.app N =
      (Scheme.Modules.pullbackComp f g).hom.app M ≫ (Scheme.Modules.pullback (f ≫ g)).map a at h
    rw [h, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  have h0 : Scheme.Modules.pullbackCongr (rfl : f ≫ g = f ≫ g) = Iso.refl _ := by
    apply Iso.ext
    simp [Scheme.Modules.pullbackCongr]
  rw [h0]
  simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id]
  exact h1

/-- Pullback along a flat surjective affine morphism is faithful on finite locally free
modules. -/
private theorem flfPullback_map_injective {X P : Scheme.{u}} (π : P ⟶ X)
    [IsAffineHom π] [Flat π] [Surjective π] {M N : X.Modules}
    (hM : Scheme.Modules.isFiniteLocallyFree X M)
    (hN : Scheme.Modules.isFiniteLocallyFree X N) {a b : M ⟶ N}
    (h : (Scheme.Modules.pullback π).map a = (Scheme.Modules.pullback π).map b) : a = b := by
  have hcompat : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P) (h : f₁ ≫ π = f₂ ≫ π),
      ((Scheme.Modules.pullbackComp f₁ π).inv.app M ≫
          (Scheme.Modules.pullback f₁).map ((Scheme.Modules.pullback π).map a) ≫
          (Scheme.Modules.pullbackComp f₁ π).hom.app N) =
        (Scheme.Modules.pullbackCongr h).hom.app M ≫
          (Scheme.Modules.pullbackComp f₂ π).inv.app M ≫
          (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullback π).map a) ≫
          (Scheme.Modules.pullbackComp f₂ π).hom.app N ≫
          (Scheme.Modules.pullbackCongr h).inv.app N := by
    intro Y f₁ f₂ hf
    have h1 := pullbackComp_conj π f₁ (q := f₁ ≫ π) rfl a
    have h2 := pullbackComp_conj π f₂ (q := f₁ ≫ π) hf.symm a
    have h0 : Scheme.Modules.pullbackCongr (rfl : f₁ ≫ π = f₁ ≫ π) = Iso.refl _ := by
      apply Iso.ext
      simp [Scheme.Modules.pullbackCongr]
    have hc : ∀ (K : X.Modules),
        (Scheme.Modules.pullbackCongr hf).hom.app K =
          (Scheme.Modules.pullbackCongr hf.symm).inv.app K ∧
        (Scheme.Modules.pullbackCongr hf).inv.app K =
          (Scheme.Modules.pullbackCongr hf.symm).hom.app K := by
      intro K
      have : ∀ {a b : Y ⟶ X} (e : a = b),
          (Scheme.Modules.pullbackCongr e).hom.app K =
            (Scheme.Modules.pullbackCongr e.symm).inv.app K ∧
          (Scheme.Modules.pullbackCongr e).inv.app K =
            (Scheme.Modules.pullbackCongr e.symm).hom.app K := by
        intro a b e
        subst e
        exact ⟨by simp [Scheme.Modules.pullbackCongr], by simp [Scheme.Modules.pullbackCongr]⟩
      exact this hf
    rw [h0] at h1
    simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp,
      Category.comp_id] at h1
    rw [h1, (hc M).1, (hc N).2, h2]
  obtain ⟨y, hy, hu⟩ := flfHom_descent_existsUnique π hM hN ((Scheme.Modules.pullback π).map a)
    hcompat
  exact (hu a rfl).trans (hu b h.symm).symm

/-- A morphism from a pulled-back bundle to a cocycle line bundle is determined by the functions
it attaches to pulled-back sections. -/
theorem cocycleLine_hom_ext {X X' P' : Scheme.{u}} {π' : P' ⟶ X'}
    {c' : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P'), f₁ ≫ π' = f₂ ≫ π' → Γ(Y, ⊤)ˣ}
    [IsAffineHom π'] [Flat π'] [Surjective π'] (D' : CocycleLine π' c') (g : X' ⟶ X)
    {M : X.Modules} (hM : Scheme.Modules.isFiniteLocallyFree X' ((Scheme.Modules.pullback g).obj M))
    {a b : (Scheme.Modules.pullback g).obj M ⟶ D'.line.obj}
    (h : ∀ (U : X.Opens) (s : Γ(M, U)),
      lineCoord D'.triv (g ⁻¹ᵁ U) (π' ⁻¹ᵁ (g ⁻¹ᵁ U)) le_rfl
          (a.app (g ⁻¹ᵁ U) (g.pullbackSectionsLE M U (g ⁻¹ᵁ U) le_rfl s)) =
        lineCoord D'.triv (g ⁻¹ᵁ U) (π' ⁻¹ᵁ (g ⁻¹ᵁ U)) le_rfl
          (b.app (g ⁻¹ᵁ U) (g.pullbackSectionsLE M U (g ⁻¹ᵁ U) le_rfl s))) :
    a = b := by
  refine flfPullback_map_injective π' hM D'.line.property ?_
  rw [← cancel_mono D'.triv.hom]
  refine pullback_pullback_hom_ext g π' (fun U s => ?_)
  have key : ∀ (e : (Scheme.Modules.pullback g).obj M ⟶ D'.line.obj),
      ((Scheme.Modules.pullback π').map e ≫ D'.triv.hom).app (π' ⁻¹ᵁ (g ⁻¹ᵁ U))
          (π'.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U)
            (π' ⁻¹ᵁ (g ⁻¹ᵁ U)) le_rfl (g.pullbackSectionsLE M U (g ⁻¹ᵁ U) le_rfl s)) =
        lineCoord D'.triv (g ⁻¹ᵁ U) (π' ⁻¹ᵁ (g ⁻¹ᵁ U)) le_rfl
          (e.app (g ⁻¹ᵁ U) (g.pullbackSectionsLE M U (g ⁻¹ᵁ U) le_rfl s)) := by
    intro e
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, lineCoord_def]
    exact congrArg (D'.triv.hom.app (π' ⁻¹ᵁ (g ⁻¹ᵁ U)))
      (Scheme.Hom.pullbackSectionsLE_naturality π' _ (g ⁻¹ᵁ U) (π' ⁻¹ᵁ (g ⁻¹ᵁ U)) le_rfl e _)
  exact (key a).trans ((h U s).trans (key b).symm)

variable {X P X' P' : Scheme.{u}} {π : P ⟶ X} {π' : P' ⟶ X'}
  {c : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P), f₁ ≫ π = f₂ ≫ π → Γ(Y, ⊤)ˣ}
  {c' : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P'), f₁ ≫ π' = f₂ ≫ π' → Γ(Y, ⊤)ˣ}

/-- Line bundles attached to compatible cocycles are identified along a morphism of covers, by
an isomorphism respecting the trivialisations. -/
theorem exists_cocycleLine_iso [IsAffineHom π'] [Flat π'] [Surjective π']
    (D : CocycleLine π c) (D' : CocycleLine π' c') (g : X' ⟶ X) (u : P' ⟶ P)
    (w : u ≫ π = π' ≫ g)
    (hc : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P') (h : f₁ ≫ π' = f₂ ≫ π'),
      (c' f₁ f₂ h).val = (c (f₁ ≫ u) (f₂ ≫ u)
        (by rw [Category.assoc, Category.assoc, w, reassoc_of% h])).val) :
    ∃ e : (Scheme.Modules.pullback g).obj D.line.obj ≅ D'.line.obj,
      ∀ (U : X.Opens) (s : Γ(D.line.obj, U)) (W : P'.Opens)
        (hW : W ≤ π' ⁻¹ᵁ (g ⁻¹ᵁ U)) (hW' : W ≤ u ⁻¹ᵁ (π ⁻¹ᵁ U)),
        lineCoord D'.triv (g ⁻¹ᵁ U) W hW
          (e.hom.app (g ⁻¹ᵁ U) (g.pullbackSectionsLE D.line.obj U (g ⁻¹ᵁ U) le_rfl s)) =
        u.appLE (π ⁻¹ᵁ U) W hW' (lineCoord D.triv U (π ⁻¹ᵁ U) le_rfl s) := by
  let M := (Scheme.Modules.pullback g).obj D.line.obj
  let N := D'.line.obj
  have hM : Scheme.Modules.isFiniteLocallyFree X' M := by
    have h := ((FiniteLocallyFreeSheaf.pullback g).obj D.line).property
    rwa [FiniteLocallyFreeSheaf.pullback_obj_obj] at h
  have hN : Scheme.Modules.isFiniteLocallyFree X' N := D'.line.property
  -- the transport of the trivialisation of the first line to the second cover
  let Θ : (Scheme.Modules.pullback π').obj M ≅ 𝟙_ P'.Modules :=
    (Scheme.Modules.pullbackComp π' g).app D.line.obj ≪≫
      (Scheme.Modules.pullbackCongr w).symm.app D.line.obj ≪≫
      (Scheme.Modules.pullbackComp u π).symm.app D.line.obj ≪≫
      (Scheme.Modules.pullback u).mapIso D.triv ≪≫ Scheme.Modules.pullbackObjUnitIso u
  have hΘ : Θ.hom = (Scheme.Modules.pullbackComp π' g).hom.app D.line.obj ≫
      (lineTrivAt D.triv u w).hom := by
    rw [lineTrivAt_hom]
    rfl
  let Φ : (Scheme.Modules.pullback π').obj M ≅ (Scheme.Modules.pullback π').obj N :=
    Θ ≪≫ D'.triv.symm
  -- values of the transported trivialisation on pulled-back sections
  have hΘs : ∀ {Y : Scheme.{u}} (f : Y ⟶ P') {q : Y ⟶ X'} (hf : f ≫ π' = q)
      (U : X.Opens) (s : Γ(D.line.obj, U)) (W : Y.Opens) (hW : W ≤ q ⁻¹ᵁ (g ⁻¹ᵁ U)),
      (lineTrivAt Θ f hf).hom.app W (q.pullbackSectionsLE M (g ⁻¹ᵁ U) W hW
          (g.pullbackSectionsLE D.line.obj U (g ⁻¹ᵁ U) le_rfl s)) =
        (f ≫ u).appLE (π ⁻¹ᵁ U) W (by
          have e : (f ≫ u) ≫ π = q ≫ g := by rw [Category.assoc, w, reassoc_of% hf]
          change W ≤ ((f ≫ u) ≫ π) ⁻¹ᵁ U
          rw [e]; exact hW) (lineCoord D.triv U (π ⁻¹ᵁ U) le_rfl s) := by
    intro Y f q hf U s W hW
    rw [lineTrivAt_apply]
    have h1 : lineCoord Θ (g ⁻¹ᵁ U) (π' ⁻¹ᵁ (g ⁻¹ᵁ U)) le_rfl
        (g.pullbackSectionsLE D.line.obj U (g ⁻¹ᵁ U) le_rfl s) =
        u.appLE (π ⁻¹ᵁ U) (π' ⁻¹ᵁ (g ⁻¹ᵁ U)) (by
          change π' ⁻¹ᵁ (g ⁻¹ᵁ U) ≤ (u ≫ π) ⁻¹ᵁ U
          rw [w]; exact le_rfl) (lineCoord D.triv U (π ⁻¹ᵁ U) le_rfl s) := by
      have h2 := Scheme.Hom.pullbackSectionsLE_comp_hom g D.line.obj U π' (g ⁻¹ᵁ U) le_rfl
        (W := π' ⁻¹ᵁ (g ⁻¹ᵁ U)) le_rfl s
      rw [lineCoord_def, hΘ]
      refine (congrArg ((lineTrivAt D.triv u w).hom.app (π' ⁻¹ᵁ (g ⁻¹ᵁ U))) h2).trans ?_
      exact lineTrivAt_apply D.triv u w U _ le_rfl s
    rw [h1, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  have hcompat : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P') (h : f₁ ≫ π' = f₂ ≫ π'),
      ((Scheme.Modules.pullbackComp f₁ π').inv.app M ≫
          (Scheme.Modules.pullback f₁).map Φ.hom ≫
          (Scheme.Modules.pullbackComp f₁ π').hom.app N) =
        (Scheme.Modules.pullbackCongr h).hom.app M ≫
          (Scheme.Modules.pullbackComp f₂ π').inv.app M ≫
          (Scheme.Modules.pullback f₂).map Φ.hom ≫
          (Scheme.Modules.pullbackComp f₂ π').hom.app N ≫
          (Scheme.Modules.pullbackCongr h).inv.app N := by
    intro Y f₁ f₂ h
    have h0 : Scheme.Modules.pullbackCongr (rfl : f₁ ≫ π' = f₁ ≫ π') = Iso.refl _ := by
      apply Iso.ext
      simp [Scheme.Modules.pullbackCongr]
    have hc12 : ∀ {a b : Y ⟶ X'} (e : a = b) (K : X'.Modules),
        (Scheme.Modules.pullbackCongr e).hom.app K =
          (Scheme.Modules.pullbackCongr e.symm).inv.app K ∧
        (Scheme.Modules.pullbackCongr e).inv.app K =
          (Scheme.Modules.pullbackCongr e.symm).hom.app K := by
      intro a b e K
      subst e
      exact ⟨by simp [Scheme.Modules.pullbackCongr], by simp [Scheme.Modules.pullbackCongr]⟩
    have hf₁ : f₁ ≫ π' = f₁ ≫ π' := rfl
    have hf₂ : f₂ ≫ π' = f₁ ≫ π' := h.symm
    -- conjugating the pullback of `Φ` gives the transported trivialisation followed by the
    -- inverse of the second one
    have key : ∀ (f : Y ⟶ P') (hf : f ≫ π' = f₁ ≫ π'),
        (Scheme.Modules.pullbackCongr hf).inv.app M ≫
          (Scheme.Modules.pullbackComp f π').inv.app M ≫
          (Scheme.Modules.pullback f).map Φ.hom ≫
          (Scheme.Modules.pullbackComp f π').hom.app N ≫
          (Scheme.Modules.pullbackCongr hf).hom.app N =
        (lineTrivAt Θ f hf).hom ≫ (lineTrivAt D'.triv f hf).inv := by
      intro f hf
      rw [Iso.eq_comp_inv, lineTrivAt_hom, lineTrivAt_hom]
      change ((Scheme.Modules.pullbackCongr hf).inv.app M ≫
          (Scheme.Modules.pullbackComp f π').inv.app M ≫
          (Scheme.Modules.pullback f).map (Θ.hom ≫ D'.triv.inv) ≫
          (Scheme.Modules.pullbackComp f π').hom.app N ≫
          (Scheme.Modules.pullbackCongr hf).hom.app N) ≫
          ((Scheme.Modules.pullbackCongr hf).inv.app N ≫
          (Scheme.Modules.pullbackComp f π').inv.app N ≫
          (Scheme.Modules.pullback f).map D'.triv.hom ≫
          (Scheme.Modules.pullbackObjUnitIso f).hom) =
        (Scheme.Modules.pullbackCongr hf).inv.app M ≫
          (Scheme.Modules.pullbackComp f π').inv.app M ≫
          (Scheme.Modules.pullback f).map Θ.hom ≫
          (Scheme.Modules.pullbackObjUnitIso f).hom
      simp only [Category.assoc, Functor.map_comp, Iso.hom_inv_id_app_assoc]
      rw [← (Scheme.Modules.pullback f).map_comp_assoc D'.triv.inv D'.triv.hom,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have e1 := key f₁ rfl
    rw [h0] at e1
    simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp,
      Category.comp_id] at e1
    have e2 := key f₂ hf₂
    rw [e1, (hc12 h M).1, (hc12 h N).2, e2]
    have hD := D'.compat (q := f₁ ≫ π') f₁ f₂ rfl hf₂
    have hΘ12 : (lineTrivAt Θ f₂ hf₂).hom = (lineTrivAt Θ f₁ rfl).hom ≫
        Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules) (c' f₁ f₂ (hf₁.trans hf₂.symm)).val := by
      refine pullback_pullback_hom_ext g (f₁ ≫ π') (fun U s => ?_)
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        hΘs f₂ hf₂ U s _ le_rfl, hΘs f₁ rfl U s _ le_rfl]
      have q₁ : (f₁ ≫ u) ≫ π = (f₁ ≫ π') ≫ g := by rw [Category.assoc, w, Category.assoc]
      have q₂ : (f₂ ≫ u) ≫ π = (f₁ ≫ π') ≫ g := by
        rw [Category.assoc, w, reassoc_of% hf₂, Category.assoc]
      have hDc := D.compat (q := (f₁ ≫ π') ≫ g) (f₁ ≫ u) (f₂ ≫ u) q₁ q₂
      have a₁ := lineTrivAt_apply D.triv (f₁ ≫ u) q₁ U (((f₁ ≫ π') ≫ g) ⁻¹ᵁ U) le_rfl s
      have a₂ := lineTrivAt_apply D.triv (f₂ ≫ u) q₂ U (((f₁ ≫ π') ≫ g) ⁻¹ᵁ U) le_rfl s
      have hDs : (lineTrivAt D.triv (f₂ ≫ u) q₂).hom.app (((f₁ ≫ π') ≫ g) ⁻¹ᵁ U)
            ((((f₁ ≫ π') ≫ g)).pullbackSectionsLE D.line.obj U (((f₁ ≫ π') ≫ g) ⁻¹ᵁ U)
              le_rfl s) =
          (Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules)
              (c (f₁ ≫ u) (f₂ ≫ u) (q₁.trans q₂.symm)).val).app (((f₁ ≫ π') ≫ g) ⁻¹ᵁ U)
            ((lineTrivAt D.triv (f₁ ≫ u) q₁).hom.app (((f₁ ≫ π') ≫ g) ⁻¹ᵁ U)
              ((((f₁ ≫ π') ≫ g)).pullbackSectionsLE D.line.obj U (((f₁ ≫ π') ≫ g) ⁻¹ᵁ U)
                le_rfl s)) := by
        rw [hDc]
        rfl
      rw [hc f₁ f₂ (hf₁.trans hf₂.symm)]
      exact a₂.symm.trans (hDs.trans (congrArg _ a₁))
    have hinv : (lineTrivAt D'.triv f₁ hf₁).inv =
        Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules) (c' f₁ f₂ (hf₁.trans hf₂.symm)).val ≫
          (lineTrivAt D'.triv f₂ hf₂).inv := by
      rw [← cancel_mono (lineTrivAt D'.triv f₂ hf₂).hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, hD, Iso.inv_hom_id_assoc]
    rw [hinv, hΘ12, Category.assoc]
  obtain ⟨y, hy, -⟩ := flfHom_descent_existsUnique π' hM hN Φ.hom hcompat
  have hcompat' : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P') (h : f₁ ≫ π' = f₂ ≫ π'),
      ((Scheme.Modules.pullbackComp f₁ π').inv.app N ≫
          (Scheme.Modules.pullback f₁).map Φ.inv ≫
          (Scheme.Modules.pullbackComp f₁ π').hom.app M) =
        (Scheme.Modules.pullbackCongr h).hom.app N ≫
          (Scheme.Modules.pullbackComp f₂ π').inv.app N ≫
          (Scheme.Modules.pullback f₂).map Φ.inv ≫
          (Scheme.Modules.pullbackComp f₂ π').hom.app M ≫
          (Scheme.Modules.pullbackCongr h).inv.app M := by
    intro Y f₁ f₂ h
    let A : ∀ (f : Y ⟶ P'), (Scheme.Modules.pullback (f ≫ π')).obj M ≅
        (Scheme.Modules.pullback (f ≫ π')).obj N := fun f =>
      (Scheme.Modules.pullbackComp f π').symm.app M ≪≫
        (Scheme.Modules.pullback f).mapIso Φ ≪≫ (Scheme.Modules.pullbackComp f π').app N
    have h' : A f₁ = (Scheme.Modules.pullbackCongr h).app M ≪≫ A f₂ ≪≫
        (Scheme.Modules.pullbackCongr h).symm.app N := by
      apply Iso.ext
      change ((Scheme.Modules.pullbackComp f₁ π').inv.app M ≫
          (Scheme.Modules.pullback f₁).map Φ.hom ≫
          (Scheme.Modules.pullbackComp f₁ π').hom.app N) =
        (Scheme.Modules.pullbackCongr h).hom.app M ≫
          ((Scheme.Modules.pullbackComp f₂ π').inv.app M ≫
          (Scheme.Modules.pullback f₂).map Φ.hom ≫
          (Scheme.Modules.pullbackComp f₂ π').hom.app N) ≫
          (Scheme.Modules.pullbackCongr h).inv.app N
      simp only [Category.assoc]
      exact hcompat f₁ f₂ h
    have h'' := congrArg Iso.inv h'
    change ((Scheme.Modules.pullbackComp f₁ π').inv.app N ≫
        (Scheme.Modules.pullback f₁).map Φ.inv) ≫
        (Scheme.Modules.pullbackComp f₁ π').hom.app M =
      ((Scheme.Modules.pullbackCongr h).hom.app N ≫
        ((Scheme.Modules.pullbackComp f₂ π').inv.app N ≫
          (Scheme.Modules.pullback f₂).map Φ.inv) ≫
          (Scheme.Modules.pullbackComp f₂ π').hom.app M) ≫
        (Scheme.Modules.pullbackCongr h).inv.app M at h''
    simpa only [Category.assoc] using h''
  obtain ⟨z, hz, -⟩ := flfHom_descent_existsUnique π' hN hM Φ.inv hcompat'
  have hyz : y ≫ z = 𝟙 M := by
    refine flfPullback_map_injective π' hM hM ?_
    rw [Functor.map_comp, hy, hz, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have hzy : z ≫ y = 𝟙 N := by
    refine flfPullback_map_injective π' hN hN ?_
    rw [Functor.map_comp, hy, hz, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  refine ⟨⟨y, z, hyz, hzy⟩, fun U s W hW hW' => ?_⟩
  rw [lineCoord_def D'.triv]
  rw [← Scheme.Hom.pullbackSectionsLE_naturality π' M (g ⁻¹ᵁ U) W hW y, hy]
  change (D'.triv.inv ≫ D'.triv.hom).app W
    (Θ.hom.app W (π'.pullbackSectionsLE M (g ⁻¹ᵁ U) W hW
      (g.pullbackSectionsLE D.line.obj U (g ⁻¹ᵁ U) le_rfl s))) = _
  rw [Iso.inv_hom_id]
  change Θ.hom.app W (π'.pullbackSectionsLE M (g ⁻¹ᵁ U) W hW
    (g.pullbackSectionsLE D.line.obj U (g ⁻¹ᵁ U) le_rfl s)) = _
  have h2 := Scheme.Hom.pullbackSectionsLE_comp_hom g D.line.obj U π' (g ⁻¹ᵁ U) le_rfl
    (W := W) hW s
  rw [hΘ]
  refine (congrArg ((lineTrivAt D.triv u w).hom.app W) h2).trans ?_
  exact lineTrivAt_apply D.triv u w U W _ s

end HodgeAtoms.Stack
