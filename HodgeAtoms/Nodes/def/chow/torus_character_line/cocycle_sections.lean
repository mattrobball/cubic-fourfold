module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_line
import HodgeAtoms.Nodes.«def».chow.torus_character_line.unique
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.SectionsComplete

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {X P : Scheme.{u}} {π : P ⟶ X}
  {c : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P), f₁ ≫ π = f₂ ≫ π → Γ(Y, ⊤)ˣ}

/-- The function attached to a global section of a line bundle transforms by the cocycle. -/
theorem lineCoord_compat (D : CocycleLine π c) (s : Γ(D.line.obj, ⊤)) {Y : Scheme.{u}}
    (f₁ f₂ : Y ⟶ P) (h : f₁ ≫ π = f₂ ≫ π) :
    f₂.appTop.hom (lineCoord D.triv ⊤ ⊤ π.preimage_top.ge s) =
      (c f₁ f₂ h).val * f₁.appTop.hom (lineCoord D.triv ⊤ ⊤ π.preimage_top.ge s) := by
  have hD := D.compat (q := f₁ ≫ π) f₁ f₂ rfl h.symm
  have hs := congrArg (fun (a : (Scheme.Modules.pullback (f₁ ≫ π)).obj D.line.obj ⟶
      𝟙_ Y.Modules) => a.app ⊤
      ((f₁ ≫ π).pullbackSectionsLE D.line.obj ⊤ ⊤ (f₁ ≫ π).preimage_top.ge s)) hD
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, lineTrivAt_apply] at hs
  have e : ∀ (f : Y ⟶ P) (x : Γ(P, ⊤)),
      (f.appLE (π ⁻¹ᵁ ⊤) ⊤ le_rfl).hom x = f.appTop.hom x := fun f x => by
    change (f.appLE ⊤ (f ⁻¹ᵁ ⊤) le_rfl).hom x = (f.app ⊤).hom x
    rw [Scheme.Hom.appLE_eq_app]
  refine (e f₂ _).symm.trans (hs.trans ?_)
  refine (congrArg ((Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules) (c f₁ f₂ h).val).app ⊤)
    (e f₁ _)).trans ?_
  exact Scheme.Modules.globalSectionsSmul_app_top_apply _ _ _

/-- A morphism out of the structure sheaf is determined by the image of `1`. -/
private theorem unit_hom_ext_one {Y : Scheme.{u}} {N : Y.Modules} (a b : 𝟙_ Y.Modules ⟶ N)
    (h : a.app ⊤ (1 : Γ(Y, ⊤)) = b.app ⊤ (1 : Γ(Y, ⊤))) : a = b := by
  have key : ∀ (e : 𝟙_ Y.Modules ⟶ N), Stacks.Algebraization.globalSectionOfHom N e =
      e.app ⊤ (1 : Γ(Y, ⊤)) := fun e => by rfl
  have h' : Stacks.Algebraization.globalSectionOfHom N a =
      Stacks.Algebraization.globalSectionOfHom N b := by rw [key, key, h]
  exact (Stacks.Algebraization.homOfGlobalSection_globalSectionOfHom N a).symm.trans
    ((congrArg (Stacks.Algebraization.homOfGlobalSection N) h').trans
      (Stacks.Algebraization.homOfGlobalSection_globalSectionOfHom N b))

/-- Compatibility of a morphism over the cover follows when its restrictions along points of the
cover do not depend on the point. -/
private theorem flf_compat_of_conj (π : P ⟶ X) {M N : X.Modules}
    (φ : (Scheme.Modules.pullback π).obj M ⟶ (Scheme.Modules.pullback π).obj N)
    (Ψ : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) (f : Y ⟶ P), f ≫ π = q →
      ((Scheme.Modules.pullback q).obj M ⟶ (Scheme.Modules.pullback q).obj N))
    (key : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) (f : Y ⟶ P) (hf : f ≫ π = q),
      (Scheme.Modules.pullbackCongr hf).inv.app M ≫
        (Scheme.Modules.pullbackComp f π).inv.app M ≫
        (Scheme.Modules.pullback f).map φ ≫
        (Scheme.Modules.pullbackComp f π).hom.app N ≫
        (Scheme.Modules.pullbackCongr hf).hom.app N = Ψ q f hf)
    (hΨ : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) (f₁ f₂ : Y ⟶ P) (hf₁ : f₁ ≫ π = q)
      (hf₂ : f₂ ≫ π = q), Ψ q f₁ hf₁ = Ψ q f₂ hf₂)
    {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P) (h : f₁ ≫ π = f₂ ≫ π) :
    ((Scheme.Modules.pullbackComp f₁ π).inv.app M ≫
        (Scheme.Modules.pullback f₁).map φ ≫
        (Scheme.Modules.pullbackComp f₁ π).hom.app N) =
      (Scheme.Modules.pullbackCongr h).hom.app M ≫
        (Scheme.Modules.pullbackComp f₂ π).inv.app M ≫
        (Scheme.Modules.pullback f₂).map φ ≫
        (Scheme.Modules.pullbackComp f₂ π).hom.app N ≫
        (Scheme.Modules.pullbackCongr h).inv.app N := by
  have h0 : Scheme.Modules.pullbackCongr (rfl : f₁ ≫ π = f₁ ≫ π) = Iso.refl _ := by
    apply Iso.ext
    simp [Scheme.Modules.pullbackCongr]
  have hc12 : ∀ {a b : Y ⟶ X} (e : a = b) (K : X.Modules),
      (Scheme.Modules.pullbackCongr e).hom.app K =
        (Scheme.Modules.pullbackCongr e.symm).inv.app K ∧
      (Scheme.Modules.pullbackCongr e).inv.app K =
        (Scheme.Modules.pullbackCongr e.symm).hom.app K := by
    intro a b e K
    subst e
    exact ⟨by simp [Scheme.Modules.pullbackCongr], by simp [Scheme.Modules.pullbackCongr]⟩
  have e1 := key (f₁ ≫ π) f₁ rfl
  rw [h0] at e1
  simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp,
    Category.comp_id] at e1
  have e2 := key (f₁ ≫ π) f₂ h.symm
  rw [e1, (hc12 h M).1, (hc12 h N).2, e2]
  exact hΨ _ f₁ f₂ rfl h.symm

/-- Restricting along a point of the cover a morphism between trivialised modules that is
multiplication by a function gives multiplication by the restricted function. -/
private theorem conj_triv_smul {Y : Scheme.{u}} {q : Y ⟶ X} (f : Y ⟶ P) (hf : f ≫ π = q)
    {M N : X.Modules} (tM : (Scheme.Modules.pullback π).obj M ≅ 𝟙_ P.Modules)
    (tN : (Scheme.Modules.pullback π).obj N ≅ 𝟙_ P.Modules) (h : Γ(P, ⊤)) :
    (Scheme.Modules.pullbackCongr hf).inv.app M ≫
        (Scheme.Modules.pullbackComp f π).inv.app M ≫
        (Scheme.Modules.pullback f).map
          (tM.hom ≫ Scheme.Modules.globalSectionsSmul (𝟙_ P.Modules) h ≫ tN.inv) ≫
        (Scheme.Modules.pullbackComp f π).hom.app N ≫
        (Scheme.Modules.pullbackCongr hf).hom.app N =
      (lineTrivAt tM f hf).hom ≫
        Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules) (f.appTop.hom h) ≫
        (lineTrivAt tN f hf).inv := by
  rw [← Category.assoc (lineTrivAt tM f hf).hom, Iso.eq_comp_inv, lineTrivAt_hom,
    lineTrivAt_hom]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← (Scheme.Modules.pullback f).map_comp_assoc tN.inv tN.hom, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp,
    Scheme.Modules.pullback_map_globalSectionsSmul]
  have hn := Scheme.Modules.globalSectionsSmul_naturality
    (Scheme.Modules.pullbackObjUnitIso f).hom (f.appTop.hom h)
  exact congrArg (fun t => (Scheme.Modules.pullbackCongr hf).inv.app M ≫
    (Scheme.Modules.pullbackComp f π).inv.app M ≫ (Scheme.Modules.pullback f).map tM.hom ≫ t) hn

/-- The trivialisation of the structure sheaf at a point of the cover is the canonical one. -/
private theorem lineTrivAt_unit {Y : Scheme.{u}} {q : Y ⟶ X} (f : Y ⟶ P) (hf : f ≫ π = q) :
    (lineTrivAt (Scheme.Modules.pullbackObjUnitIso π) f hf).hom =
      (Scheme.Modules.pullbackObjUnitIso q).hom := by
  subst hf
  rw [lineTrivAt_hom]
  have h0 : (Scheme.Modules.pullbackCongr (rfl : f ≫ π = f ≫ π)).inv.app (𝟙_ X.Modules) =
      𝟙 _ := by simp [Scheme.Modules.pullbackCongr]
  rw [h0, Category.id_comp]
  exact Scheme.Modules.pullbackObjUnitIso_comp f π

/-- A function on the cover that transforms by the cocycle is the function of a unique global
section of the line bundle. -/
theorem existsUnique_lineCoord [IsAffineHom π] [Flat π] [Surjective π] (D : CocycleLine π c)
    (h : Γ(P, ⊤))
    (hh : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P) (e : f₁ ≫ π = f₂ ≫ π),
      f₂.appTop.hom h = (c f₁ f₂ e).val * f₁.appTop.hom h) :
    ∃! s : Γ(D.line.obj, ⊤), lineCoord D.triv ⊤ ⊤ π.preimage_top.ge s = h := by
  have hM : Scheme.Modules.isFiniteLocallyFree X (𝟙_ X.Modules) := by
    have h1 := (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin 1))).property
    exact (Scheme.Modules.isFiniteLocallyFree X).prop_of_iso (lineFrame X) h1
  let u := Scheme.Modules.pullbackObjUnitIso π
  let φ : (Scheme.Modules.pullback π).obj (𝟙_ X.Modules) ⟶
      (Scheme.Modules.pullback π).obj D.line.obj :=
    u.hom ≫ Scheme.Modules.globalSectionsSmul (𝟙_ P.Modules) h ≫ D.triv.inv
  have hcompat := fun (Y : Scheme.{u}) (f₁ f₂ : Y ⟶ P) (e : f₁ ≫ π = f₂ ≫ π) =>
    flf_compat_of_conj π φ
    (fun q f hf => (lineTrivAt u f hf).hom ≫
      Scheme.Modules.globalSectionsSmul _ (f.appTop.hom h) ≫ (lineTrivAt D.triv f hf).inv)
    (fun q f hf => conj_triv_smul f hf u D.triv h)
    (fun {Y} q f₁ f₂ hf₁ hf₂ => by
      have hinv : (lineTrivAt D.triv f₁ hf₁).inv =
          Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules)
            (c f₁ f₂ (hf₁.trans hf₂.symm)).val ≫ (lineTrivAt D.triv f₂ hf₂).inv := by
        rw [← cancel_mono (lineTrivAt D.triv f₂ hf₂).hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, D.compat f₁ f₂ hf₁ hf₂, Iso.inv_hom_id_assoc]
      rw [lineTrivAt_unit f₁ hf₁, lineTrivAt_unit f₂ hf₂, hh f₁ f₂ (hf₁.trans hf₂.symm),
        hinv, Scheme.Modules.globalSectionsSmul_mul, Category.assoc]) f₁ f₂ e
  obtain ⟨ψ, hψ, huniq⟩ := flfHom_descent_existsUnique π hM D.line.property φ
    (fun {Y} f₁ f₂ e => hcompat Y f₁ f₂ e)
  -- the function of the image of `1` under a morphism out of the structure sheaf
  have hval : ∀ (σ : 𝟙_ X.Modules ⟶ D.line.obj),
      lineCoord D.triv ⊤ ⊤ π.preimage_top.ge (σ.app ⊤ (1 : Γ(X, ⊤))) =
        (u.inv ≫ (Scheme.Modules.pullback π).map σ ≫ D.triv.hom).app ⊤ (1 : Γ(P, ⊤)) := by
    intro σ
    have h1 : u.inv.app ⊤ (1 : Γ(P, ⊤)) =
        π.pullbackSectionsLE (𝟙_ X.Modules) ⊤ ⊤ π.preimage_top.ge (1 : Γ(X, ⊤)) := by
      refine Eq.trans ?_ (Scheme.Hom.pullbackSectionsLE_top π (𝟙_ X.Modules) _).symm
      exact Scheme.Hom.pullbackObjUnitIso_inv_app_one π
    have hn := Scheme.Hom.pullbackSectionsLE_naturality π (𝟙_ X.Modules) ⊤ ⊤ π.preimage_top.ge σ
      (show Γ(𝟙_ X.Modules, ⊤) from (1 : Γ(X, ⊤)))
    rw [lineCoord_def]
    exact (congrArg (D.triv.hom.app ⊤) hn.symm).trans
      (congrArg (fun t => D.triv.hom.app ⊤ (((Scheme.Modules.pullback π).map σ).app ⊤ t)) h1.symm)
  have hsmul : (Scheme.Modules.globalSectionsSmul (𝟙_ P.Modules) h).app ⊤ (1 : Γ(P, ⊤)) = h := by
    refine (Scheme.Modules.globalSectionsSmul_app_top_apply _ _ _).trans ?_
    exact mul_one h
  refine ⟨ψ.app ⊤ (1 : Γ(X, ⊤)), ?_, fun s hs => ?_⟩
  · change lineCoord D.triv ⊤ ⊤ π.preimage_top.ge (ψ.app ⊤ (1 : Γ(X, ⊤))) = h
    rw [hval, hψ]
    simp only [φ, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    exact hsmul
  · let σ : 𝟙_ X.Modules ⟶ D.line.obj := Stacks.Algebraization.homOfGlobalSection D.line.obj s
    have hσ : σ.app ⊤ (1 : Γ(X, ⊤)) = s :=
      Stacks.Algebraization.globalSectionOfHom_homOfGlobalSection D.line.obj s
    have hπσ : (Scheme.Modules.pullback π).map σ = φ := by
      have h1 : u.inv ≫ (Scheme.Modules.pullback π).map σ ≫ D.triv.hom =
          Scheme.Modules.globalSectionsSmul (𝟙_ P.Modules) h := by
        refine unit_hom_ext_one _ _ ?_
        rw [← hval, hσ, hsmul]
        exact hs
      change _ = u.hom ≫ Scheme.Modules.globalSectionsSmul (𝟙_ P.Modules) h ≫ D.triv.inv
      rw [← h1]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
    rw [← hσ, huniq σ hπσ]

end HodgeAtoms.Stack
