module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Tilde
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite

namespace HodgeAtoms

universe u

noncomputable section

/-- For a scheme `X` over `Spec k` and a `k`-module `V`, the map sending a linear functional on
`V` to the corresponding constant global section of the dual of the trivial sheaf `𝒪_X ⊗_k V`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.constant_dual_section"]
def constantDualSection {X : Scheme.{u}} {k : Type u} [CommRing k]
    (q : X ⟶ Spec (CommRingCat.of k)) (V : Type u) [AddCommGroup V] [Module k V] :
    Module.Dual k V →ₛₗ[((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ q.appTop).hom]
      PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj)
        ((ihom ((Scheme.Modules.pullback q).obj
          (tilde (ModuleCat.of (CommRingCat.of k) V)))).obj (𝟙_ X.Modules)).val (op ⊤) :=
  let φ := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ q.appTop).hom
  let triv : X.Modules := (Scheme.Modules.pullback q).obj
    (tilde (ModuleCat.of (CommRingCat.of k) V))
  let e : (triv ⟶ 𝟙_ X.Modules) ≃ (V →ₛₗ[φ] Γ(X, ⊤)) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _).trans
      (Scheme.Hom.tildeHomPushforwardEquiv q (ModuleCat.of (CommRingCat.of k) V))
  let h : Module.Dual k V → (triv ⟶ 𝟙_ X.Modules) := fun l =>
    e.symm (φ.toSemilinearMap.comp l)
  let s : (triv ⟶ 𝟙_ X.Modules) → _ := fun a =>
    (curry ((ρ_ triv).hom ≫ a)).val.app (op ⊤) (1 : Γ(X, ⊤))
  letI : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  have eAdd : ∀ a b : triv ⟶ 𝟙_ X.Modules, e (a + b) = e a + e b := by
    intro a b
    ext v
    have hadj : (Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _ (a + b) =
        (Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _ a +
          (Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _ b := by
      simp only [Adjunction.homEquiv_unit, Functor.map_add, Preadditive.comp_add]
    change Scheme.Hom.tildeHomPushforwardEquiv q _
        ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _ (a + b)) v =
      Scheme.Hom.tildeHomPushforwardEquiv q _
          ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _ a) v +
        Scheme.Hom.tildeHomPushforwardEquiv q _
          ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _ b) v
    rw [hadj]
    have key := fun ψ => Scheme.Hom.tildeHomPushforwardEquiv_apply q
      (ModuleCat.of (CommRingCat.of k) V) ψ v
    refine (key _).trans (Eq.trans ?_ (congrArg₂ (· + ·) (key _) (key _)).symm)
    exact map_add q.pushforwardStructureAlgebraΓRingEquiv.symm _ _
  have eSmul : ∀ (c : k) (a : triv ⟶ 𝟙_ X.Modules),
      e (a ≫ Scheme.Modules.globalSectionsSmul _ (φ c)) = φ c • e a := by
    intro c a
    ext v
    have hadj : (Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _
        (a ≫ Scheme.Modules.globalSectionsSmul _ (φ c)) =
        (Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _ a ≫
          (Scheme.Modules.pushforward q).map (Scheme.Modules.globalSectionsSmul _ (φ c)) :=
      Adjunction.homEquiv_naturality_right _ _ _
    change Scheme.Hom.tildeHomPushforwardEquiv q _
        ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _
          (a ≫ Scheme.Modules.globalSectionsSmul _ (φ c))) v =
      φ c * Scheme.Hom.tildeHomPushforwardEquiv q _
        ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _ a) v
    rw [hadj]
    exact Scheme.Hom.tildeHomPushforwardEquiv_globalSectionsSmul q
      (ModuleCat.of (CommRingCat.of k) V) _ (φ c) v
  have sAdd : ∀ a b : triv ⟶ 𝟙_ X.Modules, s (a + b) = s a + s b := by
    intro a b
    have hc : curry ((ρ_ triv).hom ≫ (a + b)) =
        curry ((ρ_ triv).hom ≫ a) + curry ((ρ_ triv).hom ≫ b) := by
      apply uncurry_injective
      simp only [Preadditive.comp_add, uncurry_eq,
        MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
      simp only [← uncurry_eq, uncurry_curry]
    simp only [s, hc]
    rfl
  have sSmul : ∀ (c : Γ(X, ⊤)) (a : triv ⟶ 𝟙_ X.Modules),
      s (a ≫ Scheme.Modules.globalSectionsSmul _ c) = c • s a := by
    intro c a
    have hc : curry ((ρ_ triv).hom ≫ a ≫ Scheme.Modules.globalSectionsSmul _ c) =
        curry ((ρ_ triv).hom ≫ a) ≫
          Scheme.Modules.globalSectionsSmul ((ihom triv).obj (𝟙_ X.Modules)) c := by
      rw [← Scheme.Modules.ihom_map_globalSectionsSmul, ← curry_natural_right, Category.assoc]
    have hval := ConcreteCategory.congr_hom
      (Scheme.Modules.globalSectionsSmul_app ((ihom triv).obj (𝟙_ X.Modules)) c ⊤)
      ((curry ((ρ_ triv).hom ≫ a)).val.app (op ⊤) (1 : Γ(X, ⊤)))
    have htop : X.presheaf.map (⊤ : X.Opens).leTop.op c = c := by
      rw [Subsingleton.elim (⊤ : X.Opens).leTop.op (𝟙 _), X.presheaf.map_id]
      rfl
    simp only [s, hc]
    refine hval.trans ?_
    rw [htop]
    rfl
  { toFun := fun l => s (h l)
    map_add' := fun l l' => by
      have : h (l + l') = h l + h l' := by
        apply e.injective
        rw [eAdd]
        simp only [h, Equiv.apply_symm_apply]
        ext v
        simp
      simp only [this, sAdd]
    map_smul' := fun c l => by
      have : h (c • l) = h l ≫ Scheme.Modules.globalSectionsSmul _ (φ c) := by
        apply e.injective
        rw [eSmul]
        simp only [h, Equiv.apply_symm_apply]
        ext v
        simp [φ]
      simp only [this, sSmul]
      rfl }

end

end HodgeAtoms
