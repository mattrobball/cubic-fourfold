module

public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
import all HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

namespace HodgeAtoms

universe u

theorem tautologicalRankTwoBundle_exists_sub_stalkMap
    {𝕜 : Type u} [Field 𝕜] {V : Type u} [AddCommGroup V] [Module 𝕜 V] [Module.Finite 𝕜 V]
    (hV : 2 ≤ Module.finrank 𝕜 V) :
    ∃ (sub : SheafOfModules.Submodule
      ((Scheme.Modules.pullback
        (Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2))).obj
        (tilde (ModuleCat.of (CommRingCat.of 𝕜) V))))
    (stalkMap : letI : (Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)).Over (Spec (CommRingCat.of 𝕜)) :=
      ⟨Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)⟩
      ∀ x : Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2),
        ((Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)).presheaf.stalk x
          ⊗[𝕜] V) →ₗ[
          (Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)).presheaf.stalk x]
          (((Scheme.Modules.pullback
            (Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2))).obj
            (tilde (ModuleCat.of (CommRingCat.of 𝕜) V))).presheaf.stalk x))
    (hSeq : sub.toSheafOfModules =
      Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle 𝕜 V hV),
    (letI : (Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)).Over (Spec (CommRingCat.of 𝕜)) :=
      ⟨Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)⟩
      ∀ U : (Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)).Opensᵒᵖ,
        sub.toSubmodule.obj U =
          ⨅ x : U.unop, Submodule.comap
            ((((Scheme.Modules.pullback
              (Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2))).obj
              (tilde (ModuleCat.of (CommRingCat.of 𝕜) V))).germₗ x))
            ((Submodule.map (stalkMap x.1)
              ((Module.Grassmannian.schemeHomEquiv 𝕜 V (Module.finrank 𝕜 V - 2)
                ((Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)).presheaf.stalk
                  x.1)).symm
                ⟨(Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)).fromSpecStalk
                  x.1,
                  (Module.Grassmannian.scheme 𝕜 V
                    (Module.finrank 𝕜 V - 2)).fromSpecStalk_comp_over (k := 𝕜) x.1⟩).toSubmodule
              ).restrictScalars Γ(Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2),
              U.unop))) ∧
    (letI : (Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)).Over (Spec (CommRingCat.of 𝕜)) :=
      ⟨Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)⟩
      ∀ (x : Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)) (v : V),
        stalkMap x (1 ⊗ₜ[𝕜] v) =
          (((Scheme.Modules.pullback
            (Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2))).obj
            (tilde (ModuleCat.of (CommRingCat.of 𝕜) V))).presheaf.germ
            ((Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)) ⁻¹ᵁ ⊤) x trivial
            ((Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)).pullbackSections
              (tilde (ModuleCat.of (CommRingCat.of 𝕜) V)) ⊤
              ((tilde.toOpen (ModuleCat.of (CommRingCat.of 𝕜) V) ⊤).hom v)))) ∧
    eqToHom hSeq.symm ≫ sub.ι =
      (SheafOfModules.Submodule.ι _ :
        Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle 𝕜 V hV ⟶
        ((Scheme.Modules.pullback
          (Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2))).obj
          (tilde (ModuleCat.of (CommRingCat.of 𝕜) V)))) := by
  dsimp only [Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle]
  refine ⟨?wsub, ?wstalk, ?heq, ?hsub, ?hstalk, ?hi⟩
  case heq => rfl
  case wstalk =>
    set V0 : ModuleCat (CommRingCat.of 𝕜) := ModuleCat.of (CommRingCat.of 𝕜) V with hV0
    set Gr := Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2) with hGr
    set p : Gr ⟶ Spec (CommRingCat.of 𝕜) :=
      Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2) with hp
    set triv : Gr.Modules := (Scheme.Modules.pullback p).obj (tilde V0) with htriv
    set s : V → Γ(tilde V0, ⊤) := fun v => (tilde.toOpen V0 ⊤).hom v with hs
    intro x
    have hx : x ∈ p ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of 𝕜)).Opens) := trivial
    letI : Module 𝕜 (triv.presheaf.stalk x) :=
      Module.compHom (triv.presheaf.stalk x) (algebraMap 𝕜 (Gr.presheaf.stalk x))
    haveI : IsScalarTower 𝕜 (Gr.presheaf.stalk x) (triv.presheaf.stalk x) :=
      IsScalarTower.of_compHom _ _ _
    refine LinearMap.liftBaseChange (Gr.presheaf.stalk x)
      ({ toFun := fun v => triv.presheaf.germ (p ⁻¹ᵁ ⊤) x hx
             (Scheme.Hom.pullbackSections p (tilde V0) ⊤ (s v)),
         map_add' := ?_,
         map_smul' := ?_ } : V →ₗ[𝕜] triv.presheaf.stalk x)
    · intro v₁ v₂
      exact (congrArg (fun a : Γ(tilde V0, ⊤) =>
        triv.presheaf.germ (p ⁻¹ᵁ ⊤) x hx
          (Scheme.Hom.pullbackSections p (tilde V0) ⊤ a))
        ((tilde.toOpen V0 ⊤).hom.map_add v₁ v₂)).trans <|
      (congrArg (triv.presheaf.germ (p ⁻¹ᵁ ⊤) x hx)
        ((Scheme.Hom.pullbackSections p (tilde V0) ⊤).map_add (s v₁) (s v₂))).trans <|
      (triv.presheaf.germ (p ⁻¹ᵁ ⊤) x hx).hom.map_add _ _
    · intro c v
      have hc : s (c • v) =
          ((Spec (CommRingCat.of 𝕜)).presheaf.map (⊤ : (Spec (CommRingCat.of 𝕜)).Opens).leTop.op
            ((Scheme.ΓSpecIso (CommRingCat.of 𝕜)).inv c)) • s v :=
        (tilde.toOpen V0 ⊤).hom.map_smul c v
      have h1 := congrArg (fun a : Γ(tilde V0, ⊤) =>
        triv.presheaf.germ (p ⁻¹ᵁ ⊤) x hx
          (Scheme.Hom.pullbackSections p (tilde V0) ⊤ a)) hc
      have h2 := congrArg (triv.presheaf.germ (p ⁻¹ᵁ ⊤) x hx)
        ((Scheme.Hom.pullbackSections p (tilde V0) ⊤).map_smulₛₗ
          ((Spec (CommRingCat.of 𝕜)).presheaf.map
            (⊤ : (Spec (CommRingCat.of 𝕜)).Opens).leTop.op
            ((Scheme.ΓSpecIso (CommRingCat.of 𝕜)).inv c)) (s v))
      have h3 := Scheme.Modules.germ_smul triv x (p ⁻¹ᵁ ⊤) hx
        (p.app ⊤ ((Spec (CommRingCat.of 𝕜)).presheaf.map
          (⊤ : (Spec (CommRingCat.of 𝕜)).Opens).leTop.op
          ((Scheme.ΓSpecIso (CommRingCat.of 𝕜)).inv c)))
        (Scheme.Hom.pullbackSections p (tilde V0) ⊤ (s v))
      refine (h1.trans (h2.trans h3)).trans ?_
      change _ = (algebraMap 𝕜 (Gr.presheaf.stalk x) c) •
        triv.presheaf.germ (p ⁻¹ᵁ ⊤) x hx (Scheme.Hom.pullbackSections p (tilde V0) ⊤ (s v))
      congr 1
      rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
        Scheme.Modules.baseRingToGlobalSections_apply]
      have htop : (Spec (CommRingCat.of 𝕜)).presheaf.map
            (⊤ : (Spec (CommRingCat.of 𝕜)).Opens).leTop.op
            ((Scheme.ΓSpecIso (CommRingCat.of 𝕜)).inv c) =
          (Scheme.ΓSpecIso (CommRingCat.of 𝕜)).inv c := by
        rw [Subsingleton.elim (⊤ : (Spec (CommRingCat.of 𝕜)).Opens).leTop.op (𝟙 _)]
        exact ConcreteCategory.congr_hom ((Spec (CommRingCat.of 𝕜)).presheaf.map_id (op ⊤))
          ((Scheme.ΓSpecIso (CommRingCat.of 𝕜)).inv c)
      rw [htop]
      exact rfl
  case hsub =>
    intro U
    rfl
  case hstalk =>
    intro x v
    letI : Module 𝕜 ((((Scheme.Modules.pullback
        (Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2))).obj
        (tilde (ModuleCat.of (CommRingCat.of 𝕜) V))).presheaf.stalk x)) :=
      Module.compHom _ (algebraMap 𝕜
        ((Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)).presheaf.stalk x))
    haveI : IsScalarTower 𝕜
        ((Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)).presheaf.stalk x)
        ((((Scheme.Modules.pullback
          (Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2))).obj
          (tilde (ModuleCat.of (CommRingCat.of 𝕜) V))).presheaf.stalk x)) :=
      IsScalarTower.of_compHom _ _ _
    exact LinearMap.liftBaseChange_one_tmul
      ((Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)).presheaf.stalk x) _ v
  case hi =>
    rfl


end HodgeAtoms
