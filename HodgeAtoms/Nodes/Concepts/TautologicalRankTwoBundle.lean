module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundleChild1

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

namespace HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle

/-- On `Gr(2, V) = Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)`, the tautological
rank-two vector bundle `S` is the universal subbundle of `O_{Gr(2,V)} ⊗_𝕜 V`, packaged as a
`SheafOfModules` on `Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)` obtained from the
universal submodule via `Module.Grassmannian.schemeHomEquiv` and
`SheafOfModules.Submodule.toSheafOfModules`; it is locally free of constant rank `2` and its fiber
`fiber_W` at a `𝕜`-point `x_W` represented by a two-dimensional subspace `W ⊆ V` is canonically
identified with `W` via a `𝕜`-linear equivalence `Γ(fiber_W, ⊤) ≃ₗ[𝕜] W` compatible with
`W.subtype : W →ₗ[𝕜] V` and the pullback of the subbundle inclusion `SheafOfModules.Submodule.ι`
(see `tautologicalRankTwoBundle_isLocallyFreeRankTwo`). -/
@[blueprint "change.070506cfd80141e864925452"]
noncomputable def tautologicalRankTwoBundle
    (𝕜 : Type u) [Field 𝕜] (V : Type u) [AddCommGroup V] [Module 𝕜 V] [Module.Finite 𝕜 V]
    (hV : 2 ≤ Module.finrank 𝕜 V) :
    SheafOfModules (Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)).ringCatSheaf :=
  let X := Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)
  let f : X ⟶ Spec (.of 𝕜) := Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)
  letI : X.Over (Spec (.of 𝕜)) := ⟨f⟩
  let VMod : ModuleCat (CommRingCat.of 𝕜) := ModuleCat.of (CommRingCat.of 𝕜) V
  let triv : X.Modules := (Scheme.Modules.pullback f).obj (tilde VMod)
  let s : V → Γ(tilde VMod, ⊤) := fun v => (tilde.toOpen VMod ⊤).hom v
  let stalkMap : ∀ x : X,
      letI : Module 𝕜 (triv.presheaf.stalk x) :=
        Module.compHom (triv.presheaf.stalk x) (algebraMap 𝕜 (X.presheaf.stalk x))
      (X.presheaf.stalk x ⊗[𝕜] V) →ₗ[X.presheaf.stalk x] triv.presheaf.stalk x :=
    fun x =>
      let hx : x ∈ f ⁻¹ᵁ (⊤ : (Spec (.of 𝕜)).Opens) := trivial
      letI : Module 𝕜 (triv.presheaf.stalk x) :=
        Module.compHom (triv.presheaf.stalk x) (algebraMap 𝕜 (X.presheaf.stalk x))
      haveI : IsScalarTower 𝕜 (X.presheaf.stalk x) (triv.presheaf.stalk x) :=
        IsScalarTower.of_compHom _ _ _
      LinearMap.liftBaseChange (X.presheaf.stalk x)
        ({ toFun := fun v =>
             triv.presheaf.germ (f ⁻¹ᵁ ⊤) x hx
               (Scheme.Hom.pullbackSections f (tilde VMod) ⊤ (s v))
           map_add' := fun v₁ v₂ =>
             (congrArg (fun a : Γ(tilde VMod, ⊤) =>
               triv.presheaf.germ (f ⁻¹ᵁ ⊤) x hx
                 (Scheme.Hom.pullbackSections f (tilde VMod) ⊤ a))
               ((tilde.toOpen VMod ⊤).hom.map_add v₁ v₂)).trans <|
             (congrArg (triv.presheaf.germ (f ⁻¹ᵁ ⊤) x hx)
               ((Scheme.Hom.pullbackSections f (tilde VMod) ⊤).map_add (s v₁) (s v₂))).trans <|
             (triv.presheaf.germ (f ⁻¹ᵁ ⊤) x hx).hom.map_add _ _
           map_smul' := fun c v => by
             have hc : s (c • v) =
                 ((Spec (.of 𝕜)).presheaf.map (⊤ : (Spec (.of 𝕜)).Opens).leTop.op
                   ((Scheme.ΓSpecIso (.of 𝕜)).inv c)) • s v :=
               (tilde.toOpen VMod ⊤).hom.map_smul c v
             have h1 := congrArg (fun a : Γ(tilde VMod, ⊤) =>
               triv.presheaf.germ (f ⁻¹ᵁ ⊤) x hx
                 (Scheme.Hom.pullbackSections f (tilde VMod) ⊤ a)) hc
             have h2 := congrArg (triv.presheaf.germ (f ⁻¹ᵁ ⊤) x hx)
               ((Scheme.Hom.pullbackSections f (tilde VMod) ⊤).map_smulₛₗ
                 ((Spec (.of 𝕜)).presheaf.map (⊤ : (Spec (.of 𝕜)).Opens).leTop.op
                   ((Scheme.ΓSpecIso (.of 𝕜)).inv c)) (s v))
             have h3 := Scheme.Modules.germ_smul triv x (f ⁻¹ᵁ ⊤) hx
               (f.app ⊤ ((Spec (.of 𝕜)).presheaf.map (⊤ : (Spec (.of 𝕜)).Opens).leTop.op
                 ((Scheme.ΓSpecIso (.of 𝕜)).inv c)))
               (Scheme.Hom.pullbackSections f (tilde VMod) ⊤ (s v))
             refine (h1.trans (h2.trans h3)).trans ?_
             change _ =
               (algebraMap 𝕜 (X.presheaf.stalk x) c) •
                 triv.presheaf.germ (f ⁻¹ᵁ ⊤) x hx
                   (Scheme.Hom.pullbackSections f (tilde VMod) ⊤ (s v))
             congr 1
             rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
               Scheme.Modules.baseRingToGlobalSections_apply]
             have htop : (Spec (.of 𝕜)).presheaf.map (⊤ : (Spec (.of 𝕜)).Opens).leTop.op
                 ((Scheme.ΓSpecIso (.of 𝕜)).inv c) = (Scheme.ΓSpecIso (.of 𝕜)).inv c := by
               rw [Subsingleton.elim (⊤ : (Spec (.of 𝕜)).Opens).leTop.op (𝟙 _)]
               exact ConcreteCategory.congr_hom ((Spec (.of 𝕜)).presheaf.map_id (op ⊤))
                 ((Scheme.ΓSpecIso (.of 𝕜)).inv c)
             rw [htop]
             exact rfl } :
          V →ₗ[𝕜] triv.presheaf.stalk x)
  let sub : PresheafOfModules.Submodule triv.val :=
    { obj := fun U =>
        ⨅ x : U.unop,
          letI : Module 𝕜 (triv.presheaf.stalk x.1) :=
            Module.compHom (triv.presheaf.stalk x.1) (algebraMap 𝕜 (X.presheaf.stalk x.1))
          Submodule.comap (triv.germₗ x)
            ((Submodule.map (stalkMap x.1)
              ((Module.Grassmannian.schemeHomEquiv 𝕜 V (Module.finrank 𝕜 V - 2)
                (X.presheaf.stalk x.1)).symm
                ⟨X.fromSpecStalk x.1, X.fromSpecStalk_comp_over (k := 𝕜) x.1⟩).toSubmodule).restrictScalars
              Γ(X, U.unop))
      map := fun {U W} inc sec hsec =>
        Submodule.mem_comap.2 <| (Submodule.mem_iInf _).2 fun x => Submodule.mem_comap.2 <| by
          have hx : triv.germₗ ⟨x.1, inc.unop.le x.2⟩ sec ∈
              Submodule.map (stalkMap x.1)
                ((Module.Grassmannian.schemeHomEquiv 𝕜 V (Module.finrank 𝕜 V - 2)
                  (X.presheaf.stalk x.1)).symm
                  ⟨X.fromSpecStalk x.1, X.fromSpecStalk_comp_over (k := 𝕜) x.1⟩).toSubmodule :=
            Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 hsec ⟨x.1, inc.unop.le x.2⟩)
          have h1 : triv.germₗ ⟨x.1, inc.unop.le x.2⟩ sec =
              triv.presheaf.germ U.unop x.1 (inc.unop.le x.2) sec :=
            triv.germₗ_apply ⟨x.1, inc.unop.le x.2⟩ sec
          have h2 : triv.germₗ x ((triv.val.restrictₛₗ inc) sec) =
              triv.presheaf.germ W.unop x.1 x.2 (triv.val.map inc sec) :=
            triv.germₗ_apply x (triv.val.map inc sec)
          have h3 : triv.presheaf.germ W.unop x.1 x.2 (triv.val.map inc sec) =
              triv.presheaf.germ U.unop x.1 (inc.unop.le x.2) sec :=
            TopCat.Presheaf.germ_res_apply triv.presheaf inc.unop x.1 x.2 sec
          change triv.germₗ x ((triv.val.restrictₛₗ inc) sec) ∈
            Submodule.map (stalkMap x.1)
              ((Module.Grassmannian.schemeHomEquiv 𝕜 V (Module.finrank 𝕜 V - 2)
                (X.presheaf.stalk x.1)).symm
                ⟨X.fromSpecStalk x.1, X.fromSpecStalk_comp_over (k := 𝕜) x.1⟩).toSubmodule
          exact (h2.trans (h3.trans h1.symm)).symm ▸ hx }
  SheafOfModules.Submodule.toSheafOfModules (M := triv)
    ⟨sub, (tautologicalRankTwoBundle_isLocallyFreeRankTwo 𝕜 V hV sub (fun _ => rfl)).elim
      (fun hSheaf _ => hSheaf)⟩

end HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
