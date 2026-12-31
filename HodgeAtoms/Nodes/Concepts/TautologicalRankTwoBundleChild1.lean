module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundleChild1.chart_trivialization
import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundleChild1.rational_fiber_image
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

namespace HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle

/-- On the Grassmannian `Gr(2, V) = Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)` of
two-dimensional subspaces (equivalently, rank-`(dim V - 2)` quotients) of a finite-dimensional
`𝕜`-vector space `V` with `2 ≤ dim_𝕜 V`, the subpresheaf `sub` of the ambient trivial rank-`(dim V)`
sheaf `O_{Gr(2,V)} ⊗_𝕜 V` cut out at every point `x ∈ Gr(2, V)` by the universal submodule
`((Module.Grassmannian.schemeHomEquiv 𝕜 V (Module.finrank 𝕜 V - 2) (X.presheaf.stalk x)).symm
  ⟨X.fromSpecStalk x, X.fromSpecStalk_comp_over (k := 𝕜) x⟩).toSubmodule` of `O_{X,x} ⊗_𝕜 V`
satisfies the sheaf condition, and the resulting `SheafOfModules` `S` on `Gr(2, V)` is finite
locally free of constant rank `2` whose fiber `fiber_W` at a `𝕜`-point `x_W` represented by a
two-dimensional subspace `W ⊆ V` is canonically identified with `W` via a `𝕜`-linear equivalence
`e : Γ(fiber_W, ⊤) ≃ₗ[𝕜] W` compatible with `W.subtype : W →ₗ[𝕜] V` and the pullback of the
subbundle inclusion `SheafOfModules.Submodule.ι`. -/
@[blueprint "change.8f48e39c233491435efc1c34"]
theorem tautologicalRankTwoBundle_isLocallyFreeRankTwo
    (𝕜 : Type u) [Field 𝕜] (V : Type u) [AddCommGroup V] [Module 𝕜 V] [Module.Finite 𝕜 V]
    (hV : 2 ≤ Module.finrank 𝕜 V)
    (sub : PresheafOfModules.Submodule
      (((Scheme.Modules.pullback
        (Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2))).obj
          (tilde (ModuleCat.of (CommRingCat.of 𝕜) V)) :
          (Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)).Modules).val))
    (hsub :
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
                 have h3 := AlgebraicGeometry.Scheme.Modules.germ_smul triv x (f ⁻¹ᵁ ⊤) hx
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
      ∀ U : X.Opensᵒᵖ,
        sub.obj U =
          ⨅ x : U.unop,
            letI : Module 𝕜 (triv.presheaf.stalk x.1) :=
              Module.compHom (triv.presheaf.stalk x.1) (algebraMap 𝕜 (X.presheaf.stalk x.1))
            Submodule.comap (triv.germₗ x)
              ((Submodule.map (stalkMap x.1)
                ((Module.Grassmannian.schemeHomEquiv 𝕜 V (Module.finrank 𝕜 V - 2)
                  (X.presheaf.stalk x.1)).symm
                  ⟨X.fromSpecStalk x.1, X.fromSpecStalk_comp_over (k := 𝕜) x.1⟩).toSubmodule).restrictScalars
                Γ(X, U.unop))) :
    let X := Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)
    let f : X ⟶ Spec (.of 𝕜) := Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)
    let VMod : ModuleCat (CommRingCat.of 𝕜) := ModuleCat.of (CommRingCat.of 𝕜) V
    let triv : X.Modules := (Scheme.Modules.pullback f).obj (tilde VMod)
    ∃ (hSheaf : ∀ ⦃U : X.Opensᵒᵖ⦄ (sec : triv.val.obj U),
        sub.toSubfunctor.sieveOfSection sec ∈ Opens.grothendieckTopology X U.unop →
          sec ∈ sub.obj U),
      let S : SheafOfModules X.ringCatSheaf :=
        SheafOfModules.Submodule.toSheafOfModules (M := triv) ⟨sub, hSheaf⟩
      (∃ hLF : Scheme.Modules.isFiniteLocallyFree X S,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank X 2 ⟨S, hLF⟩) ∧
      (∀ (N : Module.Grassmannian 𝕜 (𝕜 ⊗[𝕜] V) (Module.finrank 𝕜 V - 2)),
        let W : Submodule 𝕜 V := Submodule.map (TensorProduct.lid 𝕜 V).toLinearMap N.toSubmodule
        Module.finrank 𝕜 W = 2 →
        let x_W : Spec (.of 𝕜) ⟶ X :=
          (Module.Grassmannian.schemeHomEquiv 𝕜 V (Module.finrank 𝕜 V - 2) 𝕜 N).1
        let fiber_W : (Spec (.of 𝕜)).Modules := (Scheme.Modules.pullback x_W).obj S
        letI : Module 𝕜 Γ(fiber_W, ⊤) := (moduleSpecΓFunctor.obj fiber_W).isModule
        let hx_W : x_W ≫ f = 𝟙 (Spec (.of 𝕜)) :=
          ((Module.Grassmannian.schemeHomEquiv 𝕜 V (Module.finrank 𝕜 V - 2) 𝕜 N).2).trans
            (Spec.map_id (CommRingCat.of 𝕜))
        let fiberToTilde_W : fiber_W ⟶ tilde VMod :=
          (Scheme.Modules.pullback x_W).map (SheafOfModules.Submodule.ι ⟨sub, hSheaf⟩) ≫
            (Scheme.Modules.pullbackComp x_W f).hom.app (tilde VMod) ≫
            (Scheme.Modules.pullbackCongr hx_W).hom.app (tilde VMod) ≫
            (Scheme.Modules.pullbackId (Spec (.of 𝕜))).hom.app (tilde VMod)
        let fiberToV_W : Γ(fiber_W, ⊤) →ₗ[𝕜] V :=
          (moduleSpecΓFunctor.map fiberToTilde_W ≫ (tilde.isoTop VMod).inv).hom
        Function.Injective fiberToV_W ∧
        LinearMap.range fiberToV_W = W ∧
        ∃ e : Γ(fiber_W, ⊤) ≃ₗ[𝕜] W,
          W.subtype.comp e.toLinearMap = fiberToV_W ∧
          ∀ w : W,
            ((Scheme.Modules.pullback x_W).map (SheafOfModules.Submodule.ι ⟨sub, hSheaf⟩)).app ⊤
              (e.symm w) =
            Scheme.Hom.pullbackSectionsLE x_W triv (f ⁻¹ᵁ ⊤) ⊤ le_top
              (Scheme.Hom.pullbackSections f (tilde VMod) ⊤ ((tilde.toOpen VMod ⊤).hom w.1))) := by
  extract_lets X f VMod triv s stalkMap at hsub
  have hSheaf : ∀ ⦃U : X.Opensᵒᵖ⦄ (sec : Γ(triv, U.unop)),
      sub.toSubfunctor.sieveOfSection sec ∈ Opens.grothendieckTopology X U.unop →
        sec ∈ sub.obj U := by
    intro U sec hcover
    rw [hsub U]
    refine (Submodule.mem_iInf (R := Γ(X, U.unop)) (M := Γ(triv, U.unop)) _).2 ?_
    intro x
    obtain ⟨U', i, hi, hx⟩ := hcover x.1 x.2
    have hi' : triv.presheaf.map i.op sec ∈ sub.obj (op U') := hi
    rw [hsub (op U')] at hi'
    erw [Submodule.mem_iInf] at hi'
    specialize hi' ⟨x.1, hx⟩
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem,
      Scheme.Modules.germₗ_apply] at hi'
    rw [triv.presheaf.germ_res_apply i x.1 hx sec] at hi'
    apply Submodule.mem_comap.mpr
    apply (Submodule.restrictScalars_mem _ _ _).mpr
    erw [Scheme.Modules.germₗ_apply]
    exact hi'
  let S : X.Modules := SheafOfModules.Submodule.toSheafOfModules (M := triv) ⟨sub, hSheaf⟩
  have hChart (a : Fin (Module.finrank 𝕜 V - 2) → V) :
      Nonempty ((Scheme.Modules.pullback (Module.Grassmannian.chartι 𝕜 a)).obj S ≅
        SheafOfModules.free (ULift.{u} (Fin 2))) := by
    refine tautologicalRankTwoBundle_chart_trivialization 𝕜 V hV ⟨sub, hSheaf⟩ stalkMap ?_ hsub a
    intro x v
    simp only [stalkMap, LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  have hLF : Scheme.Modules.isFiniteLocallyFree X S :=
    (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover S).2
      ⟨Module.Grassmannian.chartOpenCover 𝕜 V (Module.finrank 𝕜 V - 2),
        fun a => ⟨ULift.{u} (Fin 2), inferInstance, hChart a⟩⟩
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X := ⟨S, hLF⟩
  have hRank : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank X 2 E := by
    apply (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff E 2).2
    intro x
    obtain ⟨a, y, rfl⟩ := Module.Grassmannian.chartι_jointly_surjective
      (R := 𝕜) (M := V) (k := Module.finrank 𝕜 V - 2) x
    let g := Module.Grassmannian.chartι 𝕜 a
    open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf in
    have hIso : ((pullback g).obj E).obj ≅ (free _ (ULift.{u} (Fin 2))).obj := by
      rw [pullback_obj_obj, free_obj]
      exact (hChart a).some
    have hRankIso := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_eq_of_iso hIso
    change E.rank (g y) = 2
    rw [← TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pullback_apply g E y, hRankIso,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_free_apply, Nat.card_ulift, Nat.card_fin]
  have pullback_section {Y Z : Scheme.{u}} (g : Z ⟶ Y) (z : Y ⟶ Z) (hz : z ≫ g = 𝟙 Y)
      (M : Y.Modules) (t : Γ(M, ⊤)) :
      z.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ ⊤) ⊤ le_top
        (g.pullbackSections M ⊤ t) =
      ((Scheme.Modules.pullbackId Y).inv.app M ≫
        (Scheme.Modules.pullbackCongr hz).inv.app M ≫
        (Scheme.Modules.pullbackComp z g).inv.app M).app ⊤ t := by
    have h := congrArg (fun α => Scheme.Modules.Hom.app α ⊤ t)
      (Scheme.Modules.unit_comp_pushforwardToPullback_app hz M)
    have hCongr {a b : Y ⟶ Y} (hab : a = b) :
        (Scheme.Modules.pullbackCongr hab.symm).hom =
          (Scheme.Modules.pullbackCongr hab).inv := by
      subst b
      simp [Scheme.Modules.pullbackCongr]
    rw [hCongr hz] at h
    simp only [Scheme.Modules.pushforwardToPullback_app, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app,
      Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.pushforwardId_hom_app_app,
      ConcreteCategory.comp_apply] at h
    let P := (Scheme.Modules.pullback z).obj ((Scheme.Modules.pullback g).obj M)
    let j : (⊤ : Y.Opens) ⟶ z ⁻¹ᵁ (g ⁻¹ᵁ ⊤) := eqToHom (by simp)
    change P.presheaf.map j.op
      (((Scheme.Modules.pullbackPushforwardAdjunction z).unit.app _).app (g ⁻¹ᵁ ⊤)
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app ⊤ t)) = _ at h
    have hj : j = homOfLE le_top := Subsingleton.elim _ _
    rw [hj] at h
    erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply,
      Scheme.Hom.pullbackSections_apply]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    exact h
  refine ⟨hSheaf, ⟨hLF, hRank⟩, ?_⟩
  intro N
  dsimp only
  intro _
  let W := Submodule.map (TensorProduct.lid 𝕜 V).toLinearMap N.toSubmodule
  let x := (Module.Grassmannian.schemeHomEquiv 𝕜 V (Module.finrank 𝕜 V - 2) 𝕜 N).1
  have hx : x ≫ f = 𝟙 (Spec (.of 𝕜)) :=
    ((Module.Grassmannian.schemeHomEquiv 𝕜 V (Module.finrank 𝕜 V - 2) 𝕜 N).2).trans
      (Spec.map_id (CommRingCat.of 𝕜))
  let F := (Scheme.Modules.pullback x).obj S
  let _ : Module 𝕜 Γ(F, ⊤) := (moduleSpecΓFunctor.obj F).isModule
  let i : F ⟶ (Scheme.Modules.pullback x).obj triv :=
    (Scheme.Modules.pullback x).map (SheafOfModules.Submodule.ι ⟨sub, hSheaf⟩)
  let c := (Scheme.Modules.pullbackComp x f).app (tilde VMod) ≪≫
    (Scheme.Modules.pullbackCongr hx).app (tilde VMod) ≪≫
    (Scheme.Modules.pullbackId (Spec (.of 𝕜))).app (tilde VMod)
  let i₀ : Γ(F, ⊤) →ₗ[𝕜] V :=
    (moduleSpecΓFunctor.map (i ≫ c.hom) ≫ (tilde.isoTop VMod).inv).hom
  have hi : Function.Injective i₀ ∧ LinearMap.range i₀ = W := by
    refine tautologicalGrassmannian_rational_fiber_image 𝕜 V _ ⟨sub, hSheaf⟩ stalkMap ?_ hsub N
    intro x v
    simp only [stalkMap, LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  let e : Γ(F, ⊤) ≃ₗ[𝕜] W := (LinearEquiv.ofInjective i₀ hi.1).trans (LinearEquiv.ofEq _ _ hi.2)
  have he : W.subtype.comp e.toLinearMap = i₀ := by
    ext m
    rfl
  refine ⟨hi.1, hi.2, e, he, ?_⟩
  intro w
  have hw : i₀ (e.symm w) = w.1 := by
    rw [← he, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  have hc := congrArg (fun v : V => (tilde.toOpen VMod ⊤).hom v) hw
  change ((moduleSpecΓFunctor.map (i ≫ c.hom) ≫ (tilde.isoTop VMod).inv) ≫
    (tilde.isoTop VMod).hom).hom (e.symm w) = (tilde.toOpen VMod ⊤).hom w.1 at hc
  have hCancel :
      (moduleSpecΓFunctor.map (i ≫ c.hom) ≫ (tilde.isoTop VMod).inv) ≫
        (tilde.isoTop VMod).hom = moduleSpecΓFunctor.map (i ≫ c.hom) := by
    let q := moduleSpecΓFunctor.map (i ≫ c.hom)
    let j := tilde.isoTop VMod
    exact (Category.assoc q j.inv j.hom).trans
      ((congrArg (fun a => q ≫ a) j.inv_hom_id).trans (Category.comp_id q))
  rw [hCancel] at hc
  change (i ≫ c.hom).app ⊤ (e.symm w) = (tilde.toOpen VMod ⊤).hom w.1 at hc
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hc
  change i.app ⊤ (e.symm w) =
    x.pullbackSectionsLE triv (f ⁻¹ᵁ ⊤) ⊤ le_top
      (f.pullbackSections (tilde VMod) ⊤ ((tilde.toOpen VMod ⊤).hom w.1))
  have hinv : i.app ⊤ (e.symm w) = c.inv.app ⊤ ((tilde.toOpen VMod ⊤).hom w.1) := by
    rw [← hc]
    have h := (congrArg
      (fun α => Scheme.Modules.Hom.app α ⊤ (i.app ⊤ (e.symm w))) c.hom_inv_id).symm
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    exact h
  exact hinv.trans (pullback_section f x hx (tilde VMod) ((tilde.toOpen VMod ⊤).hom w.1)).symm

end HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
