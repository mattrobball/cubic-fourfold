module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.RingTheory.Grassmannian.Chart.Basic
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundleChild1.rational_fiber_image.chart_pullback

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct ChangeOfRings

open Module.Grassmannian

namespace HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle

variable (𝕜 : Type u) [Field 𝕜] (V : Type u) [AddCommGroup V] [Module 𝕜 V] [Module.Finite 𝕜 V]

set_option quotPrecheck false in
local notation "Gr" => Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)
set_option quotPrecheck false in
local notation "p" => Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)
set_option quotPrecheck false in
local notation "V₀" => ModuleCat.of (CommRingCat.of 𝕜) V
set_option quotPrecheck false in
local notation "T" => (Scheme.Modules.pullback p).obj (tilde V₀)


/-- Pullback of sections of a global section to the global open is the ordinary
section pullback, since the inverse image of `⊤` is `⊤`. -/
private theorem pullbackSectionsLE_top {X Y : Scheme.{u}} (g : Y ⟶ X)
    (M : X.Modules) (s : Γ(M, ⊤)) (hV : ⊤ ≤ g ⁻¹ᵁ ⊤) :
    Scheme.Hom.pullbackSectionsLE g M ⊤ ⊤ hV s =
      Scheme.Hom.pullbackSections g M ⊤ s := by
  have hle : hV = le_rfl := Subsingleton.elim _ _
  rw [hle]
  exact Scheme.Hom.pullbackSectionsLE_self g M ⊤ s

/-- The composition comparison identifies iterated pullback of a global section
with the direct pullback along the composite morphism. -/
private theorem pullbackComp_hom_app_pullbackSections {X Y Z : Scheme.{u}}
    (f : Z ⟶ Y) (g : Y ⟶ X) (M : X.Modules) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackComp f g).hom.app M).app ⊤
      (Scheme.Hom.pullbackSections f ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ ⊤)
        (Scheme.Hom.pullbackSections g M ⊤ s)) =
      Scheme.Hom.pullbackSections (f ≫ g) M ⊤ s := by
  have hinv := Scheme.Hom.pullbackSections_comp (g := g) (M := M) (U := ⊤) (f := f) s
  -- `(f ≫ g) ⁻¹ᵁ ⊤` is definitionally `⊤`.
  have happly :=
    congrArg (((Scheme.Modules.pullbackComp f g).hom.app M).app ⊤) hinv.symm
  have hid := congrArg
    (fun (φ : (Scheme.Modules.pullback (f ≫ g)).obj M ⟶
        (Scheme.Modules.pullback (f ≫ g)).obj M) =>
      φ.app ⊤ (Scheme.Hom.pullbackSections (f ≫ g) M ⊤ s))
    ((Scheme.Modules.pullbackComp f g).app M).inv_hom_id
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at hid
  exact happly.trans hid

set_option linter.unusedSectionVars false

/-- On the standard chart, the stalkwise tautological submodule pulls back to the
quasicoherent sheaf of the universal kernel. -/
@[blueprint "grassmannian_chart_pullback_iso_tilde_kernel"]
theorem grassmannianChartPullback_iso_tildeKernel
    (sub : SheafOfModules.Submodule T)
    (stalkMap :
      letI : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
      ∀ x : Gr, ((Gr).presheaf.stalk x ⊗[𝕜] V) →ₗ[(Gr).presheaf.stalk x] (T).presheaf.stalk x)
    (hStalkMap :
      letI : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
      ∀ (x : Gr) (v : V), stalkMap x (1 ⊗ₜ[𝕜] v) =
        (T).presheaf.germ (p ⁻¹ᵁ ⊤) x trivial
          ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v)))
    (hsub :
      letI : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
      ∀ U : (Gr).Opensᵒᵖ, sub.toSubmodule.obj U =
        ⨅ x : U.unop, Submodule.comap ((T).germₗ x)
          ((Submodule.map (stalkMap x.1)
            ((Module.Grassmannian.schemeHomEquiv 𝕜 V (Module.finrank 𝕜 V - 2) ((Gr).presheaf.stalk x.1)).symm
              ⟨(Gr).fromSpecStalk x.1, (Gr).fromSpecStalk_comp_over (k := 𝕜) x.1⟩).toSubmodule
            ).restrictScalars Γ(Gr, U.unop)))
    (a : Fin (Module.finrank 𝕜 V - 2) → V) :
    Nonempty ((Scheme.Modules.pullback (Module.Grassmannian.chartι 𝕜 a)).obj
        sub.toSheafOfModules ≅
      tilde (ModuleCat.of (CommRingCat.of (ChartAlgebra 𝕜 a))
        (LinearMap.ker
          ((ChartAlgebra.universalLinearMap 𝕜 a).liftBaseChange (ChartAlgebra 𝕜 a))))) := by
  let A := ChartAlgebra 𝕜 a
  let ι := chartι 𝕜 a
  let φ : CommRingCat.of 𝕜 ⟶ CommRingCat.of A :=
    CommRingCat.ofHom (algebraMap 𝕜 A)
  let eT :
      (Scheme.Modules.pullback ι).obj T ≅
        tilde (ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)) :=
    (Scheme.Modules.pullbackComp ι p).app (tilde V₀) ≪≫
      (Scheme.Modules.pullbackCongr (chartι_toSpec a)).app (tilde V₀) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).app V₀ ≪≫
      (tilde.functor (R := CommRingCat.of A)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := A) V₀)
  have heT_apply : ∀ v : V,
      eT.hom.app ⊤ (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
        ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v))) =
      (tilde.toOpen (ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)) ⊤).hom
        ((1 : A) ⊗ₜ[𝕜] v) := by
    intro v
    let s := (tilde.toOpen V₀ ⊤).hom v
    let s' := Scheme.Hom.pullbackSections p (tilde V₀) ⊤ s
    have hLE :
        Scheme.Hom.pullbackSectionsLE ι T (p ⁻¹ᵁ ⊤) ⊤ le_top s' =
        Scheme.Hom.pullbackSections ι T (p ⁻¹ᵁ ⊤) s' :=
      pullbackSectionsLE_top ι T s' le_top
    have hcomp :
        ((Scheme.Modules.pullbackComp ι p).hom.app (tilde V₀)).app ⊤
          (Scheme.Hom.pullbackSections ι T (p ⁻¹ᵁ ⊤) s') =
        Scheme.Hom.pullbackSections (ι ≫ p) (tilde V₀) ⊤ s :=
      pullbackComp_hom_app_pullbackSections ι p (tilde V₀) s
    have hcongr :
        ((Scheme.Modules.pullbackCongr (chartι_toSpec a)).hom.app (tilde V₀)).app ⊤
          (Scheme.Hom.pullbackSections (ι ≫ p) (tilde V₀) ⊤ s) =
        Scheme.Hom.pullbackSections (Spec.map φ) (tilde V₀) ⊤ s := by
      have hL :
          Scheme.Hom.pullbackSections (ι ≫ p) (tilde V₀) ⊤ s =
            Scheme.Hom.pullbackSectionsLE (ι ≫ p) (tilde V₀) ⊤ ⊤ le_top s :=
        (pullbackSectionsLE_top (ι ≫ p) (tilde V₀) s le_top).symm
      have hR :
          Scheme.Hom.pullbackSectionsLE (Spec.map φ) (tilde V₀) ⊤ ⊤ le_top s =
            Scheme.Hom.pullbackSections (Spec.map φ) (tilde V₀) ⊤ s :=
        pullbackSectionsLE_top (Spec.map φ) (tilde V₀) s le_top
      rw [hL]
      exact (Scheme.Hom.pullbackSectionsLE_congr (g := ι ≫ p) (M := tilde V₀) (U := ⊤)
        (V := ⊤) (hV := le_top) (chartι_toSpec a) s).trans hR
    have h2 :
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).hom.app V₀).app ⊤
          (Scheme.Hom.pullbackSections (Spec.map φ) (tilde V₀) ⊤ s) =
          (tilde.toOpen ((ModuleCat.extendScalars φ.hom).obj V₀) ⊤)
            ((1 : A) ⊗ₜ[𝕜, φ.hom] v) := by
      have hs_unit :
          Scheme.Hom.pullbackSections (Spec.map φ) (tilde V₀) ⊤ s =
            ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
              (tilde V₀)).app ⊤ s :=
        Scheme.Hom.pullbackSections_apply (Spec.map φ) (tilde V₀) ⊤ s
      rw [hs_unit]
      exact TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso_hom_app_unit_toOpen φ V₀ v
    have h3 :
        (tilde.map (ModuleCat.extendScalarsAlgebraMapIso (S := A) V₀).hom).app ⊤
          (tilde.toOpen ((ModuleCat.extendScalars φ.hom).obj V₀) ⊤
            ((1 : A) ⊗ₜ[𝕜, φ.hom] v)) =
          (tilde.toOpen (ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)) ⊤).hom
            ((1 : A) ⊗ₜ[𝕜] v) := by
      let t : (ModuleCat.extendScalars φ.hom).obj V₀ := (1 : A) ⊗ₜ[𝕜, φ.hom] v
      have hmap := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen
        (ModuleCat.extendScalarsAlgebraMapIso (S := A) V₀).hom ⊤ t
      have htmul :
          (ModuleCat.extendScalarsAlgebraMapIso (S := A) V₀).hom t = (1 : A) ⊗ₜ[𝕜] v :=
        ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (S := A) V₀ (1 : A) v
      exact hmap.trans (congrArg (fun m =>
        (tilde.toOpen (ModuleCat.of (CommRingCat.of A) (A ⊗[𝕜] V)) ⊤).hom m) htmul)
    -- Evaluate `eT.hom` by applying the four comparisons in turn.
    let rest₁ :=
      (Scheme.Modules.pullbackCongr (chartι_toSpec a)).app (tilde V₀) ≪≫
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).app V₀ ≪≫
          (tilde.functor (R := CommRingCat.of A)).mapIso
            (ModuleCat.extendScalarsAlgebraMapIso (S := A) V₀))
    have heT :
        eT =
          (Scheme.Modules.pullbackComp ι p).app (tilde V₀) ≪≫ rest₁ :=
      rfl
    have happ0 :=
      Scheme.Modules.Hom.comp_app
        ((Scheme.Modules.pullbackComp ι p).hom.app (tilde V₀)) rest₁.hom (U := ⊤)
    have hx0 :
        eT.hom.app ⊤ (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
          ((p).pullbackSections (tilde V₀) ⊤ s)) =
          rest₁.hom.app ⊤
            (((Scheme.Modules.pullbackComp ι p).hom.app (tilde V₀)).app ⊤
              (ι.pullbackSectionsLE T (p ⁻¹ᵁ ⊤) ⊤ le_top
                ((p).pullbackSections (tilde V₀) ⊤ s))) := by
      rw [heT, Iso.trans_hom]
      exact ConcreteCategory.congr_hom happ0 _
    rw [hx0, hLE, hcomp]
    let rest₂ :=
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).app V₀ ≪≫
        (tilde.functor (R := CommRingCat.of A)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := A) V₀)
    have happ1 :=
      Scheme.Modules.Hom.comp_app
        ((Scheme.Modules.pullbackCongr (chartι_toSpec a)).hom.app (tilde V₀)) rest₂.hom (U := ⊤)
    have hx1 :
        rest₁.hom.app ⊤ (Scheme.Hom.pullbackSections (ι ≫ p) (tilde V₀) ⊤ s) =
          rest₂.hom.app ⊤
            (((Scheme.Modules.pullbackCongr (chartι_toSpec a)).hom.app (tilde V₀)).app ⊤
              (Scheme.Hom.pullbackSections (ι ≫ p) (tilde V₀) ⊤ s)) := by
      have : rest₁.hom =
          ((Scheme.Modules.pullbackCongr (chartι_toSpec a)).app (tilde V₀)).hom ≫ rest₂.hom :=
        rfl
      rw [this]
      exact ConcreteCategory.congr_hom happ1 _
    rw [hx1, hcongr]
    have happ2 :=
      Scheme.Modules.Hom.comp_app
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).hom.app V₀)
        (tilde.map (ModuleCat.extendScalarsAlgebraMapIso (S := A) V₀).hom) (U := ⊤)
    have hx2 :
        rest₂.hom.app ⊤ (Scheme.Hom.pullbackSections (Spec.map φ) (tilde V₀) ⊤ s) =
          (tilde.map (ModuleCat.extendScalarsAlgebraMapIso (S := A) V₀).hom).app ⊤
            (((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).hom.app V₀).app ⊤
              (Scheme.Hom.pullbackSections (Spec.map φ) (tilde V₀) ⊤ s)) := by
      have : rest₂.hom =
          ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).app V₀).hom ≫
            tilde.map (ModuleCat.extendScalarsAlgebraMapIso (S := A) V₀).hom :=
        rfl
      rw [this]
      exact ConcreteCategory.congr_hom happ2 _
    rw [hx2, h2, h3]
  obtain ⟨eSub, _⟩ :=
    tautologicalGrassmannian_chart_pullback 𝕜 V (Module.finrank 𝕜 V - 2)
      sub stalkMap hStalkMap hsub a eT heT_apply
  let N_univ := (chartHomEquiv 𝕜 a A (AlgHom.id 𝕜 A)).val
  have hker : N_univ.toSubmodule =
      LinearMap.ker ((ChartAlgebra.universalLinearMap 𝕜 a).liftBaseChange A) := by
    rw [toSubmodule_chartHomEquiv_apply]
    refine congrArg LinearMap.ker ?_
    -- The identity algebra map acts trivially on the coordinates of the universal map.
    have hψ :
        ((AlgHom.id 𝕜 A).toLinearMap.compLeft (Fin (Module.finrank 𝕜 V - 2)) ∘ₗ
          ChartAlgebra.universalLinearMap 𝕜 a) =
        ChartAlgebra.universalLinearMap 𝕜 a := by
      ext m j
      simp
    rw [hψ]
  let eKer :
      ModuleCat.of (CommRingCat.of A) N_univ.toSubmodule ≅
        ModuleCat.of (CommRingCat.of A)
          (LinearMap.ker ((ChartAlgebra.universalLinearMap 𝕜 a).liftBaseChange A)) :=
    { hom := ModuleCat.ofHom (LinearEquiv.ofEq _ _ hker).toLinearMap
      inv := ModuleCat.ofHom (LinearEquiv.ofEq _ _ hker).symm.toLinearMap
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun t =>
        (LinearEquiv.ofEq _ _ hker).symm_apply_apply t)
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun t =>
        (LinearEquiv.ofEq _ _ hker).apply_symm_apply t) }
  exact ⟨eSub ≪≫ (tilde.functor (R := CommRingCat.of A)).mapIso eKer⟩


end HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
