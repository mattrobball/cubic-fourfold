module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_etale_global_sections.implementation
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.Modules.FreeSectionsBaseChange
import TauCeti.LinearAlgebra.TensorProduct.Tower

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Step of `sections_from_frame`: if the pullback of `F` at a chart point is trivialized of
rank `ρ`, then a basis of the module there transports along any morphism of test objects into
that point. -/
@[blueprint "sections_from_frame_transport"]
theorem sections_from_frame_transport {Y : StackInGroupoids.{u}} (F : StackFiniteLocallyFreeModule Y)
    (ρ : ℕ)
    (U₀ : Scheme.{u}) (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι)
    (j : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements)
    (hTriv : Nonempty (F.pullback (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j) ≅
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free
        (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base (ULift (Fin ρ))))
    (x : Y.toSchPseudofunctor.CoGrothendieck)
    (φ : x ⟶ etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j)
    (b_j : Module.Basis (Fin ρ)
      ((TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj
        (op (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j)))
      (F.carrier.val.obj
        (op (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j)))) :
    ∃ b : Module.Basis (Fin ρ)
        ((TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj
          (op x))
        (F.carrier.val.obj (op x)),
      ∀ k, b k = (F.carrier.val.map φ.op).hom (b_j k) := by
  classical
  let jx := etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j
  obtain ⟨θ⟩ := hTriv
  letI : Module Γ(x.base, ⊤) (F.carrier.val.obj (op x)) :=
    inferInstanceAs (Module ↑((TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj
      (op x)) _)
  letI : Module Γ(jx.base, ⊤) (F.carrier.val.obj (op jx)) :=
    inferInstanceAs (Module ↑((TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj
      (op jx)) _)
  let eX : (F.carrier.val.obj (op x)) ≃ₗ[Γ(x.base, ⊤)]
      Γ((Scheme.Modules.pullback φ.base).obj (F.pullback jx).obj, ⊤) :=
    { toFun := ((F.pullbackIso jx).hom.app (op (Over.mk φ))).hom
      invFun := ((F.pullbackIso jx).inv.app (op (Over.mk φ))).hom
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r s => map_smul _ r s
      left_inv := fun s => congrArg (fun t => (t.app (op (Over.mk φ))).hom s)
        (F.pullbackIso jx).hom_inv_id
      right_inv := fun s => congrArg (fun t => (t.app (op (Over.mk φ))).hom s)
        (F.pullbackIso jx).inv_hom_id }
  let eJ0 : (F.carrier.val.obj (op jx)) ≃ₗ[Γ(jx.base, ⊤)]
      Γ((Scheme.Modules.pullback (𝟙 jx.base)).obj (F.pullback jx).obj, ⊤) :=
    { toFun := ((F.pullbackIso jx).hom.app (op (Over.mk (𝟙 jx)))).hom
      invFun := ((F.pullbackIso jx).inv.app (op (Over.mk (𝟙 jx)))).hom
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r s => map_smul _ r s
      left_inv := fun s => congrArg (fun t => (t.app (op (Over.mk (𝟙 jx)))).hom s)
        (F.pullbackIso jx).hom_inv_id
      right_inv := fun s => congrArg (fun t => (t.app (op (Over.mk (𝟙 jx)))).hom s)
        (F.pullbackIso jx).inv_hom_id }
  let pId : Γ((Scheme.Modules.pullback (𝟙 jx.base)).obj (F.pullback jx).obj, ⊤) ≃ₗ[Γ(jx.base, ⊤)]
      Γ((F.pullback jx).obj, ⊤) :=
    { toFun := (((Scheme.Modules.pullbackId jx.base).hom.app (F.pullback jx).obj).val.app
        (op ⊤)).hom
      invFun := (((Scheme.Modules.pullbackId jx.base).inv.app (F.pullback jx).obj).val.app
        (op ⊤)).hom
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r s => map_smul _ r s
      left_inv := fun s => congrArg
        (fun t => (t.val.app (op (⊤ : jx.base.Opens))).hom s)
        ((Scheme.Modules.pullbackId jx.base).app (F.pullback jx).obj).hom_inv_id
      right_inv := fun s => congrArg
        (fun t => (t.val.app (op (⊤ : jx.base.Opens))).hom s)
        ((Scheme.Modules.pullbackId jx.base).app (F.pullback jx).obj).inv_hom_id }
  let eJ : (F.carrier.val.obj (op jx)) ≃ₗ[Γ(jx.base, ⊤)] Γ((F.pullback jx).obj, ⊤) :=
    eJ0.trans pId
  have hcompat : ∀ m : F.carrier.val.obj (op jx),
      eX ((F.carrier.val.map φ.op).hom m) =
        φ.base.pullbackSections (F.pullback jx).obj ⊤ (eJ m) := by
    intro m
    let hOver : Over.mk φ ⟶ Over.mk (𝟙 jx) :=
      Over.homMk φ (CategoryTheory.Category.comp_id φ)
    have hnatm := PresheafOfModules.naturality_apply (F.pullbackIso jx).hom hOver.op m
    have step1 : ((F.pullbackIso jx).hom.app (op (Over.mk φ))).hom
          ((F.carrier.val.map φ.op).hom m) =
        ((F.pullback jx).obj.bigPresheaf.map
          (Over.homMk φ.base (CategoryTheory.Category.comp_id φ.base) :
            Over.mk φ.base ⟶ Over.mk (𝟙 jx.base)).op)
          (((F.pullbackIso jx).hom.app (op (Over.mk (𝟙 jx)))).hom m) := hnatm
    have hbp := Scheme.Modules.bigPresheaf_map_apply (F.pullback jx).obj
      (Over.homMk φ.base (CategoryTheory.Category.comp_id φ.base) :
        Over.mk φ.base ⟶ Over.mk (𝟙 jx.base))
      (((F.pullbackIso jx).hom.app (op (Over.mk (𝟙 jx)))).hom m)
    have hs0 : ((F.pullbackIso jx).hom.app (op (Over.mk (𝟙 jx)))).hom m =
        Scheme.Hom.pullbackSectionsLE (𝟙 jx.base) (F.pullback jx).obj ⊤ ⊤ (by simp)
          (pId (((F.pullbackIso jx).hom.app (op (Over.mk (𝟙 jx)))).hom m)) := by
      rw [Scheme.Hom.pullbackSectionsLE_top]
      apply pId.injective
      exact (Scheme.Hom.pullbackSections_id (F.pullback jx).obj ⊤
        (pId (((F.pullbackIso jx).hom.app (op (Over.mk (𝟙 jx)))).hom m))).symm
    have step2 : (F.pullback jx).obj.bigSectionsRestrict
          (Over.homMk φ.base (CategoryTheory.Category.comp_id φ.base) :
            Over.mk φ.base ⟶ Over.mk (𝟙 jx.base))
          (((F.pullbackIso jx).hom.app (op (Over.mk (𝟙 jx)))).hom m) =
        φ.base.pullbackSections (F.pullback jx).obj ⊤
          (pId (((F.pullbackIso jx).hom.app (op (Over.mk (𝟙 jx)))).hom m)) :=
      (congrArg _ hs0).trans
        ((Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE (F.pullback jx).obj
            (Over.homMk φ.base (CategoryTheory.Category.comp_id φ.base) :
              Over.mk φ.base ⟶ Over.mk (𝟙 jx.base)) ⊤ (by simp) (by simp)
            (pId (((F.pullbackIso jx).hom.app (op (Over.mk (𝟙 jx)))).hom m))).trans
          (Scheme.Hom.pullbackSectionsLE_top φ.base (F.pullback jx).obj
            (pId (((F.pullbackIso jx).hom.app (op (Over.mk (𝟙 jx)))).hom m))))
    exact step1.trans (hbp.trans step2)
  let θM : (F.pullback jx).obj ≅
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free jx.base
        (ULift (Fin ρ))).obj :=
    { hom := θ.hom.hom
      inv := θ.inv.hom
      hom_inv_id := congrArg (fun t => t.hom) θ.hom_inv_id
      inv_hom_id := congrArg (fun t => t.hom) θ.inv_hom_id }
  let hj : Γ((F.pullback jx).obj, ⊤) ≃ₗ[Γ(jx.base, ⊤)]
      Γ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free jx.base
        (ULift (Fin ρ))).obj, ⊤) :=
    { toFun := (θM.hom.val.app (op ⊤)).hom
      invFun := (θM.inv.val.app (op ⊤)).hom
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r s => map_smul _ r s
      left_inv := fun s => congrArg (fun t => (t.val.app (op (⊤ : jx.base.Opens))).hom s)
        θM.hom_inv_id
      right_inv := fun s => congrArg (fun t => (t.val.app (op (⊤ : jx.base.Opens))).hom s)
        θM.inv_hom_id }
  let θxM : (Scheme.Modules.pullback φ.base).obj (F.pullback jx).obj ≅
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free x.base
        (ULift (Fin ρ))).obj :=
    (Scheme.Modules.pullback φ.base).mapIso θM ≪≫
      Stacks.AlgebraicGeometry.schemeModulesPullbackObjFreeIso φ.base (ULift (Fin ρ))
  let hx : Γ((Scheme.Modules.pullback φ.base).obj (F.pullback jx).obj, ⊤) ≃ₗ[Γ(x.base, ⊤)]
      Γ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free x.base
        (ULift (Fin ρ))).obj, ⊤) :=
    { toFun := (θxM.hom.val.app (op ⊤)).hom
      invFun := (θxM.inv.val.app (op ⊤)).hom
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r s => map_smul _ r s
      left_inv := fun s => congrArg (fun t => (t.val.app (op (⊤ : x.base.Opens))).hom s)
        θxM.hom_inv_id
      right_inv := fun s => congrArg (fun t => (t.val.app (op (⊤ : x.base.Opens))).hom s)
        θxM.inv_hom_id }
  let fR : Γ(jx.base, ⊤) →+* Γ(x.base, ⊤) := (φ.base.app ⊤).hom
  letI : Algebra Γ(jx.base, ⊤) Γ(x.base, ⊤) := fR.toAlgebra
  let Q : Γ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free jx.base
        (ULift (Fin ρ))).obj, ⊤) →ₛₗ[(RingHom.id Γ(x.base, ⊤)).comp
        (algebraMap Γ(jx.base, ⊤) Γ(x.base, ⊤))]
      Γ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free x.base
        (ULift (Fin ρ))).obj, ⊤) :=
    { toFun := fun s => ((Stacks.AlgebraicGeometry.schemeModulesPullbackObjFreeIso φ.base
          (ULift (Fin ρ))).hom.val.app (op ⊤)).hom
        (φ.base.pullbackSections
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free jx.base
            (ULift (Fin ρ))).obj ⊤ s)
      map_add' := by
        intro a b
        rw [map_add]
        exact map_add _ _ _
      map_smul' := by
        intro r s
        rw [map_smulₛₗ]
        let hx2 : Γ((Scheme.Modules.pullback φ.base).obj
              (Stacks.AlgebraicGeometry.Scheme.Modules.free jx.base (ULift (Fin ρ))), ⊤) :=
          φ.base.pullbackSections _ ⊤ s
        exact map_smul
          ((Stacks.AlgebraicGeometry.schemeModulesPullbackObjFreeIso φ.base
            (ULift (Fin ρ))).hom.val.app (op ⊤)).hom
          (fR r) hx2 }
  have hQcompat : ∀ s : Γ((F.pullback jx).obj, ⊤),
      hx (φ.base.pullbackSections (F.pullback jx).obj ⊤ s) = Q (hj s) := by
    intro s
    have hnat := Scheme.Hom.pullbackSections_naturality φ.base (F.pullback jx).obj ⊤
      θM.hom s
    exact congrArg
      ((Stacks.AlgebraicGeometry.schemeModulesPullbackObjFreeIso φ.base
        (ULift (Fin ρ))).hom.val.app (op ⊤)).hom hnat
  have hPS : ∀ s : Γ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free jx.base
        (ULift (Fin ρ))).obj, ⊤),
      φ.base.pullbackSections
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free jx.base
            (ULift (Fin ρ))).obj ⊤ s =
        Stacks.AlgebraicGeometry.pullbackSectionHom φ.base
          (Stacks.AlgebraicGeometry.Scheme.Modules.free jx.base (ULift (Fin ρ))) ⊤ ⊤
          (by simp) s := by
    intro s
    exact (Scheme.Hom.pullbackSections_apply φ.base _ ⊤ s).trans
      ((Stacks.AlgebraicGeometry.pullbackSectionHom_apply φ.base _ ⊤ ⊤ (by simp) s).trans
        (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection_top φ.base _ (by simp) s)).symm
  have hQc : ∀ k : Fin ρ,
      Q (Stacks.AlgebraicGeometry.freeSectionsBasis jx.base ρ k) =
        Stacks.AlgebraicGeometry.freeSectionsBasis x.base ρ k := by
    intro k
    exact (congrArg
      ((Stacks.AlgebraicGeometry.schemeModulesPullbackObjFreeIso φ.base
        (ULift (Fin ρ))).hom.val.app (op ⊤)).hom
      (hPS (Stacks.AlgebraicGeometry.freeSectionsBasis jx.base ρ k))).trans
      (Stacks.AlgebraicGeometry.schemeModulesPullbackObjFreeIso_hom_pullbackSectionHom
        φ.base ρ (by simp) k)
  let Φ : TensorProduct Γ(jx.base, ⊤) Γ(x.base, ⊤)
        Γ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free jx.base
          (ULift (Fin ρ))).obj, ⊤) →ₗ[Γ(x.base, ⊤)]
      Γ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free x.base
        (ULift (Fin ρ))).obj, ⊤) :=
    Q.liftBaseChangeSemilinear
  have hΦc : ∀ k : Fin ρ,
      Φ ((Stacks.AlgebraicGeometry.freeSectionsBasis jx.base ρ).baseChange Γ(x.base, ⊤) k) =
        Stacks.AlgebraicGeometry.freeSectionsBasis x.base ρ k := by
    intro k
    rw [Module.Basis.baseChange_apply]
    show Q.liftBaseChangeSemilinear
        (TensorProduct.tmul Γ(jx.base, ⊤) (1 : Γ(x.base, ⊤))
          ((Stacks.AlgebraicGeometry.freeSectionsBasis jx.base ρ) k)) =
      (Stacks.AlgebraicGeometry.freeSectionsBasis x.base ρ) k
    exact (LinearMap.liftBaseChangeSemilinear_tmul Q (1 : Γ(x.base, ⊤))
      ((Stacks.AlgebraicGeometry.freeSectionsBasis jx.base ρ) k)).trans (by simpa using hQc k)
  have hΦbij : Function.Bijective Φ := by
    have heq : Φ =
        (((Stacks.AlgebraicGeometry.freeSectionsBasis jx.base ρ).baseChange
          Γ(x.base, ⊤)).equiv
          (Stacks.AlgebraicGeometry.freeSectionsBasis x.base ρ)
          (Equiv.refl (Fin ρ))).toLinearMap := by
      apply Module.Basis.ext (b :=
        (Stacks.AlgebraicGeometry.freeSectionsBasis jx.base ρ).baseChange Γ(x.base, ⊤))
      intro k
      exact (hΦc k).trans (Module.Basis.equiv_apply
        ((Stacks.AlgebraicGeometry.freeSectionsBasis jx.base ρ).baseChange Γ(x.base, ⊤)) k
        (Stacks.AlgebraicGeometry.freeSectionsBasis x.base ρ) (Equiv.refl (Fin ρ))).symm
    rw [heq]
    exact EquivLike.bijective
      (((Stacks.AlgebraicGeometry.freeSectionsBasis jx.base ρ).baseChange
        Γ(x.base, ⊤)).equiv (Stacks.AlgebraicGeometry.freeSectionsBasis x.base ρ)
        (Equiv.refl (Fin ρ)))
  let Φe : TensorProduct Γ(jx.base, ⊤) Γ(x.base, ⊤)
        Γ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free jx.base
          (ULift (Fin ρ))).obj, ⊤) ≃ₗ[Γ(x.base, ⊤)]
      Γ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free x.base
        (ULift (Fin ρ))).obj, ⊤) :=
    LinearEquiv.ofBijective Φ hΦbij
  let bJΓ : Module.Basis (Fin ρ) Γ(jx.base, ⊤) (F.carrier.val.obj (op jx)) :=
    b_j.mapCoeffs (RingEquiv.refl _) (fun c x => rfl)
  have hbJΓ : ∀ k : Fin ρ, bJΓ k = b_j k := fun k =>
    Module.Basis.mapCoeffs_apply _ _ _ k
  let dJ : Module.Basis (Fin ρ) Γ(jx.base, ⊤)
      Γ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free jx.base
        (ULift (Fin ρ))).obj, ⊤) :=
    bJΓ.map (eJ.trans hj)
  have hvec : ∀ k : Fin ρ,
      ((dJ.baseChange Γ(x.base, ⊤)).map Φe) k = Q (dJ k) := by
    intro k
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    show Q.liftBaseChangeSemilinear
        (TensorProduct.tmul Γ(jx.base, ⊤) (1 : Γ(x.base, ⊤)) (dJ k)) = Q (dJ k)
    exact (LinearMap.liftBaseChangeSemilinear_tmul Q (1 : Γ(x.base, ⊤)) (dJ k)).trans
      (by simp)
  have hfinal : ∀ k : Fin ρ,
      (hx.symm.trans eX.symm) (((dJ.baseChange Γ(x.base, ⊤)).map Φe) k) =
        (F.carrier.val.map φ.op).hom (b_j k) := by
    intro k
    have hdJ : dJ k = hj (eJ (b_j k)) := by
      show hj (eJ (bJΓ k)) = hj (eJ (b_j k))
      rw [hbJΓ k]
    rw [hvec k, hdJ, ← hQcompat (eJ (b_j k)), LinearEquiv.trans_apply,
      ← hcompat (b_j k)]
    simp only [LinearEquiv.symm_apply_apply]
    exact eX.symm_apply_apply _
  refine ⟨(((dJ.baseChange Γ(x.base, ⊤)).map Φe).map
    (hx.symm.trans eX.symm)), fun k => ?_⟩
  show (hx.symm.trans eX.symm) (((dJ.baseChange Γ(x.base, ⊤)).map Φe) k) =
    (F.carrier.val.map φ.op).hom (b_j k)
  exact hfinal k

end HodgeAtoms.Stack
