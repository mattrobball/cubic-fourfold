module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.equational_flat_transport
import Mathlib.LinearAlgebra.TensorProduct.Vanishing
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import Mathlib.CategoryTheory.Topos.Sheaf
import TauCeti.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda
import TauCeti.Algebra.Category.ModuleCat.Presheaf.FreeYoneda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.equational_flat_transport_public.internalPowZero

@[expose] public section

open CategoryTheory
open MonoidalCategory TensorProduct
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

section Helpers

variable {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}

/-- Equational criterion for flatness of a sheaf of modules on a site (Stacks Project
Modules on Sites Lemma 08FC condition (2)): every finite linear relation among sections
over an object `U` locally factors through a matrix annihilating the coefficients. -/
def EquationalFlat (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R)) : Prop :=
  ∀ (U : C) (n : ℕ) (a : Fin n → R.obj.obj (Opposite.op U))
    (s : Fin n → M.val.obj (Opposite.op U)),
    (∑ i, a i • s i = 0) →
    ({ arrows := fun V g =>
        ∃ (m : ℕ) (b : Fin n → Fin m → R.obj.obj (Opposite.op V))
          (t : Fin m → M.val.obj (Opposite.op V)),
          (∀ i, (M.val.map g.op (s i) : M.val.obj (Opposite.op V)) = ∑ k, b i k • t k) ∧
          (∀ k, ∑ i, R.obj.map g.op (a i) * b i k = 0)
       downward_closed := by
         rintro V W g ⟨m, b, t, hs, ha⟩ h
         refine ⟨m, fun i k => R.obj.map h.op (b i k),
           fun k => (M.val.map h.op (t k) : M.val.obj (Opposite.op W)), ?_, ?_⟩
         · intro i
           rw [op_comp, PresheafOfModules.map_comp_apply, hs i, map_sum]
           refine Finset.sum_congr rfl fun k _ => ?_
           exact M.val.map_smul h.op (b i k) (t k)
         · intro k
           have hk := congrArg (R.obj.map h.op) (ha k)
           simpa [op_comp, Functor.map_comp, map_sum, map_mul] using hk } : Sieve U) ∈ J U

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Every flat sheaf of modules satisfies the equational criterion for flatness
(Stacks Project Modules on Sites Lemma 08FC, implication (1) to (2)). -/
theorem equationalFlat_of_flat (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R)) (hM : Flat R M) :
    EquationalFlat R M := by
  have : HasSheafify J (Type w) := inferInstance
  have : HasSheafify J AddCommGrpCat.{w} := inferInstance
  have : Abelian (SheafOfModules.{w} (ringCatSheaf R)) := inferInstance
  have : Limits.PreservesFiniteLimits
      (PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)) := inferInstance
  have : Limits.PreservesFiniteLimits (tensorLeft M) := hM.1
  intro U n a s has
  let R₀ := (ringCatSheaf R).obj
  let sh := PresheafOfModules.sheafification.{w} (𝟙 R₀)
  let Fn : Cᵒᵖ ⥤ Type w :=
    { obj := fun V => ULift.{w} (Fin n) × (V.unop ⟶ U)
      map := fun f => TypeCat.ofHom fun x => ⟨x.1, f.unop ≫ x.2⟩
      map_id := fun V => by
        apply ConcreteCategory.hom_ext
        rintro ⟨i, g⟩
        exact Prod.ext rfl (Category.id_comp g)
      map_comp := fun f₁ f₂ => by
        apply ConcreteCategory.hom_ext
        rintro ⟨i, g⟩
        exact Prod.ext rfl (Category.assoc f₂.unop f₁.unop g) }
  let Pn : PresheafOfModules.{w} R₀ := (PresheafOfModules.free R₀).obj Fn
  let P : PresheafOfModules.{w} R₀ := (PresheafOfModules.free R₀).obj (yoneda.obj U)
  let α_nat : Fn ⟶ (PresheafOfModules.toPresheaf R₀).obj P ⋙ forget AddCommGrpCat.{w} :=
    { app := fun V => TypeCat.ofHom fun x =>
        (R₀.map x.2.op (a x.1.down) : R₀.obj V) • (ModuleCat.freeMk x.2 : P.obj V)
      naturality := fun {V₁ V₂} f => by
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨i⟩, g⟩
        symm
        change P.map f ((R₀.map g.op (a i) : R₀.obj V₁) • (ModuleCat.freeMk g : P.obj V₁)) =
          (R₀.map (f.unop ≫ g).op (a i) : R₀.obj V₂) • (ModuleCat.freeMk (f.unop ≫ g) : P.obj V₂)
        refine (P.map_smul f (R₀.map g.op (a i)) (ModuleCat.freeMk g : P.obj V₁)).trans ?_
        have hf : P.map f (ModuleCat.freeMk g : P.obj V₁) = ModuleCat.freeMk (f.unop ≫ g) :=
          TauCeti.PresheafOfModules.freeObj_yoneda_map_freeMk f g
        rw [hf]
        change (R₀.map f (R₀.map g.op (a i)) : R₀.obj V₂) • (ModuleCat.freeMk (f.unop ≫ g) : P.obj V₂) =
          (R₀.map (f.unop ≫ g).op (a i) : R₀.obj V₂) • (ModuleCat.freeMk (f.unop ≫ g) : P.obj V₂)
        rw [op_comp, Functor.map_comp]
        rfl }
  let α : Pn ⟶ P := PresheafOfModules.freeHomEquiv.symm α_nat
  have hα_freeMk : ∀ (V : Cᵒᵖ) (i : Fin n) (g : V.unop ⟶ U),
      α.app V (ModuleCat.freeMk ⟨ULift.up i, g⟩) =
        (R₀.map g.op (a i) : R₀.obj V) • (ModuleCat.freeMk g : P.obj V) := fun V i g => by
    exact ModuleCat.freeDesc_apply _ _
  let Kpre : PresheafOfModules.{w} R₀ := Limits.kernel α
  let ι : Kpre ⟶ Pn := Limits.kernel.ι α
  let e (Q : PresheafOfModules.{w} R₀) : sh.obj (M.val ⊗ Q) ≅ M ⊗ sh.obj Q :=
    (Functor.Monoidal.μIso sh M.val Q).symm ≪≫
      ((TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) M) ⊗ᵢ Iso.refl (sh.obj Q))
  have he_nat : ∀ {Q₁ Q₂ : PresheafOfModules.{w} R₀} (φ : Q₁ ⟶ Q₂),
      sh.map (M.val ◁ φ) ≫ (e Q₂).hom = (e Q₁).hom ≫ (M ◁ sh.map φ) := by
    intro Q₁ Q₂ φ
    simp only [e, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      Functor.Monoidal.μIso_inv, Category.assoc]
    rw [← Functor.OplaxMonoidal.δ_natural_right_assoc sh M.val φ]
    congr 1
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  let η (Q : PresheafOfModules.{w} R₀) : M.val ⊗ Q ⟶ (M ⊗ sh.obj Q).val :=
    (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app (M.val ⊗ Q) ≫
      (SheafOfModules.forget (ringCatSheaf R)).map (e Q).hom
  have hη_nat : ∀ {Q₁ Q₂ : PresheafOfModules.{w} R₀} (φ : Q₁ ⟶ Q₂),
      η Q₁ ≫ (M ◁ sh.map φ).val = (M.val ◁ φ) ≫ η Q₂ := by
    intro Q₁ Q₂ φ
    change ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app (M.val ⊗ Q₁) ≫
        (SheafOfModules.forget (ringCatSheaf R)).map (e Q₁).hom) ≫
        (SheafOfModules.forget (ringCatSheaf R)).map (M ◁ sh.map φ) =
      (M.val ◁ φ) ≫ (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app (M.val ⊗ Q₂) ≫
        (SheafOfModules.forget (ringCatSheaf R)).map (e Q₂).hom
    rw [Category.assoc, ← Functor.map_comp, ← he_nat φ, Functor.map_comp, ← Category.assoc]
    have hnat := ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.naturality
      (M.val ◁ φ)).symm
    exact congrArg (· ≫ (SheafOfModules.forget (ringCatSheaf R)).map (e Q₂).hom) hnat
  have hW_unit : ∀ (Q : PresheafOfModules.{w} R₀),
      (J.W (A := AddCommGrpCat.{w})) ((PresheafOfModules.toPresheaf R₀).map
        ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app Q)) := by
    intro Q
    change ((J.W (A := AddCommGrpCat.{w})).inverseImage (PresheafOfModules.toPresheaf R₀))
        ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app Q)
    rw [PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms (𝟙 R₀)]
    rw [MorphismProperty.inverseImage_iff, MorphismProperty.isomorphisms.iff]
    have htri := (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).left_triangle_components Q
    have hcounit : IsIso ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).counit.app
        (sh.obj Q)) := by
      rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app]
      exact Iso.isIso_hom _
    have hcomp : IsIso (sh.map ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app Q) ≫
        (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).counit.app (sh.obj Q)) := by
      rw [htri]
      infer_instance
    exact IsIso.of_isIso_comp_right
      (sh.map ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app Q))
      ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).counit.app (sh.obj Q))
  have hη_surj : ∀ (Q : PresheafOfModules.{w} R₀),
      Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R₀).map (η Q)) := by
    intro Q
    let f₁ := (PresheafOfModules.toPresheaf R₀).map
        ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app (M.val ⊗ Q))
    let f₂ := (PresheafOfModules.toPresheaf R₀).map
        ((SheafOfModules.forget (ringCatSheaf R)).map (e Q).hom)
    have h1 : (PresheafOfModules.toPresheaf R₀).map (η Q) = f₁ ≫ f₂ := by
      dsimp only [η, f₁, f₂]
      exact Functor.map_comp _ _ _
    rw [h1]
    have : Presheaf.IsLocallySurjective J f₁ := (hW_unit (M.val ⊗ Q)).isLocallySurjective
    have : IsIso f₂ := by
      dsimp only [f₂]
      have : IsIso (e Q).hom := Iso.isIso_hom (e Q)
      infer_instance
    have : Presheaf.IsLocallySurjective J f₂ := Presheaf.isLocallySurjective_of_iso J f₂
    exact Presheaf.isLocallySurjective_comp J f₁ f₂
  have hη_inj : ∀ (Q : PresheafOfModules.{w} R₀),
      Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R₀).map (η Q)) := by
    intro Q
    let f₁ := (PresheafOfModules.toPresheaf R₀).map
        ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app (M.val ⊗ Q))
    let f₂ := (PresheafOfModules.toPresheaf R₀).map
        ((SheafOfModules.forget (ringCatSheaf R)).map (e Q).hom)
    have h1 : (PresheafOfModules.toPresheaf R₀).map (η Q) = f₁ ≫ f₂ := by
      dsimp only [η, f₁, f₂]
      exact Functor.map_comp _ _ _
    rw [h1]
    have : Presheaf.IsLocallyInjective J f₁ := (hW_unit (M.val ⊗ Q)).isLocallyInjective
    have : IsIso f₂ := by
      dsimp only [f₂]
      have : IsIso (e Q).hom := Iso.isIso_hom (e Q)
      infer_instance
    exact Presheaf.isLocallyInjective_comp J f₁ f₂
  let x₀ : (M.val ⊗ Pn).obj (Opposite.op U) :=
    ∑ i : Fin n, (s i : M.val.obj (Opposite.op U)) ⊗ₜ[R.obj.obj (Opposite.op U)]
      (ModuleCat.freeMk ⟨ULift.up i, 𝟙 U⟩ : Pn.obj (Opposite.op U))
  have hx₀_zero : (M.val ◁ α).app (Opposite.op U) x₀ = 0 := by
    let αU : Pn.obj (Opposite.op U) →ₗ[R.obj.obj (Opposite.op U)] P.obj (Opposite.op U) :=
      (α.app (Opposite.op U)).hom
    have hterm : ∀ i : Fin n,
        LinearMap.lTensor (M.val.obj (Opposite.op U)) αU
          ((s i : M.val.obj (Opposite.op U)) ⊗ₜ[R.obj.obj (Opposite.op U)]
            (ModuleCat.freeMk ⟨ULift.up i, 𝟙 U⟩ : Pn.obj (Opposite.op U))) =
        (a i • s i : M.val.obj (Opposite.op U)) ⊗ₜ[R.obj.obj (Opposite.op U)]
          (ModuleCat.freeMk (𝟙 U) : P.obj (Opposite.op U)) := by
      intro i
      refine (LinearMap.lTensor_tmul (M.val.obj (Opposite.op U)) αU (s i) _).trans ?_
      have hαi : αU (ModuleCat.freeMk ⟨ULift.up i, 𝟙 U⟩ : Pn.obj (Opposite.op U)) =
          a i • (ModuleCat.freeMk (𝟙 U) : P.obj (Opposite.op U)) := by
        have h := hα_freeMk (Opposite.op U) i (𝟙 U)
        rw [op_id, Functor.map_id] at h
        exact h
      rw [hαi]
      have h1 : (s i : M.val.obj (Opposite.op U)) ⊗ₜ[R.obj.obj (Opposite.op U)]
            (a i • (ModuleCat.freeMk (𝟙 U) : P.obj (Opposite.op U))) =
          a i • ((s i : M.val.obj (Opposite.op U)) ⊗ₜ[R.obj.obj (Opposite.op U)]
            (ModuleCat.freeMk (𝟙 U) : P.obj (Opposite.op U))) :=
        (TensorProduct.mk (R.obj.obj (Opposite.op U)) (M.val.obj (Opposite.op U))
          (P.obj (Opposite.op U)) (s i)).map_smul (a i) (ModuleCat.freeMk (𝟙 U))
      have h2 : (a i • s i : M.val.obj (Opposite.op U)) ⊗ₜ[R.obj.obj (Opposite.op U)]
            (ModuleCat.freeMk (𝟙 U) : P.obj (Opposite.op U)) =
          a i • ((s i : M.val.obj (Opposite.op U)) ⊗ₜ[R.obj.obj (Opposite.op U)]
            (ModuleCat.freeMk (𝟙 U) : P.obj (Opposite.op U))) :=
        LinearMap.congr_fun ((TensorProduct.mk (R.obj.obj (Opposite.op U))
          (M.val.obj (Opposite.op U)) (P.obj (Opposite.op U))).map_smul (a i) (s i))
          (ModuleCat.freeMk (𝟙 U))
      exact h1.trans h2.symm
    have hsum : LinearMap.lTensor (M.val.obj (Opposite.op U)) αU
        (∑ i : Fin n, (s i : M.val.obj (Opposite.op U)) ⊗ₜ[R.obj.obj (Opposite.op U)]
          (ModuleCat.freeMk ⟨ULift.up i, 𝟙 U⟩ : Pn.obj (Opposite.op U))) = 0 := by
      rw [map_sum]
      simp_rw [hterm]
      exact (TensorProduct.sum_tmul (R := R.obj.obj (Opposite.op U)) (Finset.univ)
        (fun i => a i • s i) _).symm.trans (by rw [has, TensorProduct.zero_tmul]; rfl)
    exact hsum
  let x : (M ⊗ sh.obj Pn).val.obj (Opposite.op U) := (η Pn).app (Opposite.op U) x₀
  have hx_zero : (M ◁ sh.map α).val.app (Opposite.op U) x = 0 := by
    have hn := congrArg (fun φ => φ.app (Opposite.op U) x₀) (hη_nat α)
    change (M ◁ sh.map α).val.app (Opposite.op U) ((η Pn).app (Opposite.op U) x₀) =
      (η P).app (Opposite.op U) ((M.val ◁ α).app (Opposite.op U) x₀) at hn
    rw [hn, hx₀_zero, map_zero]
  let F_sh_M := sh ⋙ tensorLeft M
  have : Limits.PreservesFiniteLimits F_sh_M := inferInstance
  let hLim := Limits.isLimitForkMapOfIsLimit F_sh_M _ (Limits.kernelIsKernel α)
  let fx : (SheafOfModules.freeYonedaFunctor (ringCatSheaf R)).obj U ⟶ M ⊗ sh.obj Pn :=
    (SheafOfModules.freeYonedaEquiv (ringCatSheaf R) U (M ⊗ sh.obj Pn)).symm x
  have hfx_zero : fx ≫ (M ◁ sh.map α) = 0 := by
    apply (SheafOfModules.freeYonedaEquiv (ringCatSheaf R) U (M ⊗ sh.obj P)).injective
    rw [SheafOfModules.freeYonedaEquiv_comp, Equiv.apply_symm_apply, hx_zero]
    rw [← Limits.comp_zero (f := (0 : (SheafOfModules.freeYonedaFunctor (ringCatSheaf R)).obj U ⟶ M ⊗ sh.obj P)),
      SheafOfModules.freeYonedaEquiv_comp]
    rfl
  let cFork : Limits.Fork (F_sh_M.map α) (F_sh_M.map (0 : Pn ⟶ P)) :=
    Limits.Fork.ofι fx (by
      change fx ≫ (M ◁ sh.map α) = fx ≫ (M ◁ sh.map (0 : Pn ⟶ P))
      rw [hfx_zero, Functor.map_zero, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero])
  let fy : (SheafOfModules.freeYonedaFunctor (ringCatSheaf R)).obj U ⟶ M ⊗ sh.obj Kpre :=
    hLim.lift cFork
  have hfy : fy ≫ (M ◁ sh.map ι) = fx := hLim.fac cFork Limits.WalkingParallelPair.zero
  let y : (M ⊗ sh.obj Kpre).val.obj (Opposite.op U) :=
    SheafOfModules.freeYonedaEquiv (ringCatSheaf R) U (M ⊗ sh.obj Kpre) fy
  have hy : (M ◁ sh.map ι).val.app (Opposite.op U) y = x := by
    have h := congrArg (SheafOfModules.freeYonedaEquiv (ringCatSheaf R) U (M ⊗ sh.obj Pn)) hfy
    simpa [y, fx] using h
  have : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R₀).map (η Kpre)) :=
    hη_surj Kpre
  have : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R₀).map (η Pn)) :=
    hη_inj Pn
  have hS₁ := Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf R₀).map (η Kpre)) y
  refine J.transitive hS₁ _ fun V g hg => ?_
  rcases hg with ⟨y0, hy0⟩
  change (η Kpre).app (Opposite.op V) y0 = (M ⊗ sh.obj Kpre).val.map g.op y at hy0
  have hη_eq : (η Pn).app (Opposite.op V) ((M.val ◁ ι).app (Opposite.op V) y0) =
      (η Pn).app (Opposite.op V) ((M.val ⊗ Pn).map g.op x₀) := by
    have hn₁ := congrArg (fun φ => φ.app (Opposite.op V) y0) (hη_nat ι)
    change (M ◁ sh.map ι).val.app (Opposite.op V) ((η Kpre).app (Opposite.op V) y0) =
      (η Pn).app (Opposite.op V) ((M.val ◁ ι).app (Opposite.op V) y0) at hn₁
    rw [← hn₁, hy0]
    exact (PresheafOfModules.naturality_apply (M ◁ sh.map ι).val g.op y).trans
      ((congrArg ((M ⊗ sh.obj Pn).val.map g.op) hy).trans
        (PresheafOfModules.naturality_apply (η Pn) g.op x₀).symm)
  have hS₂ := Presheaf.equalizerSieve_mem J ((PresheafOfModules.toPresheaf R₀).map (η Pn)) _ _ hη_eq
  refine J.superset_covering ?_ hS₂
  intro W h hh
  change (M.val ⊗ Pn).map h.op ((M.val ◁ ι).app (Opposite.op V) y0) =
    (M.val ⊗ Pn).map h.op ((M.val ⊗ Pn).map g.op x₀) at hh
  let y1 : (M.val ⊗ Kpre).obj (Opposite.op W) := (M.val ⊗ Kpre).map h.op y0
  obtain ⟨S_fin, hS_fin⟩ := TensorProduct.exists_finset y1
  let eFin := Fintype.equivFin S_fin
  let m := Fintype.card S_fin
  let t : Fin m → M.val.obj (Opposite.op W) := fun k => (eFin.symm k).1.1
  let κ : Fin m → Kpre.obj (Opposite.op W) := fun k => (eFin.symm k).1.2
  have hy1_sum : y1 = ∑ k : Fin m, t k ⊗ₜ[R.obj.obj (Opposite.op W)] κ k := by
    rw [hS_fin, ← Finset.sum_attach S_fin]
    exact (Fintype.sum_equiv eFin.symm _ _ (fun _ => rfl)).symm
  have hEqW : ∑ k : Fin m, t k ⊗ₜ[R.obj.obj (Opposite.op W)] (ι.app (Opposite.op W) (κ k)) =
      ∑ i : Fin n, (M.val.map (h ≫ g).op (s i) : M.val.obj (Opposite.op W)) ⊗ₜ[R.obj.obj (Opposite.op W)]
        (ModuleCat.freeMk ⟨ULift.up i, h ≫ g⟩ : Pn.obj (Opposite.op W)) := by
    have hL : (M.val ⊗ Pn).map h.op ((M.val ◁ ι).app (Opposite.op V) y0) =
        ∑ k : Fin m, t k ⊗ₜ[R.obj.obj (Opposite.op W)] (ι.app (Opposite.op W) (κ k)) := by
      rw [← PresheafOfModules.naturality_apply (M.val ◁ ι) h.op y0]
      change LinearMap.lTensor (M.val.obj (Opposite.op W)) (ι.app (Opposite.op W)).hom y1 = _
      rw [hy1_sum, map_sum]
      rfl
    have hR : (M.val ⊗ Pn).map h.op ((M.val ⊗ Pn).map g.op x₀) =
        ∑ i : Fin n, (M.val.map (h ≫ g).op (s i) : M.val.obj (Opposite.op W)) ⊗ₜ[R.obj.obj (Opposite.op W)]
          (ModuleCat.freeMk ⟨ULift.up i, h ≫ g⟩ : Pn.obj (Opposite.op W)) := by
      rw [← PresheafOfModules.map_comp_apply, ← op_comp]
      have hmap : ((M.val ⊗ Pn).map (h ≫ g).op).hom x₀ =
          ∑ i : Fin n, ((M.val ⊗ Pn).map (h ≫ g).op).hom
            ((s i : M.val.obj (Opposite.op U)) ⊗ₜ[R.obj.obj (Opposite.op U)]
              (ModuleCat.freeMk ⟨ULift.up i, 𝟙 U⟩ : Pn.obj (Opposite.op U)) :
              (M.val ⊗ Pn).obj (Opposite.op U)) :=
        map_sum ((M.val ⊗ Pn).map (h ≫ g).op).hom _ _
      refine hmap.trans (Finset.sum_congr rfl fun i _ => ?_)
      change (M.val.map (h ≫ g).op (s i) : M.val.obj (Opposite.op W)) ⊗ₜ[R.obj.obj (Opposite.op W)]
          (Pn.map (h ≫ g).op (ModuleCat.freeMk ⟨ULift.up i, 𝟙 U⟩)) = _
      have hfm : Pn.map (h ≫ g).op (ModuleCat.freeMk ⟨ULift.up i, 𝟙 U⟩) =
          ModuleCat.freeMk (Fn.map (h ≫ g).op ⟨ULift.up i, 𝟙 U⟩) :=
        TauCeti.PresheafOfModules.freeObj_map_freeMk (F := Fn) (h ≫ g).op ⟨ULift.up i, 𝟙 U⟩
      rw [hfm]
      have hfn : Fn.map (h ≫ g).op ⟨ULift.up i, 𝟙 U⟩ = ⟨ULift.up i, h ≫ g⟩ :=
        Prod.ext rfl (Category.comp_id (h ≫ g))
      rw [hfn]
      rfl
    exact hL.symm.trans (hh.trans hR)
  let RW := R.obj.obj (Opposite.op W)
  let coord (i : Fin n) : (ULift.{w} (Fin n) × (W ⟶ U) →₀ RW) →ₗ[RW] RW :=
    Finsupp.lapply ⟨ULift.up i, h ≫ g⟩
  let b : Fin n → Fin m → RW := fun i k => coord i (ι.app (Opposite.op W) (κ k))
  refine ⟨m, b, t, ?_, ?_⟩
  · intro i
    let φ : M.val.obj (Opposite.op W) ⊗[RW] (ULift.{w} (Fin n) × (W ⟶ U) →₀ RW) →ₗ[RW]
        M.val.obj (Opposite.op W) :=
      (TensorProduct.rid RW (M.val.obj (Opposite.op W))).toLinearMap.comp
        (LinearMap.lTensor (M.val.obj (Opposite.op W)) (coord i))
    have hφ_tmul : ∀ (v : M.val.obj (Opposite.op W)) (z : ULift.{w} (Fin n) × (W ⟶ U) →₀ RW),
        φ (v ⊗ₜ[RW] z) = coord i z • v := fun v z => by
      dsimp only [φ]
      rw [LinearMap.comp_apply, LinearMap.lTensor_tmul]
      exact TensorProduct.rid_tmul v (coord i z)
    have hφ := congrArg φ hEqW
    have hL : φ (∑ k : Fin m, t k ⊗ₜ[RW] (ι.app (Opposite.op W) (κ k) :
          ULift.{w} (Fin n) × (W ⟶ U) →₀ RW)) =
        ∑ k : Fin m, b i k • t k := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact hφ_tmul (t k) (ι.app (Opposite.op W) (κ k))
    have hR : φ (∑ j : Fin n, (M.val.map (h ≫ g).op (s j) : M.val.obj (Opposite.op W)) ⊗ₜ[RW]
          (Finsupp.single ⟨ULift.up j, h ≫ g⟩ (1 : RW))) =
        (M.val.map (h ≫ g).op (s i) : M.val.obj (Opposite.op W)) := by
      rw [map_sum, Finset.sum_eq_single i]
      · refine (hφ_tmul (M.val.map (h ≫ g).op (s i)) _).trans ?_
        have hc : coord i (Finsupp.single ⟨ULift.up i, h ≫ g⟩ (1 : RW)) = 1 := by simp [coord]
        rw [hc]
        exact one_smul RW _
      · intro j _ hji
        have hne : (⟨ULift.up j, h ≫ g⟩ : ULift.{w} (Fin n) × (W ⟶ U)) ≠ ⟨ULift.up i, h ≫ g⟩ := by
          intro heq
          exact hji (congrArg (fun z => z.1.down) heq)
        refine (hφ_tmul (M.val.map (h ≫ g).op (s j)) _).trans ?_
        have hc : coord i (Finsupp.single ⟨ULift.up j, h ≫ g⟩ (1 : RW)) = 0 := by
          simp [coord, Finsupp.single_eq_of_ne hne.symm]
        rw [hc]
        exact zero_smul RW _
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact (hR.symm.trans hφ.symm).trans hL
  · intro k
    have hcond : (α.app (Opposite.op W)).hom (ι.app (Opposite.op W) (κ k)) = 0 := by
      have hc := congrArg (fun ψ => (ψ.app (Opposite.op W)).hom (κ k)) (Limits.kernel.condition α)
      exact hc
    let evalG : ((W ⟶ U) →₀ RW) →ₗ[RW] RW := Finsupp.lapply (h ≫ g)
    have hev0 : evalG ((α.app (Opposite.op W)).hom (ι.app (Opposite.op W) (κ k))) = 0 :=
      (congrArg evalG hcond).trans (map_zero evalG)
    let αW : (ULift.{w} (Fin n) × (W ⟶ U) →₀ RW) →ₗ[RW] ((W ⟶ U) →₀ RW) :=
      (α.app (Opposite.op W)).hom
    have hev_eq : ∀ z : ULift.{w} (Fin n) × (W ⟶ U) →₀ RW,
        evalG (αW z) =
          ∑ i : Fin n, R.obj.map (h ≫ g).op (a i) * coord i z := by
      intro z
      induction z using Finsupp.induction_linear with
      | zero =>
        simp [map_zero]
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add, map_add, hz₁, hz₂, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add, mul_add]
      | single x r =>
        rcases x with ⟨⟨j⟩, g'⟩
        have hα : αW (Finsupp.single ⟨ULift.up j, g'⟩ r) =
            r • (R.obj.map g'.op (a j) • (Finsupp.single g' (1 : RW))) := by
          have hs : Finsupp.single (⟨ULift.up j, g'⟩ : ULift.{w} (Fin n) × (W ⟶ U)) r =
              r • Finsupp.single (⟨ULift.up j, g'⟩ : ULift.{w} (Fin n) × (W ⟶ U)) (1 : RW) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [hs, map_smul]
          congr 1
          exact hα_freeMk (Opposite.op W) j g'
        rw [hα, map_smul, map_smul]
        by_cases hgg : g' = h ≫ g
        · subst hgg
          rw [Finset.sum_eq_single j]
          · simp [evalG, coord, smul_eq_mul, mul_comm]
          · intro i _ hij
            have hne : (⟨ULift.up j, h ≫ g⟩ : ULift.{w} (Fin n) × (W ⟶ U)) ≠ ⟨ULift.up i, h ≫ g⟩ := by
              intro heq; exact hij (congrArg (fun z => z.1.down) heq).symm
            simp [coord, Finsupp.single_eq_of_ne hne.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · have hL0 : evalG (Finsupp.single g' (1 : RW)) = 0 := by
            simp [evalG, Finsupp.single_eq_of_ne (Ne.symm hgg)]
          rw [hL0, smul_zero, smul_zero]
          symm
          apply Finset.sum_eq_zero
          intro i _
          have hne : (⟨ULift.up j, g'⟩ : ULift.{w} (Fin n) × (W ⟶ U)) ≠ ⟨ULift.up i, h ≫ g⟩ := by
            intro heq; exact hgg (Prod.mk.inj heq).2
          simp [coord, Finsupp.single_eq_of_ne hne.symm]
    rw [← hev_eq (ι.app (Opposite.op W) (κ k))]
    exact hev0

/-- A sheaf of modules satisfying the equational criterion is flat
(Stacks Project Modules on Sites Lemma 08FC, implications (2) to (3) to (1)). -/
theorem flat_of_equationalFlat (B : Sheaf J CommRingCat.{w})
    (N : SheafOfModules.{w} (ringCatSheaf B)) (hEq : EquationalFlat B N) :
    Flat B N := by
  have : HasSheafify J (Type w) := inferInstance
  have : HasSheafify J AddCommGrpCat.{w} := inferInstance
  have : Abelian (SheafOfModules.{w} (ringCatSheaf B)) := inferInstance
  have hEq_multi : ∀ (q : ℕ) (U : C) (p : ℕ)
      (a : Fin q → Fin p → B.obj.obj (Opposite.op U))
      (s : Fin p → N.val.obj (Opposite.op U)),
      (∀ j, ∑ i, a j i • s i = 0) →
      ({ arrows := fun V g =>
          ∃ (m : ℕ) (b : Fin p → Fin m → B.obj.obj (Opposite.op V))
            (t : Fin m → N.val.obj (Opposite.op V)),
            (∀ i, (N.val.map g.op (s i) : N.val.obj (Opposite.op V)) = ∑ k, b i k • t k) ∧
            (∀ j k, ∑ i, B.obj.map g.op (a j i) * b i k = 0)
         downward_closed := by
           rintro V W g ⟨m, b, t, hs, ha⟩ h
           refine ⟨m, fun i k => B.obj.map h.op (b i k),
             fun k => (N.val.map h.op (t k) : N.val.obj (Opposite.op W)), ?_, ?_⟩
           · intro i
             rw [op_comp, PresheafOfModules.map_comp_apply, hs i, map_sum]
             refine Finset.sum_congr rfl fun k _ => ?_
             exact N.val.map_smul h.op (b i k) (t k)
           · intro j k
             have hk := congrArg (B.obj.map h.op) (ha j k)
             simpa [op_comp, Functor.map_comp, map_sum, map_mul] using hk } : Sieve U) ∈ J U := by
    intro q
    induction q with
    | zero =>
      intro U p a s _
      refine J.superset_covering ?_ (J.top_mem U)
      intro V g _
      classical
      refine ⟨p, fun i k => if i = k then 1 else 0,
        fun k => (N.val.map g.op (s k) : N.val.obj (Opposite.op V)), ?_, ?_⟩
      · intro i
        rw [Finset.sum_eq_single i
          (fun k _ hki => by
            dsimp only
            rw [ite_eq_right (Ne.symm hki)]
            exact zero_smul (B.obj.obj (Opposite.op V)) _)
          (fun hi => absurd (Finset.mem_univ i) hi)]
        dsimp only
        rw [ite_eq_left rfl]
        exact (one_smul (B.obj.obj (Opposite.op V)) _).symm
      · intro j
        exact Fin.elim0 j
    | succ q ih =>
      intro U p a s has
      have hS₁ := ih U p (fun j => a j.castSucc) s (fun j => has j.castSucc)
      refine J.transitive hS₁ _ fun V g hg => ?_
      rcases hg with ⟨m₁, b, t, hs, ha⟩
      let c : Fin m₁ → B.obj.obj (Opposite.op V) :=
        fun k => ∑ i, B.obj.map g.op (a (Fin.last q) i) * b i k
      have hct : ∑ k, c k • t k = 0 := by
        have h1 : ∑ k, c k • t k =
            ∑ i, B.obj.map g.op (a (Fin.last q) i) • (∑ k, b i k • t k) := by
          simp_rw [c, Finset.sum_smul, mul_smul]
          rw [Finset.sum_comm]
          simp_rw [Finset.smul_sum]
        rw [h1]
        have h2 : ∑ i, B.obj.map g.op (a (Fin.last q) i) • (∑ k, b i k • t k) =
            (N.val.map g.op (∑ i, a (Fin.last q) i • s i) : N.val.obj (Opposite.op V)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hs i]
          exact (N.val.map_smul g.op (a (Fin.last q) i) (s i)).symm
        rw [h2, has (Fin.last q), map_zero]
        rfl
      have hS₂ := hEq V m₁ c t hct
      refine J.superset_covering ?_ hS₂
      rintro W h ⟨m₂, d, u, ht, hc⟩
      refine ⟨m₂, fun i l => ∑ k, B.obj.map h.op (b i k) * d k l, u, ?_, ?_⟩
      · intro i
        have hstep : (N.val.map (h ≫ g).op (s i) : N.val.obj (Opposite.op W)) =
            ∑ k, B.obj.map h.op (b i k) • (∑ l, d k l • u l) := by
          rw [op_comp, PresheafOfModules.map_comp_apply, hs i, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← ht k]
          exact N.val.map_smul h.op (b i k) (t k)
        rw [hstep]
        simp_rw [Finset.smul_sum, ← mul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul]
        rfl
      · intro j l
        refine Fin.lastCases ?_ ?_ j
        · calc
            ∑ i, B.obj.map (h ≫ g).op (a (Fin.last q) i) *
                (∑ k, B.obj.map h.op (b i k) * d k l)
                = ∑ k, (∑ i, B.obj.map h.op (B.obj.map g.op (a (Fin.last q) i) * b i k)) *
                    d k l := by
                      simp_rw [op_comp, Functor.map_comp, map_mul, Finset.mul_sum,
                        Finset.sum_mul, ← mul_assoc]
                      exact Finset.sum_comm
            _ = ∑ k, B.obj.map h.op (c k) * d k l := by
                      simp [c, map_sum]
            _ = 0 := hc l
        · intro j'
          calc
            ∑ i, B.obj.map (h ≫ g).op (a j'.castSucc i) *
                (∑ k, B.obj.map h.op (b i k) * d k l)
                = ∑ k, (B.obj.map h.op (∑ i, B.obj.map g.op (a j'.castSucc i) * b i k)) *
                    d k l := by
                      simp_rw [op_comp, Functor.map_comp, map_sum, map_mul, Finset.mul_sum,
                        Finset.sum_mul, ← mul_assoc]
                      exact Finset.sum_comm
            _ = 0 := by simp [ha j']
  have hPresMono : (MonoidalCategory.tensorLeft N).PreservesMonomorphisms := by
    constructor
    intro P₁ P₂ u hu
    have hu_inj : ∀ (U : C), Function.Injective (u.val.app (Opposite.op U)) := by
      intro U x y hxy
      have hmor : (SheafOfModules.freeYonedaEquiv (ringCatSheaf B) U P₁).symm x ≫ u =
          (SheafOfModules.freeYonedaEquiv (ringCatSheaf B) U P₁).symm y ≫ u := by
        apply (SheafOfModules.freeYonedaEquiv (ringCatSheaf B) U P₂).injective
        simp [hxy]
      exact (SheafOfModules.freeYonedaEquiv (ringCatSheaf B) U P₁).symm.injective
        ((cancel_mono u).1 hmor)
    have hW_unit : ∀ (Q : PresheafOfModules.{w} (ringCatSheaf B).obj),
        (J.W (A := AddCommGrpCat.{w})) ((PresheafOfModules.toPresheaf (ringCatSheaf B).obj).map
          ((TauCeti.SheafOfModules.sheafificationForgetAdjunction B).unit.app Q)) := by
      intro Q
      change ((J.W (A := AddCommGrpCat.{w})).inverseImage
        (PresheafOfModules.toPresheaf (ringCatSheaf B).obj))
          ((TauCeti.SheafOfModules.sheafificationForgetAdjunction B).unit.app Q)
      rw [PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
        (𝟙 (ringCatSheaf B).obj)]
      rw [MorphismProperty.inverseImage_iff, MorphismProperty.isomorphisms.iff]
      have htri := (TauCeti.SheafOfModules.sheafificationForgetAdjunction B).left_triangle_components Q
      have hcounit : IsIso ((TauCeti.SheafOfModules.sheafificationForgetAdjunction B).counit.app
          ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj Q)) := by
        rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app]
        exact Iso.isIso_hom _
      have hcomp : IsIso ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).map
            ((TauCeti.SheafOfModules.sheafificationForgetAdjunction B).unit.app Q) ≫
          (TauCeti.SheafOfModules.sheafificationForgetAdjunction B).counit.app _) := by
        rw [htri]
        infer_instance
      exact IsIso.of_isIso_comp_right
        ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).map
          ((TauCeti.SheafOfModules.sheafificationForgetAdjunction B).unit.app Q))
        ((TauCeti.SheafOfModules.sheafificationForgetAdjunction B).counit.app _)
    let μ₁ := Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf B)) N P₁
    let μ₂ := Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf B)) N P₂
    have hμ₁_surj : Presheaf.IsLocallySurjective J
        ((PresheafOfModules.toPresheaf (ringCatSheaf B).obj).map μ₁) := by
      let f₁ := (PresheafOfModules.toPresheaf (ringCatSheaf B).obj).map
          ((TauCeti.SheafOfModules.sheafificationForgetAdjunction B).unit.app (N.val ⊗ P₁.val))
      let f₂ := (PresheafOfModules.toPresheaf (ringCatSheaf B).obj).map
          ((SheafOfModules.forget (ringCatSheaf B)).map (N.tensorUnderlyingIso P₁).inv)
      have h1 : (PresheafOfModules.toPresheaf (ringCatSheaf B).obj).map μ₁ = f₁ ≫ f₂ := by
        dsimp only [μ₁, f₁, f₂]
        rw [TauCeti.SheafOfModules.forget_μ]
        exact Functor.map_comp _ _ _
      rw [h1]
      have : Presheaf.IsLocallySurjective J f₁ := (hW_unit (N.val ⊗ P₁.val)).isLocallySurjective
      have : IsIso f₂ := by
        dsimp only [f₂]
        have : IsIso (N.tensorUnderlyingIso P₁).inv := Iso.isIso_inv _
        infer_instance
      have : Presheaf.IsLocallySurjective J f₂ := Presheaf.isLocallySurjective_of_iso J f₂
      exact Presheaf.isLocallySurjective_comp J f₁ f₂
    have hμ₂_inj : Presheaf.IsLocallyInjective J
        ((PresheafOfModules.toPresheaf (ringCatSheaf B).obj).map μ₂) := by
      let f₁ := (PresheafOfModules.toPresheaf (ringCatSheaf B).obj).map
          ((TauCeti.SheafOfModules.sheafificationForgetAdjunction B).unit.app (N.val ⊗ P₂.val))
      let f₂ := (PresheafOfModules.toPresheaf (ringCatSheaf B).obj).map
          ((SheafOfModules.forget (ringCatSheaf B)).map (N.tensorUnderlyingIso P₂).inv)
      have h2 : (PresheafOfModules.toPresheaf (ringCatSheaf B).obj).map μ₂ = f₁ ≫ f₂ := by
        dsimp only [μ₂, f₁, f₂]
        rw [TauCeti.SheafOfModules.forget_μ]
        exact Functor.map_comp _ _ _
      rw [h2]
      have : Presheaf.IsLocallyInjective J f₁ := (hW_unit (N.val ⊗ P₂.val)).isLocallyInjective
      have : IsIso f₂ := by
        dsimp only [f₂]
        have : IsIso (N.tensorUnderlyingIso P₂).inv := Iso.isIso_inv _
        infer_instance
      exact Presheaf.isLocallyInjective_comp J f₁ f₂
    have hμ_nat : μ₁ ≫ (MonoidalCategory.whiskerLeft N u).val =
        MonoidalCategory.whiskerLeft N.val u.val ≫ μ₂ :=
      (Functor.LaxMonoidal.μ_natural_right (SheafOfModules.forget (ringCatSheaf B)) N u).symm
    have hinj : ∀ (U : C) (x : (N ⊗ P₁).val.obj (Opposite.op U)),
        (MonoidalCategory.whiskerLeft N u).val.app (Opposite.op U) x = 0 → x = 0 := by
      intro U x hx
      have hzero_of_sieve : ∀ (S : Sieve U), S ∈ J U →
          (∀ (V : C) (g : V ⟶ U), S g → (N ⊗ P₁).val.map g.op x = 0) → x = 0 := by
        intro S hS hloc
        have hsep := (isSheaf_iff_isSheaf_of_type J _).1
          (Presheaf.isSheaf_comp_of_isSheaf J _ (forget AddCommGrpCat.{w}) (N ⊗ P₁).isSheaf)
        apply (hsep.isSeparated S hS).ext
        intro V g hg
        exact (hloc V g hg).trans (map_zero ((N ⊗ P₁).val.map g.op).hom).symm
      have hS₁ : Presheaf.imageSieve
          ((PresheafOfModules.toPresheaf (ringCatSheaf B).obj).map μ₁) x ∈ J U :=
        Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf (ringCatSheaf B).obj).map μ₁) x
      have hS_zero : Presheaf.equalizerSieve
          (F := (PresheafOfModules.toPresheaf (ringCatSheaf B).obj).obj (N ⊗ P₁).val) x 0 ∈
            J U := by
        refine J.transitive hS₁ _ fun V g hg => ?_
        rcases hg with ⟨t, ht⟩
        change μ₁.app (Opposite.op V) t = (N ⊗ P₁).val.map g.op x at ht
        have ht₂ : μ₂.app (Opposite.op V) ((MonoidalCategory.whiskerLeft N.val u.val).app (Opposite.op V) t) =
            μ₂.app (Opposite.op V) 0 := by
          have hn := congrArg (fun φ => φ.app (Opposite.op V) t) hμ_nat
          change (MonoidalCategory.whiskerLeft N u).val.app (Opposite.op V) (μ₁.app (Opposite.op V) t) =
            μ₂.app (Opposite.op V) ((MonoidalCategory.whiskerLeft N.val u.val).app (Opposite.op V) t) at hn
          rw [← hn, ht]
          have hnat := PresheafOfModules.naturality_apply (MonoidalCategory.whiskerLeft N u).val g.op x
          exact hnat.trans (by
            rw [hx]
            exact (map_zero ((N ⊗ P₂).val.map g.op).hom).trans
              (map_zero (μ₂.app (Opposite.op V)).hom).symm)
        have hS₂ := Presheaf.equalizerSieve_mem J
          ((PresheafOfModules.toPresheaf (ringCatSheaf B).obj).map μ₂) _ _ ht₂
        refine J.transitive hS₂ _ fun W h hh => ?_
        change (N.val ⊗ P₂.val).map h.op
            ((MonoidalCategory.whiskerLeft N.val u.val).app (Opposite.op V) t) =
            (N.val ⊗ P₂.val).map h.op 0 at hh
        rw [map_zero] at hh
        let t' : (N.val.obj (Opposite.op W) ⊗[B.obj.obj (Opposite.op W)] P₁.val.obj (Opposite.op W)) :=
          (N.val ⊗ P₁.val).map h.op t
        have ht'_zero : LinearMap.lTensor (N.val.obj (Opposite.op W))
            (u.val.app (Opposite.op W)).hom t' = 0 := by
          have hnat := PresheafOfModules.naturality_apply
            (MonoidalCategory.whiskerLeft N.val u.val) h.op t
          exact hnat.trans hh
        obtain ⟨S_fin, hS_fin⟩ := TensorProduct.exists_finset t'
        let eFin := Fintype.equivFin S_fin
        let n₀ := Fintype.card S_fin
        let s₀ : Fin n₀ → N.val.obj (Opposite.op W) := fun i => (eFin.symm i).1.1
        let y₀ : Fin n₀ → P₁.val.obj (Opposite.op W) := fun i => (eFin.symm i).1.2
        have ht'_sum : t' = ∑ i : Fin n₀, s₀ i ⊗ₜ[B.obj.obj (Opposite.op W)] y₀ i := by
          rw [hS_fin, ← Finset.sum_attach S_fin]
          exact (Fintype.sum_equiv eFin.symm _ _ (fun _ => rfl)).symm
        let RW := B.obj.obj (Opposite.op W)
        let Psub : Submodule RW (N.val.obj (Opposite.op W)) := Submodule.span RW (Set.range s₀)
        let t_sub : Psub ⊗[RW] P₂.val.obj (Opposite.op W) :=
          ∑ i : Fin n₀,
            (⟨s₀ i, Submodule.subset_span ⟨i, rfl⟩⟩ : Psub) ⊗ₜ[RW] u.val.app (Opposite.op W) (y₀ i)
        have ht_sub_zero : LinearMap.rTensor (P₂.val.obj (Opposite.op W)) Psub.subtype t_sub = 0 := by
          rw [← ht'_zero, ht'_sum]
          simp [t_sub, map_sum]
          rfl
        obtain ⟨Q, hPQ, hQfg, hQt_zero⟩ :=
          TensorProduct.eq_zero_of_fg_of_subtype_eq_zero
            (Submodule.fg_span (Set.finite_range s₀)) ht_sub_zero
        obtain ⟨G, hG⟩ := hQfg
        let eG := Fintype.equivFin G
        let n₁ := Fintype.card G
        let p := n₀ + n₁
        let sQ : Fin p → Q := Fin.addCases
          (fun i => ⟨s₀ i, hPQ (Submodule.subset_span ⟨i, rfl⟩)⟩)
          (fun j => ⟨(eG.symm j).1, by rw [← hG]; exact Submodule.subset_span (eG.symm j).2⟩)
        let yP : Fin p → P₁.val.obj (Opposite.op W) := Fin.addCases y₀ (fun _ => 0)
        have hspanQ : Submodule.span RW (Set.range sQ) = ⊤ := by
          rw [eq_top_iff]
          rintro ⟨z, hz⟩ _
          have hzG : z ∈ Submodule.span RW (G : Set (N.val.obj (Opposite.op W))) := by
            rwa [hG]
          have hmem : ∀ z ∈ Submodule.span RW (G : Set (N.val.obj (Opposite.op W))),
              ∀ (hzQ : z ∈ Q), (⟨z, hzQ⟩ : Q) ∈ Submodule.span RW (Set.range sQ) := by
            intro z hz'
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hz'
            · intro x hx hxQ
              apply Submodule.subset_span
              refine ⟨Fin.natAdd n₀ (eG ⟨x, hx⟩), ?_⟩
              ext
              simp [sQ]
            · intro _
              exact Submodule.zero_mem _
            · intro x y hx hy ihx ihy hxyQ
              have hxQ : x ∈ Q := by rw [← hG]; exact hx
              have hyQ : y ∈ Q := by rw [← hG]; exact hy
              exact Submodule.add_mem _ (ihx hxQ) (ihy hyQ)
            · intro r x hx ihx hrxQ
              have hxQ : x ∈ Q := by rw [← hG]; exact hx
              exact Submodule.smul_mem _ r (ihx hxQ)
          exact hmem z hzG hz
        have hsumQ : ∑ i : Fin p, sQ i ⊗ₜ[RW] u.val.app (Opposite.op W) (yP i) = 0 := by
          rw [Fin.sum_univ_add]
          simp only [sQ, yP, Fin.addCases_left, Fin.addCases_right, map_zero,
            TensorProduct.tmul_zero, Finset.sum_const_zero, add_zero]
          have hinc : ∀ i : Fin n₀,
              Submodule.inclusion hPQ ⟨s₀ i, Submodule.subset_span ⟨i, rfl⟩⟩ =
                ⟨s₀ i, hPQ (Submodule.subset_span ⟨i, rfl⟩)⟩ := fun _ => rfl
          simpa [t_sub, map_sum, hinc] using hQt_zero
        obtain ⟨q, aMat, wVec, huy, hasQ⟩ :=
          TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero RW hspanQ hsumQ
        dsimp only at huy
        have hasW : ∀ j : Fin q, ∑ i : Fin p, aMat i j • (sQ i : N.val.obj (Opposite.op W)) = 0 := by
          intro j
          have hj := congrArg Subtype.val (hasQ j)
          simpa [Submodule.coe_sum] using hj
        have hS₃ := hEq_multi q W p (fun j i => aMat i j) (fun i => (sQ i : N.val.obj (Opposite.op W))) hasW
        refine J.superset_covering ?_ hS₃
        rintro Z r ⟨m, b, zVec, hsZ, haZ⟩
        have ht'_r : (N.val ⊗ P₁.val).map r.op t' = 0 := by
          let RZ := B.obj.obj (Opposite.op Z)
          let rs (i : Fin p) : N.val.obj (Opposite.op Z) := N.val.map r.op (sQ i : N.val.obj (Opposite.op W))
          let ry (i : Fin p) : P₁.val.obj (Opposite.op Z) := P₁.val.map r.op (yP i)
          have h1 : ((N.val ⊗ P₁.val).map r.op t' :
                N.val.obj (Opposite.op Z) ⊗[RZ] P₁.val.obj (Opposite.op Z)) =
              ∑ i : Fin p, rs i ⊗ₜ[RZ] ry i := by
            rw [ht'_sum]
            have hmap : ((N.val ⊗ P₁.val).map r.op).hom
                (∑ i : Fin n₀, s₀ i ⊗ₜ[RW] y₀ i : (N.val ⊗ P₁.val).obj (Opposite.op W)) =
                ∑ i : Fin n₀, ((N.val ⊗ P₁.val).map r.op).hom
                  (s₀ i ⊗ₜ[RW] y₀ i : (N.val ⊗ P₁.val).obj (Opposite.op W)) :=
              map_sum ((N.val ⊗ P₁.val).map r.op).hom _ _
            refine hmap.trans ?_
            rw [Fin.sum_univ_add]
            have hzero : ∑ j : Fin n₁, rs (Fin.natAdd n₀ j) ⊗ₜ[RZ] ry (Fin.natAdd n₀ j) = 0 := by
              apply Finset.sum_eq_zero
              intro j _
              have hry : ry (Fin.natAdd n₀ j) = 0 := by
                change (P₁.val.map r.op).hom (Fin.addCases y₀ (fun _ => 0) (Fin.natAdd n₀ j)) = 0
                rw [Fin.addCases_right]
                exact map_zero _
              rw [hry, TensorProduct.tmul_zero]
            rw [hzero, add_zero]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [rs, ry, sQ, yP, Fin.addCases_left]
            rfl
          rw [h1]
          have h2 : ∑ i : Fin p, rs i ⊗ₜ[RZ] ry i =
              ∑ i : Fin p, (∑ k : Fin m, b i k • zVec k) ⊗ₜ[RZ] ry i :=
            Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ[RZ] ry i) (hsZ i)
          rw [h2]
          simp_rw [TensorProduct.sum_tmul, TensorProduct.smul_tmul]
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero
          intro k _
          rw [← TensorProduct.tmul_sum]
          have hsum_zero : ∑ i : Fin p, b i k • ry i = 0 := by
            apply hu_inj Z
            rw [map_zero, map_sum]
            have hstep : ∀ i : Fin p, u.val.app (Opposite.op Z) (b i k • ry i) =
                ∑ j : Fin q, (B.obj.map r.op (aMat i j) * b i k) •
                  (P₂.val.map r.op (wVec j) : P₂.val.obj (Opposite.op Z)) := by
              intro i
              rw [map_smul, PresheafOfModules.naturality_apply u.val r.op (yP i), huy i, map_sum]
              change b i k • (∑ j : Fin q,
                  (P₂.val.map r.op (aMat i j • wVec j) : P₂.val.obj (Opposite.op Z))) = _
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [P₂.val.map_smul]
              change b i k • (B.obj.map r.op (aMat i j) •
                  (P₂.val.map r.op (wVec j) : P₂.val.obj (Opposite.op Z))) = _
              rw [← mul_smul, mul_comm]
            have hsum2 : ∑ i : Fin p, u.val.app (Opposite.op Z) (b i k • ry i) =
                ∑ i : Fin p, ∑ j : Fin q, (B.obj.map r.op (aMat i j) * b i k) •
                  (P₂.val.map r.op (wVec j) : P₂.val.obj (Opposite.op Z)) :=
              Finset.sum_congr rfl fun i _ => hstep i
            rw [hsum2, Finset.sum_comm]
            apply Finset.sum_eq_zero
            intro j _
            rw [← Finset.sum_smul, haZ j k, zero_smul]
            rfl
          rw [hsum_zero, TensorProduct.tmul_zero]
          rfl
        change (N ⊗ P₁).val.map ((r ≫ h) ≫ g).op x = (N ⊗ P₁).val.map ((r ≫ h) ≫ g).op 0
        rw [map_zero, op_comp, PresheafOfModules.map_comp_apply, ← ht]
        exact (PresheafOfModules.naturality_apply μ₁ (r ≫ h).op t).symm.trans (by
          have hcomp : ((N.val ⊗ P₁.val).map (r ≫ h).op) t = (N.val ⊗ P₁.val).map r.op t' := by
            rw [op_comp]
            exact PresheafOfModules.map_comp_apply (N.val ⊗ P₁.val) h.op r.op t
          change μ₁.app (Opposite.op Z) (((N.val ⊗ P₁.val).map (r ≫ h).op) t) = 0
          rw [hcomp]
          exact (congrArg (μ₁.app (Opposite.op Z)).hom ht'_r).trans
            (map_zero (μ₁.app (Opposite.op Z)).hom))
      exact hzero_of_sieve _ hS_zero fun V g hg => by
        change (N ⊗ P₁).val.map g.op x = (N ⊗ P₁).val.map g.op 0 at hg
        rwa [map_zero] at hg
    exact ⟨fun {Q} g₁ g₂ hg => by
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro U
      apply ConcreteCategory.hom_ext
      intro z
      apply sub_eq_zero.1
      apply hinj U.unop
      rw [map_sub, sub_eq_zero]
      exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.val.app U) hg) z⟩
  exact ⟨Functor.preservesFiniteLimits_of_preservesMonomorphisms _, inferInstance⟩

end Helpers

section InternalEquationalFlat

open CartesianMonoidalCategory

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- Identification of sections of an iterated cartesian power of a sheaf of sets with `Fin n`-tuples. -/
@[no_expose] noncomputable def internalPowEquiv {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    (X : Sheaf J (Type w)) (V : Cᵒᵖ) :
    (n : ℕ) → ((TauCeti.tensorPow X n).obj.obj V ≃ (Fin n → X.obj.obj V))
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => Fin.elim0 i }
  | n + 1 =>
    { toFun := fun p => Fin.cons p.1 (internalPowEquiv X V n p.2)
      invFun := fun f => (f 0, (internalPowEquiv X V n).symm (Fin.tail f))
      left_inv := fun ⟨a, b⟩ => Prod.ext rfl (by simp)
      right_inv := fun f => by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp [Fin.tail] }

/-- The internal factorization morphism `W_{n,m} ⟶ Z_n` encoding an `m`-column factorization of
an `n`-term linear relation in a sheaf of modules. -/
@[no_expose] noncomputable def eqFlatFactorMap {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    (A : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringCatSheaf A)) (n m : ℕ) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let UA := (sheafCompose J (forget CommRingCat.{w})).obj A
    let UN := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj N
    let cA := ((sheafCommRingEquivCommRingObj J).functor.obj A).commRingObj
    let gN := moduleSheafAdditiveObject A N
    let sN := moduleSheafScalarAction A N
    Limits.equalizer
      (fst (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow (TauCeti.tensorPow UA m) n) (TauCeti.tensorPow UN m) ≫
        internalDot (internalPowZero UA cA.zero m) (internalPowAdd UA cA.add m)
          (internalPowAct UA UA cA.mul m) n)
      (toUnit _ ≫ internalPowZero UA cA.zero m) ⟶
    Limits.equalizer
      (internalDot gN.zero gN.add sN n)
      (toUnit _ ≫ gN.zero) := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let UA := (sheafCompose J (forget CommRingCat.{w})).obj A
  let UN := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})).obj N
  let cA := ((sheafCommRingEquivCommRingObj J).functor.obj A).commRingObj
  let gN := moduleSheafAdditiveObject A N
  let sN := moduleSheafScalarAction A N
  let rowMat := internalDot (internalPowZero UA cA.zero m) (internalPowAdd UA cA.add m)
    (internalPowAct UA UA cA.mul m) n
  let modDotM := internalDot gN.zero gN.add sN m
  let modDotN := internalDot gN.zero gN.add sN n
  let matVec := internalMapPowLeft modDotM n
  let ψ : (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow (TauCeti.tensorPow UA m) n) ⊗ TauCeti.tensorPow UN m ⟶
      TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow UN n :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ matVec)
  refine Limits.equalizer.lift (Limits.equalizer.ι _ _ ≫ ψ) ?_
  let toA {V : Cᵒᵖ} (x : UA.obj.obj V) : A.obj.obj V := x
  let toN {V : Cᵒᵖ} (x : UN.obj.obj V) : N.val.obj V := x
  have hPowZero : ∀ (V : Cᵒᵖ) (k : ℕ) (j : Fin k),
      toA (internalPowEquiv UA V k ((internalPowZero UA cA.zero k).hom.app V PUnit.unit) j) = 0 := by
    intro V k
    induction k with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
      intro j
      have hfst : internalPowZero UA cA.zero (k + 1) ≫ fst UA (TauCeti.tensorPow UA k) = cA.zero := by
        dsimp only [internalPowZero]
        erw [TauCeti.tensorPowUnitIso_succ_inv, TauCeti.tensorPowMap_succ]
        erw [Category.assoc, Category.assoc, tensorHom_fst, ← Category.assoc _ (fst _ _),
          ← Category.assoc _ (_ ≫ fst _ _)]
        exact (congrArg (· ≫ cA.zero) (toUnit_unique _ (𝟙 _))).trans (Category.id_comp _)
      have hsnd : internalPowZero UA cA.zero (k + 1) ≫ snd UA (TauCeti.tensorPow UA k) =
          internalPowZero UA cA.zero k := by
        dsimp only [internalPowZero]
        erw [TauCeti.tensorPowUnitIso_succ_inv, TauCeti.tensorPowMap_succ]
        erw [Category.assoc, Category.assoc, tensorHom_snd, leftUnitor_inv_snd_assoc]
      refine Fin.cases ?_ ?_ j
      · change toA ((internalPowZero UA cA.zero (k + 1) ≫ fst UA (TauCeti.tensorPow UA k)).hom.app V PUnit.unit) = 0
        rw [hfst]; rfl
      · intro j'
        change toA (internalPowEquiv UA V k
          ((internalPowZero UA cA.zero (k + 1) ≫ snd UA (TauCeti.tensorPow UA k)).hom.app V PUnit.unit) j') = 0
        rw [hsnd]; exact ih j'
  have hPowAdd : ∀ (V : Cᵒᵖ) (k : ℕ) (p q : (TauCeti.tensorPow UA k).obj.obj V) (j : Fin k),
      toA (internalPowEquiv UA V k ((internalPowAdd UA cA.add k).hom.app V (p, q)) j) =
        toA (internalPowEquiv UA V k p j) + toA (internalPowEquiv UA V k q j) := by
    intro V k
    induction k with
    | zero => intro p q j; exact Fin.elim0 j
    | succ k ih =>
      intro p q j
      have hfst : internalPowAdd UA cA.add (k + 1) ≫ fst UA (TauCeti.tensorPow UA k) =
          lift (fst _ _ ≫ fst UA _) (snd _ _ ≫ fst UA _) ≫ cA.add := by
        dsimp only [internalPowAdd]
        erw [TauCeti.tensorPowTensorIso_succ_inv, TauCeti.tensorPowMap_succ]
        erw [Category.assoc, Category.assoc, tensorHom_fst, whiskerLeft_fst_assoc, tensorδ_fst_assoc]
      have hsnd : internalPowAdd UA cA.add (k + 1) ≫ snd UA (TauCeti.tensorPow UA k) =
          lift (fst _ _ ≫ snd UA _) (snd _ _ ≫ snd UA _) ≫ internalPowAdd UA cA.add k := by
        dsimp only [internalPowAdd]
        erw [TauCeti.tensorPowTensorIso_succ_inv, TauCeti.tensorPowMap_succ]
        erw [Category.assoc, Category.assoc, tensorHom_snd, whiskerLeft_snd_assoc, tensorδ_snd_assoc]
      refine Fin.cases ?_ ?_ j
      · change toA ((internalPowAdd UA cA.add (k + 1) ≫ fst UA (TauCeti.tensorPow UA k)).hom.app V (p, q)) = _
        rw [hfst]; rfl
      · intro j'
        change toA (internalPowEquiv UA V k
          ((internalPowAdd UA cA.add (k + 1) ≫ snd UA (TauCeti.tensorPow UA k)).hom.app V (p, q)) j') = _
        rw [hsnd]; exact ih p.2 q.2 j'
  have hPowAct : ∀ (V : Cᵒᵖ) (k : ℕ) (r : UA.obj.obj V) (p : (TauCeti.tensorPow UA k).obj.obj V)
      (j : Fin k),
      toA (internalPowEquiv UA V k ((internalPowAct UA UA cA.mul k).hom.app V (r, p)) j) =
        toA r * toA (internalPowEquiv UA V k p j) := by
    intro V k
    induction k with
    | zero => intro r p j; exact Fin.elim0 j
    | succ k ih =>
      intro r p j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro j'; exact ih r p.2 j'
  have hModDot : ∀ (V : Cᵒᵖ) (k : ℕ) (p : (TauCeti.tensorPow UA k).obj.obj V)
      (q : (TauCeti.tensorPow UN k).obj.obj V),
      toN ((internalDot gN.zero gN.add sN k).hom.app V (p, q)) =
        ∑ i : Fin k, toA (internalPowEquiv UA V k p i) •
          toN (internalPowEquiv UN V k q i) := by
    intro V k
    induction k with
    | zero =>
      intro p q
      change (0 : N.val.obj V) = ∑ i : Fin 0, _
      simp
    | succ k ih =>
      intro p q
      rw [Fin.sum_univ_succ]
      change toA p.1 • toN q.1 +
          toN ((internalDot gN.zero gN.add sN k).hom.app V (p.2, q.2)) = _
      rw [ih p.2 q.2]
      rfl
  have hRowMat : ∀ (V : Cᵒᵖ) (k : ℕ) (p : (TauCeti.tensorPow UA k).obj.obj V)
      (q : (TauCeti.tensorPow (TauCeti.tensorPow UA m) k).obj.obj V) (j : Fin m),
      toA (internalPowEquiv UA V m
        ((internalDot (internalPowZero UA cA.zero m) (internalPowAdd UA cA.add m)
          (internalPowAct UA UA cA.mul m) k).hom.app V (p, q)) j) =
        ∑ i : Fin k, toA (internalPowEquiv UA V k p i) *
          toA (internalPowEquiv UA V m (internalPowEquiv (TauCeti.tensorPow UA m) V k q i) j) := by
    intro V k
    induction k with
    | zero =>
      intro p q j
      change toA (internalPowEquiv UA V m ((internalPowZero UA cA.zero m).hom.app V PUnit.unit) j) =
        ∑ i : Fin 0, _
      rw [hPowZero V m j, Finset.univ_eq_empty, Finset.sum_empty]
    | succ k ih =>
      intro p q j
      rw [Fin.sum_univ_succ]
      change toA (internalPowEquiv UA V m
        ((internalPowAdd UA cA.add m).hom.app V
          ((internalPowAct UA UA cA.mul m).hom.app V (p.1, q.1),
           (internalDot (internalPowZero UA cA.zero m) (internalPowAdd UA cA.add m)
             (internalPowAct UA UA cA.mul m) k).hom.app V (p.2, q.2))) j) = _
      rw [hPowAdd, hPowAct, ih p.2 q.2 j]
      rfl
  have hMapPowLeft : ∀ (V : Cᵒᵖ) (k : ℕ) (q : (TauCeti.tensorPow (TauCeti.tensorPow UA m) k).obj.obj V)
      (t : (TauCeti.tensorPow UN m).obj.obj V) (i : Fin k),
      internalPowEquiv UN V k ((internalMapPowLeft modDotM k).hom.app V (q, t)) i =
        modDotM.hom.app V (internalPowEquiv (TauCeti.tensorPow UA m) V k q i, t) := by
    intro V k
    induction k with
    | zero => intro q t i; exact Fin.elim0 i
    | succ k ih =>
      intro q t i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro i'; exact ih q.2 t i'
  apply InducedCategory.hom_ext
  ext V w
  have hw := ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
      (Limits.equalizer.condition
        (fst (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow (TauCeti.tensorPow UA m) n) (TauCeti.tensorPow UN m) ≫ rowMat)
        (toUnit _ ≫ internalPowZero UA cA.zero m))) V) w
  let x := (Limits.equalizer.ι
    (fst (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow (TauCeti.tensorPow UA m) n) (TauCeti.tensorPow UN m) ≫ rowMat)
    (toUnit _ ≫ internalPowZero UA cA.zero m)).hom.app V w
  have hx : ∀ j : Fin m,
      ∑ i : Fin n, toA (internalPowEquiv UA V n x.1.1 i) *
        toA (internalPowEquiv UA V m (internalPowEquiv (TauCeti.tensorPow UA m) V n x.1.2 i) j) = 0 := by
    intro j
    have hj := congrArg (fun v => toA (internalPowEquiv UA V m v j)) hw
    change toA (internalPowEquiv UA V m (rowMat.hom.app V (x.1.1, x.1.2)) j) =
      toA (internalPowEquiv UA V m ((internalPowZero UA cA.zero m).hom.app V PUnit.unit) j) at hj
    rw [hRowMat V n x.1.1 x.1.2 j, hPowZero V m j] at hj
    exact hj
  change toN (modDotN.hom.app V (x.1.1, matVec.hom.app V (x.1.2, x.2))) = (0 : N.val.obj V)
  rw [hModDot V n]
  calc
    ∑ i : Fin n, toA (internalPowEquiv UA V n x.1.1 i) •
        toN (internalPowEquiv UN V n (matVec.hom.app V (x.1.2, x.2)) i)
      = ∑ i : Fin n, toA (internalPowEquiv UA V n x.1.1 i) •
          ∑ j : Fin m,
            toA (internalPowEquiv UA V m (internalPowEquiv (TauCeti.tensorPow UA m) V n x.1.2 i) j) •
            toN (internalPowEquiv UN V m x.2 j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hMapPowLeft V n x.1.2 x.2 i, hModDot V m]
    _ = ∑ i : Fin n, ∑ j : Fin m,
          (toA (internalPowEquiv UA V n x.1.1 i) *
            toA (internalPowEquiv UA V m (internalPowEquiv (TauCeti.tensorPow UA m) V n x.1.2 i) j)) •
            toN (internalPowEquiv UN V m x.2 j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul]
    _ = ∑ j : Fin m, (∑ i : Fin n,
          toA (internalPowEquiv UA V n x.1.1 i) *
            toA (internalPowEquiv UA V m (internalPowEquiv (TauCeti.tensorPow UA m) V n x.1.2 i) j)) •
            toN (internalPowEquiv UN V m x.2 j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_smul]
    _ = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hx j, zero_smul]

/-- The equational criterion for flatness is equivalent to the joint epimorphicity of the
internal factorization morphisms `eqFlatFactorMap A N n m` in the topos `Sheaf J (Type w)`. -/
theorem equationalFlat_iff_jointlyEpi {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    (A : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringCatSheaf A)) :
    EquationalFlat A N ↔
      ∀ (n : ℕ) (Y : Sheaf J (Type w)) (u v : _ ⟶ Y),
        (∀ m : ℕ, eqFlatFactorMap A N n m ≫ u = eqFlatFactorMap A N n m ≫ v) → u = v := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let UA := (sheafCompose J (forget CommRingCat.{w})).obj A
  let UN := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})).obj N
  let cA := ((sheafCommRingEquivCommRingObj J).functor.obj A).commRingObj
  let gN := moduleSheafAdditiveObject A N
  let sN := moduleSheafScalarAction A N
  let toA {V : Cᵒᵖ} (x : UA.obj.obj V) : A.obj.obj V := x
  let toN {V : Cᵒᵖ} (x : UN.obj.obj V) : N.val.obj V := x
  have hPowNat : ∀ (X : Sheaf J (Type w)) {V₁ V₂ : Cᵒᵖ} (g : V₁ ⟶ V₂) (k : ℕ)
      (p : (TauCeti.tensorPow X k).obj.obj V₁) (i : Fin k),
      internalPowEquiv X V₂ k ((TauCeti.tensorPow X k).obj.map g p) i =
        X.obj.map g (internalPowEquiv X V₁ k p i) := by
    intro X V₁ V₂ g k
    induction k with
    | zero => intro p i; exact Fin.elim0 i
    | succ k ih =>
      intro p i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro i'; exact ih p.2 i'
  have hPowZero : ∀ (V : Cᵒᵖ) (k : ℕ) (j : Fin k),
      toA (internalPowEquiv UA V k ((internalPowZero UA cA.zero k).hom.app V PUnit.unit) j) = 0 := by
    intro V k
    induction k with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
      intro j
      have hfst : internalPowZero UA cA.zero (k + 1) ≫ fst UA (TauCeti.tensorPow UA k) = cA.zero := by
        dsimp only [internalPowZero]
        erw [TauCeti.tensorPowUnitIso_succ_inv, TauCeti.tensorPowMap_succ]
        erw [Category.assoc, Category.assoc, tensorHom_fst, ← Category.assoc _ (fst _ _),
          ← Category.assoc _ (_ ≫ fst _ _)]
        exact (congrArg (· ≫ cA.zero) (toUnit_unique _ (𝟙 _))).trans (Category.id_comp _)
      have hsnd : internalPowZero UA cA.zero (k + 1) ≫ snd UA (TauCeti.tensorPow UA k) =
          internalPowZero UA cA.zero k := by
        dsimp only [internalPowZero]
        erw [TauCeti.tensorPowUnitIso_succ_inv, TauCeti.tensorPowMap_succ]
        erw [Category.assoc, Category.assoc, tensorHom_snd, leftUnitor_inv_snd_assoc]
      refine Fin.cases ?_ ?_ j
      · change toA ((internalPowZero UA cA.zero (k + 1) ≫ fst UA (TauCeti.tensorPow UA k)).hom.app V PUnit.unit) = 0
        rw [hfst]; rfl
      · intro j'
        change toA (internalPowEquiv UA V k
          ((internalPowZero UA cA.zero (k + 1) ≫ snd UA (TauCeti.tensorPow UA k)).hom.app V PUnit.unit) j') = 0
        rw [hsnd]; exact ih j'
  have hPowAdd : ∀ (V : Cᵒᵖ) (k : ℕ) (p q : (TauCeti.tensorPow UA k).obj.obj V) (j : Fin k),
      toA (internalPowEquiv UA V k ((internalPowAdd UA cA.add k).hom.app V (p, q)) j) =
        toA (internalPowEquiv UA V k p j) + toA (internalPowEquiv UA V k q j) := by
    intro V k
    induction k with
    | zero => intro p q j; exact Fin.elim0 j
    | succ k ih =>
      intro p q j
      have hfst : internalPowAdd UA cA.add (k + 1) ≫ fst UA (TauCeti.tensorPow UA k) =
          lift (fst _ _ ≫ fst UA _) (snd _ _ ≫ fst UA _) ≫ cA.add := by
        dsimp only [internalPowAdd]
        erw [TauCeti.tensorPowTensorIso_succ_inv, TauCeti.tensorPowMap_succ]
        erw [Category.assoc, Category.assoc, tensorHom_fst, whiskerLeft_fst_assoc, tensorδ_fst_assoc]
      have hsnd : internalPowAdd UA cA.add (k + 1) ≫ snd UA (TauCeti.tensorPow UA k) =
          lift (fst _ _ ≫ snd UA _) (snd _ _ ≫ snd UA _) ≫ internalPowAdd UA cA.add k := by
        dsimp only [internalPowAdd]
        erw [TauCeti.tensorPowTensorIso_succ_inv, TauCeti.tensorPowMap_succ]
        erw [Category.assoc, Category.assoc, tensorHom_snd, whiskerLeft_snd_assoc, tensorδ_snd_assoc]
      refine Fin.cases ?_ ?_ j
      · change toA ((internalPowAdd UA cA.add (k + 1) ≫ fst UA (TauCeti.tensorPow UA k)).hom.app V (p, q)) = _
        rw [hfst]; rfl
      · intro j'
        change toA (internalPowEquiv UA V k
          ((internalPowAdd UA cA.add (k + 1) ≫ snd UA (TauCeti.tensorPow UA k)).hom.app V (p, q)) j') = _
        rw [hsnd]; exact ih p.2 q.2 j'
  have hPowAct : ∀ (V : Cᵒᵖ) (k : ℕ) (r : UA.obj.obj V) (p : (TauCeti.tensorPow UA k).obj.obj V)
      (j : Fin k),
      toA (internalPowEquiv UA V k ((internalPowAct UA UA cA.mul k).hom.app V (r, p)) j) =
        toA r * toA (internalPowEquiv UA V k p j) := by
    intro V k
    induction k with
    | zero => intro r p j; exact Fin.elim0 j
    | succ k ih =>
      intro r p j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro j'; exact ih r p.2 j'
  have hModDot : ∀ (V : Cᵒᵖ) (k : ℕ) (p : (TauCeti.tensorPow UA k).obj.obj V)
      (q : (TauCeti.tensorPow UN k).obj.obj V),
      toN ((internalDot gN.zero gN.add sN k).hom.app V (p, q)) =
        ∑ i : Fin k, toA (internalPowEquiv UA V k p i) •
          toN (internalPowEquiv UN V k q i) := by
    intro V k
    induction k with
    | zero =>
      intro p q
      change (0 : N.val.obj V) = ∑ i : Fin 0, _
      simp
    | succ k ih =>
      intro p q
      rw [Fin.sum_univ_succ]
      change toA p.1 • toN q.1 +
          toN ((internalDot gN.zero gN.add sN k).hom.app V (p.2, q.2)) = _
      rw [ih p.2 q.2]
      rfl
  have hRowMat : ∀ (V : Cᵒᵖ) (m k : ℕ) (p : (TauCeti.tensorPow UA k).obj.obj V)
      (q : (TauCeti.tensorPow (TauCeti.tensorPow UA m) k).obj.obj V) (j : Fin m),
      toA (internalPowEquiv UA V m
        ((internalDot (internalPowZero UA cA.zero m) (internalPowAdd UA cA.add m)
          (internalPowAct UA UA cA.mul m) k).hom.app V (p, q)) j) =
        ∑ i : Fin k, toA (internalPowEquiv UA V k p i) *
          toA (internalPowEquiv UA V m (internalPowEquiv (TauCeti.tensorPow UA m) V k q i) j) := by
    intro V m k
    induction k with
    | zero =>
      intro p q j
      change toA (internalPowEquiv UA V m ((internalPowZero UA cA.zero m).hom.app V PUnit.unit) j) =
        ∑ i : Fin 0, _
      rw [hPowZero V m j, Finset.univ_eq_empty, Finset.sum_empty]
    | succ k ih =>
      intro p q j
      rw [Fin.sum_univ_succ]
      change toA (internalPowEquiv UA V m
        ((internalPowAdd UA cA.add m).hom.app V
          ((internalPowAct UA UA cA.mul m).hom.app V (p.1, q.1),
           (internalDot (internalPowZero UA cA.zero m) (internalPowAdd UA cA.add m)
             (internalPowAct UA UA cA.mul m) k).hom.app V (p.2, q.2))) j) = _
      rw [hPowAdd, hPowAct, ih p.2 q.2 j]
      rfl
  have hMapPowLeft : ∀ (V : Cᵒᵖ) (m k : ℕ) (q : (TauCeti.tensorPow (TauCeti.tensorPow UA m) k).obj.obj V)
      (t : (TauCeti.tensorPow UN m).obj.obj V) (i : Fin k),
      internalPowEquiv UN V k
        ((internalMapPowLeft (internalDot gN.zero gN.add sN m) k).hom.app V (q, t)) i =
        (internalDot gN.zero gN.add sN m).hom.app V
          (internalPowEquiv (TauCeti.tensorPow UA m) V k q i, t) := by
    intro V m k
    induction k with
    | zero => intro q t i; exact Fin.elim0 i
    | succ k ih =>
      intro q t i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro i'; exact ih q.2 t i'
  have hEqSec : ∀ {X Y : Sheaf J (Type w)} (f₁ f₂ : X ⟶ Y) (V : Cᵒᵖ),
      (∀ x : X.obj.obj V, f₁.hom.app V x = f₂.hom.app V x →
        ∃ e : (Limits.equalizer f₁ f₂).obj.obj V, (Limits.equalizer.ι f₁ f₂).hom.app V e = x) ∧
      Function.Injective ((Limits.equalizer.ι f₁ f₂).hom.app V) := by
    intro X Y f₁ f₂ V
    let evV : Sheaf J (Type w) ⥤ Type w :=
      sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj V
    have : HasSheafify J (Type w) := inferInstance
    have : Limits.PreservesLimitsOfSize.{w, w} (sheafToPresheaf J (Type w)) := inferInstance
    let eIso : (Limits.equalizer f₁ f₂).obj.obj V ≅
        { x : X.obj.obj V // f₁.hom.app V x = f₂.hom.app V x } :=
      Limits.PreservesEqualizer.iso evV f₁ f₂ ≪≫
        Limits.Types.equalizerIso (f₁.hom.app V) (f₂.hom.app V)
    have hι_inv : ∀ y : { x : X.obj.obj V // f₁.hom.app V x = f₂.hom.app V x },
        (Limits.equalizer.ι f₁ f₂).hom.app V (eIso.inv y) = y.1 := by
      intro y
      have h1 := ConcreteCategory.congr_hom (CC := fun X => X)
        (Limits.PreservesEqualizer.iso_inv_ι evV f₁ f₂)
        ((Limits.Types.equalizerIso (f₁.hom.app V) (f₂.hom.app V)).inv y)
      have h2 := ConcreteCategory.congr_hom (CC := fun X => X)
        (Limits.Types.equalizerIso_inv_comp_ι (f₁.hom.app V) (f₂.hom.app V)) y
      exact h1.trans h2
    refine ⟨?_, ?_⟩
    · intro x hx
      exact ⟨eIso.inv ⟨x, hx⟩, hι_inv ⟨x, hx⟩⟩
    · intro e₁ e₂ he
      have h1 : (eIso.hom e₁).1 = (eIso.hom e₂).1 := by
        have hi₁ : eIso.inv (eIso.hom e₁) = e₁ :=
          ConcreteCategory.congr_hom (CC := fun X => X) eIso.hom_inv_id e₁
        have hi₂ : eIso.inv (eIso.hom e₂) = e₂ :=
          ConcreteCategory.congr_hom (CC := fun X => X) eIso.hom_inv_id e₂
        rw [← hι_inv (eIso.hom e₁), ← hι_inv (eIso.hom e₂), hi₁, hi₂, he]
      have h2 := congrArg eIso.inv (Subtype.ext h1)
      have hi₁ : eIso.inv (eIso.hom e₁) = e₁ :=
        ConcreteCategory.congr_hom (CC := fun X => X) eIso.hom_inv_id e₁
      have hi₂ : eIso.inv (eIso.hom e₂) = e₂ :=
        ConcreteCategory.congr_hom (CC := fun X => X) eIso.hom_inv_id e₂
      rwa [hi₁, hi₂] at h2
  constructor
  · intro hEq n Y u v huv
    let modDotN := internalDot gN.zero gN.add sN n
    let Z := Limits.equalizer modDotN (toUnit _ ≫ gN.zero)
    let ιZ := Limits.equalizer.ι modDotN (toUnit _ ≫ gN.zero)
    apply InducedCategory.hom_ext
    ext U z
    let x := ιZ.hom.app U z
    let a : Fin n → A.obj.obj U := internalPowEquiv UA U n x.1
    let s : Fin n → N.val.obj U := internalPowEquiv UN U n x.2
    have has : ∑ i : Fin n, a i • s i = 0 := by
      have hz := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          (Limits.equalizer.condition modDotN (toUnit _ ≫ gN.zero))) U) z
      rw [← hModDot U n x.1 x.2]
      exact hz
    have hS := hEq U.unop n a s has
    have hsep := ((isSheaf_iff_isSheaf_of_type J Y.obj).1 Y.property).isSeparated
    refine (hsep _ hS).ext fun V g hg => ?_
    rcases hg with ⟨m, b, t, hs, ha⟩
    let rowMat := internalDot (internalPowZero UA cA.zero m) (internalPowAdd UA cA.add m)
      (internalPowAct UA UA cA.mul m) n
    let aV : (TauCeti.tensorPow UA n).obj.obj (Opposite.op V) :=
      (internalPowEquiv UA (Opposite.op V) n).symm fun i => A.obj.map g.op (a i)
    let bV : (TauCeti.tensorPow (TauCeti.tensorPow UA m) n).obj.obj (Opposite.op V) :=
      (internalPowEquiv (TauCeti.tensorPow UA m) (Opposite.op V) n).symm fun i =>
        (internalPowEquiv UA (Opposite.op V) m).symm (b i)
    let tV : (TauCeti.tensorPow UN m).obj.obj (Opposite.op V) :=
      (internalPowEquiv UN (Opposite.op V) m).symm t
    let domW := (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow (TauCeti.tensorPow UA m) n) ⊗ TauCeti.tensorPow UN m
    have hrow : (fst (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow (TauCeti.tensorPow UA m) n) (TauCeti.tensorPow UN m) ≫
        rowMat).hom.app (Opposite.op V) ((aV, bV), tV) =
        (toUnit domW ≫ internalPowZero UA cA.zero m).hom.app (Opposite.op V) ((aV, bV), tV) := by
      apply (internalPowEquiv UA (Opposite.op V) m).injective
      ext j
      change toA (internalPowEquiv UA (Opposite.op V) m (rowMat.hom.app (Opposite.op V) (aV, bV)) j) =
        toA (internalPowEquiv UA (Opposite.op V) m
          ((internalPowZero UA cA.zero m).hom.app (Opposite.op V) PUnit.unit) j)
      rw [hRowMat (Opposite.op V) m n aV bV j, hPowZero (Opposite.op V) m j]
      convert ha j using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [aV, bV, toA]
    obtain ⟨w, hw⟩ := (hEqSec
      (fst (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow (TauCeti.tensorPow UA m) n) (TauCeti.tensorPow UN m) ≫ rowMat)
      (toUnit domW ≫ internalPowZero UA cA.zero m) (Opposite.op V)).1 ((aV, bV), tV) hrow
    have hlift : (eqFlatFactorMap A N n m).hom.app (Opposite.op V) w = Z.obj.map g.op z := by
      apply (hEqSec modDotN (toUnit _ ≫ gN.zero) (Opposite.op V)).2
      have hfac : eqFlatFactorMap A N n m ≫ ιZ =
          Limits.equalizer.ι
            (fst (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow (TauCeti.tensorPow UA m) n) (TauCeti.tensorPow UN m) ≫ rowMat)
            (toUnit domW ≫ internalPowZero UA cA.zero m) ≫
          lift (fst _ _ ≫ fst _ _)
            (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫
              internalMapPowLeft (internalDot gN.zero gN.add sN m) n) := by
        dsimp only [eqFlatFactorMap, ιZ, rowMat, modDotN, domW]
        exact Limits.equalizer.lift_ι _ _
      have hfac_w := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hfac) (Opposite.op V)) w
      have hnatZ := ConcreteCategory.congr_hom (CC := fun X => X)
        (ιZ.hom.naturality g.op) z
      change ιZ.hom.app (Opposite.op V) (Z.obj.map g.op z) =
        (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow UN n).obj.map g.op x at hnatZ
      let ψ : domW ⟶ TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow UN n :=
        lift (fst _ _ ≫ fst _ _)
          (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫
            internalMapPowLeft (internalDot gN.zero gN.add sN m) n)
      have hψ : (eqFlatFactorMap A N n m ≫ ιZ).hom.app (Opposite.op V) w =
          ψ.hom.app (Opposite.op V) ((aV, bV), tV) :=
        hfac_w.trans (congrArg (ψ.hom.app (Opposite.op V)) hw)
      rw [show ιZ.hom.app (Opposite.op V) ((eqFlatFactorMap A N n m).hom.app (Opposite.op V) w) =
          (eqFlatFactorMap A N n m ≫ ιZ).hom.app (Opposite.op V) w from rfl, hψ, hnatZ]
      refine Prod.ext ?_ ?_
      · apply (internalPowEquiv UA (Opposite.op V) n).injective
        ext i
        change internalPowEquiv UA (Opposite.op V) n aV i =
          internalPowEquiv UA (Opposite.op V) n ((TauCeti.tensorPow UA n).obj.map g.op x.1) i
        rw [hPowNat UA g.op n x.1 i]
        exact congrFun (Equiv.apply_symm_apply (internalPowEquiv UA (Opposite.op V) n) _) i
      · apply (internalPowEquiv UN (Opposite.op V) n).injective
        ext i
        change toN (internalPowEquiv UN (Opposite.op V) n
            ((internalMapPowLeft (internalDot gN.zero gN.add sN m) n).hom.app (Opposite.op V)
              (bV, tV)) i) =
          toN (internalPowEquiv UN (Opposite.op V) n ((TauCeti.tensorPow UN n).obj.map g.op x.2) i)
        rw [hMapPowLeft (Opposite.op V) m n bV tV i, hModDot (Opposite.op V) m,
          hPowNat UN g.op n x.2 i]
        have hb : internalPowEquiv (TauCeti.tensorPow UA m) (Opposite.op V) n bV i =
            (internalPowEquiv UA (Opposite.op V) m).symm (b i) :=
          congrFun (Equiv.apply_symm_apply (internalPowEquiv (TauCeti.tensorPow UA m) (Opposite.op V) n) _) i
        rw [hb]
        refine (Finset.sum_congr rfl fun j _ => ?_).trans (hs i).symm
        exact congrArg₂ (fun (r : A.obj.obj (Opposite.op V)) (y : N.val.obj (Opposite.op V)) => r • y)
          (congrFun (Equiv.apply_symm_apply (internalPowEquiv UA (Opposite.op V) m) (b i)) j)
          (congrFun (Equiv.apply_symm_apply (internalPowEquiv UN (Opposite.op V) m) t) j)
    have hnu := ConcreteCategory.congr_hom (CC := fun X => X) (u.hom.naturality g.op) z
    have hnv := ConcreteCategory.congr_hom (CC := fun X => X) (v.hom.naturality g.op) z
    have huv_w := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (huv m)) (Opposite.op V)) w
    exact hnu.symm.trans ((congrArg (u.hom.app (Opposite.op V)) hlift.symm).trans
      (huv_w.trans ((congrArg (v.hom.app (Opposite.op V)) hlift).trans hnv)))
  · intro hJoint U n a s has
    let modDotN := internalDot gN.zero gN.add sN n
    let Z := Limits.equalizer modDotN (toUnit (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow UN n) ≫ gN.zero)
    let ιZ := Limits.equalizer.ι modDotN (toUnit (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow UN n) ≫ gN.zero)
    let Wobj (m : ℕ) : Sheaf J (Type w) :=
      Limits.equalizer
        (fst (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow (TauCeti.tensorPow UA m) n) (TauCeti.tensorPow UN m) ≫
          internalDot (internalPowZero UA cA.zero m) (internalPowAdd UA cA.add m)
            (internalPowAct UA UA cA.mul m) n)
        (toUnit ((TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow (TauCeti.tensorPow UA m) n) ⊗ TauCeti.tensorPow UN m) ≫
          internalPowZero UA cA.zero m)
    let liftingSieve (V : Cᵒᵖ) (z : Z.obj.obj V) : Sieve V.unop :=
      { arrows := fun W g =>
          ∃ (m : ℕ) (w : (Wobj m).obj.obj (Opposite.op W)),
            (eqFlatFactorMap A N n m).hom.app (Opposite.op W) w = Z.obj.map g.op z
        downward_closed := by
          rintro W W' g ⟨m, w, hw⟩ h
          refine ⟨m, (Wobj m).obj.map h.op w, ?_⟩
          have hnat := ConcreteCategory.congr_hom (CC := fun X => X)
            ((eqFlatFactorMap A N n m).hom.naturality h.op) w
          change (eqFlatFactorMap A N n m).hom.app (Opposite.op W') ((Wobj m).obj.map h.op w) =
            Z.obj.map h.op ((eqFlatFactorMap A N n m).hom.app (Opposite.op W) w) at hnat
          exact hnat.trans (by
            rw [hw, op_comp]
            exact (ConcreteCategory.congr_hom (CC := fun X => X) (Z.obj.map_comp g.op h.op) z).symm) }
    have hpull : ∀ {V₁ V₂ : Cᵒᵖ} (g : V₁ ⟶ V₂) (z : Z.obj.obj V₁),
        (liftingSieve V₁ z).pullback g.unop = liftingSieve V₂ (Z.obj.map g z) := by
      intro V₁ V₂ g z
      ext W h
      simp only [Sieve.pullback_apply, liftingSieve, op_comp]
      constructor <;> rintro ⟨m, w, hw⟩ <;> refine ⟨m, w, ?_⟩
      · exact hw.trans (ConcreteCategory.congr_hom (CC := fun X => X) (Z.obj.map_comp g h.op) z)
      · exact hw.trans (ConcreteCategory.congr_hom (CC := fun X => X) (Z.obj.map_comp g h.op) z).symm
    let u : Z ⟶ Sheaf.Ω J := ObjectProperty.homMk
      { app := fun V => ↾(fun _ => ⟨(⊤ : Sieve V.unop), fun _ _ _ => trivial⟩)
        naturality := fun {V₁ V₂} g => by
          ext z
          apply Subtype.ext
          exact Sieve.ext fun W h => Iff.intro (fun _ => trivial) (fun _ => trivial) }
    let v : Z ⟶ Sheaf.Ω J := ObjectProperty.homMk
      { app := fun V => ↾(fun z => ⟨J.close (liftingSieve V z), J.close_isClosed _⟩)
        naturality := fun {V₁ V₂} g => by
          ext z
          apply Subtype.ext
          refine Sieve.ext fun W h => ?_
          change (liftingSieve V₂ (Z.obj.map g z)).pullback h ∈ J W ↔
            (liftingSieve V₁ z).pullback (h ≫ g.unop) ∈ J W
          rw [← hpull g z, Sieve.pullback_comp] }
    have huv : u = v := hJoint n (Sheaf.Ω J) u v fun m => by
      apply InducedCategory.hom_ext
      ext V w
      apply Subtype.ext
      refine Sieve.ext fun W h => ?_
      change True ↔ (liftingSieve V ((eqFlatFactorMap A N n m).hom.app V w)).pullback h ∈ J W
      rw [true_iff]
      refine J.superset_covering ?_ (J.top_mem W)
      intro W' r _
      refine ⟨m, (Wobj m).obj.map (r ≫ h).op w, ?_⟩
      exact ConcreteCategory.congr_hom (CC := fun X => X)
        ((eqFlatFactorMap A N n m).hom.naturality (r ≫ h).op) w
    let pU : (TauCeti.tensorPow UA n).obj.obj (Opposite.op U) :=
      (internalPowEquiv UA (Opposite.op U) n).symm a
    let qU : (TauCeti.tensorPow UN n).obj.obj (Opposite.op U) :=
      (internalPowEquiv UN (Opposite.op U) n).symm s
    have hdotU : modDotN.hom.app (Opposite.op U) (pU, qU) =
        (toUnit (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow UN n) ≫ gN.zero).hom.app (Opposite.op U) (pU, qU) := by
      change toN (modDotN.hom.app (Opposite.op U) (pU, qU)) = (0 : N.val.obj (Opposite.op U))
      rw [hModDot (Opposite.op U) n pU qU]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans has
      exact congrArg₂ (fun (r : A.obj.obj (Opposite.op U)) (y : N.val.obj (Opposite.op U)) => r • y)
        (congrFun (Equiv.apply_symm_apply (internalPowEquiv UA (Opposite.op U) n) a) i)
        (congrFun (Equiv.apply_symm_apply (internalPowEquiv UN (Opposite.op U) n) s) i)
    obtain ⟨z, hz⟩ := (hEqSec modDotN (toUnit (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow UN n) ≫ gN.zero)
      (Opposite.op U)).1 (pU, qU) hdotU
    have hz_eq := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom huv) (Opposite.op U)) z
    have hmem_top : (J.close (liftingSieve (Opposite.op U) z)).arrows (𝟙 U) := by
      have := congrArg Subtype.val hz_eq
      change (⊤ : Sieve U) = J.close (liftingSieve (Opposite.op U) z) at this
      rw [← this]
      trivial
    have hlift_cov : liftingSieve (Opposite.op U) z ∈ J U := by
      exact (J.covering_iff_covers_id _).2 hmem_top
    refine J.superset_covering ?_ hlift_cov
    rintro V g ⟨m, w, hw⟩
    let rowMat := internalDot (internalPowZero UA cA.zero m) (internalPowAdd UA cA.add m)
      (internalPowAct UA UA cA.mul m) n
    let domW := (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow (TauCeti.tensorPow UA m) n) ⊗ TauCeti.tensorPow UN m
    let x := (Limits.equalizer.ι
      (fst (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow (TauCeti.tensorPow UA m) n) (TauCeti.tensorPow UN m) ≫ rowMat)
      (toUnit domW ≫ internalPowZero UA cA.zero m)).hom.app (Opposite.op V) w
    let b : Fin n → Fin m → A.obj.obj (Opposite.op V) := fun i j =>
      internalPowEquiv UA (Opposite.op V) m
        (internalPowEquiv (TauCeti.tensorPow UA m) (Opposite.op V) n x.1.2 i) j
    let t : Fin m → N.val.obj (Opposite.op V) := internalPowEquiv UN (Opposite.op V) m x.2
    have hfac : eqFlatFactorMap A N n m ≫ ιZ =
        Limits.equalizer.ι
          (fst (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow (TauCeti.tensorPow UA m) n) (TauCeti.tensorPow UN m) ≫ rowMat)
          (toUnit domW ≫ internalPowZero UA cA.zero m) ≫
        lift (fst _ _ ≫ fst _ _)
          (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫
            internalMapPowLeft (internalDot gN.zero gN.add sN m) n) := by
      dsimp only [eqFlatFactorMap, ιZ, rowMat, modDotN, domW]
      exact Limits.equalizer.lift_ι _ _
    have hzw : (x.1.1,
        (internalMapPowLeft (internalDot gN.zero gN.add sN m) n).hom.app (Opposite.op V)
          (x.1.2, x.2)) =
        (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow UN n).obj.map g.op (pU, qU) := by
      have hfac_w := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hfac) (Opposite.op V)) w
      have hnatZ := ConcreteCategory.congr_hom (CC := fun X => X) (ιZ.hom.naturality g.op) z
      change ιZ.hom.app (Opposite.op V) (Z.obj.map g.op z) =
        (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow UN n).obj.map g.op (ιZ.hom.app (Opposite.op U) z) at hnatZ
      have h1 : (eqFlatFactorMap A N n m ≫ ιZ).hom.app (Opposite.op V) w =
          (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow UN n).obj.map g.op (pU, qU) := by
        change ιZ.hom.app (Opposite.op V) ((eqFlatFactorMap A N n m).hom.app (Opposite.op V) w) = _
        rw [hw, hnatZ, hz]
      exact hfac_w.symm.trans h1
    have hzw' : (x.1.1,
        (internalMapPowLeft (internalDot gN.zero gN.add sN m) n).hom.app (Opposite.op V)
          (x.1.2, x.2)) =
        ((TauCeti.tensorPow UA n).obj.map g.op pU, (TauCeti.tensorPow UN n).obj.map g.op qU) := hzw
    have ha_eq : ∀ i : Fin n,
        toA (internalPowEquiv UA (Opposite.op V) n x.1.1 i) = A.obj.map g.op (a i) := by
      intro i
      have h1 := congrArg (fun p => internalPowEquiv UA (Opposite.op V) n p.1 i) hzw'
      dsimp only at h1
      rw [hPowNat UA g.op n pU i] at h1
      exact h1.trans (congrArg (fun y => UA.obj.map g.op y)
        (congrFun (Equiv.apply_symm_apply (internalPowEquiv UA (Opposite.op U) n) a) i))
    refine ⟨m, b, t, ?_, ?_⟩
    · intro i
      have h2 := congrArg (fun p => toN (internalPowEquiv UN (Opposite.op V) n p.2 i)) hzw'
      dsimp only at h2
      rw [hPowNat UN g.op n qU i] at h2
      have h2' : toN (internalPowEquiv UN (Opposite.op V) n
          ((internalMapPowLeft (internalDot gN.zero gN.add sN m) n).hom.app (Opposite.op V)
            (x.1.2, x.2)) i) =
          (N.val.map g.op (s i) : N.val.obj (Opposite.op V)) := by
        exact h2.trans (congrArg (fun y => UN.obj.map g.op y)
          (congrFun (Equiv.apply_symm_apply (internalPowEquiv UN (Opposite.op U) n) s) i))
      rw [← h2', hMapPowLeft (Opposite.op V) m n x.1.2 x.2 i, hModDot (Opposite.op V) m]
    · intro j
      have hcond := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          (Limits.equalizer.condition
            (fst (TauCeti.tensorPow UA n ⊗ TauCeti.tensorPow (TauCeti.tensorPow UA m) n) (TauCeti.tensorPow UN m) ≫ rowMat)
            (toUnit domW ≫ internalPowZero UA cA.zero m))) (Opposite.op V)) w
      have hj := congrArg (fun v => toA (internalPowEquiv UA (Opposite.op V) m v j)) hcond
      change toA (internalPowEquiv UA (Opposite.op V) m (rowMat.hom.app (Opposite.op V) (x.1.1, x.1.2)) j) =
        toA (internalPowEquiv UA (Opposite.op V) m
          ((internalPowZero UA cA.zero m).hom.app (Opposite.op V) PUnit.unit) j) at hj
      rw [hRowMat (Opposite.op V) m n x.1.1 x.1.2 j, hPowZero (Opposite.op V) m j] at hj
      rw [← hj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha_eq i]

/-- The module inverse image along a geometric morphism preserves the equational flatness
criterion. -/
theorem equationalFlat_moduleInverseImage {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R)) (hEq : EquationalFlat R M) :
    EquationalFlat ((ringedInverseImage f).obj R) ((moduleInverseImage f R).obj M) := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : Limits.PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  have hJoint := (equationalFlat_iff_jointlyEpi R M).1 hEq
  rw [equationalFlat_iff_jointlyEpi]
  intro n Y u v huv
  let B := (ringedInverseImage f).obj R
  let N := (moduleInverseImage f R).obj M
  let UR := (sheafCompose J (forget CommRingCat.{w})).obj R
  let UM := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})).obj M
  let UB := (sheafCompose K (forget CommRingCat.{w})).obj B
  let UN := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj N
  let cR := ((sheafCommRingEquivCommRingObj J).functor.obj R).commRingObj
  let gM := moduleSheafAdditiveObject R M
  let sM := moduleSheafScalarAction R M
  let cB := ((sheafCommRingEquivCommRingObj K).functor.obj B).commRingObj
  let gN := moduleSheafAdditiveObject B N
  let sN := moduleSheafScalarAction B N
  let zeroR : 𝟙_ (Sheaf J (Type w)) ⟶ UR := cR.zero
  let addR : UR ⊗ UR ⟶ UR := cR.add
  let mulR : UR ⊗ UR ⟶ UR := cR.mul
  let zeroM : 𝟙_ (Sheaf J (Type w)) ⟶ UM := gM.zero
  let addM : UM ⊗ UM ⟶ UM := gM.add
  let zeroB : 𝟙_ (Sheaf K (Type w)) ⟶ UB := cB.zero
  let addB : UB ⊗ UB ⟶ UB := cB.add
  let mulB : UB ⊗ UB ⟶ UB := cB.mul
  let zeroN : 𝟙_ (Sheaf K (Type w)) ⟶ UN := gN.zero
  let addN : UN ⊗ UN ⟶ UN := gN.add
  have hZeroB : zeroB = Functor.LaxMonoidal.ε f.L ≫ f.L.map zeroR := by
    apply InducedCategory.hom_ext; ext V x; rfl
  have hAddB : addB = Functor.LaxMonoidal.μ f.L UR UR ≫ f.L.map addR := by
    apply InducedCategory.hom_ext; ext V x; rfl
  have hMulB : mulB = Functor.LaxMonoidal.μ f.L UR UR ≫ f.L.map mulR := by
    apply InducedCategory.hom_ext; ext V x; rfl
  have hZeroN : zeroN = Functor.LaxMonoidal.ε f.L ≫ f.L.map zeroM := by
    apply InducedCategory.hom_ext; ext V x; rfl
  have hAddN : addN = Functor.LaxMonoidal.μ f.L UM UM ≫ f.L.map addM := by
    apply InducedCategory.hom_ext; ext V x; rfl
  have hActN : sN = Functor.LaxMonoidal.μ f.L UR UM ≫ f.L.map sM := by
    apply InducedCategory.hom_ext; ext V x; rfl
  have idTensor : ∀ {X X' Z : Sheaf K (Type w)} (g : X ⊗ X' ⟶ Z), (𝟙 X ⊗ₘ 𝟙 X') ≫ g = g :=
    fun {X X' _} g => (congrArg (· ≫ g) (id_tensorHom_id X X')).trans (Category.id_comp g)
  let eR : f.L.obj UR ⟶ UB := 𝟙 (f.L.obj UR)
  let eM : f.L.obj UM ⟶ UN := 𝟙 (f.L.obj UM)
  haveI : IsIso eR := IsIso.id (f.L.obj UR)
  haveI : IsIso eM := IsIso.id (f.L.obj UM)
  obtain ⟨θ, hθ, hsq⟩ := eqFlatFactor_transport f.L (A := UR) (N := UM) (A' := UB) (N' := UN)
    eR eM
    (zA := zeroR) (addA := addR) (mulA := mulR) (zN := zeroM) (addN := addM) (sN := sM)
    (zA' := zeroB) (addA' := addB) (mulA' := mulB) (zN' := zeroN) (addN' := addN) (sN' := sN)
    ((congrArg (Functor.LaxMonoidal.ε f.L ≫ ·) (Category.comp_id _)).trans hZeroB.symm)
    ((congrArg (Functor.LaxMonoidal.μ f.L UR UR ≫ ·) (Category.comp_id _)).trans
      (hAddB.symm.trans (idTensor addB).symm))
    ((congrArg (Functor.LaxMonoidal.μ f.L UR UR ≫ ·) (Category.comp_id _)).trans
      (hMulB.symm.trans (idTensor mulB).symm))
    ((congrArg (Functor.LaxMonoidal.ε f.L ≫ ·) (Category.comp_id _)).trans hZeroN.symm)
    ((congrArg (Functor.LaxMonoidal.μ f.L UM UM ≫ ·) (Category.comp_id _)).trans
      (hAddN.symm.trans (idTensor addN).symm))
    ((congrArg (Functor.LaxMonoidal.μ f.L UR UM ≫ ·) (Category.comp_id _)).trans
      (hActN.symm.trans (idTensor sN).symm)) n
  have hm : ∀ m : ℕ, f.L.map (eqFlatFactorMap R M n m) ≫ θ ≫ u =
      f.L.map (eqFlatFactorMap R M n m) ≫ θ ≫ v := by
    intro m
    obtain ⟨θW, hW⟩ := hsq m (eqFlatFactorMap R M n m) (eqFlatFactorMap B N n m)
      (Limits.equalizer.lift_ι _ _) (Limits.equalizer.lift_ι _ _)
    calc f.L.map (eqFlatFactorMap R M n m) ≫ θ ≫ u
        = (f.L.map (eqFlatFactorMap R M n m) ≫ θ) ≫ u := (Category.assoc _ _ _).symm
      _ = (θW ≫ eqFlatFactorMap B N n m) ≫ u := by rw [hW]
      _ = θW ≫ eqFlatFactorMap B N n m ≫ u := Category.assoc _ _ _
      _ = θW ≫ eqFlatFactorMap B N n m ≫ v := by rw [huv m]
      _ = (θW ≫ eqFlatFactorMap B N n m) ≫ v := (Category.assoc _ _ _).symm
      _ = (f.L.map (eqFlatFactorMap R M n m) ≫ θ) ≫ v := by rw [hW]
      _ = f.L.map (eqFlatFactorMap R M n m) ≫ θ ≫ v := Category.assoc _ _ _
  have hadj : f.adj.homEquiv _ Y (θ ≫ u) = f.adj.homEquiv _ Y (θ ≫ v) := by
    refine hJoint n (f.R.obj Y) _ _ fun m => ?_
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left, hm m]
  exact (cancel_epi θ).1 ((f.adj.homEquiv _ Y).injective hadj)

end InternalEquationalFlat

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The module inverse image along a geometric morphism preserves flat module sheaves. -/
@[blueprint "inverse_image_preserves_flat"]
theorem inverseImage_preserves_flat
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R)) (hM : Flat R M) :
    Flat ((ringedInverseImage f).obj R) ((moduleInverseImage f R).obj M) := by
  exact flat_of_equationalFlat _ _
    (equationalFlat_moduleInverseImage f R M (equationalFlat_of_flat R M hM))

end CategoryTheory.Sheaf
