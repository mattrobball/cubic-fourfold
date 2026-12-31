module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import Mathlib.Algebra.Homology.ShortComplex.Linear

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.affine_etale_module_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_local_cover_lifting.etale_comp_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.EpiMono

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

@[blueprint "torus_weight_image_coproduct"]
theorem torusWeight_imageCoproduct {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (hc : ModuleWeightChartCompat r Y hY) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    (∀ (H : DifferentialStackModules YOver.X)
        (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
        (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H),
        IsIso (Limits.Sigma.desc
          (fun χ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
            Limits.image.ι (moduleWeightProjector r Y hY H hH lin χ.down)))) := by
  intro T YOver hTY hTTY RY act H hH lin
  classical
  let Λ := TauCeti.SplitTorus.characterGroup (Fin r)
  let e : Λ → (H ⟶ H) := fun χ => moduleWeightProjector r Y hY H hH lin χ
  let Hsub : ULift.{u + 1} Λ → DifferentialStackModules YOver.X := fun χ => Limits.image (e χ.down)
  let imgι : ∀ χ : ULift.{u + 1} Λ, Hsub χ ⟶ H := fun χ => Limits.image.ι (e χ.down)
  let φ : (∐ Hsub) ⟶ H := Limits.Sigma.desc imgι
  let p : Λ → (H ⟶ ∐ Hsub) := fun χ => Limits.factorThruImage (e χ) ≫ Limits.Sigma.ι Hsub (ULift.up χ)
  -- Step 1: Idempotence and orthogonality of the weight projectors.
  obtain ⟨hidem_all, horth_all⟩ := torusWeight_projectorProducts r Y hY hc
  have hidem : ∀ χ : Λ, e χ ≫ e χ = e χ := fun χ => hidem_all H hH lin χ
  have horth : ∀ χ χ' : Λ, χ ≠ χ' → e χ ≫ e χ' = 0 := fun χ χ' hne => horth_all H hH lin χ χ' hne
  have hι_fac_self : ∀ χ : Λ, Limits.image.ι (e χ) ≫ Limits.factorThruImage (e χ) = 𝟙 (Limits.image (e χ)) := by
    intro χ
    rw [← cancel_mono (Limits.image.ι (e χ)), ← cancel_epi (Limits.factorThruImage (e χ))]
    simp only [Category.assoc, Limits.image.fac, Category.id_comp, Limits.image.fac_assoc, hidem χ]
  have hι_fac_ne : ∀ χ χ' : Λ, χ ≠ χ' → Limits.image.ι (e χ) ≫ Limits.factorThruImage (e χ') = 0 := by
    intro χ χ' hne
    rw [← cancel_mono (Limits.image.ι (e χ')), ← cancel_epi (Limits.factorThruImage (e χ))]
    simp only [Category.assoc, Limits.image.fac, Limits.image.fac_assoc, horth χ χ' hne,
      Limits.comp_zero, Limits.zero_comp]
  -- Step 2: Pointwise injectivity of `image.ι (e χ)`.
  have hι_inj : ∀ (χ : Λ) (V : (AlgebraicSpaceEtaleObject YOver.X.toSchPseudofunctor)ᵒᵖ),
      Function.Injective ((Limits.image.ι (e χ)).val.app V) := by
    intro χ V
    have hmono : Mono ((Limits.image.ι (e χ)).val.app V) :=
      (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ V).map_mono (Limits.image.ι (e χ))
    exact (ModuleCat.mono_iff_injective _).mp hmono
  -- Step 3: Chartwise comodule structures and finite support of `p χ`.
  obtain ⟨coact, hproj⟩ := moduleWeightChartCompat_exists_comodule r Y hY hc H hH lin
  have hsupp : ∀ (U : AffineEtaleChart YOver.X) (s : H.val.obj (op U.object)),
      (Function.support (fun χ : Λ => ((p χ).val.app (op U.object)) s)).Finite := by
    intro U s
    let := Module.compHom (H.val.obj (op U.object)) U.ringHom
    let := coact U
    refine (Finset.finite_toSet
      (TauCeti.Comodule.weightDecomposition U.A Λ (H.val.obj (op U.object)) s).support).subset ?_
    intro χ hχ
    simp only [Function.mem_support, ne_eq] at hχ
    rw [Finset.mem_coe, Finsupp.mem_support_iff, TauCeti.Comodule.weightDecomposition_apply]
    intro hw0
    apply hχ
    have he0 : ((e χ).val.app (op U.object)) s = 0 := (hproj U χ s).trans hw0
    have hfac0 : ((Limits.factorThruImage (e χ)).val.app (op U.object)) s = 0 := by
      apply hι_inj χ (op U.object)
      rw [map_zero]
      have hfac_eq := ConcreteCategory.congr_hom
        (congrArg (fun f => f.val.app (op U.object)) (Limits.image.fac (e χ))) s
      simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] using
        hfac_eq.trans he0
    change ((Limits.Sigma.ι Hsub (ULift.up χ)).val.app (op U.object))
      (((Limits.factorThruImage (e χ)).val.app (op U.object)) s) = 0
    rw [hfac0, map_zero]
  -- Step 4: Local inverse `ψ_raw` on sections and its properties on affine étale charts.
  let ψ_raw (V : AlgebraicSpaceEtaleObject YOver.X.toSchPseudofunctor)
      (s : H.val.obj (op V)) : (∐ Hsub).val.obj (op V) :=
    ∑ᶠ χ : Λ, ((p χ).val.app (op V)) s
  have hψ_add : ∀ (U : AffineEtaleChart YOver.X) (s₁ s₂ : H.val.obj (op U.object)),
      ψ_raw U.object (s₁ + s₂) = ψ_raw U.object s₁ + ψ_raw U.object s₂ := by
    intro U s₁ s₂
    dsimp only [ψ_raw]
    simp_rw [map_add]
    exact finsum_add_distrib (hsupp U s₁) (hsupp U s₂)
  have hψ_smul : ∀ (U : AffineEtaleChart YOver.X)
      (a : (ringCatSheaf RY).obj.obj (op U.object)) (s : H.val.obj (op U.object)),
      ψ_raw U.object (a • s) = a • ψ_raw U.object s := by
    intro U a s
    dsimp only [ψ_raw]
    simp_rw [map_smul]
    exact (map_finsum (AddMonoidHom.mk' (fun x : (∐ Hsub).val.obj (op U.object) => a • x)
      (fun x y => smul_add a x y)) (hsupp U s)).symm
  have hψ_map : ∀ (U V : AffineEtaleChart YOver.X) (f : V.object ⟶ U.object)
      (s : H.val.obj (op U.object)),
      (∐ Hsub).val.map f.op (ψ_raw U.object s) = ψ_raw V.object (H.val.map f.op s) := by
    intro U V f s
    dsimp only [ψ_raw]
    rw [map_finsum ((∐ Hsub).val.map f.op).hom (hsupp U s)]
    congr 1
    ext χ
    exact (ConcreteCategory.congr_hom ((p χ).val.naturality f.op) s).symm
  -- Step 5: Every object of the small étale site is covered by affine étale charts.
  have hcover : ∀ V : AlgebraicSpaceEtaleObject YOver.X.toSchPseudofunctor,
      ∃ (I : Type u) (chart : I → AffineEtaleChart YOver.X)
        (g : ∀ i : I, (chart i).object ⟶ V),
        Sieve.generate (Presieve.ofArrows (fun i => (chart i).object) g) ∈
          etaleTopology YOver.X.toSchPseudofunctor V := by
    intro V
    obtain ⟨S₀, a, ha⟩ := V.V.property.exists_etaleAtlas
    let cov := S₀.affineCover
    let φc : ∀ i : cov.I₀, AlgSpace.ofScheme.obj (cov.X i) ⟶ V.V := fun i =>
      ObjectProperty.homMk (yoneda.map (cov.f i) ≫ a)
    have hφ_etale : ∀ i : cov.I₀, IsEtaleSpaceHom (φc i) := fun i => by
      refine isEtaleSpaceHom_comp_etaleAtlas (S := AlgSpace.ofScheme.obj (cov.X i))
        (yoneda.map (cov.f i)) ?_ a ha
      refine ⟨⟨cov.X i, 𝟙 _, .of_isIso _⟩, ?_⟩
      change Etale (yoneda.preimage (𝟙 _ ≫ yoneda.map (cov.f i)))
      rw [Category.id_comp, Functor.preimage_map]
      infer_instance
    let W : cov.I₀ → AlgebraicSpaceEtaleObject YOver.X.toSchPseudofunctor := fun i =>
      { V := AlgSpace.ofScheme.obj (cov.X i)
        v := (HodgeAtoms.Stack.ofPresheafHom (φc i).hom).vcomp V.v
        isEtale := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 (hφ_etale i)) V.isEtale }
    let chart : cov.I₀ → AffineEtaleChart YOver.X := fun i =>
      { object := W i
        U := cov.X i
        chart := Iso.refl _
        A := Γ(cov.X i, ⊤)
        specIso := (cov.X i).isoSpec }
    let g_mor : ∀ i : cov.I₀, (chart i).object ⟶ V := fun i =>
      (⟨φc i, Iso.refl _⟩ : EtaleSiteHom (W i) V)
    refine ⟨cov.I₀, chart, g_mor, Precoverage.generate_mem_toGrothendieck ?_⟩
    rw [etalePrecoverage_mem_iff]
    refine ⟨?_, ?_⟩
    · rintro U u ⟨i⟩
      exact hφ_etale i
    · intro x
      obtain ⟨q, hq⟩ := exists_points_lift_of_isPullback
        (IsPullback.of_id_fst (f := 𝟙 V.V.obj)) ha x x (by simp)
      obtain ⟨t, rfl⟩ := Points.exists_rep q
      obtain ⟨L, hL, ⟨eL⟩⟩ := t.isSpecOfField
      have hone_ne_zero : (1 : L) ≠ 0 := by
        intro h10
        obtain ⟨x, y, hxy⟩ := hL.exists_pair_ne
        exact hxy (by rw [← mul_one x, ← mul_one y, h10, mul_zero, mul_zero])
      have hbot : (⊥ : Ideal L).IsPrime := by
        refine ⟨by rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_bot]; exact hone_ne_zero, ?_⟩
        intro a b hab
        by_cases ha0 : a = 0
        · exact Or.inl (Ideal.mem_bot.mpr ha0)
        · by_cases hb0 : b = 0
          · exact Or.inr (Ideal.mem_bot.mpr hb0)
          · exfalso
            obtain ⟨a', ha'⟩ := hL.mul_inv_cancel ha0
            obtain ⟨b', hb'⟩ := hL.mul_inv_cancel hb0
            apply hone_ne_zero
            calc
              (1 : L) = (a * a') * (b * b') := by rw [ha', hb', mul_one]
              _ = (a * b) * (a' * b') := by ring
              _ = 0 := by rw [Ideal.mem_bot.mp hab, zero_mul]
      have hspec_sub : ∀ z₁ z₂ : Spec L, z₁ = z₂ := fun z₁ z₂ => by
        apply PrimeSpectrum.ext
        ext a
        have hmem : ∀ z : PrimeSpectrum L, a ∈ z.asIdeal ↔ a = 0 := fun z =>
          ⟨fun ha => by
            by_contra ha0
            obtain ⟨b, hb⟩ := hL.mul_inv_cancel ha0
            exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (isUnit_iff_exists_inv.mpr ⟨b, hb⟩)),
          by rintro rfl; exact z.asIdeal.zero_mem⟩
        exact (hmem z₁).trans (hmem z₂).symm
      let pt : t.S := eL.inv.base (⟨⊥, hbot⟩ : PrimeSpectrum L)
      let i : cov.I₀ := cov.idx (t.x.base pt)
      have hsub : Set.range t.x.base ⊆ Set.range (cov.f i).base := by
        rintro _ ⟨y, rfl⟩
        have hy : y = pt := by
          have h1 : eL.hom.base y = eL.hom.base pt := hspec_sub _ _
          have h2 := congrArg eL.inv.base h1
          have h3 : ∀ z : t.S, eL.inv.base (eL.hom.base z) = z := fun z => by
            change (eL.hom ≫ eL.inv).base z = z
            rw [eL.hom_inv_id]
            rfl
          simpa only [h3] using h2
        subst hy
        exact cov.covers (t.x.base pt)
      let lift_t : t.S ⟶ cov.X i := IsOpenImmersion.lift (cov.f i) t.x hsub
      refine ⟨(chart i).object, g_mor i, ⟨i⟩, Points.mk ⟨t.S, t.isSpecOfField, lift_t⟩, ?_⟩
      change Points.map (yoneda.map (cov.f i) ≫ a) (Points.mk ⟨t.S, t.isSpecOfField, lift_t⟩) = x
      rw [Points.map_mk]
      have hfac : (yoneda.map (cov.f i) ≫ a).app (op t.S) lift_t = a.app (op t.S) t.x := by
        change a.app (op t.S) (lift_t ≫ cov.f i) = a.app (op t.S) t.x
        rw [IsOpenImmersion.lift_fac]
      have hmk : Points.mk ⟨t.S, t.isSpecOfField, (yoneda.map (cov.f i) ≫ a).app (op t.S) lift_t⟩ =
          Points.map (a ≫ 𝟙 V.V.obj) (Points.mk t) := by
        rw [Category.comp_id, Points.map_mk]
        congr 2
      exact hmk.trans hq
  -- Step 6: Sheaf condition and descent of `ψ_raw` to a global morphism `ψ : H ⟶ ∐ Hsub`.
  have hmap_comp_S : ∀ {A B C : AlgebraicSpaceEtaleObject YOver.X.toSchPseudofunctor}
      (f : A ⟶ B) (g : B ⟶ C) (x : (∐ Hsub).val.obj (op C)),
      (∐ Hsub).val.map f.op ((∐ Hsub).val.map g.op x) = (∐ Hsub).val.map (f ≫ g).op x := by
    intro A B C f g x
    exact (ConcreteCategory.congr_hom ((∐ Hsub).val.presheaf.map_comp g.op f.op) x).symm
  have hmap_id_S : ∀ {A : AlgebraicSpaceEtaleObject YOver.X.toSchPseudofunctor}
      (x : (∐ Hsub).val.obj (op A)),
      (∐ Hsub).val.map (𝟙 A).op x = x := by
    intro A x
    exact ConcreteCategory.congr_hom ((∐ Hsub).val.presheaf.map_id (op A)) x
  have hmap_comp_H : ∀ {A B C : AlgebraicSpaceEtaleObject YOver.X.toSchPseudofunctor}
      (f : A ⟶ B) (g : B ⟶ C) (s : H.val.obj (op C)),
      H.val.map f.op (H.val.map g.op s) = H.val.map (f ≫ g).op s := by
    intro A B C f g s
    exact (ConcreteCategory.congr_hom (H.val.presheaf.map_comp g.op f.op) s).symm
  have hmap_id_H : ∀ {A : AlgebraicSpaceEtaleObject YOver.X.toSchPseudofunctor}
      (s : H.val.obj (op A)),
      H.val.map (𝟙 A).op s = s := by
    intro A s
    exact ConcreteCategory.congr_hom (H.val.presheaf.map_id (op A)) s
  let P := (∐ Hsub).val.presheaf ⋙ forget AddCommGrpCat
  have hP_sheaf : Presieve.IsSheaf (etaleTopology YOver.X.toSchPseudofunctor) P :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology YOver.X.toSchPseudofunctor)
        (∐ Hsub).val.presheaf (forget AddCommGrpCat)).mp (∐ Hsub).isSheaf)
  have hsep_chart : ∀ (V : AlgebraicSpaceEtaleObject YOver.X.toSchPseudofunctor)
      (x y : (∐ Hsub).val.obj (op V)),
      (∀ (U : AffineEtaleChart YOver.X) (f : U.object ⟶ V),
        (∐ Hsub).val.map f.op x = (∐ Hsub).val.map f.op y) → x = y := by
    intro V x y hxy
    obtain ⟨I, chart, g, hS_mem⟩ := hcover V
    have hsep : (Presieve.ofArrows (fun i => (chart i).object) g).IsSeparatedFor P :=
      Presieve.isSeparatedFor_iff_generate.mpr (hP_sheaf.isSeparated _ hS_mem)
    apply hsep.ext
    rintro U u ⟨i⟩
    exact hxy (chart i) (g i)
  have hψ_exists_unique : ∀ (V : AlgebraicSpaceEtaleObject YOver.X.toSchPseudofunctor)
      (s : H.val.obj (op V)),
      ∃! x : (∐ Hsub).val.obj (op V),
        ∀ (U : AffineEtaleChart YOver.X) (f : U.object ⟶ V),
          (∐ Hsub).val.map f.op x = ψ_raw U.object (H.val.map f.op s) := by
    intro V s
    obtain ⟨I, chart, g, hS_mem⟩ := hcover V
    let R := Presieve.ofArrows (fun i => (chart i).object) g
    have hR_sheaf : R.IsSheafFor P :=
      (Presieve.isSheafFor_iff_generate R).mpr (hP_sheaf _ hS_mem)
    let fam : Presieve.FamilyOfElements P R := fun Z f _ => ψ_raw Z (H.val.map f.op s)
    have hcompat : fam.Compatible := by
      intro Z₁ Z₂ Z u₁ u₂ f₁ f₂ hf₁ hf₂ hcomm
      cases hf₁ with | mk i₁ =>
      cases hf₂ with | mk i₂ =>
      apply hsep_chart Z
      intro W k
      change (∐ Hsub).val.map k.op ((∐ Hsub).val.map u₁.op (ψ_raw (chart i₁).object (H.val.map (g i₁).op s))) =
        (∐ Hsub).val.map k.op ((∐ Hsub).val.map u₂.op (ψ_raw (chart i₂).object (H.val.map (g i₂).op s)))
      rw [hmap_comp_S, hmap_comp_S, hψ_map (chart i₁) W (k ≫ u₁), hψ_map (chart i₂) W (k ≫ u₂),
        hmap_comp_H, hmap_comp_H, Category.assoc, Category.assoc, hcomm]
    let x : (∐ Hsub).val.obj (op V) := hR_sheaf.amalgamate fam hcompat
    have hx_all : ∀ (U : AffineEtaleChart YOver.X) (f : U.object ⟶ V),
        (∐ Hsub).val.map f.op x = ψ_raw U.object (H.val.map f.op s) := by
      intro U f
      let S := Sieve.generate R
      have hSpb : S.pullback f ∈ etaleTopology YOver.X.toSchPseudofunctor U.object :=
        (etaleTopology YOver.X.toSchPseudofunctor).pullback_stable f hS_mem
      apply (hP_sheaf.isSeparated _ hSpb).ext
      intro Z h hh
      rcases hh with ⟨Z', a, f', hf', hcomm⟩
      cases hf' with | mk i =>
      apply hsep_chart Z
      intro W k
      have hx_i : (∐ Hsub).val.map (g i).op x = ψ_raw (chart i).object (H.val.map (g i).op s) :=
        hR_sheaf.valid_glue hcompat (g i) ⟨i⟩
      change (∐ Hsub).val.map k.op ((∐ Hsub).val.map h.op ((∐ Hsub).val.map f.op x)) =
        (∐ Hsub).val.map k.op ((∐ Hsub).val.map h.op (ψ_raw U.object (H.val.map f.op s)))
      rw [hmap_comp_S, hmap_comp_S, hmap_comp_S, Category.assoc, ← hcomm, ← Category.assoc,
        ← hmap_comp_S, hx_i, hψ_map (chart i) W (k ≫ a), hψ_map U W (k ≫ h),
        hmap_comp_H, hmap_comp_H, Category.assoc, Category.assoc, hcomm]
    exact ⟨x, hx_all, fun y hy => hsep_chart V y x fun U f => (hy U f).trans (hx_all U f).symm⟩
  -- Step 7: Package the descended sections into a morphism `ψ : H ⟶ ∐ Hsub`.
  let ψ_fun : ∀ (V : AlgebraicSpaceEtaleObject YOver.X.toSchPseudofunctor),
      H.val.obj (op V) → (∐ Hsub).val.obj (op V) :=
    fun V s => (hψ_exists_unique V s).choose
  have hψ_spec : ∀ (V : AlgebraicSpaceEtaleObject YOver.X.toSchPseudofunctor)
      (s : H.val.obj (op V)) (U : AffineEtaleChart YOver.X) (f : U.object ⟶ V),
      (∐ Hsub).val.map f.op (ψ_fun V s) = ψ_raw U.object (H.val.map f.op s) :=
    fun V s => (hψ_exists_unique V s).choose_spec.1
  have hψ_uniq : ∀ (V : AlgebraicSpaceEtaleObject YOver.X.toSchPseudofunctor)
      (s : H.val.obj (op V)) (y : (∐ Hsub).val.obj (op V)),
      (∀ (U : AffineEtaleChart YOver.X) (f : U.object ⟶ V),
        (∐ Hsub).val.map f.op y = ψ_raw U.object (H.val.map f.op s)) →
      y = ψ_fun V s :=
    fun V s y hy => (hψ_exists_unique V s).choose_spec.2 y hy
  have hψ_chart_eq : ∀ (U : AffineEtaleChart YOver.X) (s : H.val.obj (op U.object)),
      ψ_fun U.object s = ψ_raw U.object s := by
    intro U s
    have h := hψ_spec U.object s U (𝟙 U.object)
    rwa [hmap_id_S, hmap_id_H] at h
  let ψ : H ⟶ ∐ Hsub :=
    SheafOfModules.Hom.mk
      { app := fun V =>
          ModuleCat.ofHom
            { toFun := fun s => ψ_fun V.unop s
              map_add' := fun s₁ s₂ => by
                symm
                apply hψ_uniq V.unop (s₁ + s₂)
                intro U f
                rw [map_add, map_add, hψ_spec V.unop s₁ U f, hψ_spec V.unop s₂ U f, hψ_add]
              map_smul' := fun a s => by
                symm
                apply hψ_uniq V.unop (a • s)
                intro U f
                rw [map_smul, map_smul, hψ_spec V.unop s U f]
                change ((ringCatSheaf RY).obj.map f.op) a • ψ_raw U.object (H.val.map f.op s) =
                  ψ_raw U.object (((ringCatSheaf RY).obj.map f.op) a • H.val.map f.op s)
                exact (hψ_smul U (((ringCatSheaf RY).obj.map f.op) a) (H.val.map f.op s)).symm }
        naturality := fun {V₁ V₂} g => by
          ext s
          symm
          change (∐ Hsub).val.map g (ψ_fun V₁.unop s) = ψ_fun V₂.unop (H.val.map g s)
          apply hψ_uniq V₂.unop (H.val.map g s)
          intro U f
          rw [show g = g.unop.op from rfl, hmap_comp_S, hmap_comp_H, hψ_spec V₁.unop s U (f ≫ g.unop)] }
  -- Step 8: Verify `ψ ≫ φ = 𝟙 H` and `φ ≫ ψ = 𝟙 (∐ Hsub)`.
  have hψφ : ψ ≫ φ = 𝟙 H := by
    apply affineEtale_moduleHom_ext hY
    intro U s
    let := Module.compHom (H.val.obj (op U.object)) U.ringHom
    let := coact U
    change (φ.val.app (op U.object)) (ψ_fun U.object s) = s
    rw [hψ_chart_eq U s]
    dsimp only [ψ_raw]
    rw [map_finsum (φ.val.app (op U.object)).hom (hsupp U s)]
    have hterm : ∀ χ : Λ, (φ.val.app (op U.object)) (((p χ).val.app (op U.object)) s) =
        TauCeti.Comodule.weightProj U.A Λ (H.val.obj (op U.object)) χ s := by
      intro χ
      have hcomp : p χ ≫ φ = e χ := by
        dsimp only [p, φ]
        rw [Category.assoc, Limits.Sigma.ι_comp_desc]
        exact Limits.image.fac (e χ)
      have hcomp_s := ConcreteCategory.congr_hom
        (congrArg (fun f => f.val.app (op U.object)) hcomp) s
      have hcomp_s' : (φ.val.app (op U.object)) (((p χ).val.app (op U.object)) s) =
          ((e χ).val.app (op U.object)) s := by
        simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] using
          hcomp_s
      exact hcomp_s'.trans (hproj U χ s)
    simp_rw [hterm]
    have hsum_eq :
        (∑ᶠ χ : Λ, TauCeti.Comodule.weightProj U.A Λ (H.val.obj (op U.object)) χ s) =
        (TauCeti.Comodule.weightDecomposition U.A Λ (H.val.obj (op U.object)) s).sum
          (fun _ w => w) := by
      rw [Finsupp.sum]
      rw [finsum_eq_sum_of_support_subset _
        (s := (TauCeti.Comodule.weightDecomposition U.A Λ (H.val.obj (op U.object)) s).support)]
      · refine Finset.sum_congr rfl fun g _ => ?_
        rw [TauCeti.Comodule.weightDecomposition_apply]
      · intro χ hχ
        simp only [Function.mem_support, ne_eq] at hχ
        rw [Finset.mem_coe, Finsupp.mem_support_iff, TauCeti.Comodule.weightDecomposition_apply]
        exact hχ
    rw [hsum_eq, TauCeti.Comodule.weightDecomposition_sum]
  have hφψ : φ ≫ ψ = 𝟙 (∐ Hsub) := by
    apply Limits.Sigma.hom_ext
    intro χ
    rw [Category.comp_id, ← Category.assoc, Limits.Sigma.ι_comp_desc]
    apply affineEtale_moduleHom_ext hY
    intro U x
    change ψ_fun U.object ((imgι χ).val.app (op U.object) x) =
      (Limits.Sigma.ι Hsub χ).val.app (op U.object) x
    rw [hψ_chart_eq U ((imgι χ).val.app (op U.object) x)]
    dsimp only [ψ_raw]
    rw [finsum_eq_single _ χ.down]
    · have hself : imgι χ ≫ p χ.down = Limits.Sigma.ι Hsub χ := by
        dsimp only [imgι, p]
        rw [← Category.assoc, hι_fac_self χ.down, Category.id_comp]
      have hself_x := ConcreteCategory.congr_hom
        (congrArg (fun f => f.val.app (op U.object)) hself) x
      simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] using
        hself_x
    · intro χ' hne
      have hzero : imgι χ ≫ p χ' = 0 := by
        dsimp only [imgι, p]
        rw [← Category.assoc, hι_fac_ne χ.down χ' hne.symm, Limits.zero_comp]
      have hzero_x := ConcreteCategory.congr_hom
        (congrArg (fun f => f.val.app (op U.object)) hzero) x
      have h0 : ((0 : Hsub χ ⟶ ∐ Hsub).val.app (op U.object)) x = 0 := by
        change (((SheafOfModules.forget _).map (0 : Hsub χ ⟶ ∐ Hsub)).app (op U.object)) x = 0
        rw [Functor.map_zero, PresheafOfModules.zero_app]
        rfl
      have hzero_x' : ((p χ').val.app (op U.object)) ((imgι χ).val.app (op U.object) x) =
          ((0 : Hsub χ ⟶ ∐ Hsub).val.app (op U.object)) x := by
        simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] using
          hzero_x
      exact hzero_x'.trans h0
  exact ⟨⟨ψ, hφψ, hψφ⟩⟩

end HodgeAtoms
