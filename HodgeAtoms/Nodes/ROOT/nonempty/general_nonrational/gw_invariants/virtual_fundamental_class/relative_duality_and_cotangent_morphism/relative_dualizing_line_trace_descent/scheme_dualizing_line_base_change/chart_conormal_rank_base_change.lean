module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.lci_curve_chart
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Tensor
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory

namespace HodgeAtoms

private lemma isIso_pullbackSheafHom_of_flat_subscheme
    {S S' P P' W : Scheme.{u}} {p : P ⟶ S} {p' : P' ⟶ S'} {g : S' ⟶ S} {l : P' ⟶ P}
    (hP : IsPullback l p' p g) (i : W ⟶ P) [IsClosedImmersion i] [Flat (i ≫ p)] :
    IsIso (i.ker.pullbackSheafHom l) := by
  have : Flat (i.ker.subschemeι ≫ p) := by
    have hcomp : inv i.toImage ≫ (i ≫ p) = i.ker.subschemeι ≫ p := by
      rw [← Category.assoc, (IsIso.inv_comp_eq i.toImage).mpr i.toImage_imageι.symm]
    rw [← hcomp]
    infer_instance
  have hloc : ∀ x : P', ∃ U' : P'.Opens, x ∈ U' ∧
      IsIso ((Scheme.Modules.restrictFunctor U'.ι).map (i.ker.pullbackSheafHom l)) := by
    intro x
    obtain ⟨VS, hVS, hxVS, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := p (l x)) (U := ⊤) trivial
    have hxS' : p' x ∈ g ⁻¹ᵁ VS := by
      change g (p' x) ∈ VS
      rw [← Scheme.Hom.comp_apply, ← hP.w, Scheme.Hom.comp_apply]
      exact hxVS
    obtain ⟨VS', hVS', hxVS', hVS'le⟩ :=
      exists_isAffineOpen_mem_and_subset (x := p' x) (U := g ⁻¹ᵁ VS) hxS'
    have hxP : l x ∈ p ⁻¹ᵁ VS := hxVS
    obtain ⟨UP, hUP, hxUP, hUPle⟩ :=
      exists_isAffineOpen_mem_and_subset (x := l x) (U := p ⁻¹ᵁ VS) hxP
    let U' : P'.Opens := l ⁻¹ᵁ UP ⊓ p' ⁻¹ᵁ VS'
    have hxU' : x ∈ U' := ⟨hxUP, hxVS'⟩
    have hU' : IsAffineOpen U' := by
      have : IsAffine VS.toScheme := hVS
      have : IsAffine VS'.toScheme := hVS'
      have : IsAffine UP.toScheme := hUP
      exact .of_isIso (Scheme.Hom.isPullback_resLE hP hVS'le hUPle rfl).isoPullback.hom
    refine ⟨U', hxU', ?_⟩
    have hpush := (isIso_pushoutSection_iff hP hVS'le hUPle rfl).mp
      (isIso_pushoutSection_of_isAffineOpen hP hVS'le hUPle rfl hVS hVS' hUP)
    let R := Γ(S, VS)
    let R' := Γ(S', VS')
    let B := Γ(P, UP)
    let B' := Γ(P', U')
    let : Algebra R B := (p.appLE VS UP hUPle).hom.toAlgebra
    let : Algebra R R' := (g.appLE VS VS' hVS'le).hom.toAlgebra
    let : Algebra R' B' := (p'.appLE VS' U' inf_le_right).hom.toAlgebra
    let : Algebra B B' := (l.appLE UP U' inf_le_left).hom.toAlgebra
    let : Algebra R B' := ((p'.appLE VS' U' inf_le_right).hom.comp (g.appLE VS VS' hVS'le).hom).toAlgebra
    have : IsScalarTower R R' B' := .of_algebraMap_eq' rfl
    have : IsScalarTower R B B' := .of_algebraMap_eq' (by
      simpa only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp] using
        congrArg CommRingCat.Hom.hom hpush.w.symm)
    have hAlgPush : Algebra.IsPushout R R' B B' :=
      CommRingCat.isPushout_iff_isPushout.mp (by
        simpa only [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom] using hpush.flip)
    have hFlatQuot : Module.Flat R (B ⧸ i.ker.ideal ⟨UP, hUP⟩) := by
      have hflat := i.ker.flat_appLE_comp_ofHom_quotient_mk p hVS ⟨UP, hUP⟩ hUPle
      rw [← RingHom.flat_algebraMap_iff]
      exact hflat
    -- Show `(pullback u').map (i.ker.pullbackSheafHom l)` is an iso on `Spec B'`.
    let u : Spec B ⟶ P := hUP.fromSpec
    let u' : Spec B' ⟶ P' := hU'.fromSpec
    let ρ : B ⟶ B' := l.appLE UP U' inf_le_left
    have : IsOpenImmersion u := hUP.isOpenImmersion_fromSpec
    have : IsOpenImmersion u' := hU'.isOpenImmersion_fromSpec
    have hu' : u' ≫ l = Spec.map ρ ≫ u :=
      (IsAffineOpen.SpecMap_appLE_fromSpec l hUP hU' inf_le_left).symm
    have hIsoSpec : IsIso ((Scheme.Modules.pullback u').map (i.ker.pullbackSheafHom l)) := by
      have : ((Scheme.Modules.pullback u').obj ((Scheme.Modules.pullback l).obj i.ker.sheaf)).IsQuasicoherent :=
        inferInstance
      have : ((Scheme.Modules.pullback u').obj (i.ker.comap l).sheaf).IsQuasicoherent :=
        inferInstance
      have hIsoΓ : IsIso (moduleSpecΓFunctor.map ((Scheme.Modules.pullback u').map (i.ker.pullbackSheafHom l))) := by
        have hEpiPull : Epi ((Scheme.Modules.pullback u').map (i.ker.pullbackSheafHom l)) :=
          Functor.map_epi _ _
        have hEpiΓ : Epi (moduleSpecΓFunctor.map ((Scheme.Modules.pullback u').map (i.ker.pullbackSheafHom l))) := by
          let Pq := SheafOfModules.isQuasicoherent (Spec B').ringCatSheaf
          let ψ : (⟨_, inferInstance⟩ : Pq.FullSubcategory) ⟶ ⟨_, inferInstance⟩ :=
            ObjectProperty.homMk ((Scheme.Modules.pullback u').map (i.ker.pullbackSheafHom l))
          have : Epi ψ := by
            constructor
            intro Z f g hfg
            apply ObjectProperty.hom_ext
            have := congrArg (fun m => m.hom) hfg
            exact (cancel_epi ((Scheme.Modules.pullback u').map (i.ker.pullbackSheafHom l))).mp this
          exact Functor.map_epi (tildeEquiv (R := B')).inverse ψ
        have hMonoComp : Mono (moduleSpecΓFunctor.map
            ((Scheme.Modules.pullback u').map ((Scheme.Modules.pullback l).map i.ker.sheafι))) := by
          -- Identify with `extendScalars ρ.hom` applied to `I → B`.
          let ι : (i.ker.sheaf : P.Modules) ⟶ 𝟙_ P.Modules := i.ker.sheafι
          let e₁ := (Scheme.Modules.pullbackComp u' l).app i.ker.sheaf ≪≫
            (Scheme.Modules.pullbackCongr hu').app i.ker.sheaf ≪≫
            ((Scheme.Modules.pullbackComp (Spec.map ρ) u).app i.ker.sheaf).symm
          let e₂ := (Scheme.Modules.pullbackComp u' l).app (𝟙_ P.Modules) ≪≫
            (Scheme.Modules.pullbackCongr hu').app (𝟙_ P.Modules) ≪≫
            ((Scheme.Modules.pullbackComp (Spec.map ρ) u).app (𝟙_ P.Modules)).symm
          have hsq : (Scheme.Modules.pullback u').map ((Scheme.Modules.pullback l).map ι) ≫
              e₂.hom = e₁.hom ≫ (Scheme.Modules.pullback (Spec.map ρ)).map
                ((Scheme.Modules.pullback u).map ι) := by
            simp only [e₁, e₂, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
            rw [← Functor.comp_map (Scheme.Modules.pullback l) (Scheme.Modules.pullback u'),
              (Scheme.Modules.pullbackComp u' l).hom.naturality_assoc ι,
              (Scheme.Modules.pullbackCongr hu').hom.naturality_assoc ι,
              (Scheme.Modules.pullbackComp (Spec.map ρ) u).inv.naturality ι]
            rfl
          suffices hMono2 : Mono (moduleSpecΓFunctor.map
              ((Scheme.Modules.pullback (Spec.map ρ)).map ((Scheme.Modules.pullback u).map i.ker.sheafι))) by
            have hsqΓ := congrArg moduleSpecΓFunctor.map hsq
            simp only [Functor.map_comp] at hsqΓ
            have : Mono (moduleSpecΓFunctor.map
                ((Scheme.Modules.pullback u').map ((Scheme.Modules.pullback l).map i.ker.sheafι)) ≫
                moduleSpecΓFunctor.map e₂.hom) := by
              rw [hsqΓ]
              exact mono_comp _ _
            exact mono_of_mono _ (moduleSpecΓFunctor.map e₂.hom)
          -- Use `ρ.moduleSpecΓPullbackIso` to reduce to `(ModuleCat.extendScalars ρ.hom).map`.
          let M₁ := (Scheme.Modules.pullback u).obj i.ker.sheaf
          let M₂ := (Scheme.Modules.pullback u).obj (𝟙_ P.Modules)
          have : M₁.IsQuasicoherent := inferInstance
          have : M₂.IsQuasicoherent := inferInstance
          have hnat : (ρ.moduleSpecΓPullbackIso M₁).hom ≫
              moduleSpecΓFunctor.map ((Scheme.Modules.pullback (Spec.map ρ)).map
                ((Scheme.Modules.pullback u).map ι)) =
              (ModuleCat.extendScalars ρ.hom).map
                (moduleSpecΓFunctor.map ((Scheme.Modules.pullback u).map ι)) ≫
                (ρ.moduleSpecΓPullbackIso M₂).hom := by
            simpa only [CommRingCat.Hom.moduleSpecΓPullbackIso_hom, Functor.comp_map] using
              ((CommRingCat.Hom.moduleSpecΓPullback ρ).naturality
                ((Scheme.Modules.pullback u).map ι)).symm
          suffices hMonoExt : Mono ((ModuleCat.extendScalars ρ.hom).map
              (moduleSpecΓFunctor.map ((Scheme.Modules.pullback u).map ι))) by
            have h1 : Mono ((ρ.moduleSpecΓPullbackIso M₁).hom ≫
                moduleSpecΓFunctor.map ((Scheme.Modules.pullback (Spec.map ρ)).map
                  ((Scheme.Modules.pullback u).map ι))) := by
              rw [hnat]
              exact mono_comp _ _
            have h2 : Mono ((ρ.moduleSpecΓPullbackIso M₁).inv ≫
                (ρ.moduleSpecΓPullbackIso M₁).hom ≫
                moduleSpecΓFunctor.map ((Scheme.Modules.pullback (Spec.map ρ)).map
                  ((Scheme.Modules.pullback u).map ι))) := mono_comp _ _
            rwa [Iso.inv_hom_id_assoc] at h2
          -- Identify `moduleSpecΓFunctor.map ((pullback u).map i.ker.sheafι)` with `I.subtype`.
          let I : Ideal B := i.ker.ideal ⟨UP, hUP⟩
          let fI : Γ(i.ker.sheaf, UP) →ₗ[B] B :=
            { toFun := (Scheme.Modules.Hom.app i.ker.sheafι UP).hom
              map_add' := fun a b => (Scheme.Modules.Hom.app i.ker.sheafι UP).hom.map_add a b
              map_smul' := fun r x => Scheme.Modules.Hom.app_smul _ r x }
          have hfI_inj : Function.Injective fI := i.ker.sheafι_app_injective UP
          have hfI_range : LinearMap.range fI = I := by
            apply SetLike.coe_set_eq.mp
            rw [LinearMap.coe_range]
            exact (i.ker.range_sheafι_app UP).trans (congrArg SetLike.coe (i.ker.sections_eq_ideal ⟨UP, hUP⟩))
          let eI : Γ(i.ker.sheaf, UP) ≃ₗ[B] I :=
            (LinearEquiv.ofInjective fI hfI_inj).trans (LinearEquiv.ofEq _ _ hfI_range)
          let r₁ : (Scheme.Modules.restrictFunctor u).obj i.ker.sheaf ≅ M₁ :=
            (Scheme.Modules.restrictFunctorIsoPullback u).app i.ker.sheaf
          let r₂ : (Scheme.Modules.restrictFunctor u).obj (𝟙_ P.Modules) ≅ M₂ :=
            (Scheme.Modules.restrictFunctorIsoPullback u).app (𝟙_ P.Modules)
          let t₁ : moduleSpecΓFunctor.obj ((Scheme.Modules.restrictFunctor u).obj i.ker.sheaf) ≅
              ModuleCat.of B I :=
            ((i.ker.sheaf.fromSpecSectionsEquiv hUP).symm.trans eI).toModuleIso
          let t₂ : moduleSpecΓFunctor.obj ((Scheme.Modules.restrictFunctor u).obj (𝟙_ P.Modules)) ≅
              ModuleCat.of B B :=
            ((𝟙_ P.Modules).fromSpecSectionsEquiv hUP).symm.toModuleIso
          let s₁ : moduleSpecΓFunctor.obj M₁ ≅ ModuleCat.of B I :=
            moduleSpecΓFunctor.mapIso r₁.symm ≪≫ t₁
          let s₂ : moduleSpecΓFunctor.obj M₂ ≅ ModuleCat.of B B :=
            moduleSpecΓFunctor.mapIso r₂.symm ≪≫ t₂
          have hdiag : moduleSpecΓFunctor.map ((Scheme.Modules.pullback u).map ι) ≫ s₂.hom =
              s₁.hom ≫ ModuleCat.ofHom I.subtype := by
            apply (cancel_epi (moduleSpecΓFunctor.map r₁.hom)).mp
            have hrnat : r₁.hom ≫ (Scheme.Modules.pullback u).map ι =
                (Scheme.Modules.restrictFunctor u).map ι ≫ r₂.hom :=
              ((Scheme.Modules.restrictFunctorIsoPullback u).hom.naturality ι).symm
            have hrnatΓ := congrArg moduleSpecΓFunctor.map hrnat
            simp only [Functor.map_comp] at hrnatΓ
            rw [← Category.assoc, hrnatΓ, Category.assoc]
            dsimp only [s₁, s₂]
            simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
              ← Functor.map_comp_assoc, Iso.hom_inv_id, Category.comp_id]
            apply ModuleCat.hom_ext
            ext x
            obtain ⟨y, rfl⟩ := (i.ker.sheaf.fromSpecSectionsEquiv hUP).surjective x
            have hsec := Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality (i.ker.sheaf : P.Modules) ι hUP y
            change ((𝟙_ P.Modules).fromSpecSectionsEquiv hUP).symm
                (((Scheme.Modules.restrictFunctor hUP.fromSpec).map ι).app ⊤
                  (i.ker.sheaf.fromSpecSectionsEquiv hUP y)) =
              (I.subtype (eI ((i.ker.sheaf.fromSpecSectionsEquiv hUP).symm
                (i.ker.sheaf.fromSpecSectionsEquiv hUP y))) : B)
            rw [LinearEquiv.symm_apply_apply]
            change ((𝟙_ P.Modules).fromSpecSectionsEquiv hUP).symm _ = ι.app UP y
            exact ((𝟙_ P.Modules).fromSpecSectionsEquiv hUP).symm_apply_eq.mpr hsec
          suffices hMonoSub : Mono ((ModuleCat.extendScalars ρ.hom).map (ModuleCat.ofHom I.subtype)) by
            have hdiagE := congrArg (ModuleCat.extendScalars ρ.hom).map hdiag
            simp only [Functor.map_comp] at hdiagE
            have : Mono ((ModuleCat.extendScalars ρ.hom).map
                (moduleSpecΓFunctor.map ((Scheme.Modules.pullback u).map ι)) ≫
                (ModuleCat.extendScalars ρ.hom).map s₂.hom) := by
              rw [hdiagE]
              exact mono_comp _ _
            exact mono_of_mono _ ((ModuleCat.extendScalars ρ.hom).map s₂.hom)
          rw [ModuleCat.mono_iff_injective]
          -- Under `Algebra.IsPushout R R' B B'`, `B' ⊗[B] I → B' ⊗[B] B` is `R' ⊗[R] I → R' ⊗[R] B`.
          have hExact : Function.Exact (I.subtype.restrictScalars R)
              ((Ideal.Quotient.mkₐ R I).toLinearMap) := by
            intro x
            simp [Ideal.Quotient.eq_zero_iff_mem]
          have hInjR : Function.Injective (LinearMap.lTensor R' (I.subtype.restrictScalars R)) :=
            LinearMap.lTensor_injective_of_exact_of_flat
              (Ideal.Quotient.mkₐ R I).toLinearMap Ideal.Quotient.mk_surjective
              (I.subtype.restrictScalars R) Subtype.val_injective hExact R'
          have : Algebra.IsPushout R R' B B' := hAlgPush
          let eI' : B' ⊗[B] I ≃ₗ[R'] R' ⊗[R] I := Algebra.IsPushout.cancelBaseChange R R' B B' I
          let eB' : B' ⊗[B] B ≃ₗ[R'] R' ⊗[R] B := Algebra.IsPushout.cancelBaseChange R R' B B' B
          let φ_ext : B' ⊗[B] I →ₗ[B'] B' ⊗[B] B :=
            ((ModuleCat.extendScalars ρ.hom).map (ModuleCat.ofHom I.subtype)).hom
          have hcomm : ∀ x : B' ⊗[B] I,
              eB' (φ_ext x) =
                LinearMap.lTensor R' (I.subtype.restrictScalars R) (eI' x) := by
            intro x
            obtain ⟨y, rfl⟩ := eI'.symm.surjective x
            rw [eI'.apply_symm_apply]
            induction y using TensorProduct.inductionOn with
            | add a b ha hb =>
              rw [map_add, map_add, map_add, map_add, ha, hb]
            | tmul r' m =>
              rw [Algebra.IsPushout.cancelBaseChange_symm_tmul]
              change eB' (algebraMap R' B' r' ⊗ₜ[B] (m : B)) = r' ⊗ₜ[R] (m : B)
              rw [← Algebra.IsPushout.cancelBaseChange_symm_tmul (R := R) (S := R') (A := B) (B := B') (M := B) r' (m : B)]
              exact eB'.apply_symm_apply _
          intro x y hxy
          apply eI'.injective
          apply hInjR
          rw [← hcomm x, ← hcomm y]
          exact congrArg eB' hxy
        have hMonoΓ : Mono (moduleSpecΓFunctor.map
            ((Scheme.Modules.pullback u').map (i.ker.pullbackSheafHom l))) := by
          let ι' : ((i.ker.comap l).sheaf : P'.Modules) ⟶ 𝟙_ P'.Modules := (i.ker.comap l).sheafι
          let ψ' : ((Scheme.Modules.pullback l).obj i.ker.sheaf : P'.Modules) ⟶ (i.ker.comap l).sheaf :=
            i.ker.pullbackSheafHom l
          have hfac0 : ψ' ≫ ι' =
              (Scheme.Modules.pullback l).map (i.ker.sheafι : (i.ker.sheaf : P.Modules) ⟶ 𝟙_ P.Modules) ≫
                (Scheme.Modules.pullbackObjUnitIso l).hom :=
            i.ker.pullbackSheafHom_sheafι l
          have hfac := congrArg (fun f => moduleSpecΓFunctor.map ((Scheme.Modules.pullback u').map f)) hfac0
          rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp] at hfac
          have : Mono (moduleSpecΓFunctor.map ((Scheme.Modules.pullback u').map ψ') ≫
              moduleSpecΓFunctor.map ((Scheme.Modules.pullback u').map ι')) := by
            rw [hfac]
            exact mono_comp _ _
          exact mono_of_mono (moduleSpecΓFunctor.map ((Scheme.Modules.pullback u').map ψ'))
            (moduleSpecΓFunctor.map ((Scheme.Modules.pullback u').map ι'))
        exact isIso_of_mono_of_epi _
      exact Scheme.Modules.isIso_of_isIso_moduleSpecΓFunctor_map _
    have hIsoRes : IsIso ((Scheme.Modules.restrictFunctor u').map (i.ker.pullbackSheafHom l)) :=
      (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback u') _).mpr hIsoSpec
    have hIsoRange : IsIso ((Scheme.Modules.restrictFunctor u'.opensRange.ι).map (i.ker.pullbackSheafHom l)) :=
      (Scheme.Modules.isIso_restrictFunctor_map_iff_opensRange u' _).mp hIsoRes
    have hrange : u'.opensRange = U' := by
      ext y
      simp [u']
    exact hrange ▸ hIsoRange
  have hMono : Mono (i.ker.pullbackSheafHom l) := by
    classical
    choose U hxU hIso using hloc
    have hiSup : iSup U = ⊤ := by
      ext x
      rw [TopologicalSpace.Opens.coe_iSup]
      simp only [Set.mem_iUnion, TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
      exact ⟨x, hxU x⟩
    constructor
    intro Z a b hab
    apply Scheme.Modules.hom_ext_of_iSup_eq_top U hiSup
    intro x
    have := hIso x
    have hab' := congrArg (Scheme.Modules.restrictFunctor (U x).ι).map hab
    simp only [Functor.map_comp] at hab'
    exact (cancel_mono _).mp hab'
  exact isIso_of_mono_of_epi _

/-- The conormal rank of a chart is preserved by flat base change. -/
@[blueprint "dualizing_chart_base_change_conormal_rank"]
theorem lciCurveChart_baseChange_conormalRank
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} [Flat f] {f' : C' ⟶ S'} {g : S' ⟶ S}
    {gC : C' ⟶ C} (hbase : IsPullback gC f' f g) (A : LCICurveChart f)
    {W' P' : Scheme.{u}} {k : W' ⟶ A.W} {e' : W' ⟶ C'}
    {l : P' ⟶ A.P} {p' : P' ⟶ S'} {i' : W' ⟶ P'}
    (hW : IsPullback k e' A.e gC) (hP : IsPullback l p' A.p g)
    (hI : IsPullback k i' A.i l) (hreg : IsRegularClosedImmersion i') :
    ∀ w : W', ∃ U : W'.Opens, w ∈ U ∧
      Nonempty
        (SheafOfModules.free (R := W'.ringCatSheaf.over U) (ULift.{u} (Fin (A.d - 1))) ≅
          ((@Scheme.Hom.conormal _ _ i' (@IsImmersion.instOfIsClosedImmersion _ _ _ hreg.1)).obj).over U) := by
  let _ := hbase
  let _ := hW
  let : IsClosedImmersion A.i := A.regular.1
  let : IsClosedImmersion i' := hreg.1
  let : Etale A.e := A.etale
  have : Flat (A.i ≫ A.p) := by
    rw [A.comm]
    infer_instance
  have : IsIso (A.i.ker.pullbackSheafHom l) :=
    isIso_pullbackSheafHom_of_flat_subscheme hP A.i
  let eCon : (Scheme.Modules.pullback k).obj A.i.conormal.obj ≅ i'.conormal.obj :=
    (Scheme.Modules.pullback k).mapIso A.i.conormalObjIsoPullbackKer ≪≫
      (Scheme.Modules.pullbackComp k A.i).app A.i.ker.sheaf ≪≫
      (Scheme.Modules.pullbackCongr hI.w).app A.i.ker.sheaf ≪≫
      ((Scheme.Modules.pullbackComp i' l).app A.i.ker.sheaf).symm ≪≫
      (Scheme.Modules.pullback i').mapIso
        (asIso (A.i.ker.pullbackSheafHom l) ≪≫
          eqToIso (congrArg Scheme.IdealSheafData.sheaf
            (Scheme.IdealSheafData.ker_eq_comap_of_isPullback A.i hI.flip).symm)) ≪≫
      i'.conormalObjIsoPullbackKer.symm
  intro w
  obtain ⟨U₀, hkw, ⟨eU₀⟩⟩ := A.conormalRank (k w)
  let U : W'.Opens := k ⁻¹ᵁ U₀
  refine ⟨U, hkw, ?_⟩
  let eR₀ : (Scheme.Modules.restrictFunctor U₀.ι).obj A.i.conormal.obj ≅
      SheafOfModules.free (ULift.{u} (Fin (A.d - 1))) :=
    Scheme.Modules.restrictIsoFreeOfOverIsoFree A.i.conormal.obj U₀ eU₀.symm
  let kU : U.toScheme ⟶ U₀.toScheme := k.resLE U₀ U le_rfl
  have hkU : kU ≫ U₀.ι = U.ι ≫ k := Scheme.Hom.resLE_comp_ι k le_rfl
  let eR : (Scheme.Modules.restrictFunctor U.ι).obj i'.conormal.obj ≅
      SheafOfModules.free (ULift.{u} (Fin (A.d - 1))) :=
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app i'.conormal.obj ≪≫
      (Scheme.Modules.pullback U.ι).mapIso eCon.symm ≪≫
      (Scheme.Modules.pullbackComp U.ι k).app A.i.conormal.obj ≪≫
      (Scheme.Modules.pullbackCongr hkU.symm).app A.i.conormal.obj ≪≫
      ((Scheme.Modules.pullbackComp kU U₀.ι).app A.i.conormal.obj).symm ≪≫
      (Scheme.Modules.pullback kU).mapIso
        (((Scheme.Modules.restrictFunctorIsoPullback U₀.ι).app A.i.conormal.obj).symm ≪≫ eR₀) ≪≫
      SheafOfModules.pullbackObjFreeIso kU.toRingCatSheafHom (ULift.{u} (Fin (A.d - 1)))
  exact ⟨(Scheme.Modules.overIsoFreeOfRestrictIsoFree i'.conormal.obj U eR).symm⟩

/-- The ideal sheaf of a closed subscheme flat over the base pulls back isomorphically along a
flat base change of the ambient scheme. Public form of the private lemma above. -/
theorem isIso_pullbackSheafHom_of_flat_subscheme_baseChange
    {S S' P P' W : Scheme.{u}} {p : P ⟶ S} {p' : P' ⟶ S'} {g : S' ⟶ S} {l : P' ⟶ P}
    (hP : IsPullback l p' p g) (i : W ⟶ P) [IsClosedImmersion i] [Flat (i ≫ p)] :
    IsIso (i.ker.pullbackSheafHom l) :=
  isIso_pullbackSheafHom_of_flat_subscheme hP i

end HodgeAtoms
