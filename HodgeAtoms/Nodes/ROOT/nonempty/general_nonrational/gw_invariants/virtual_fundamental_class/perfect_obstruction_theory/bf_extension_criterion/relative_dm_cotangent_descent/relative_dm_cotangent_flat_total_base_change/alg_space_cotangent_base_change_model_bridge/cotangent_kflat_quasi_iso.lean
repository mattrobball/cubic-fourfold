module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.inverse_image_preserves_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.bounded_above_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_variable_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Every term of `cotangentCochainComplexOfSheafMap` is flat, and the complex is K-flat.
Hence `ringedToposCotangentMap` is invertible whenever its underlying cochain map of
sheaves of modules is a quasi-isomorphism. -/
theorem isIso_ringedToposCotangentMap_of_quasiIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (hqi :
      let F := modulePullback B B' g
      let adj : F ⊣ moduleDirectImage g :=
        CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction B B' g
      let H := modulePullback_preserves_kflat_and_quasi_iso B B' g
      letI : F.Additive := H.choose
      let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
      let s := cotangentSimplicialModuleOfSheafMap.{w} φ
      let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
      let l : s ⋙ F ⟶ t := (adj.whiskerRight _).homEquiv s t |>.symm k
      let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
      let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
      let m := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
      let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
        (ComplexShape.embeddingDownNat.extendFunctor _).map m
      QuasiIso n) :
    (∀ i : ℤ, Flat B ((cotangentCochainComplexOfSheafMap.{w} φ).X i)) ∧
      CochainComplex.IsKFlat (cotangentCochainComplexOfSheafMap.{w} φ) ∧
      IsIso (ringedToposCotangentMap.{w} φ φ' g a comm) := by
  have hSheafifyFlat :
      ∀ (M : PresheafOfModules.{w} (ringCatSheaf B).obj),
        (∀ U : Cᵒᵖ, Module.Flat (B.obj.obj U) (M.obj U)) →
        Flat B ((PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf B).obj)).obj M) := by
    intro M hMflat
    apply flat_of_equationalFlat
    intro U n coeff s hsum
    let R₀ := (ringCatSheaf B).obj
    let shM := (PresheafOfModules.sheafification.{w} (𝟙 R₀)).obj M
    let u := (PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R₀)).unit.app M
    let η : M.presheaf ⟶ shM.val.presheaf := (PresheafOfModules.toPresheaf R₀).map u
    have hη_eq : η = CategoryTheory.toSheafify J M.presheaf :=
      PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app (α := 𝟙 R₀) M
    have hW : J.W η := hη_eq ▸ J.W_toSheafify M.presheaf
    have hSurj : Presheaf.IsLocallySurjective J η := hW.isLocallySurjective
    have hInj : Presheaf.IsLocallyInjective J η := hW.isLocallyInjective
    have hS1 : (Finset.univ.inf fun i : Fin n => Presheaf.imageSieve η (s i)) ∈ J U := by
      let S : Finset (Fin n) → Sieve U := fun I => I.inf fun i => Presheaf.imageSieve η (s i)
      have hfin : ∀ I : Finset (Fin n), S I ∈ J U := by
        intro I
        induction I using Finset.induction_on with
        | empty =>
          change (∅ : Finset (Fin n)).inf (fun i => Presheaf.imageSieve η (s i)) ∈ J U
          rw [Finset.inf_empty]
          exact J.top_mem U
        | @insert x I hx ih =>
          change (insert x I).inf (fun i => Presheaf.imageSieve η (s i)) ∈ J U
          rw [Finset.inf_insert]
          exact J.intersection_covering (hSurj.imageSieve_mem (s x)) ih
      exact hfin Finset.univ
    refine J.transitive hS1 _ ?_
    intro V f hf
    have hlift : ∀ i : Fin n, ∃ t : M.obj (op V), (u.app (op V)).hom t =
        (shM.val.map f.op (s i) : shM.val.obj (op V)) := by
      intro i
      have hle : (Finset.univ.inf fun j : Fin n => Presheaf.imageSieve η (s j)) ≤
          Presheaf.imageSieve η (s i) :=
        Finset.inf_le (Finset.mem_univ i)
      exact hle f hf
    choose t ht using hlift
    let rel : M.obj (op V) := ∑ i : Fin n, (B.obj.map f.op (coeff i)) • t i
    have hurel : (u.app (op V)).hom rel = (u.app (op V)).hom 0 := by
      rw [map_zero]
      have hmaprel : (u.app (op V)).hom rel =
          ∑ i : Fin n, (u.app (op V)).hom ((B.obj.map f.op (coeff i)) • t i) :=
        map_sum (u.app (op V)).hom _ Finset.univ
      let sV : Fin n → shM.val.obj (op V) := fun i => shM.val.map f.op (s i)
      have hterm : ∀ i : Fin n,
          (u.app (op V)).hom ((B.obj.map f.op (coeff i)) • t i) =
            (B.obj.map f.op (coeff i)) • sV i := by
        intro i
        have hti : (u.app (op V)).hom (t i) = sV i := ht i
        rw [← hti]
        exact LinearMap.map_smul (u.app (op V)).hom (B.obj.map f.op (coeff i)) (t i)
      have hsumV : ∑ i : Fin n,
          (B.obj.map f.op (coeff i)) • sV i = 0 := by
        have hmapsum : (shM.val.map f.op).hom (∑ i : Fin n, coeff i • s i) = 0 := by
          rw [hsum, map_zero]
        have hms : (shM.val.map f.op).hom (∑ i : Fin n, coeff i • s i) =
            ∑ i : Fin n, (shM.val.map f.op).hom (coeff i • s i) :=
          map_sum (shM.val.map f.op).hom _ Finset.univ
        have hst : ∑ i : Fin n, (B.obj.map f.op (coeff i)) • sV i =
            ∑ i : Fin n, (shM.val.map f.op).hom (coeff i • s i) :=
          Finset.sum_congr rfl fun i _ => (shM.val.map_smul f.op (coeff i) (s i)).symm
        exact hst.trans (hms.symm.trans hmapsum)
      exact hmaprel.trans ((Finset.sum_congr rfl fun i _ => hterm i).trans hsumV)
    have hS2 : Presheaf.equalizerSieve (F := M.presheaf) rel 0 ∈ J V :=
      hInj.equalizerSieve_mem rel 0 hurel
    refine J.superset_covering ?_ hS2
    intro W h hh
    let tw : Fin n → M.obj (op W) := fun i => (M.map h.op (t i) : M.obj (op W))
    have hrelW : ∑ i : Fin n, (B.obj.map (h ≫ f).op (coeff i)) • tw i = 0 := by
      have hh' : (M.map h.op).hom rel = 0 := by
        change (M.map h.op).hom rel = (M.map h.op).hom 0 at hh
        exact hh.trans (map_zero _)
      have hmapsum : (M.map h.op).hom rel =
          ∑ i : Fin n, (M.map h.op).hom ((B.obj.map f.op (coeff i)) • t i) :=
        map_sum (M.map h.op).hom _ Finset.univ
      have hterm : ∀ i : Fin n,
          (B.obj.map (h ≫ f).op (coeff i)) • tw i =
            (M.map h.op).hom ((B.obj.map f.op (coeff i)) • t i) := by
        intro i
        have hsm := (M.map_smul h.op (B.obj.map f.op (coeff i)) (t i)).symm
        have hcomp : B.obj.map (h ≫ f).op (coeff i) =
            R₀.map h.op (B.obj.map f.op (coeff i)) := by
          rw [op_comp, Functor.map_comp]
          rfl
        rw [hcomp]
        exact hsm
      exact (Finset.sum_congr rfl fun i _ => hterm i).trans (hmapsum.symm.trans hh')
    have htriv : Module.IsTrivialRelation (fun i => B.obj.map (h ≫ f).op (coeff i)) tw := by
      have := hMflat (op W)
      exact Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrelW
    rcases htriv with ⟨m, b, y, hy, hb⟩
    refine ⟨m, b, fun k => (u.app (op W)).hom (y k), ?_, hb⟩
    intro i
    have h1 : (shM.val.map (h ≫ f).op (s i) : shM.val.obj (op W)) =
        (u.app (op W)).hom (tw i) := by
      rw [op_comp, PresheafOfModules.map_comp_apply, ← ht i]
      exact (PresheafOfModules.naturality_apply u h.op (t i)).symm
    rw [h1, hy i, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact LinearMap.map_smul (u.app (op W)).hom (b i k) (y k)
  have hFlatIso : ∀ {M N : SheafOfModules.{w} (ringCatSheaf B)}, (M ≅ N) → Flat B M → Flat B N := by
    intro M N e hM
    let eT : MonoidalCategory.tensorLeft M ≅ MonoidalCategory.tensorLeft N :=
      NatIso.ofComponents (fun X => MonoidalCategory.tensorIso e (Iso.refl X))
        (fun f => by
          dsimp [MonoidalCategory.tensorIso]
          rw [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id]
          exact MonoidalCategory.whisker_exchange e.hom f)
    refine ⟨?_, ?_⟩
    · have : PreservesFiniteLimits (MonoidalCategory.tensorLeft M) := hM.1
      exact preservesFiniteLimits_of_natIso eT
    · have : PreservesFiniteColimits (MonoidalCategory.tensorLeft M) := hM.2
      exact preservesFiniteColimits_of_natIso eT
  have hSimpFlat : ∀ n : ℕ, Flat B ((cotangentSimplicialModuleOfSheafMap.{w} φ).obj
      (op (SimplexCategory.mk n))) := by
    intro n
    let R₀ := (ringCatSheaf B).obj
    let E : Cᵒᵖ ⥤ Type w :=
      Under.right (Functor.obj (Comonad.resolutionStage (PolyG A.obj) n)
        (Under.mk φ.hom)) ⋙ forget CommRingCat.{w}
    let X := (cotangentSimplicialModuleOfSheafMap.{w} φ).obj (op (SimplexCategory.mk n))
    let Y := (PresheafOfModules.sheafification.{w} (𝟙 R₀)).obj ((PresheafOfModules.free R₀).obj E)
    let eY : ∀ M : SheafOfModules.{w} (ringCatSheaf B),
        (Y ⟶ M) ≃ (E ⟶ M.val.presheaf ⋙ forget AddCommGrpCat.{w}) := fun M =>
      ((PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R₀)).homEquiv
          ((PresheafOfModules.free R₀).obj E) M).trans
        (PresheafOfModules.freeHomEquiv (R := R₀) (F := E)
          (G := (PresheafOfModules.restrictScalars (𝟙 R₀)).obj M.val))
    let hEquiv : ∀ M : SheafOfModules.{w} (ringCatSheaf B), (X ⟶ M) ≃ (Y ⟶ M) := fun M =>
      (cotangentVariableDifferentials φ n M).choose.trans (eY M).symm
    have hNat : ∀ {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf B)} (f : M₁ ⟶ M₂) (h : X ⟶ M₁),
        hEquiv M₂ (h ≫ f) = hEquiv M₁ h ≫ f := by
      intro M₁ M₂ f h
      let eX1 := (cotangentVariableDifferentials φ n M₁).choose
      let heX1 := (cotangentVariableDifferentials φ n M₁).choose_spec
      let eX2 := (cotangentVariableDifferentials φ n M₂).choose
      let heX2 := (cotangentVariableDifferentials φ n M₂).choose_spec
      apply (eY M₂).injective
      change (eY M₂) ((eY M₂).symm (eX2 (h ≫ f))) = (eY M₂) ((eY M₁).symm (eX1 h) ≫ f)
      rw [Equiv.apply_symm_apply]
      have hrhs : (eY M₂) ((eY M₁).symm (eX1 h) ≫ f) =
          eX1 h ≫ Functor.whiskerRight ((PresheafOfModules.toPresheaf R₀).map f.val) _ := by
        dsimp only [eY, Equiv.trans_apply]
        have hcomp :
            (PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R₀)).homEquiv _ M₂
              ((eY M₁).symm (eX1 h) ≫ f) =
            (PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R₀)).homEquiv _ M₁
              ((eY M₁).symm (eX1 h)) ≫ (PresheafOfModules.restrictScalars (𝟙 R₀)).map f.val :=
          (PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R₀)).homEquiv_naturality_right _ f
        rw [hcomp]
        have hF :
            PresheafOfModules.freeHomEquiv (R := R₀) (F := E)
              ((PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R₀)).homEquiv _ M₁
                ((eY M₁).symm (eX1 h)) ≫ (PresheafOfModules.restrictScalars (𝟙 R₀)).map f.val) =
            (eY M₁) ((eY M₁).symm (eX1 h)) ≫
              Functor.whiskerRight ((PresheafOfModules.toPresheaf R₀).map f.val) _ := by
          ext V x
          rfl
        refine hF.trans ?_
        rw [Equiv.apply_symm_apply]
      rw [hrhs]
      ext V x
      rcases V with ⟨V⟩
      change (eX2 (h ≫ f)).app (op V) x = f.val.app (op V) ((eX1 h).app (op V) x)
      exact (heX2 (h ≫ f) V x).trans (congrArg (f.val.app (op V)) (heX1 h V x).symm)
    let eXY : X ≅ Y :=
      { hom := (hEquiv Y).symm (𝟙 Y)
        inv := hEquiv X (𝟙 X)
        hom_inv_id := by
          apply (hEquiv X).injective
          rw [hNat, (hEquiv Y).apply_symm_apply, Category.id_comp]
        inv_hom_id := by
          have h1 := hNat ((hEquiv Y).symm (𝟙 Y)) (𝟙 X)
          rw [Category.id_comp, (hEquiv Y).apply_symm_apply] at h1
          exact h1.symm }
    refine hFlatIso eXY.symm ?_
    refine hSheafifyFlat ((PresheafOfModules.free R₀).obj E) ?_
    intro U
    change Module.Flat (B.obj.obj U) (E.obj U →₀ B.obj.obj U)
    exact Module.Flat.of_free
  let K₀ := cotangentCochainComplexOfSheafMap.{w} φ
  have hBound : ∀ i : ℤ, (0 : ℤ) < i → IsZero (K₀.X i) := by
    intro i hi
    refine HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingDownNat i ?_
    intro k hk
    change -(k : ℤ) = i at hk
    omega
  have hFlatAll : ∀ i : ℤ, Flat B (K₀.X i) := by
    intro i
    rcases le_or_gt i 0 with hi | hi
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, -(n : ℤ) = i := ⟨i.natAbs, by omega⟩
      have he : K₀.X i ≅ (cotangentSimplicialModuleOfSheafMap.{w} φ).obj
          (op (SimplexCategory.mk n)) :=
        HomologicalComplex.extendXIso _ ComplexShape.embeddingDownNat hn
      exact hFlatIso he.symm (hSimpFlat n)
    · exact isZero_flat B (K₀.X i) (hBound i hi)
  have hKFlat : CochainComplex.IsKFlat K₀ :=
    FlatKResolution.bounded_above_flat B K₀ 0 hBound hFlatAll
  let F := modulePullback B B' g
  let adj : F ⊣ moduleDirectImage g :=
    CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction B B' g
  let H := modulePullback_preserves_kflat_and_quasi_iso B B' g
  have : F.Additive := H.choose
  let G := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B)) (ComplexShape.up ℤ)
  have : G.HasLeftDerivedFunctor W := H.choose_spec.2
  have hcounit : IsIso ((G.totalLeftDerivedCounit DerivedCategory.Qh W).app
      ((HomotopyCategory.quotient _ _).obj K₀)) := by
    let PR : ObjectProperty (HomotopyCategory (SheafOfModules.{w} (ringCatSheaf B))
        (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat B (X.as.X n)
    let PcR := PR.inverseImage (HomotopyCategory.quotient _ (ComplexShape.up ℤ))
    let Xc : PcR.FullSubcategory := ⟨K₀, ⟨hKFlat, hFlatAll⟩⟩
    have : IsIso (totalLeftPullbackFlatKFlatComparison B B' g) :=
      totalLeftPullbackFlatKFlatComparisonIsIso B B' g
    have hcomp : IsIso ((totalLeftPullbackFlatKFlatComparison B B' g).app Xc) := inferInstance
    rw [totalLeftPullbackFlatKFlatComparison_app B B' g Xc] at hcomp
    have : IsIso (((G.totalLeftDerivedCounit DerivedCategory.Qh W).app
        ((HomotopyCategory.quotient _ _).obj K₀)) ≫
        DerivedCategory.Qh.map
          ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K₀)) := hcomp
    have : IsIso (DerivedCategory.Qh.map
        ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K₀)) := inferInstance
    exact IsIso.of_isIso_comp_right
      ((G.totalLeftDerivedCounit DerivedCategory.Qh W).app ((HomotopyCategory.quotient _ _).obj K₀))
      (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K₀))
  let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
  let s := cotangentSimplicialModuleOfSheafMap.{w} φ
  let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
  let l : s ⋙ F ⟶ t := (adj.whiskerRight _).homEquiv s t |>.symm k
  let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
  let m := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
  let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
    (ComplexShape.embeddingDownNat.extendFunctor _).map m
  have : QuasiIso n := hqi
  have : IsIso (DerivedCategory.Q.map n) :=
    Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf B')) (ComplexShape.up ℤ)) n hqi
  refine ⟨hFlatAll, hKFlat, ?_⟩
  rw [ringedToposCotangentMap_def]
  dsimp only
  have : IsIso ((G.totalLeftDerivedCounit DerivedCategory.Qh W).app
      ((HomotopyCategory.quotient _ _).obj K₀)) := hcounit
  infer_instance

end HodgeAtoms.Stack
