module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import Mathlib.Algebra.Homology.ShortComplex.Linear

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.affine_etale_module_hom_ext
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent
import StacksFrontier.Algebra.Category.Grp.DirectSumCoproduct

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_counit
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

private theorem chartTensorComparison {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (r : ℕ) (H : DifferentialStackModules X) (U : AffineEtaleChart X) :
    letI := Module.compHom (H.val.obj (op U.object)) U.ringHom
    let B := MonoidAlgebra U.A (TauCeti.SplitTorus.characterGroup (Fin r))
    let M := H.val.obj (op U.object)
    ∃ e : TensorProduct U.A M B ≃+ (groupAlgebraSheaf X r ⊗ H).val.obj (op U.object),
      (∀ (χ : TauCeti.SplitTorus.characterGroup (Fin r)) (h : M),
        e (TensorProduct.tmul U.A h (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1)) =
          (((λ_ H).inv ≫ (groupAlgebraCoordIncl X r χ ▷ H)).val.app (op U.object)) h) ∧
      (∀ (χ : TauCeti.SplitTorus.characterGroup (Fin r))
          (x : (groupAlgebraSheaf X r ⊗ H).val.obj (op U.object)),
        (TauCeti.Comodule.tensorCoeffEquiv U.A (TauCeti.SplitTorus.characterGroup (Fin r)) M
          (e.symm x)) (Multiplicative.ofAdd χ) =
          ((groupAlgebraCoordApply r H χ).val.app (op U.object)) x) ∧
      (∀ (a : U.A) (t : TensorProduct U.A M B),
        e (a • t) = U.ringHom a • e t) := by
  classical
  let _ := Module.compHom (H.val.obj (op U.object)) U.ringHom
  let Λ₀ := TauCeti.SplitTorus.characterGroup (Fin r)
  let I := ULift.{u + 1} Λ₀
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let R := ringCatSheaf RX
  let J := etaleTopology X.toSchPseudofunctor
  let incl : Λ₀ → (H ⟶ groupAlgebraSheaf X r ⊗ H) :=
    fun χ => (λ_ H).inv ≫ (groupAlgebraCoordIncl X r χ ▷ H)
  let proj : Λ₀ → (groupAlgebraSheaf X r ⊗ H ⟶ H) :=
    fun χ => groupAlgebraCoordApply r H χ
  -- 1.1: Orthogonality incl χ ≫ proj ψ = δ_{χ, ψ}
  have hInclProj : ∀ χ ψ : Λ₀, incl χ ≫ proj ψ = if χ = ψ then 𝟙 H else 0 := by
    intro χ ψ
    change ((λ_ H).inv ≫ (groupAlgebraCoordIncl X r χ ▷ H)) ≫
        groupAlgebraCoordApply r H ψ = _
    rw [groupAlgebraCoordApply_def, Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      groupAlgebraCoordIncl_def, groupAlgebraCoordProj_def, Limits.Sigma.ι_π]
    by_cases h : χ = ψ
    · subst h
      simp only [↓reduceDIte, eqToHom_refl, MonoidalCategory.id_whiskerRight,
        Category.id_comp, Iso.inv_hom_id, ↓reduceIte]
    · have hne : (⟨χ⟩ : I) ≠ ⟨ψ⟩ := fun h' => h (congrArg ULift.down h')
      simp only [hne, ↓reduceDIte, h, ↓reduceIte,
        MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  -- 1.2: Local finite-sum representation of sections of `groupAlgebraSheaf X r ⊗ H`
  have hLocalSum : ∀ (x : (groupAlgebraSheaf X r ⊗ H).val.obj (op U.object)),
      ∃ S : Sieve U.object, S ∈ J U.object ∧
        ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (f : W ⟶ U.object),
          S f → ∃ (F : Finset Λ₀) (h : Λ₀ → H.val.obj (op W)),
            (groupAlgebraSheaf X r ⊗ H).val.map f.op x =
              ∑ χ ∈ F, ((incl χ).val.app (op W)) (h χ) := by
    intro x
    let eTR : MonoidalCategory.tensorRight H ≅ MonoidalCategory.tensorLeft H :=
      NatIso.ofComponents (fun A => β_ A H)
        (fun f => BraidedCategory.braiding_naturality_left f H)
    have hPL : PreservesColimitsOfSize.{0, u + 1} (MonoidalCategory.tensorLeft H) :=
      (CategoryTheory.ihom.adjunction H).leftAdjoint_preservesColimits
    have : PreservesColimitsOfSize.{0, u + 1} (MonoidalCategory.tensorRight H) :=
      (Limits.preservesColimitsOfSize_iff_of_natIso eTR.symm).mp hPL
    let cTens : Cofan (fun _ : I => H) := Cofan.mk (groupAlgebraSheaf X r ⊗ H) (fun i => incl i.down)
    have hcFree : IsColimit ((MonoidalCategory.tensorRight H).mapCocone
        (SheafOfModules.freeCofan (R := R) I)) :=
      isColimitOfPreserves (MonoidalCategory.tensorRight H) (SheafOfModules.isColimitFreeCofan (R := R) I)
    have hcTens : IsColimit cTens := by
      let mkFreeCocone : Cofan (fun _ : I => H) →
          Cocone (Discrete.functor (fun _ : I => SheafOfModules.unit R) ⋙ MonoidalCategory.tensorRight H) :=
        fun s => Cocone.mk s.pt
          { app := fun j => (λ_ H).hom ≫ s.inj j.as
            naturality := by rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩; simp }
      refine Cofan.IsColimit.mk cTens
        (fun s => hcFree.desc (mkFreeCocone s))
        (fun s i => ?_)
        (fun s m hm => ?_)
      · change ((λ_ H).inv ≫ (groupAlgebraCoordIncl X r i.down ▷ H)) ≫ _ = s.inj i
        rw [groupAlgebraCoordIncl_def, Category.assoc]
        have hfac := hcFree.fac (mkFreeCocone s) ⟨i⟩
        change (Limits.Sigma.ι (fun _ : I => SheafOfModules.unit R) i ▷ H) ≫ _ = (λ_ H).hom ≫ s.inj i at hfac
        rw [hfac, Iso.inv_hom_id_assoc]
      · refine hcFree.hom_ext fun ⟨i⟩ => ?_
        have hfac := hcFree.fac (mkFreeCocone s) ⟨i⟩
        change _ ≫ hcFree.desc (mkFreeCocone s) = (λ_ H).hom ≫ s.inj i at hfac
        rw [hfac]
        have hi := hm i
        change ((λ_ H).inv ≫ (groupAlgebraCoordIncl X r i.down ▷ H)) ≫ m = s.inj i at hi
        rw [groupAlgebraCoordIncl_def, Category.assoc] at hi
        change (Limits.Sigma.ι (fun _ : I => SheafOfModules.unit R) i ▷ H) ≫ m = (λ_ H).hom ≫ s.inj i
        rw [← hi, Iso.hom_inv_id_assoc]
    -- Presheaf coproduct of `H' = (restrictScalars (𝟙 R.obj)).obj H.val` and its sheafification
    let H' : PresheafOfModules.{u + 1} R.obj := (PresheafOfModules.restrictScalars (𝟙 R.obj)).obj H.val
    let P₀ : PresheafOfModules.{u + 1} R.obj := ∐ (fun _ : I => H')
    let cP₀ : Cofan (fun _ : I => H') := Cofan.mk P₀ (Limits.Sigma.ι (fun _ : I => H'))
    let sh := PresheafOfModules.sheafification (𝟙 R.obj)
    let adjSh := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
    let Q : DifferentialStackModules X := sh.obj P₀
    have : PreservesColimitsOfSize.{0, u + 1} sh := adjSh.leftAdjoint_preservesColimits
    let hcShP : IsColimit (sh.mapCocone cP₀) :=
      isColimitOfPreserves sh (coproductIsCoproduct (fun _ : I => H'))
    let jSh : I → (H ⟶ Q) := fun i =>
      (asIso (adjSh.counit.app H)).inv ≫ sh.map (Limits.Sigma.ι (fun _ : I => H') i)
    let cSh : Cofan (fun _ : I => H) := Cofan.mk Q jSh
    have hcSh : IsColimit cSh := by
      let mkShCocone : Cofan (fun _ : I => H) →
          Cocone (Discrete.functor (fun _ : I => H') ⋙ sh) :=
        fun s => Cocone.mk s.pt
          { app := fun j => adjSh.counit.app H ≫ s.inj j.as
            naturality := by rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩; simp }
      refine Cofan.IsColimit.mk cSh
        (fun s => hcShP.desc (mkShCocone s))
        (fun s i => ?_)
        (fun s m hm => ?_)
      · change ((asIso (adjSh.counit.app H)).inv ≫ sh.map (Limits.Sigma.ι (fun _ : I => H') i)) ≫ _ = s.inj i
        rw [Category.assoc]
        have hfac := hcShP.fac (mkShCocone s) ⟨i⟩
        change sh.map (Limits.Sigma.ι (fun _ : I => H') i) ≫ _ = adjSh.counit.app H ≫ s.inj i at hfac
        rw [hfac]
        exact (asIso (adjSh.counit.app H)).inv_hom_id_assoc (s.inj i)
      · refine hcShP.hom_ext fun ⟨i⟩ => ?_
        have hfac := hcShP.fac (mkShCocone s) ⟨i⟩
        change _ ≫ hcShP.desc (mkShCocone s) = adjSh.counit.app H ≫ s.inj i at hfac
        rw [hfac]
        have hi := hm i
        change ((asIso (adjSh.counit.app H)).inv ≫ sh.map (Limits.Sigma.ι (fun _ : I => H') i)) ≫ m = s.inj i at hi
        rw [Category.assoc] at hi
        change sh.map (Limits.Sigma.ι (fun _ : I => H') i) ≫ m = adjSh.counit.app H ≫ s.inj i
        rw [← hi]
        exact ((asIso (adjSh.counit.app H)).hom_inv_id_assoc _).symm
    let Ψ : Q ≅ groupAlgebraSheaf X r ⊗ H := IsColimit.coconePointUniqueUpToIso hcSh hcTens
    have hΨ_inj : ∀ i : I, jSh i ≫ Ψ.hom = incl i.down := fun i =>
      IsColimit.comp_coconePointUniqueUpToIso_hom hcSh hcTens ⟨i⟩
    -- Local surjectivity of `toSheafify J P₀.presheaf : P₀.presheaf ⟶ Q.val.presheaf`
    let y : Q.val.presheaf.obj (op U.object) := Ψ.inv.val.app (op U.object) x
    have : Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P₀.presheaf) :=
      inferInstance
    let S : Sieve U.object := Presheaf.imageSieve (CategoryTheory.toSheafify J P₀.presheaf) y
    have hS : S ∈ J U.object :=
      Presheaf.IsLocallySurjective.imageSieve_mem (f := CategoryTheory.toSheafify J P₀.presheaf) y
    refine ⟨S, hS, fun W f hf => ?_⟩
    obtain ⟨z, hz⟩ := hf
    let evalW : PresheafOfModules.{u + 1} R.obj ⥤ AddCommGrpCat.{u + 1} :=
      PresheafOfModules.toPresheaf R.obj ⋙ (evaluation _ _).obj (op W)
    have hcEval : IsColimit (evalW.mapCocone cP₀) :=
      isColimitOfPreserves evalW (coproductIsCoproduct (fun _ : I => H'))
    let eDS : AddCommGrpCat.of.{u + 1} (⨁ _ : I, (H'.presheaf.obj (op W) : Type (u + 1))) ≅
        P₀.presheaf.obj (op W) :=
      IsColimit.coconePointUniqueUpToIso
        (Stacks.AddCommGrpCat.directSumCofanIsColimit.{u + 1, u + 1} (fun _ : I => H'.presheaf.obj (op W)))
        hcEval
    have heDS_of : ∀ (i : I) (v : H'.presheaf.obj (op W)),
        eDS.hom (DirectSum.of (fun _ : I => (H'.presheaf.obj (op W) : Type (u + 1))) i v) =
          ((Limits.Sigma.ι (fun _ : I => H') i).app (op W)) v := fun i v => by
      have hcomp :
          (Stacks.AddCommGrpCat.directSumCofan.{u + 1, u + 1} (fun _ : I => H'.presheaf.obj (op W))).ι.app ⟨i⟩ ≫
            eDS.hom = (evalW.mapCocone cP₀).ι.app ⟨i⟩ :=
        IsColimit.comp_coconePointUniqueUpToIso_hom
          (Stacks.AddCommGrpCat.directSumCofanIsColimit.{u + 1, u + 1} (fun _ : I => H'.presheaf.obj (op W)))
          hcEval ⟨i⟩
      have hcompv := ConcreteCategory.congr_hom hcomp v
      rw [AddCommGrpCat.comp_apply] at hcompv
      have h1 : (Stacks.AddCommGrpCat.directSumCofan.{u + 1, u + 1} (fun _ : I => H'.presheaf.obj (op W))).ι.app ⟨i⟩ v =
          DirectSum.of (fun _ : I => (H'.presheaf.obj (op W) : Type (u + 1))) i v := by
        refine DFinsupp.ext fun j => ?_
        unfold Stacks.AddCommGrpCat.directSumCofan
        dsimp only [Cofan.mk_ι_app, AddCommGrpCat.ofHom_apply]
        by_cases hj : i = j
        · subst hj; simp [DirectSum.of_eq_same]
        · simp [DirectSum.of_eq_of_ne, Ne.symm hj]
      rw [h1] at hcompv
      exact hcompv
    let d : ⨁ _ : I, (H'.presheaf.obj (op W) : Type (u + 1)) := eDS.inv z
    have hz_sum : z = ∑ i ∈ d.support,
        ((Limits.Sigma.ι (fun _ : I => H') i).app (op W)) (d i) := by
      have hd : d = ∑ i ∈ d.support, DirectSum.of (fun _ : I => (H'.presheaf.obj (op W) : Type (u + 1))) i (d i) :=
        (DFinsupp.sum_single (f := d)).symm
      calc
        z = eDS.hom d := (ConcreteCategory.congr_hom eDS.inv_hom_id z).symm
        _ = eDS.hom (∑ i ∈ d.support,
              DirectSum.of (fun _ : I => (H'.presheaf.obj (op W) : Type (u + 1))) i (d i)) :=
            congrArg eDS.hom hd
        _ = ∑ i ∈ d.support, eDS.hom
              (DirectSum.of (fun _ : I => (H'.presheaf.obj (op W) : Type (u + 1))) i (d i)) :=
            map_sum eDS.hom.hom _ _
        _ = ∑ i ∈ d.support, ((Limits.Sigma.ι (fun _ : I => H') i).app (op W)) (d i) := by
            refine Finset.sum_congr rfl fun i _ => heDS_of i (d i)
    have htoSh_inj : ∀ (i : I) (v : H.val.obj (op W)),
        (CategoryTheory.toSheafify J P₀.presheaf).app (op W)
          (((Limits.Sigma.ι (fun _ : I => H') i).app (op W)) v) =
          ((jSh i).val.app (op W)) v := by
      intro i v
      have hunit := adjSh.unit.naturality (Limits.Sigma.ι (fun _ : I => H') i)
      have hinv : adjSh.unit.app H' =
          (PresheafOfModules.restrictScalars (𝟙 R.obj)).map (asIso (adjSh.counit.app H)).inv.val := by
        have h1 : adjSh.unit.app H' ≫
            (PresheafOfModules.restrictScalars (𝟙 R.obj)).map (adjSh.counit.app H).val = 𝟙 H' :=
          adjSh.right_triangle_components H
        have h2 : (PresheafOfModules.restrictScalars (𝟙 R.obj)).map (adjSh.counit.app H).val ≫
            (PresheafOfModules.restrictScalars (𝟙 R.obj)).map (asIso (adjSh.counit.app H)).inv.val =
            𝟙 ((PresheafOfModules.restrictScalars (𝟙 R.obj)).obj (sh.obj H').val) := by
          rw [← Functor.map_comp]
          have hhi : (adjSh.counit.app H).val ≫ (asIso (adjSh.counit.app H)).inv.val =
              𝟙 (sh.obj H').val :=
            congrArg SheafOfModules.Hom.val (asIso (adjSh.counit.app H)).hom_inv_id
          rw [hhi]
          exact (PresheafOfModules.restrictScalars (𝟙 R.obj)).map_id _
        calc
          adjSh.unit.app H'
              = adjSh.unit.app H' ≫
                  ((PresheafOfModules.restrictScalars (𝟙 R.obj)).map (adjSh.counit.app H).val ≫
                    (PresheafOfModules.restrictScalars (𝟙 R.obj)).map (asIso (adjSh.counit.app H)).inv.val) := by
                  erw [h2, Category.comp_id]
          _ = (adjSh.unit.app H' ≫
                  (PresheafOfModules.restrictScalars (𝟙 R.obj)).map (adjSh.counit.app H).val) ≫
                  (PresheafOfModules.restrictScalars (𝟙 R.obj)).map (asIso (adjSh.counit.app H)).inv.val := by
                  rw [Category.assoc]
          _ = (PresheafOfModules.restrictScalars (𝟙 R.obj)).map (asIso (adjSh.counit.app H)).inv.val := by
                  erw [h1, Category.id_comp]
      have hcomp : Limits.Sigma.ι (fun _ : I => H') i ≫ adjSh.unit.app P₀ =
          (PresheafOfModules.restrictScalars (𝟙 R.obj)).map (jSh i).val := by
        erw [hunit, hinv]
        erw [← CategoryTheory.Functor.map_comp]
        rfl
      have hpres := congrArg (fun m => ((PresheafOfModules.toPresheaf R.obj).map m).app (op W) v) hcomp
      rw [Functor.map_comp, PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app] at hpres
      exact hpres
    refine ⟨d.support.image ULift.down, fun χ => d ⟨χ⟩, ?_⟩
    have hfx : (groupAlgebraSheaf X r ⊗ H).val.map f.op x =
        Ψ.hom.val.app (op W) (Q.val.map f.op y) := by
      have h1 : (groupAlgebraSheaf X r ⊗ H).val.map f.op x =
          (groupAlgebraSheaf X r ⊗ H).val.map f.op
            (Ψ.hom.val.app (op U.object) (Ψ.inv.val.app (op U.object) x)) := by
        have hhi := congrArg (fun m => (m.val.app (op U.object)) x) Ψ.inv_hom_id
        simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
          SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.id_apply] using
          congrArg ((groupAlgebraSheaf X r ⊗ H).val.map f.op) hhi.symm
      rw [h1]
      exact (ConcreteCategory.congr_hom (Ψ.hom.val.naturality f.op) y).symm
    have hz' : Q.val.map f.op y = (CategoryTheory.toSheafify J P₀.presheaf).app (op W) z := hz.symm
    rw [hfx, hz', hz_sum, map_sum ((CategoryTheory.toSheafify J P₀.presheaf).app (op W)).hom,
      map_sum (Ψ.hom.val.app (op W)).hom]
    rw [Finset.sum_image (fun a _ b _ hab => ULift.ext hab)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [htoSh_inj i (d i)]
    have hji := congrArg (fun m => (m.val.app (op W)) (d i)) (hΨ_inj i)
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] using hji
  -- 1.3: Finite support and decomposition on `U.object`, then assemble `e`
  have hDecomp : ∀ (x : (groupAlgebraSheaf X r ⊗ H).val.obj (op U.object)),
      ∃ F : Finset Λ₀,
        (∀ ψ : Λ₀, ψ ∉ F → ((proj ψ).val.app (op U.object)) x = 0) ∧
        x = ∑ χ ∈ F, ((incl χ).val.app (op U.object)) (((proj χ).val.app (op U.object)) x) := by
    intro x
    obtain ⟨S, hS, hSsum⟩ := hLocalSum x
    have hExist : ∃ (n : ℕ) (W : Fin n → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (g : ∀ k, W k ⟶ U.object),
        (∀ k, S (g k)) ∧
        Sieve.generate (Presieve.ofArrows W g) ∈ etaleTopology X.toSchPseudofunctor U.object := by
      let Y : Over U.object := Over.mk (𝟙 U.object)
      let eU : U.object.V ≅ AlgSpace.ofScheme.obj (Spec U.A) :=
        U.chart ≪≫ AlgSpace.ofScheme.mapIso U.specIso
      have hUaff : IsAffineEtaleObject U.object :=
        ⟨Spec U.A, inferInstance, ⟨eU⟩⟩
      let S' : Sieve Y := (Sieve.overEquiv Y).symm S
      have hS' : S' ∈ ((etaleTopology X.toSchPseudofunctor).over U.object) Y :=
        GrothendieckTopology.overEquiv_symm_mem_over
          (J := etaleTopology X.toSchPseudofunctor) Y S hS
      obtain ⟨n, W', j', hcov', _, hj'S⟩ :=
        affineSlice_finiteAffineSubcover X hX U.object hUaff S' hS'
      let W : Fin n → AlgebraicSpaceEtaleObject X.toSchPseudofunctor := fun k => (W' k).left
      let g : ∀ k, W k ⟶ U.object := fun k => (j' k).left
      have hgS : ∀ k, S (g k) := fun k =>
        (Sieve.overEquiv_symm_iff S (j' k)).mp (hj'S k)
      have hCov : Sieve.generate (Presieve.ofArrows W g) ∈
          etaleTopology X.toSchPseudofunctor U.object := by
        have h1 := (GrothendieckTopology.mem_over_iff _ _).1 hcov'
        rwa [Sieve.overEquiv_ofArrows] at h1
      exact ⟨n, W, g, hgS, hCov⟩
    obtain ⟨n, W, g, hgS, hCov⟩ := hExist
    let loc := fun k : Fin n => hSsum (W k) (g k) (hgS k)
    let F : Finset Λ₀ := Finset.univ.biUnion fun k => (loc k).choose
    have hSep : ∀ (K : DifferentialStackModules X) (a b : K.val.obj (op U.object)),
        (∀ k : Fin n, K.val.map (g k).op a = K.val.map (g k).op b) → a = b := by
      intro K a b hab
      have hK_sheaf : Presieve.IsSheaf J (K.val.presheaf ⋙ forget AddCommGrpCat) :=
        (isSheaf_iff_isSheaf_of_type _ _).mp
          ((Presheaf.isSheaf_iff_isSheaf_forget J K.val.presheaf (forget AddCommGrpCat)).mp K.isSheaf)
      have hsep := Presieve.isSeparatedFor_iff_generate.mpr (hK_sheaf.isSeparated _ hCov)
      apply hsep.ext
      rintro V u ⟨k⟩
      exact hab k
    refine ⟨F, ?_, ?_⟩
    · intro ψ hψ
      apply hSep H
      intro k
      rw [map_zero]
      let Fk : Finset Λ₀ := (loc k).choose
      let hk : Λ₀ → H.val.obj (op (W k)) := (loc k).choose_spec.choose
      have hxk : (groupAlgebraSheaf X r ⊗ H).val.map (g k).op x =
          ∑ χ ∈ Fk, ((incl χ).val.app (op (W k))) (hk χ) :=
        (loc k).choose_spec.choose_spec
      have hnat : H.val.map (g k).op (((proj ψ).val.app (op U.object)) x) =
          ((proj ψ).val.app (op (W k))) ((groupAlgebraSheaf X r ⊗ H).val.map (g k).op x) :=
        (ConcreteCategory.congr_hom ((proj ψ).val.naturality (g k).op) x).symm
      rw [hnat, hxk, map_sum ((proj ψ).val.app (op (W k))).hom]
      refine Finset.sum_eq_zero fun χ hχ => ?_
      have hne : χ ≠ ψ := fun heq => hψ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, heq ▸ hχ⟩)
      have h0 := congrArg (fun m => (m.val.app (op (W k))) (hk χ)) (hInclProj χ ψ)
      simp only [hne, ↓reduceIte, SheafOfModules.comp_val, PresheafOfModules.comp_app,
        ModuleCat.comp_apply] at h0
      exact h0
    · apply hSep (groupAlgebraSheaf X r ⊗ H)
      intro k
      let Fk : Finset Λ₀ := (loc k).choose
      let hk : Λ₀ → H.val.obj (op (W k)) := (loc k).choose_spec.choose
      have hxk : (groupAlgebraSheaf X r ⊗ H).val.map (g k).op x =
          ∑ χ ∈ Fk, ((incl χ).val.app (op (W k))) (hk χ) :=
        (loc k).choose_spec.choose_spec
      rw [hxk, map_sum ((groupAlgebraSheaf X r ⊗ H).val.map (g k).op).hom]
      have hterm : ∀ χ ∈ F,
          (groupAlgebraSheaf X r ⊗ H).val.map (g k).op
            (((incl χ).val.app (op U.object)) (((proj χ).val.app (op U.object)) x)) =
            if χ ∈ Fk then ((incl χ).val.app (op (W k))) (hk χ) else 0 := by
        intro χ _
        have h1 : (groupAlgebraSheaf X r ⊗ H).val.map (g k).op
            (((incl χ).val.app (op U.object)) (((proj χ).val.app (op U.object)) x)) =
            ((incl χ).val.app (op (W k)))
              (H.val.map (g k).op (((proj χ).val.app (op U.object)) x)) :=
          (ConcreteCategory.congr_hom ((incl χ).val.naturality (g k).op)
            (((proj χ).val.app (op U.object)) x)).symm
        have h2 : H.val.map (g k).op (((proj χ).val.app (op U.object)) x) =
            ((proj χ).val.app (op (W k)))
              ((groupAlgebraSheaf X r ⊗ H).val.map (g k).op x) :=
          (ConcreteCategory.congr_hom ((proj χ).val.naturality (g k).op) x).symm
        rw [h1, h2, hxk, map_sum ((proj χ).val.app (op (W k))).hom]
        have hsum_proj : (∑ χ' ∈ Fk,
            ((proj χ).val.app (op (W k))) (((incl χ').val.app (op (W k))) (hk χ'))) =
            if χ ∈ Fk then hk χ else 0 := by
          have hstep : ∀ χ' ∈ Fk,
              ((proj χ).val.app (op (W k))) (((incl χ').val.app (op (W k))) (hk χ')) =
                if χ' = χ then hk χ' else 0 := by
            intro χ' _
            have h0 := congrArg (fun m => (m.val.app (op (W k))) (hk χ')) (hInclProj χ' χ)
            by_cases heq : χ' = χ
            · subst heq
              simpa only [↓reduceIte, SheafOfModules.comp_val, PresheafOfModules.comp_app,
                ModuleCat.comp_apply, SheafOfModules.id_val, PresheafOfModules.id_app,
                ModuleCat.id_apply] using h0
            · simp only [heq, ↓reduceIte]
              simp only [heq, ↓reduceIte, SheafOfModules.comp_val, PresheafOfModules.comp_app,
                ModuleCat.comp_apply] at h0
              exact h0
          rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq']
        rw [hsum_proj]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : F.filter (fun χ => χ ∈ Fk) = Fk := by
        ext χ
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro hχ
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hχ⟩
      rw [hfilt]
  let M := H.val.obj (op U.object)
  let B := MonoidAlgebra U.A Λ₀
  let _ := Module.compHom ((groupAlgebraSheaf X r ⊗ H).val.obj (op U.object)) U.ringHom
  let inclU : Λ₀ → (M →ₗ[U.A] (groupAlgebraSheaf X r ⊗ H).val.obj (op U.object)) :=
    fun χ =>
      { toFun := fun m => ((incl χ).val.app (op U.object)) m
        map_add' := fun a b => map_add _ a b
        map_smul' := fun a m => ((incl χ).val.app (op U.object)).hom.map_smul (U.ringHom a) m }
  let Φ_to : (Λ₀ →₀ M) →ₗ[U.A] (groupAlgebraSheaf X r ⊗ H).val.obj (op U.object) :=
    Finsupp.lsum U.A inclU
  have hfin : ∀ x : (groupAlgebraSheaf X r ⊗ H).val.obj (op U.object),
      (Function.support fun χ : Λ₀ => ((proj χ).val.app (op U.object)) x).Finite := fun x => by
    obtain ⟨F, hF, _⟩ := hDecomp x
    refine F.finite_toSet.subset fun χ hχ => ?_
    by_contra hnot
    exact hχ (hF χ hnot)
  let Φ_inv : (groupAlgebraSheaf X r ⊗ H).val.obj (op U.object) → (Λ₀ →₀ M) :=
    fun x => Finsupp.ofSupportFinite (fun χ => ((proj χ).val.app (op U.object)) x) (hfin x)
  have hBij : Function.Bijective Φ_to := by
    refine ⟨?_, ?_⟩
    · intro f₁ f₂ hf
      refine Finsupp.ext fun ψ => ?_
      have hψ := congrArg ((proj ψ).val.app (op U.object)) hf
      have hcomp : ∀ f : Λ₀ →₀ M, ((proj ψ).val.app (op U.object)) (Φ_to f) = f ψ := fun f => by
        change ((proj ψ).val.app (op U.object)) (f.sum fun χ m => ((incl χ).val.app (op U.object)) m) = f ψ
        rw [Finsupp.sum, map_sum ((proj ψ).val.app (op U.object)).hom]
        have hstep : ∀ χ ∈ f.support,
            ((proj ψ).val.app (op U.object)) (((incl χ).val.app (op U.object)) (f χ)) =
              if χ = ψ then f χ else 0 := by
          intro χ _
          have h0 := congrArg (fun m => (m.val.app (op U.object)) (f χ)) (hInclProj χ ψ)
          by_cases heq : χ = ψ
          · subst heq
            simpa only [↓reduceIte, SheafOfModules.comp_val, PresheafOfModules.comp_app,
              ModuleCat.comp_apply, SheafOfModules.id_val, PresheafOfModules.id_app,
              ModuleCat.id_apply] using h0
          · simp only [heq, ↓reduceIte]
            simp only [heq, ↓reduceIte, SheafOfModules.comp_val, PresheafOfModules.comp_app,
              ModuleCat.comp_apply] at h0
            exact h0
        rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq']
        by_cases hmem : ψ ∈ f.support
        · simp [hmem]
        · simp [hmem, Finsupp.notMem_support_iff.mp hmem]
      rw [hcomp f₁, hcomp f₂] at hψ
      exact hψ
    · intro x
      refine ⟨Φ_inv x, ?_⟩
      obtain ⟨F, hF, hFx⟩ := hDecomp x
      change (Φ_inv x).sum (fun χ m => ((incl χ).val.app (op U.object)) m) = x
      rw [Finsupp.sum_of_support_subset _ (fun χ hχ => by
        by_contra hnot
        have h0 : Φ_inv x χ = 0 := hF χ hnot
        exact Finsupp.mem_support_iff.mp hχ h0) _ (fun _ _ => map_zero _)]
      exact hFx.symm
  let Φ : (Λ₀ →₀ M) ≃ₗ[U.A] (groupAlgebraSheaf X r ⊗ H).val.obj (op U.object) :=
    LinearEquiv.ofBijective Φ_to hBij
  let eLin : TensorProduct U.A M B ≃ₗ[U.A] (groupAlgebraSheaf X r ⊗ H).val.obj (op U.object) :=
    (TauCeti.Comodule.tensorCoeffEquiv U.A Λ₀ M).trans Φ
  refine ⟨eLin.toAddEquiv, ?_, ?_, ?_⟩
  · intro χ h
    change Φ (TauCeti.Comodule.tensorCoeffEquiv U.A Λ₀ M
      (TensorProduct.tmul U.A h (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1))) = _
    have hsingle : TauCeti.Comodule.tensorCoeffEquiv U.A Λ₀ M
        (TensorProduct.tmul U.A h (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1)) =
        Finsupp.single (Multiplicative.ofAdd χ) h := by
      rw [← TauCeti.Comodule.tensorCoeffEquiv_symm_single (R := U.A) (G := Λ₀) (V := M),
        LinearEquiv.apply_symm_apply]
    rw [hsingle]
    change Finsupp.lsum U.A inclU (Finsupp.single (Multiplicative.ofAdd χ) h) = _
    rw [Finsupp.lsum_single]
    rfl
  · intro χ x
    have hPhi : Φ.symm x = Φ_inv x := by
      apply Φ.injective
      rw [Φ.apply_symm_apply]
      obtain ⟨F, hF, hFx⟩ := hDecomp x
      symm
      change (Φ_inv x).sum (fun ψ m => ((incl ψ).val.app (op U.object)) m) = x
      rw [Finsupp.sum_of_support_subset _ (fun ψ hψ => by
        by_contra hnot
        have h0 : Φ_inv x ψ = 0 := hF ψ hnot
        exact Finsupp.mem_support_iff.mp hψ h0) _ (fun _ _ => map_zero _)]
      exact hFx.symm
    change (TauCeti.Comodule.tensorCoeffEquiv U.A Λ₀ M
      ((TauCeti.Comodule.tensorCoeffEquiv U.A Λ₀ M).symm (Φ.symm x))) (Multiplicative.ofAdd χ) = _
    rw [LinearEquiv.apply_symm_apply, hPhi]
    rfl
  · intro a t
    exact eLin.map_smul a t

@[blueprint "torus_weight_chart_comparison"]
theorem torusWeight_chartComparison {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    ModuleWeightChartCompat r Y hY := by
  refine (moduleWeightChartCompat_iff r Y hY).mpr fun H hH lin => ?_
  classical
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
  let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
  let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X YOver).X YOver.X :=
    groupSchemeActionProjectionPseudofunctor T.X YOver
  let α := lin.lin.hom ≫
    (dmModulePullbackCongr hY hTY (trivialDmStackGroupAction_smul_eq_proj T Y)).hom.app H
  let δ := dmModuleCoactionOfProjFormula r p hY hTY
    (splitTorusProjectionFormula r YOver hY) H hH α
  let P : TauCeti.SplitTorus.characterGroup (Fin r) → (H ⟶ H) :=
    fun χ => moduleWeightProjector r Y hY H hH lin χ
  have hP_eq : ∀ χ, P χ = δ ≫ groupAlgebraCoordApply r H χ := fun χ => by
    change moduleWeightProjector r Y hY H hH lin χ = _
    rw [moduleWeightProjector_def, dmModuleWeightProjectorOfProjFormula_def]
  -- Step 1: Chart tensor comparison for `groupAlgebraSheaf YOver.X r ⊗ H` on affine étale charts
  have hChartIso : ∀ (U : AffineEtaleChart YOver.X),
      letI := Module.compHom (H.val.obj (op U.object)) U.ringHom
      let B := MonoidAlgebra U.A (TauCeti.SplitTorus.characterGroup (Fin r))
      let M := H.val.obj (op U.object)
      ∃ e : TensorProduct U.A M B ≃+ (groupAlgebraSheaf YOver.X r ⊗ H).val.obj (op U.object),
        (∀ (χ : TauCeti.SplitTorus.characterGroup (Fin r)) (h : M),
          e (TensorProduct.tmul U.A h (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1)) =
            (((λ_ H).inv ≫ (groupAlgebraCoordIncl YOver.X r χ ▷ H)).val.app (op U.object)) h) ∧
        (∀ (χ : TauCeti.SplitTorus.characterGroup (Fin r))
            (x : (groupAlgebraSheaf YOver.X r ⊗ H).val.obj (op U.object)),
          (TauCeti.Comodule.tensorCoeffEquiv U.A (TauCeti.SplitTorus.characterGroup (Fin r)) M
            (e.symm x)) (Multiplicative.ofAdd χ) =
            ((groupAlgebraCoordApply r H χ).val.app (op U.object)) x) ∧
        (∀ (a : U.A) (t : TensorProduct U.A M B),
          e (a • t) = U.ringHom a • e t) :=
    fun U => chartTensorComparison hY r H U
  -- Step 2: Counit law (weight projections sum to identity on each affine étale chart)
  have hCounit : ∀ (U : AffineEtaleChart YOver.X) (s : H.val.obj (op U.object)),
      letI := Module.compHom (H.val.obj (op U.object)) U.ringHom
      let e := (hChartIso U).choose
      ((TauCeti.Comodule.tensorCoeffEquiv U.A (TauCeti.SplitTorus.characterGroup (Fin r))
        (H.val.obj (op U.object)) (e.symm (δ.val.app (op U.object) s))).sum fun _ w => w) = s := by
    intro U s
    let _ := Module.compHom (H.val.obj (op U.object)) U.ringHom
    refine torusWeight_chartCounit r Y hY H hH lin U s
      (TauCeti.Comodule.tensorCoeffEquiv U.A (TauCeti.SplitTorus.characterGroup (Fin r))
        (H.val.obj (op U.object)) ((hChartIso U).choose.symm (δ.val.app (op U.object) s))) ?_
    intro χ
    have h1 := (hChartIso U).choose_spec.2.1 χ (δ.val.app (op U.object) s)
    have heq : ((groupAlgebraCoordApply r H χ).val.app (op U.object))
        (δ.val.app (op U.object) s) = ((P χ).val.app (op U.object)) s := by
      rw [hP_eq χ, SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]
    exact h1.trans heq
  -- Step 3: Coassociativity / orthogonality of projectors on affine étale charts
  have hOrth : ∀ (U : AffineEtaleChart YOver.X)
      (χ ψ : TauCeti.SplitTorus.characterGroup (Fin r)) (s : H.val.obj (op U.object)),
      ((P ψ).val.app (op U.object)) (((P χ).val.app (op U.object)) s) =
        if ψ = χ then ((P χ).val.app (op U.object)) s else 0 := by
    exact torusWeight_chartOrthogonality r Y hY H hH lin
  -- Step 4: Assemble comodule structures and all four compatibility laws
  let Λ := TauCeti.SplitTorus.characterGroup (Fin r)
  let hρ_lin : ∀ (U : AffineEtaleChart YOver.X),
      letI := Module.compHom (H.val.obj (op U.object)) U.ringHom
      let B := MonoidAlgebra U.A Λ
      let M := H.val.obj (op U.object)
      M →ₗ[U.A] TensorProduct U.A M B := fun U =>
    letI := Module.compHom (H.val.obj (op U.object)) U.ringHom
    let e := (hChartIso U).choose
    let he_smul := (hChartIso U).choose_spec.2.2
    { toFun := fun s => e.symm (δ.val.app (op U.object) s)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun a x => by
        apply e.injective
        rw [e.apply_symm_apply, RingHom.id_apply, he_smul, e.apply_symm_apply]
        exact (δ.val.app (op U.object)).hom.map_smul (U.ringHom a) x }
  have hρ_coeff : ∀ (U : AffineEtaleChart YOver.X) (χ : Λ) (s : H.val.obj (op U.object)),
      letI := Module.compHom (H.val.obj (op U.object)) U.ringHom
      (TauCeti.Comodule.tensorCoeffEquiv U.A Λ (H.val.obj (op U.object)) (hρ_lin U s))
        (Multiplicative.ofAdd χ) = ((P χ).val.app (op U.object)) s := by
    intro U χ s
    let _ := Module.compHom (H.val.obj (op U.object)) U.ringHom
    have h1 := (hChartIso U).choose_spec.2.1 χ (δ.val.app (op U.object) s)
    change (TauCeti.Comodule.tensorCoeffEquiv U.A Λ (H.val.obj (op U.object))
      ((hChartIso U).choose.symm (δ.val.app (op U.object) s))) (Multiplicative.ofAdd χ) = _
    rw [h1, hP_eq χ, SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]
  let hcoact : ∀ (U : AffineEtaleChart YOver.X),
      letI := Module.compHom (H.val.obj (op U.object)) U.ringHom
      TauCeti.Comodule U.A (MonoidAlgebra U.A Λ) (H.val.obj (op U.object)) := fun U =>
    letI := Module.compHom (H.val.obj (op U.object)) U.ringHom
    let B := MonoidAlgebra U.A Λ
    let M := H.val.obj (op U.object)
    let ρ : M →ₗ[U.A] TensorProduct U.A M B := hρ_lin U
    have hsum : ∀ s : M, ρ s =
        (TauCeti.Comodule.tensorCoeffEquiv U.A Λ M (ρ s)).sum
          fun g w => TensorProduct.tmul U.A w (MonoidAlgebra.single g (1 : U.A)) := fun s => by
      set f := TauCeti.Comodule.tensorCoeffEquiv U.A Λ M (ρ s)
      have hf : f = f.sum (fun g w => Finsupp.single g w) := (Finsupp.sum_single f).symm
      calc
        ρ s = (TauCeti.Comodule.tensorCoeffEquiv U.A Λ M).symm f :=
              ((TauCeti.Comodule.tensorCoeffEquiv U.A Λ M).symm_apply_apply (ρ s)).symm
        _ = (TauCeti.Comodule.tensorCoeffEquiv U.A Λ M).symm
              (f.sum fun g w => Finsupp.single g w) := congrArg _ hf
        _ = f.sum fun g w => (TauCeti.Comodule.tensorCoeffEquiv U.A Λ M).symm
              (Finsupp.single g w) := map_finsuppSum _ _ _
        _ = f.sum fun g w => TensorProduct.tmul U.A w (MonoidAlgebra.single g (1 : U.A)) := by
              refine Finsupp.sum_congr fun g _ => ?_
              exact TauCeti.Comodule.tensorCoeffEquiv_symm_single g (f g)
    { coact := ρ
      coassoc := by
        apply LinearMap.ext
        intro s
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        set f := TauCeti.Comodule.tensorCoeffEquiv U.A Λ M (ρ s)
        have hL : TensorProduct.assoc U.A M B B (ρ.rTensor B (ρ s)) =
            f.sum fun g w => TensorProduct.tmul U.A w
              (TensorProduct.tmul U.A (MonoidAlgebra.single g (1 : U.A))
                (MonoidAlgebra.single g (1 : U.A))) := by
          rw [hsum s, map_finsuppSum, map_finsuppSum]
          refine Finsupp.sum_congr fun g _ => ?_
          rw [LinearMap.rTensor_tmul]
          have hfg : f g = ((P g).val.app (op U.object)) s := hρ_coeff U g s
          have hρw : ρ (f g) = TensorProduct.tmul U.A (f g) (MonoidAlgebra.single g (1 : U.A)) := by
            have hsingle : TauCeti.Comodule.tensorCoeffEquiv U.A Λ M (ρ (f g)) =
                Finsupp.single g (f g) := by
              refine Finsupp.ext fun h => ?_
              have hh : (TauCeti.Comodule.tensorCoeffEquiv U.A Λ M (ρ (f g))) h =
                  ((P h).val.app (op U.object)) (f g) := hρ_coeff U h (f g)
              rw [hh, hfg, hOrth U g h s]
              by_cases hgh : h = g
              · subst hgh; simp
              · simp [hgh]
            calc
              ρ (f g) = (TauCeti.Comodule.tensorCoeffEquiv U.A Λ M).symm
                    (TauCeti.Comodule.tensorCoeffEquiv U.A Λ M (ρ (f g))) :=
                  ((TauCeti.Comodule.tensorCoeffEquiv U.A Λ M).symm_apply_apply _).symm
              _ = (TauCeti.Comodule.tensorCoeffEquiv U.A Λ M).symm (Finsupp.single g (f g)) :=
                  congrArg _ hsingle
              _ = TensorProduct.tmul U.A (f g) (MonoidAlgebra.single g (1 : U.A)) :=
                  TauCeti.Comodule.tensorCoeffEquiv_symm_single g (f g)
          rw [hρw, TensorProduct.assoc_tmul]
        have hR : (Coalgebra.comul (R := U.A) (A := B)).lTensor M (ρ s) =
            f.sum fun g w => TensorProduct.tmul U.A w
              (TensorProduct.tmul U.A (MonoidAlgebra.single g (1 : U.A))
                (MonoidAlgebra.single g (1 : U.A))) := by
          rw [hsum s, map_finsuppSum]
          refine Finsupp.sum_congr fun g _ => ?_
          rw [LinearMap.lTensor_tmul, MonoidAlgebra.comul_single]
          have h1 : Coalgebra.comul (R := U.A) (1 : U.A) = TensorProduct.tmul U.A (1 : U.A) 1 := rfl
          rw [h1, TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply]
        exact hL.trans hR.symm
      lTensor_counit_comp_coact := by
        apply LinearMap.ext
        intro s
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
        rw [hsum s, map_finsuppSum]
        calc
          ((TauCeti.Comodule.tensorCoeffEquiv U.A Λ M (ρ s)).sum fun g w =>
              (Coalgebra.counit (R := U.A) (A := B)).lTensor M
                (TensorProduct.tmul U.A w (MonoidAlgebra.single g (1 : U.A))))
              = (TauCeti.Comodule.tensorCoeffEquiv U.A Λ M (ρ s)).sum fun _ w =>
                  TensorProduct.tmul U.A w (1 : U.A) := by
                refine Finsupp.sum_congr fun g _ => ?_
                rw [LinearMap.lTensor_tmul, MonoidAlgebra.counit_single]
                rfl
          _ = TensorProduct.tmul U.A
                ((TauCeti.Comodule.tensorCoeffEquiv U.A Λ M (ρ s)).sum fun _ w => w) (1 : U.A) := by
                rw [Finsupp.sum, Finsupp.sum, TensorProduct.sum_tmul]
          _ = TensorProduct.tmul U.A s (1 : U.A) :=
                congrArg (fun w => TensorProduct.tmul U.A w (1 : U.A)) (hCounit U s) }
  have hProj : ∀ (U : AffineEtaleChart YOver.X) (χ : Λ) (s : H.val.obj (op U.object)),
      letI := Module.compHom (H.val.obj (op U.object)) U.ringHom
      letI := hcoact U
      ((moduleWeightProjector r Y hY H hH lin χ).val.app (op U.object)) s =
        TauCeti.Comodule.weightProj U.A Λ (H.val.obj (op U.object)) (Multiplicative.ofAdd χ) s := by
    intro U χ s
    let _ := Module.compHom (H.val.obj (op U.object)) U.ringHom
    let _ := hcoact U
    rw [TauCeti.Comodule.weightProj_apply, ← TauCeti.Comodule.tensorCoeffEquiv_apply]
    exact (hρ_coeff U χ s).symm
  refine ⟨hcoact, ?_, hProj, ?_, ?_⟩
  · intro U
    rw [isMonomialCoaction_iff]
    let _ := Module.compHom (H.val.obj (op U.object)) U.ringHom
    exact ⟨(hChartIso U).choose, (hChartIso U).choose_spec.1,
      fun s => (hChartIso U).choose.apply_symm_apply _⟩
  · intro U χ
    let _ := Module.compHom (H.val.obj (op U.object)) U.ringHom
    let _ := hcoact U
    have hIdem : P χ ≫ P χ = P χ := by
      apply affineEtale_moduleHom_ext hY
      intro V s
      rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
        hOrth V χ χ s]
      simp only [↓reduceIte]
    have hRetract : Limits.image.ι (P χ) ≫ Limits.factorThruImage (P χ) = 𝟙 (Limits.image (P χ)) := by
      rw [← cancel_mono (Limits.image.ι (P χ)), Category.assoc, Limits.image.fac, Category.id_comp]
      rw [← cancel_epi (Limits.factorThruImage (P χ)), ← Category.assoc,
        Limits.image.fac, hIdem]
    have hRangeEq : Set.range ((Limits.image.ι (P χ)).val.app (op U.object)) =
        Set.range ((P χ).val.app (op U.object)) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨((Limits.image.ι (P χ)).val.app (op U.object)) x, ?_⟩
        have hfac : ((Limits.image.ι (P χ)).val.app (op U.object))
            (((Limits.factorThruImage (P χ)).val.app (op U.object))
              (((Limits.image.ι (P χ)).val.app (op U.object)) x)) =
            ((P χ).val.app (op U.object)) (((Limits.image.ι (P χ)).val.app (op U.object)) x) := by
          have := congrArg (fun m => (m.val.app (op U.object))
            (((Limits.image.ι (P χ)).val.app (op U.object)) x)) (Limits.image.fac (P χ))
          simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] using this
        have hret : ((Limits.factorThruImage (P χ)).val.app (op U.object))
            (((Limits.image.ι (P χ)).val.app (op U.object)) x) = x := by
          have := congrArg (fun m => (m.val.app (op U.object)) x) hRetract
          simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
            SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.id_apply] using this
        rw [hret] at hfac
        exact hfac.symm
      · rintro ⟨s, rfl⟩
        refine ⟨((Limits.factorThruImage (P χ)).val.app (op U.object)) s, ?_⟩
        have := congrArg (fun m => (m.val.app (op U.object)) s) (Limits.image.fac (P χ))
        simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] using this
    have hRangeProj : Set.range ((P χ).val.app (op U.object)) =
        (LinearMap.range (TauCeti.Comodule.weightProj U.A Λ (H.val.obj (op U.object))
          (Multiplicative.ofAdd χ)) : Set (H.val.obj (op U.object))) := by
      ext y
      simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_range]
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨s, (hProj U χ s).symm⟩
      · rintro ⟨s, rfl⟩
        exact ⟨s, hProj U χ s⟩
    have hWS : (TauCeti.Comodule.weightSpace U.A Λ (H.val.obj (op U.object))
          (Multiplicative.ofAdd χ) : Set (H.val.obj (op U.object))) =
        (TauCeti.DiagonalizableGroup.weightSpace (H.val.obj (op U.object))
          (CoalgHom.id U.A (MonoidAlgebra U.A Λ))
          (Multiplicative.ofAdd χ) : Set (H.val.obj (op U.object))) := by
      ext v
      simp only [SetLike.mem_coe, TauCeti.Comodule.mem_weightSpace,
        TauCeti.DiagonalizableGroup.mem_weightSpace]
      have hid : (CoalgHom.id U.A (MonoidAlgebra U.A Λ)).toLinearMap = LinearMap.id := rfl
      rw [hid, TensorProduct.map_id, LinearMap.id_apply]
    exact hRangeEq.trans (hRangeProj.trans ((congrArg SetLike.coe
      (TauCeti.Comodule.range_weightProj U.A Λ (H.val.obj (op U.object))
        (Multiplicative.ofAdd χ))).trans hWS))
  · intro U V f χ s
    rw [← hProj U χ s, ← hProj V χ ((H.val.map f.op) s)]
    exact (ConcreteCategory.congr_hom ((P χ).val.naturality f.op) s).symm

end HodgeAtoms
