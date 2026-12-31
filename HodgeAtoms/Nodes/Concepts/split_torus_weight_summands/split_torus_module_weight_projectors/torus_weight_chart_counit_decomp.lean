module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import StacksFrontier.Algebra.Category.Grp.DirectSumCoproduct

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped DirectSum

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- On any étale chart `U` of a stack `X`, a section `x` of `groupAlgebraSheaf X r ⊗ H` whose
character projections agree with a finitely supported family `v` equals the finite sum of the
coordinate inclusions of `v`. -/
theorem groupAlgebraTensor_section_eq_finsupp_sum
    {X : StackInGroupoids.{u}} (r : ℕ) (H : DifferentialStackModules X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (x : (groupAlgebraSheaf X r ⊗ H).val.obj (op U))
    (v : Multiplicative (TauCeti.SplitTorus.characterGroup (Fin r)) →₀ H.val.obj (op U))
    (hv : ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
      v (Multiplicative.ofAdd χ) = ((groupAlgebraCoordApply r H χ).val.app (op U)) x) :
    x = v.sum (fun k w =>
      (((λ_ H).inv ≫ (groupAlgebraCoordIncl X r (Multiplicative.toAdd k) ▷ H)).val.app (op U)) w) := by
  classical
  let Λ₀ := TauCeti.SplitTorus.characterGroup (Fin r)
  let I := ULift.{u + 1} Λ₀
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let R := ringCatSheaf RX
  let J := etaleTopology X.toSchPseudofunctor
  let incl : Λ₀ → (H ⟶ groupAlgebraSheaf X r ⊗ H) :=
    fun χ => (λ_ H).inv ≫ (groupAlgebraCoordIncl X r χ ▷ H)
  let proj : Λ₀ → (groupAlgebraSheaf X r ⊗ H ⟶ H) :=
    fun χ => groupAlgebraCoordApply r H χ
  -- Step 1: Orthogonality `incl χ ≫ proj ψ = δ_{χ, ψ}`.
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
  -- Step 2: Locally on a covering sieve `S ∈ J U`, `x` is a finite sum of coordinate inclusions.
  have hLocalSum :
      ∃ S : Sieve U, S ∈ J U ∧
        ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (f : W ⟶ U),
          S f → ∃ (F : Finset Λ₀) (h : Λ₀ → H.val.obj (op W)),
            (groupAlgebraSheaf X r ⊗ H).val.map f.op x =
              ∑ χ ∈ F, ((incl χ).val.app (op W)) (h χ) := by
    let eTR : MonoidalCategory.tensorRight H ≅ MonoidalCategory.tensorLeft H :=
      NatIso.ofComponents (fun A => β_ A H)
        (fun f => BraidedCategory.braiding_naturality_left f H)
    have hPL : PreservesColimitsOfSize.{0, u + 1} (MonoidalCategory.tensorLeft H) :=
      (CategoryTheory.ihom.adjunction H).leftAdjoint_preservesColimits
    have : PreservesColimitsOfSize.{0, u + 1} (MonoidalCategory.tensorRight H) :=
      (Limits.preservesColimitsOfSize_iff_of_natIso eTR.symm).mp hPL
    let cTens : Cofan (fun _ : I => H) :=
      Cofan.mk (groupAlgebraSheaf X r ⊗ H) (fun i => incl i.down)
    have hcFree : IsColimit ((MonoidalCategory.tensorRight H).mapCocone
        (SheafOfModules.freeCofan (R := R) I)) :=
      isColimitOfPreserves (MonoidalCategory.tensorRight H)
        (SheafOfModules.isColimitFreeCofan (R := R) I)
    have hcTens : IsColimit cTens := by
      let mkFreeCocone : Cofan (fun _ : I => H) →
          Cocone (Discrete.functor (fun _ : I => SheafOfModules.unit R) ⋙
            MonoidalCategory.tensorRight H) :=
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
        change (Limits.Sigma.ι (fun _ : I => SheafOfModules.unit R) i ▷ H) ≫ _ =
            (λ_ H).hom ≫ s.inj i at hfac
        rw [hfac, Iso.inv_hom_id_assoc]
      · refine hcFree.hom_ext fun ⟨i⟩ => ?_
        have hfac := hcFree.fac (mkFreeCocone s) ⟨i⟩
        change _ ≫ hcFree.desc (mkFreeCocone s) = (λ_ H).hom ≫ s.inj i at hfac
        rw [hfac]
        have hi := hm i
        change ((λ_ H).inv ≫ (groupAlgebraCoordIncl X r i.down ▷ H)) ≫ m = s.inj i at hi
        rw [groupAlgebraCoordIncl_def, Category.assoc] at hi
        change (Limits.Sigma.ι (fun _ : I => SheafOfModules.unit R) i ▷ H) ≫ m =
            (λ_ H).hom ≫ s.inj i
        rw [← hi, Iso.hom_inv_id_assoc]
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
      · change ((asIso (adjSh.counit.app H)).inv ≫ sh.map (Limits.Sigma.ι (fun _ : I => H') i)) ≫ _ =
            s.inj i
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
        change ((asIso (adjSh.counit.app H)).inv ≫ sh.map (Limits.Sigma.ι (fun _ : I => H') i)) ≫ m =
            s.inj i at hi
        rw [Category.assoc] at hi
        change sh.map (Limits.Sigma.ι (fun _ : I => H') i) ≫ m = adjSh.counit.app H ≫ s.inj i
        rw [← hi]
        exact ((asIso (adjSh.counit.app H)).hom_inv_id_assoc _).symm
    let Ψ : Q ≅ groupAlgebraSheaf X r ⊗ H := IsColimit.coconePointUniqueUpToIso hcSh hcTens
    have hΨ_inj : ∀ i : I, jSh i ≫ Ψ.hom = incl i.down := fun i =>
      IsColimit.comp_coconePointUniqueUpToIso_hom hcSh hcTens ⟨i⟩
    let y : Q.val.presheaf.obj (op U) := Ψ.inv.val.app (op U) x
    have : Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P₀.presheaf) :=
      inferInstance
    let S : Sieve U := Presheaf.imageSieve (CategoryTheory.toSheafify J P₀.presheaf) y
    have hS : S ∈ J U :=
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
    have heDS_of : ∀ (i : I) (w : H'.presheaf.obj (op W)),
        eDS.hom (DirectSum.of (fun _ : I => (H'.presheaf.obj (op W) : Type (u + 1))) i w) =
          ((Limits.Sigma.ι (fun _ : I => H') i).app (op W)) w := fun i w => by
      have hcomp :
          (Stacks.AddCommGrpCat.directSumCofan.{u + 1, u + 1}
            (fun _ : I => H'.presheaf.obj (op W))).ι.app ⟨i⟩ ≫ eDS.hom =
            (evalW.mapCocone cP₀).ι.app ⟨i⟩ :=
        IsColimit.comp_coconePointUniqueUpToIso_hom
          (Stacks.AddCommGrpCat.directSumCofanIsColimit.{u + 1, u + 1}
            (fun _ : I => H'.presheaf.obj (op W)))
          hcEval ⟨i⟩
      have hcompw := ConcreteCategory.congr_hom hcomp w
      rw [AddCommGrpCat.comp_apply] at hcompw
      have h1 : (Stacks.AddCommGrpCat.directSumCofan.{u + 1, u + 1}
            (fun _ : I => H'.presheaf.obj (op W))).ι.app ⟨i⟩ w =
          DirectSum.of (fun _ : I => (H'.presheaf.obj (op W) : Type (u + 1))) i w := by
        refine DFinsupp.ext fun j => ?_
        unfold Stacks.AddCommGrpCat.directSumCofan
        dsimp only [Cofan.mk_ι_app, AddCommGrpCat.ofHom_apply]
        by_cases hj : i = j
        · subst hj; simp [DirectSum.of_eq_same]
        · simp [DirectSum.of_eq_of_ne, Ne.symm hj]
      rw [h1] at hcompw
      exact hcompw
    let d : ⨁ _ : I, (H'.presheaf.obj (op W) : Type (u + 1)) := eDS.inv z
    have hz_sum : z = ∑ i ∈ d.support,
        ((Limits.Sigma.ι (fun _ : I => H') i).app (op W)) (d i) := by
      have hd : d = ∑ i ∈ d.support,
          DirectSum.of (fun _ : I => (H'.presheaf.obj (op W) : Type (u + 1))) i (d i) :=
        (DFinsupp.sum_single (f := d)).symm
      calc
        z = eDS.hom d := (ConcreteCategory.congr_hom eDS.inv_hom_id z).symm
        _ = eDS.hom (∑ i ∈ d.support,
              DirectSum.of (fun _ : I => (H'.presheaf.obj (op W) : Type (u + 1))) i (d i)) :=
            congrArg eDS.hom hd
        _ = ∑ i ∈ d.support, eDS.hom
              (DirectSum.of (fun _ : I => (H'.presheaf.obj (op W) : Type (u + 1))) i (d i)) :=
            map_sum eDS.hom.hom _ _
        _ = ∑ i ∈ d.support, ((Limits.Sigma.ι (fun _ : I => H') i).app (op W)) (d i) :=
            Finset.sum_congr rfl fun i _ => heDS_of i (d i)
    have htoSh_inj : ∀ (i : I) (w : H.val.obj (op W)),
        (CategoryTheory.toSheafify J P₀.presheaf).app (op W)
          (((Limits.Sigma.ι (fun _ : I => H') i).app (op W)) w) =
          ((jSh i).val.app (op W)) w := by
      intro i w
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
                    (PresheafOfModules.restrictScalars (𝟙 R.obj)).map
                      (asIso (adjSh.counit.app H)).inv.val) := by
                  erw [h2, Category.comp_id]
          _ = (adjSh.unit.app H' ≫
                  (PresheafOfModules.restrictScalars (𝟙 R.obj)).map (adjSh.counit.app H).val) ≫
                  (PresheafOfModules.restrictScalars (𝟙 R.obj)).map
                    (asIso (adjSh.counit.app H)).inv.val := by
                  rw [Category.assoc]
          _ = (PresheafOfModules.restrictScalars (𝟙 R.obj)).map
                (asIso (adjSh.counit.app H)).inv.val := by
                  erw [h1, Category.id_comp]
      have hcomp : Limits.Sigma.ι (fun _ : I => H') i ≫ adjSh.unit.app P₀ =
          (PresheafOfModules.restrictScalars (𝟙 R.obj)).map (jSh i).val := by
        erw [hunit, hinv]
        erw [← CategoryTheory.Functor.map_comp]
        rfl
      have hpres := congrArg (fun m => ((PresheafOfModules.toPresheaf R.obj).map m).app (op W) w) hcomp
      rw [Functor.map_comp, PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app] at hpres
      exact hpres
    refine ⟨d.support.image ULift.down, fun χ => d ⟨χ⟩, ?_⟩
    have hfx : (groupAlgebraSheaf X r ⊗ H).val.map f.op x =
        Ψ.hom.val.app (op W) (Q.val.map f.op y) := by
      have h1 : (groupAlgebraSheaf X r ⊗ H).val.map f.op x =
          (groupAlgebraSheaf X r ⊗ H).val.map f.op
            (Ψ.hom.val.app (op U) (Ψ.inv.val.app (op U) x)) := by
        have hhi := congrArg (fun m => (m.val.app (op U)) x) Ψ.inv_hom_id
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
  -- Step 3: Compare `x` and `v.sum ...` on the covering sieve `S` by sheaf separation.
  obtain ⟨S, hS, hSsum⟩ := hLocalSum
  let K : DifferentialStackModules X := groupAlgebraSheaf X r ⊗ H
  have hK_sheaf : Presieve.IsSheaf J (K.val.presheaf ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget J K.val.presheaf (forget AddCommGrpCat)).mp K.isSheaf)
  apply (hK_sheaf.isSeparated _ hS).ext
  intro W f hf
  obtain ⟨F, h, hxW⟩ := hSsum W f hf
  -- Compute `(H.val.map f.op) (v (Multiplicative.ofAdd ψ))` on `W`.
  have hcoeff : ∀ ψ : Λ₀,
      (H.val.map f.op) (v (Multiplicative.ofAdd ψ)) = if ψ ∈ F then h ψ else 0 := by
    intro ψ
    rw [hv ψ]
    have hnat : (H.val.map f.op) (((proj ψ).val.app (op U)) x) =
        ((proj ψ).val.app (op W)) (K.val.map f.op x) :=
      ConcreteCategory.congr_hom ((proj ψ).val.naturality f.op).symm x
    rw [hnat, hxW, map_sum ((proj ψ).val.app (op W)).hom]
    have hterm : ∀ χ : Λ₀,
        ((proj ψ).val.app (op W)) (((incl χ).val.app (op W)) (h χ)) =
          if χ = ψ then h χ else 0 := by
      intro χ
      by_cases hEq : χ = ψ
      · subst hEq
        have hcomp := congrArg (fun m => (m.val.app (op W)) (h χ)) (hInclProj χ χ)
        simpa only [↓reduceIte, SheafOfModules.comp_val, PresheafOfModules.comp_app,
          ModuleCat.comp_apply, SheafOfModules.id_val, PresheafOfModules.id_app,
          ModuleCat.id_apply] using hcomp
      · have hcomp := congrArg (fun m => (m.val.app (op W)) (h χ)) (hInclProj χ ψ)
        simp only [hEq, ↓reduceIte, SheafOfModules.comp_val, PresheafOfModules.comp_app,
          ModuleCat.comp_apply] at hcomp ⊢
        exact hcomp
    simp_rw [hterm]
    simp
  -- Restrict `v.sum ...` along `f : W ⟶ U`.
  have hyW : K.val.map f.op
      (v.sum (fun k w => ((incl (Multiplicative.toAdd k)).val.app (op U)) w)) =
      ∑ χ ∈ v.support.image Multiplicative.toAdd,
        ((incl χ).val.app (op W)) ((H.val.map f.op) (v (Multiplicative.ofAdd χ))) := by
    rw [Finsupp.sum, map_sum (K.val.map f.op).hom]
    rw [Finset.sum_image (fun a _ b _ hab => Multiplicative.toAdd.injective hab)]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (ConcreteCategory.congr_hom
      ((incl (Multiplicative.toAdd k)).val.naturality f.op) (v k)).symm
  change K.val.map f.op x = K.val.map f.op
    (v.sum (fun k w => ((incl (Multiplicative.toAdd k)).val.app (op U)) w))
  rw [hxW, hyW]
  let G : Finset Λ₀ := F ∪ v.support.image Multiplicative.toAdd
  have hLHS : ∑ χ ∈ F, ((incl χ).val.app (op W)) (h χ) =
      ∑ χ ∈ G, ((incl χ).val.app (op W)) ((H.val.map f.op) (v (Multiplicative.ofAdd χ))) := by
    rw [← Finset.sum_subset Finset.subset_union_left]
    · refine Finset.sum_congr rfl fun χ hχ => ?_
      simp only [hcoeff χ, hχ, ↓reduceIte]
    · intro χ _ hχ
      simp only [hcoeff χ, hχ, ↓reduceIte, map_zero]
  have hRHS : ∑ χ ∈ v.support.image Multiplicative.toAdd,
        ((incl χ).val.app (op W)) ((H.val.map f.op) (v (Multiplicative.ofAdd χ))) =
      ∑ χ ∈ G, ((incl χ).val.app (op W)) ((H.val.map f.op) (v (Multiplicative.ofAdd χ))) := by
    refine Finset.sum_subset Finset.subset_union_right fun χ _ hχ => ?_
    have hv0 : v (Multiplicative.ofAdd χ) = 0 := by
      by_contra hne
      have hmem : Multiplicative.ofAdd χ ∈ v.support := Finsupp.mem_support_iff.mpr hne
      exact hχ (Finset.mem_image.mpr ⟨Multiplicative.ofAdd χ, hmem, rfl⟩)
    rw [hv0, map_zero, map_zero]
  exact hLHS.trans hRHS.symm

end HodgeAtoms
