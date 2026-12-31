module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda
import TauCeti.Algebra.Category.ModuleCat.Presheaf.FreeYoneda
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.Data.Int.Interval
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.Homology.Monoidal.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Underived projection formula for cochain complexes along a morphism of ring sheaves on one
site: `Q ⊗ U A ≅ U (F Q ⊗ A)`, with `F` extension and `U` restriction of scalars. This is the
underived instance, distinct from the derived projection formula in Stacks Project, Cohomology
on Sites, 21.50 (tag 0943), whose Lemma 21.50.1 (tag 0944) assumes the second argument is
perfect. Here only the underived `tensorObj` is used. -/
@[blueprint "pushforward_id_tensor_projection"]
theorem pushforwardId_tensor_projection
    (R' S : Sheaf K CommRingCat.{w})
    (α : ringCatSheaf R' ⟶ ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf S))
    [(SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint]
    [(SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).PreservesZeroMorphisms]
    [(SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).PreservesZeroMorphisms]
    (Q : CochainComplex (SheafOfModules.{w} (ringCatSheaf R')) ℤ)
    (A : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ) :
    Nonempty (HomologicalComplex.tensorObj Q
        (((SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj A) ≅
      ((SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        (HomologicalComplex.tensorObj
          (((SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Q) A)) := by
  classical
  -- Module level (steps 1-6 of `CategoryTheory.Sheaf.scalarExtension_preserves_flat`, redone for
  -- a general coefficient morphism `φ` into the identity pushforward): restriction of scalars `U`
  -- preserves small colimits, and the projection morphism `N ⊗ U M ⟶ U (F N ⊗ M)` (unit of
  -- `F ⊣ U` tensored with `U M`, then the lax monoidal structure of `U`) is an isomorphism.
  have key : ∀ {A B : Sheaf K CommRingCat.{w}}
      (φ : ringCatSheaf A ⟶ ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf B))
      [(SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) φ).IsRightAdjoint],
      PreservesColimitsOfSize.{w, w} (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) φ) ∧
      ∀ (N' : SheafOfModules.{w} (ringCatSheaf A)) (M : SheafOfModules.{w} (ringCatSheaf B)),
        IsIso (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app N' ▷
            (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) φ).obj M) ≫
          Functor.LaxMonoidal.μ (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) φ)
            ((SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) φ).obj N') M) := by
    intro A B φ _
    let L : SheafOfModules.{w} (ringCatSheaf A) ⥤ SheafOfModules.{w} (ringCatSheaf B) :=
      SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K) φ
    let R : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf A) :=
      SheafOfModules.pushforward φ
    let adj : L ⊣ R := SheafOfModules.pullbackPushforwardAdjunction φ
    -- Step 1: On underlying sheaves of abelian groups, `R` is the identity (up to isomorphism).
    have hR_toSheaf : R ⋙ SheafOfModules.toSheaf (ringCatSheaf A) ≅
        SheafOfModules.toSheaf (ringCatSheaf B) :=
      NatIso.ofComponents
        (fun M =>
          { hom := ⟨{ app := fun _ => 𝟙 _, naturality := fun _ _ _ => by simp; rfl }⟩
            inv := ⟨{ app := fun _ => 𝟙 _, naturality := fun _ _ _ => by simp; rfl }⟩
            hom_inv_id := by ext; rfl
            inv_hom_id := by ext; rfl })
        (fun _ => by ext; rfl)
    -- Step 2: `R` reflects isomorphisms, hence reflects finite limits (being a right adjoint).
    have hR_reflIso : R.ReflectsIsomorphisms := ⟨fun f _ => by
      have : IsIso ((R ⋙ SheafOfModules.toSheaf (ringCatSheaf A)).map f) :=
        Functor.map_isIso (SheafOfModules.toSheaf (ringCatSheaf A)) (R.map f)
      have : IsIso ((SheafOfModules.toSheaf (ringCatSheaf B)).map f) :=
        (NatIso.isIso_map_iff hR_toSheaf f).mp this
      exact isIso_of_reflects_iso f (SheafOfModules.toSheaf (ringCatSheaf B))⟩
    have hR_reflLim : ReflectsFiniteLimits R := by
      refine ⟨fun J _ _ => ⟨fun {F} => ⟨fun {c} hc => ?_⟩⟩⟩
      have hl := limit.isLimit F
      have hRl : IsLimit (R.mapCone (limit.cone F)) := isLimitOfPreserves R hl
      have hIso : IsIso (R.map (hl.lift c)) := by
        have heq : R.map (hl.lift c) = (hRl.conePointUniqueUpToIso hc).inv :=
          hRl.hom_ext fun j => by
            dsimp
            rw [← R.map_comp, show hl.lift c ≫ limit.π F j = c.π.app j from hl.fac c j]
            exact (IsLimit.conePointUniqueUpToIso_inv_comp hRl hc j).symm
        rw [heq]
        infer_instance
      have : IsIso (hl.lift c) := isIso_of_reflects_iso (hl.lift c) R
      exact ⟨IsLimit.ofIsoLimit hl (Cone.ext (asIso (hl.lift c)).symm fun j => by
        dsimp
        rw [IsIso.eq_inv_comp]
        exact hl.fac c j)⟩
    -- Step 3: `R` preserves all small colimits.
    have hToSheaf_presColim : ∀ (S : Sheaf K RingCat.{w}),
        PreservesColimitsOfSize.{w, w} (SheafOfModules.toSheaf.{w} S) := by
      intro S
      refine ⟨fun {J} _ => ⟨fun {F} => ?_⟩⟩
      let e : F ≅ (F ⋙ SheafOfModules.forget S) ⋙ PresheafOfModules.sheafification (𝟙 S.obj) :=
        Functor.isoWhiskerLeft F
          (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).counit).symm
      have hcomp : PreservesColimit (F ⋙ SheafOfModules.forget S)
          (PresheafOfModules.sheafification.{w} (𝟙 S.obj) ⋙ SheafOfModules.toSheaf.{w} S) :=
        preservesColimit_of_natIso _ (PresheafOfModules.sheafificationCompToSheaf.{w} (𝟙 S.obj)).symm
      have hsh : PreservesColimit ((F ⋙ SheafOfModules.forget S) ⋙
          PresheafOfModules.sheafification.{w} (𝟙 S.obj)) (SheafOfModules.toSheaf.{w} S) := by
        refine preservesColimit_of_preserves_colimit_cocone
          (isColimitOfPreserves (PresheafOfModules.sheafification.{w} (𝟙 S.obj))
            (colimit.isColimit (F ⋙ SheafOfModules.forget S))) ?_
        exact isColimitOfPreserves
          (PresheafOfModules.sheafification.{w} (𝟙 S.obj) ⋙ SheafOfModules.toSheaf.{w} S)
          (colimit.isColimit (F ⋙ SheafOfModules.forget S))
      exact preservesColimit_of_iso_diagram (SheafOfModules.toSheaf.{w} S) e.symm
    have hToSheafA_pres : PreservesColimitsOfSize.{w, w} (SheafOfModules.toSheaf.{w} (ringCatSheaf A)) :=
      hToSheaf_presColim (ringCatSheaf A)
    have hToSheafB_pres : PreservesColimitsOfSize.{w, w} (SheafOfModules.toSheaf.{w} (ringCatSheaf B)) :=
      hToSheaf_presColim (ringCatSheaf B)
    have hToSheafA_reflColim :
        ReflectsColimitsOfSize.{w, w} (SheafOfModules.toSheaf.{w} (ringCatSheaf A)) := by
      refine ⟨fun {J} _ => ⟨fun {F} => ⟨fun {c} hc => ?_⟩⟩⟩
      have hl := colimit.isColimit F
      have hTl : IsColimit ((SheafOfModules.toSheaf.{w} (ringCatSheaf A)).mapCocone
          (colimit.cocone F)) := isColimitOfPreserves _ hl
      have hIso : IsIso ((SheafOfModules.toSheaf.{w} (ringCatSheaf A)).map (hl.desc c)) := by
        have heq : (SheafOfModules.toSheaf.{w} (ringCatSheaf A)).map (hl.desc c) =
            (hTl.coconePointUniqueUpToIso hc).hom :=
          hTl.hom_ext fun j => by
            dsimp
            rw [← Functor.map_comp, show colimit.ι F j ≫ hl.desc c = c.ι.app j from hl.fac c j]
            exact (IsColimit.comp_coconePointUniqueUpToIso_hom hTl hc j).symm
        rw [heq]
        infer_instance
      have : IsIso (hl.desc c) :=
        isIso_of_reflects_iso (hl.desc c) (SheafOfModules.toSheaf.{w} (ringCatSheaf A))
      exact ⟨IsColimit.ofIsoColimit hl (Cocone.ext (asIso (hl.desc c)) fun j => by
        dsimp
        exact hl.fac c j)⟩
    have hR_presColim : PreservesColimitsOfSize.{w, w} R := by
      refine ⟨fun {J} _ => ⟨fun {G} => ?_⟩⟩
      have : PreservesColimit G (R ⋙ SheafOfModules.toSheaf.{w} (ringCatSheaf A)) :=
        preservesColimit_of_natIso G hR_toSheaf.symm
      exact preservesColimit_of_reflects_of_preserves R (SheafOfModules.toSheaf.{w} (ringCatSheaf A))
    -- Step 4: The canonical projection morphism `N' ⊗ R M ⟶ R (L N' ⊗ M)`.
    let proj : ∀ (N' : SheafOfModules.{w} (ringCatSheaf A))
        (M : SheafOfModules.{w} (ringCatSheaf B)),
        N' ⊗ R.obj M ⟶ R.obj (L.obj N' ⊗ M) :=
      fun N' M => (adj.unit.app N' ▷ R.obj M) ≫ Functor.LaxMonoidal.μ R (L.obj N') M
    -- Step 5: `proj` is an isomorphism on free Yoneda generators `freeYonedaFunctor A U`.
    have hproj_free : ∀ (U : D) (M : SheafOfModules.{w} (ringCatSheaf B)),
        IsIso (proj ((SheafOfModules.freeYonedaFunctor (ringCatSheaf A)).obj U) M) := by
      intro U M
      rw [SheafOfModules.freeYonedaFunctor_obj]
      let FA : PresheafOfModules.{w} (ringCatSheaf A).obj :=
        (PresheafOfModules.free (ringCatSheaf A).obj).obj (yoneda.obj U)
      let FB : PresheafOfModules.{w} (ringCatSheaf B).obj :=
        (PresheafOfModules.free (ringCatSheaf B).obj).obj (yoneda.obj U)
      let SA := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf A).obj)
      let SB := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf B).obj)
      let adjA := TauCeti.SheafOfModules.sheafificationForgetAdjunction A
      let adjB := TauCeti.SheafOfModules.sheafificationForgetAdjunction B
      let NA : SheafOfModules.{w} (ringCatSheaf A) := SA.obj FA
      let NB : SheafOfModules.{w} (ringCatSheaf B) := SB.obj FB
      let Pφ := TauCeti.SheafOfModules.presheafPushforward φ
      let eqA : ∀ (X : SheafOfModules.{w} (ringCatSheaf A)),
          (NA ⟶ X) ≃ X.val.obj (Opposite.op U) :=
        fun X => (adjA.homEquiv FA X).trans PresheafOfModules.freeYonedaEquiv
      let eqB : ∀ (Y : SheafOfModules.{w} (ringCatSheaf B)),
          (NB ⟶ Y) ≃ Y.val.obj (Opposite.op U) :=
        fun Y => (adjB.homEquiv FB Y).trans PresheafOfModules.freeYonedaEquiv
      have heqA_comp : ∀ {X₁ X₂ : SheafOfModules.{w} (ringCatSheaf A)}
          (m : NA ⟶ X₁) (f : X₁ ⟶ X₂),
          eqA X₂ (m ≫ f) = f.val.app (Opposite.op U) (eqA X₁ m) := fun m f => by
        dsimp [eqA]
        exact congrArg PresheafOfModules.freeYonedaEquiv (adjA.homEquiv_naturality_right m f)
      have heqB_comp : ∀ {Y₁ Y₂ : SheafOfModules.{w} (ringCatSheaf B)}
          (m : NB ⟶ Y₁) (f : Y₁ ⟶ Y₂),
          eqB Y₂ (m ≫ f) = f.val.app (Opposite.op U) (eqB Y₁ m) := fun m f => by
        dsimp [eqB]
        exact congrArg PresheafOfModules.freeYonedaEquiv (adjB.homEquiv_naturality_right m f)
      -- 5a: Identify `L (SA.obj FA) ≅ SB.obj FB`.
      let genB : (R.obj NB).val.obj (Opposite.op U) := eqB NB (𝟙 NB)
      let uAB : NA ⟶ R.obj NB := (eqA (R.obj NB)).symm genB
      let eL_hom : L.obj NA ⟶ NB := (adj.homEquiv NA NB).symm uAB
      let genL : (L.obj NA).val.obj (Opposite.op U) := eqA (R.obj (L.obj NA)) (adj.unit.app NA)
      let eL_inv : NB ⟶ L.obj NA := (eqB (L.obj NA)).symm genL
      have huAB_eq : adj.unit.app NA ≫ R.map eL_hom = uAB :=
        (adj.homEquiv_unit NA NB eL_hom).symm.trans ((adj.homEquiv NA NB).apply_symm_apply uAB)
      have heL_inv_hom : eL_inv ≫ eL_hom = 𝟙 NB := by
        apply (eqB NB).injective
        rw [heqB_comp, Equiv.apply_symm_apply]
        change (R.map eL_hom).val.app (Opposite.op U) (eqA (R.obj (L.obj NA)) (adj.unit.app NA)) =
          genB
        rw [← heqA_comp, huAB_eq, Equiv.apply_symm_apply]
      have heL_hom_inv : eL_hom ≫ eL_inv = 𝟙 (L.obj NA) := by
        apply (adj.homEquiv NA (L.obj NA)).injective
        apply (eqA (R.obj (L.obj NA))).injective
        rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, heqA_comp, Equiv.apply_symm_apply]
        change eL_inv.val.app (Opposite.op U) (eqB NB (𝟙 NB)) =
          eqA (R.obj (L.obj NA)) (adj.homEquiv NA (L.obj NA) (𝟙 (L.obj NA)))
        rw [← heqB_comp, Category.id_comp, Equiv.apply_symm_apply,
          adj.homEquiv_unit, R.map_id]
        exact congrArg (eqA (R.obj (L.obj NA))) (Category.comp_id (adj.unit.app NA)).symm
      let eL : L.obj NA ≅ NB := ⟨eL_hom, eL_inv, heL_hom_inv, heL_inv_hom⟩
      -- 5b: Reduce to `IsIso ((uAB ▷ R.obj M) ≫ μ R NB M)`.
      have hred : proj NA M ≫ R.map (eL.hom ▷ M) =
          (uAB ▷ R.obj M) ≫ Functor.LaxMonoidal.μ R NB M := by
        dsimp [proj, eL]
        rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural_left, ← comp_whiskerRight_assoc, huAB_eq]
      suffices htarget : IsIso ((uAB ▷ R.obj M) ≫ Functor.LaxMonoidal.μ R NB M) by
        have : IsIso (R.map (eL.hom ▷ M)) := (R.mapIso ((tensorRight M).mapIso eL)).isIso_hom
        have : IsIso (proj NA M ≫ R.map (eL.hom ▷ M)) := by rwa [hred]
        exact IsIso.of_isIso_comp_right (proj NA M) (R.map (eL.hom ▷ M))
      -- 5c: Presheaf map `g : FA ⟶ Pφ.obj FB` representing `uAB`.
      let g : FA ⟶ Pφ.obj FB :=
        PresheafOfModules.freeYonedaEquiv.symm
          (ModuleCat.freeMk (R := (ringCatSheaf B).obj.obj (Opposite.op U)) (𝟙 U) :
            (Pφ.obj FB).obj (Opposite.op U))
      have hg_unit : adjA.unit.app FA ≫ uAB.val = g ≫ Pφ.map (adjB.unit.app FB) := by
        apply PresheafOfModules.freeYonedaEquiv.injective
        have hL : PresheafOfModules.freeYonedaEquiv (adjA.unit.app FA ≫ uAB.val) = genB := by
          have h1 : adjA.unit.app FA ≫ uAB.val = adjA.homEquiv FA (R.obj NB) uAB :=
            (adjA.homEquiv_unit FA (R.obj NB) uAB).symm
          rw [h1]
          exact (eqA (R.obj NB)).apply_symm_apply genB
        have hR : PresheafOfModules.freeYonedaEquiv (g ≫ Pφ.map (adjB.unit.app FB)) = genB := by
          have hg0 : PresheafOfModules.freeYonedaEquiv g =
              (ModuleCat.freeMk (R := (ringCatSheaf B).obj.obj (Opposite.op U)) (𝟙 U) :
                (Pφ.obj FB).obj (Opposite.op U)) :=
            PresheafOfModules.freeYonedaEquiv.apply_symm_apply _
          have h1 : PresheafOfModules.freeYonedaEquiv (g ≫ Pφ.map (adjB.unit.app FB)) =
              ((Pφ.map (adjB.unit.app FB)).app (Opposite.op U))
                (PresheafOfModules.freeYonedaEquiv g) := rfl
          have h2 : genB = ((adjB.unit.app FB).app (Opposite.op U))
              (ModuleCat.freeMk (R := (ringCatSheaf B).obj.obj (Opposite.op U)) (𝟙 U)) := by
            change PresheafOfModules.freeYonedaEquiv (adjB.homEquiv FB NB (𝟙 NB)) = _
            rw [adjB.homEquiv_unit, Functor.map_id]
            exact congrArg PresheafOfModules.freeYonedaEquiv (Category.comp_id (adjB.unit.app FB))
          exact h1.trans ((congrArg ((Pφ.map (adjB.unit.app FB)).app (Opposite.op U)) hg0).trans
            h2.symm)
        exact hL.trans hR.symm
      -- 5d: Presheaf tensor comparison `c : FA ⊗ Pφ.obj M.val ⟶ Pφ.obj (FB ⊗ M.val)` is an iso.
      let c : FA ⊗ Pφ.obj M.val ⟶ Pφ.obj (FB ⊗ M.val) :=
        (g ▷ Pφ.obj M.val) ≫ Functor.LaxMonoidal.μ Pφ FB M.val
      have hc_iso : IsIso c := by
        have happ : ∀ V : Dᵒᵖ, IsIso (c.app V) := by
          intro V
          classical
          let rA := A.obj.obj V
          let rB := B.obj.obj V
          let ι := V.unop ⟶ U
          let mV := M.val.obj V
          let e₁ : (ι →₀ rA) ⊗[rA] (Pφ.obj M.val).obj V ≃ₗ[rA] (ι →₀ (Pφ.obj M.val).obj V) :=
            (TensorProduct.finsuppLeft rA rA rA ((Pφ.obj M.val).obj V) ι).trans
              (Finsupp.mapRange.linearEquiv (TensorProduct.lid rA ((Pφ.obj M.val).obj V)))
          let e₂ : (ι →₀ rB) ⊗[rB] mV ≃ₗ[rB] (ι →₀ mV) :=
            (TensorProduct.finsuppLeft rB rB rB mV ι).trans
              (Finsupp.mapRange.linearEquiv (TensorProduct.lid rB mV))
          have hcomp : ∀ (x : (ι →₀ rA) ⊗[rA] (Pφ.obj M.val).obj V),
              e₂ ((c.app V).hom x) = e₁ x := by
            intro x
            refine TensorProduct.inductionOn x ?_ ?_
            · intro p m
              refine Finsupp.induction_linear p ?_ ?_ ?_
              · rw [TensorProduct.zero_tmul]
                exact (congrArg e₂ (map_zero (c.app V).hom)).trans
                  ((map_zero e₂).trans (map_zero e₁).symm)
              · intro p₁ p₂ hp₁ hp₂
                rw [TensorProduct.add_tmul]
                exact (congrArg e₂ (map_add (c.app V).hom _ _)).trans
                  ((map_add e₂ _ _).trans ((congrArg₂ (· + ·) hp₁ hp₂).trans (map_add e₁ _ _).symm))
              · intro f a
                let b : rB := (φ.hom.app V).hom a
                have hgf : (g.app V).hom (Finsupp.single f a) = Finsupp.single f b := by
                  have h1 : (g.app V).hom (ModuleCat.freeMk f) = ModuleCat.freeMk f := by
                    let m₀ : (Pφ.obj FB).obj (Opposite.op U) :=
                      ModuleCat.freeMk (R := (ringCatSheaf B).obj.obj (Opposite.op U)) (𝟙 U)
                    have hn := TauCeti.PresheafOfModules.freeYonedaEquiv_symm_app_freeMk
                      (P := Pφ.obj FB) m₀ f
                    have hm : (Pφ.obj FB).map f.op m₀ = ModuleCat.freeMk f := by
                      change (FB.map f.op) (ModuleCat.freeMk (𝟙 U)) = ModuleCat.freeMk f
                      have := TauCeti.PresheafOfModules.freeObj_yoneda_map_freeMk
                        (R := (ringCatSheaf B).obj) f.op (𝟙 U)
                      rw [Category.comp_id] at this
                      exact this
                    exact hn.trans hm
                  have h2 : Finsupp.single f a = a • ModuleCat.freeMk f := by
                    change Finsupp.single f a = a • Finsupp.single f (1 : rA)
                    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
                  have h3 : (g.app V).hom (a • ModuleCat.freeMk f) =
                      a • (g.app V).hom (ModuleCat.freeMk f) :=
                    map_smul (g.app V).hom a (ModuleCat.freeMk f)
                  have h4 : b • Finsupp.single f (1 : rB) = Finsupp.single f b := by
                    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
                  exact (congrArg (g.app V).hom h2).trans (h3.trans ((congrArg (a • ·) h1).trans h4))
                let m' : mV := m
                have hcv : (c.app V).hom (Finsupp.single f a ⊗ₜ[rA] m) =
                    Finsupp.single f b ⊗ₜ[rB] m' := by
                  have hstep1 : (c.app V).hom (Finsupp.single f a ⊗ₜ[rA] m) =
                      ((Functor.LaxMonoidal.μ Pφ FB M.val).app V).hom
                        ((g.app V).hom (Finsupp.single f a) ⊗ₜ[rA] m) := rfl
                  exact hstep1.trans ((congrArg (fun z =>
                    ((Functor.LaxMonoidal.μ Pφ FB M.val).app V).hom (z ⊗ₜ[rA] m)) hgf).trans
                      (SheafOfModules.presheafPushforward_μ_app_tmul φ FB M.val V
                        (Finsupp.single f b) m'))
                refine (congrArg e₂ hcv).trans ?_
                simp only [e₁, e₂, LinearEquiv.trans_apply, TensorProduct.finsuppLeft_apply_tmul,
                  Finsupp.sum_single_index, TensorProduct.zero_tmul, Finsupp.single_zero,
                  Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single,
                  TensorProduct.lid_tmul]
                rfl
            · intro x y hx hy
              exact (congrArg e₂ (map_add (c.app V).hom x y)).trans
                ((map_add e₂ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add e₁ x y).symm))
          have heq : (e₂ : _ → _) ∘ (c.app V) = e₁ := funext hcomp
          have hbij : Function.Bijective (c.app V).hom :=
            (Function.Bijective.of_comp_iff' e₂.bijective (c.app V)).mp (by rw [heq]; exact e₁.bijective)
          exact (LinearEquiv.ofBijective (c.app V).hom hbij).toModuleIso.isIso_hom
        let invHom : Pφ.obj (FB ⊗ M.val) ⟶ FA ⊗ Pφ.obj M.val :=
          { app := fun V => inv (c.app V)
            naturality := fun {V W} f => by
              have hnat := c.naturality f
              have hinvW : (ModuleCat.restrictScalars
                  (RingCat.Hom.hom ((ringCatSheaf A).obj.map f))).map (inv (c.app W)) =
                  inv ((ModuleCat.restrictScalars
                    (RingCat.Hom.hom ((ringCatSheaf A).obj.map f))).map (c.app W)) :=
                Functor.map_inv _ (c.app W)
              rw [hinvW, IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
              exact hnat.symm }
        exact ⟨invHom, by ext V : 1; exact IsIso.hom_inv_id (c.app V),
          by ext V : 1; exact IsIso.inv_hom_id (c.app V)⟩
      -- 5e: Auxiliary `K.W` facts for sheafification units and `θ`.
      have hW_unitA : ((K.W (A := AddCommGrpCat.{w})).inverseImage
          (PresheafOfModules.toPresheaf.{w} (ringCatSheaf A).obj)) (adjA.unit.app FA) := by
        rw [PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
          (𝟙 (ringCatSheaf A).obj)]
        have htri := adjA.left_triangle_components FA
        have : IsIso (SA.map (adjA.unit.app FA) ≫ adjA.counit.app (SA.obj FA)) := by
          rw [htri]
          infer_instance
        exact IsIso.of_isIso_comp_right (SA.map (adjA.unit.app FA)) (adjA.counit.app (SA.obj FA))
      have hW_unitB : ((K.W (A := AddCommGrpCat.{w})).inverseImage
          (PresheafOfModules.toPresheaf.{w} (ringCatSheaf B).obj)) (adjB.unit.app FB) := by
        rw [PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
          (𝟙 (ringCatSheaf B).obj)]
        have htri := adjB.left_triangle_components FB
        have : IsIso (SB.map (adjB.unit.app FB) ≫ adjB.counit.app (SB.obj FB)) := by
          rw [htri]
          infer_instance
        exact IsIso.of_isIso_comp_right (SB.map (adjB.unit.app FB)) (adjB.counit.app (SB.obj FB))
      have hW_unitBM : ((K.W (A := AddCommGrpCat.{w})).inverseImage
          (PresheafOfModules.toPresheaf.{w} (ringCatSheaf B).obj))
          (adjB.unit.app (NB.val ⊗ M.val)) := by
        rw [PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
          (𝟙 (ringCatSheaf B).obj)]
        have htri := adjB.left_triangle_components (NB.val ⊗ M.val)
        have : IsIso (SB.map (adjB.unit.app (NB.val ⊗ M.val)) ≫
            adjB.counit.app (SB.obj (NB.val ⊗ M.val))) := by
          rw [htri]
          infer_instance
        exact IsIso.of_isIso_comp_right _ (adjB.counit.app (SB.obj (NB.val ⊗ M.val)))
      have hSA_whiskerA : IsIso (SA.map (adjA.unit.app FA ▷ (R.obj M).val)) := by
        change ((MorphismProperty.isomorphisms _).inverseImage SA) (adjA.unit.app FA ▷ (R.obj M).val)
        rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
          (𝟙 (ringCatSheaf A).obj)]
        exact MorphismProperty.whiskerRight_mem _ _ hW_unitA _
      let eSrcHom : SA.obj (FA ⊗ (R.obj M).val) ⟶ NA ⊗ R.obj M :=
        SA.map (adjA.unit.app FA ▷ (R.obj M).val) ≫ (NA.tensorUnderlyingIso (R.obj M)).inv
      have heSrcHom_iso : IsIso eSrcHom :=
        IsIso.comp_isIso' hSA_whiskerA (NA.tensorUnderlyingIso (R.obj M)).isIso_inv
      let θB : FB ⊗ M.val ⟶ (NB ⊗ M).val :=
        (adjB.unit.app FB ▷ M.val) ≫ Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf B)) NB M
      have hW_θB : ((K.W (A := AddCommGrpCat.{w})).inverseImage
          (PresheafOfModules.toPresheaf.{w} (ringCatSheaf B).obj)) θB := by
        dsimp [θB]
        rw [TauCeti.SheafOfModules.forget_μ]
        refine MorphismProperty.comp_mem _ _ _ (MorphismProperty.whiskerRight_mem _ _ hW_unitB _) ?_
        refine MorphismProperty.comp_mem _ _ _ hW_unitBM ?_
        exact MorphismProperty.of_isIso _ _
      let θ : Pφ.obj (FB ⊗ M.val) ⟶ Pφ.obj (NB ⊗ M).val := Pφ.map θB
      have hSA_θ : IsIso (SA.map θ) := by
        change ((MorphismProperty.isomorphisms _).inverseImage SA) θ
        rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
          (𝟙 (ringCatSheaf A).obj)]
        exact hW_θB
      -- 5f: Compare `eSrcHom ≫ (uAB ▷ R.obj M) ≫ μ R NB M` with `SA.map (c ≫ θ) ≫ counit`.
      have hsq : eSrcHom ≫ (uAB ▷ R.obj M) ≫ Functor.LaxMonoidal.μ R NB M =
          SA.map (c ≫ θ) ≫ (TauCeti.SheafOfModules.sheafificationIso _ (R.obj (NB ⊗ M))).hom := by
        apply (adjA.homEquiv (FA ⊗ Pφ.obj M.val) (R.obj (NB ⊗ M))).injective
        have hRHS : adjA.homEquiv (FA ⊗ Pφ.obj M.val) (R.obj (NB ⊗ M))
            (SA.map (c ≫ θ) ≫ (TauCeti.SheafOfModules.sheafificationIso _ (R.obj (NB ⊗ M))).hom) =
            c ≫ θ := by
          have h3 : (TauCeti.SheafOfModules.sheafificationIso _ (R.obj (NB ⊗ M))).hom =
              adjA.counit.app (R.obj (NB ⊗ M)) :=
            (TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app A _).symm
          have h1 : adjA.homEquiv (FA ⊗ Pφ.obj M.val) (R.obj (NB ⊗ M))
              (SA.map (c ≫ θ) ≫ adjA.counit.app (R.obj (NB ⊗ M))) =
              (c ≫ θ) ≫ adjA.homEquiv _ (R.obj (NB ⊗ M)) (adjA.counit.app (R.obj (NB ⊗ M))) :=
            adjA.homEquiv_naturality_left (c ≫ θ) (adjA.counit.app (R.obj (NB ⊗ M)))
          have h2 : adjA.homEquiv _ (R.obj (NB ⊗ M)) (adjA.counit.app (R.obj (NB ⊗ M))) =
              𝟙 ((SheafOfModules.forget (ringCatSheaf A)).obj (R.obj (NB ⊗ M))) :=
            (adjA.homEquiv_unit _ _ _).trans (adjA.right_triangle_components (R.obj (NB ⊗ M)))
          exact (congrArg (adjA.homEquiv _ _ ∘ (SA.map (c ≫ θ) ≫ ·)) h3).trans
            (h1.trans ((congrArg ((c ≫ θ) ≫ ·) h2).trans (Category.comp_id _)))
        have hLHS : adjA.homEquiv (FA ⊗ Pφ.obj M.val) (R.obj (NB ⊗ M))
            (eSrcHom ≫ (uAB ▷ R.obj M) ≫ Functor.LaxMonoidal.μ R NB M) =
            (adjA.unit.app FA ▷ (R.obj M).val) ≫
              Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf A)) NA (R.obj M) ≫
              (SheafOfModules.forget (ringCatSheaf A)).map
                ((uAB ▷ R.obj M) ≫ Functor.LaxMonoidal.μ R NB M) := by
          have h1 : eSrcHom ≫ (uAB ▷ R.obj M) ≫ Functor.LaxMonoidal.μ R NB M =
              SA.map (adjA.unit.app FA ▷ (R.obj M).val) ≫
                ((NA.tensorUnderlyingIso (R.obj M)).inv ≫
                  (uAB ▷ R.obj M) ≫ Functor.LaxMonoidal.μ R NB M) := Category.assoc _ _ _
          have h2 : adjA.homEquiv (FA ⊗ (R.obj M).val) (R.obj (NB ⊗ M))
              (SA.map (adjA.unit.app FA ▷ (R.obj M).val) ≫
                ((NA.tensorUnderlyingIso (R.obj M)).inv ≫
                  (uAB ▷ R.obj M) ≫ Functor.LaxMonoidal.μ R NB M)) =
              (adjA.unit.app FA ▷ (R.obj M).val) ≫
                adjA.homEquiv (NA.val ⊗ (R.obj M).val) (R.obj (NB ⊗ M))
                  ((NA.tensorUnderlyingIso (R.obj M)).inv ≫
                    (uAB ▷ R.obj M) ≫ Functor.LaxMonoidal.μ R NB M) :=
            adjA.homEquiv_naturality_left _ _
          have h3 := (TauCeti.SheafOfModules.forget_μ_comp_map
            ((uAB ▷ R.obj M) ≫ Functor.LaxMonoidal.μ R NB M)).symm
          exact (congrArg _ h1).trans (h2.trans (congrArg _ h3))
        have hmid : (adjA.unit.app FA ▷ (R.obj M).val) ≫
              Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf A)) NA (R.obj M) ≫
              (SheafOfModules.forget (ringCatSheaf A)).map
                ((uAB ▷ R.obj M) ≫ Functor.LaxMonoidal.μ R NB M) = c ≫ θ := by
          have h1 : Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf A)) NA (R.obj M) ≫
              (SheafOfModules.forget (ringCatSheaf A)).map
                ((uAB ▷ R.obj M) ≫ Functor.LaxMonoidal.μ R NB M) =
              (uAB.val ▷ (R.obj M).val) ≫
                Functor.LaxMonoidal.μ Pφ NB.val M.val ≫
                Pφ.map (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf B)) NB M) := by
            rw [Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_left_assoc,
              SheafOfModules.forget_μ_comp_map_pushforward_μ]
            rfl
          have h2 : c ≫ θ =
              (g ≫ Pφ.map (adjB.unit.app FB)) ▷ Pφ.obj M.val ≫
                Functor.LaxMonoidal.μ Pφ NB.val M.val ≫
                Pφ.map (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf B)) NB M) := by
            dsimp [c, θ, θB]
            rw [Category.assoc]
            erw [Pφ.map_comp, ← Functor.LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc]
            rfl
          have h3 : (adjA.unit.app FA ▷ (R.obj M).val) ≫ (uAB.val ▷ (R.obj M).val) ≫
              Functor.LaxMonoidal.μ Pφ NB.val M.val ≫
              Pφ.map (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf B)) NB M) =
              (g ≫ Pφ.map (adjB.unit.app FB)) ▷ Pφ.obj M.val ≫
                Functor.LaxMonoidal.μ Pφ NB.val M.val ≫
                Pφ.map (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf B)) NB M) := by
            erw [← comp_whiskerRight_assoc, hg_unit]
            rfl
          exact (congrArg ((adjA.unit.app FA ▷ (R.obj M).val) ≫ ·) h1).trans (h3.trans h2.symm)
        exact hLHS.trans (hmid.trans hRHS.symm)
      have hcompIso : IsIso (eSrcHom ≫ (uAB ▷ R.obj M) ≫ Functor.LaxMonoidal.μ R NB M) := by
        rw [hsq, SA.map_comp]
        have : IsIso (SA.map c) := Functor.map_isIso SA c
        exact IsIso.comp_isIso' (IsIso.comp_isIso' this hSA_θ)
          (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf A) (R.obj (NB ⊗ M))).isIso_hom
      exact IsIso.of_isIso_comp_left eSrcHom _
    -- Step 6: Since both sides preserve small colimits in `N'` and `freeYonedaFunctor` generates
    -- `SheafOfModules (ringCatSheaf A)` under small coproducts and cokernels, `proj N' M` is
    -- an isomorphism for all `N'` and `M`.
    have hproj_iso : ∀ (N' : SheafOfModules.{w} (ringCatSheaf A))
        (M : SheafOfModules.{w} (ringCatSheaf B)), IsIso (proj N' M) := by
      intro N' M
      let F₁ : SheafOfModules.{w} (ringCatSheaf A) ⥤ SheafOfModules.{w} (ringCatSheaf A) :=
        tensorRight (R.obj M)
      let F₂ : SheafOfModules.{w} (ringCatSheaf A) ⥤ SheafOfModules.{w} (ringCatSheaf A) :=
        L ⋙ tensorRight M ⋙ R
      let α : F₁ ⟶ F₂ :=
        { app := fun X => proj X M
          naturality := fun X Y f => by
            dsimp [F₁, F₂, proj]
            rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural_left, ← comp_whiskerRight_assoc,
              ← comp_whiskerRight_assoc]
            exact congrArg (· ▷ R.obj M ≫ _) (adj.unit.naturality f) }
      have hF₁_pres : PreservesColimitsOfSize.{w, w} F₁ := inferInstance
      have hF₂_pres : PreservesColimitsOfSize.{w, w} F₂ :=
        ⟨fun {J} _ => ⟨fun {G} => comp_preservesColimit L (tensorRight M ⋙ R)⟩⟩
      have hisIso_colim : ∀ {J : Type w} [Category.{w} J] {G : J ⥤ SheafOfModules.{w} (ringCatSheaf A)}
          {c : Cocone G} (_ : IsColimit c), (∀ j, IsIso (α.app (G.obj j))) → IsIso (α.app c.pt) := by
        intro J _ G c hc hj
        have : IsIso (Functor.whiskerLeft G α) := by
          rw [NatTrans.isIso_iff_isIso_app]
          exact hj
        exact isIso_app_coconePt_of_preservesColimit G α c hc
      have hexists_epi : ∀ (P : SheafOfModules.{w} (ringCatSheaf A)),
          ∃ (Q : SheafOfModules.{w} (ringCatSheaf A)) (π : Q ⟶ P), Epi π ∧ IsIso (α.app Q) := by
        intro P
        let ι := Σ U : D, P.val.obj (Opposite.op U)
        let G : Discrete ι ⥤ SheafOfModules.{w} (ringCatSheaf A) :=
          Discrete.functor fun s => (SheafOfModules.freeYonedaFunctor (ringCatSheaf A)).obj s.1
        let Q : SheafOfModules.{w} (ringCatSheaf A) := ∐ fun s : ι =>
          (SheafOfModules.freeYonedaFunctor (ringCatSheaf A)).obj s.1
        let π : Q ⟶ P := Sigma.desc fun s =>
          (SheafOfModules.freeYonedaEquiv (ringCatSheaf A) s.1 P).symm s.2
        refine ⟨Q, π, ⟨fun {Z} f g hfg => ?_⟩, ?_⟩
        · refine (SheafOfModules.isSeparating_freeYonedaFunctor (ringCatSheaf A)) f g ?_
          rintro _ ⟨U⟩ m
          let s : ι := ⟨U, SheafOfModules.freeYonedaEquiv (ringCatSheaf A) U P m⟩
          have hm : Sigma.ι (fun s : ι =>
              (SheafOfModules.freeYonedaFunctor (ringCatSheaf A)).obj s.1) s ≫ π = m := by
            simp [π, s]
          rw [← hm, Category.assoc, Category.assoc, hfg]
        · exact hisIso_colim (colimit.isColimit G) fun ⟨s⟩ => hproj_free s.1 M
      obtain ⟨Q₀, π₀, hπ₀, hQ₀⟩ := hexists_epi N'
      obtain ⟨Q₁, π₁, hπ₁, hQ₁⟩ := hexists_epi (kernel π₀)
      let d : Q₁ ⟶ Q₀ := π₁ ≫ kernel.ι π₀
      have hd : d ≫ π₀ = 0 := by simp [d]
      have hkerCok : IsColimit (CokernelCofork.ofπ π₀ (kernel.condition π₀)) :=
        Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι π₀) (kernel.condition π₀))
          (kernelIsKernel π₀)
      have hcok : IsColimit (CokernelCofork.ofπ π₀ hd) :=
        CokernelCofork.IsColimit.ofπ _ _
          (fun {W} k hk =>
            have hk' : kernel.ι π₀ ≫ k = 0 :=
              (cancel_epi π₁).mp (by simpa [d, Category.assoc] using hk)
            hkerCok.desc (CokernelCofork.ofπ k hk'))
          (fun {W} k hk => hkerCok.fac (CokernelCofork.ofπ k _) WalkingParallelPair.one)
          (fun {W} k hk m hm => (cancel_epi π₀).mp (by
            rw [hm]
            exact (hkerCok.fac (CokernelCofork.ofπ k _) WalkingParallelPair.one).symm))
      have : IsIso (Functor.whiskerLeft (parallelPair d 0) α) := by
        rw [NatTrans.isIso_iff_isIso_app]
        rintro (_ | _)
        · exact hQ₁
        · exact hQ₀
      exact isIso_app_coconePt_of_preservesColimit (parallelPair d 0) α _ hcok
    exact ⟨hR_presColim, hproj_iso⟩
  obtain ⟨hU, hproj⟩ := key α
  let U := SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α
  let F := SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α
  let adj : F ⊣ U := SheafOfModules.pullbackPushforwardAdjunction α
  let proj : ∀ (X : SheafOfModules.{w} (ringCatSheaf R')) (Y : SheafOfModules.{w} (ringCatSheaf S)),
      X ⊗ U.obj Y ⟶ U.obj (F.obj X ⊗ Y) :=
    fun X Y => (adj.unit.app X ▷ U.obj Y) ≫ Functor.LaxMonoidal.μ U (F.obj X) Y
  have hproj' : ∀ X Y, IsIso (proj X Y) := hproj
  have nat_left : ∀ {X X' : SheafOfModules.{w} (ringCatSheaf R')} (f : X ⟶ X')
      (Y : SheafOfModules.{w} (ringCatSheaf S)),
      (f ▷ U.obj Y) ≫ proj X' Y = proj X Y ≫ U.map (F.map f ▷ Y) := by
    intro X X' f Y
    dsimp only [proj]
    rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural_left, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc]
    exact congrArg (· ▷ U.obj Y ≫ _) (adj.unit.naturality f)
  have nat_right : ∀ (X : SheafOfModules.{w} (ringCatSheaf R'))
      {Y Y' : SheafOfModules.{w} (ringCatSheaf S)} (g : Y ⟶ Y'),
      (X ◁ U.map g) ≫ proj X Y' = proj X Y ≫ U.map (F.obj X ◁ g) := by
    intro X Y Y' g
    dsimp only [proj, Functor.comp_obj]
    rw [whisker_exchange_assoc, Category.assoc, Functor.LaxMonoidal.μ_natural_right]
  have : U.Additive := Functor.additive_of_preserves_binary_products U
  have hU0 : PreservesColimitsOfSize.{0, 0} U := preservesColimitsOfSize_shrink.{0, w, 0, w} U
  let QF := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q
  let AU := (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj A
  let Ssrc := HomologicalComplex.tensorObj Q AU
  let T := HomologicalComplex.tensorObj QF A
  let fn : ∀ n : ℤ, Ssrc.X n ⟶ U.obj (T.X n) := fun n =>
    mapBifunctorDesc (fun p q h =>
      proj (Q.X p) (A.X q) ≫ U.map (ιMapBifunctor QF A (curriedTensor _) (ComplexShape.up ℤ) p q n h))
  have hι : ∀ (p q n : ℤ) (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (p, q) = n),
      ιMapBifunctor Q AU (curriedTensor _) (ComplexShape.up ℤ) p q n h ≫ fn n =
        proj (Q.X p) (A.X q) ≫ U.map (ιMapBifunctor QF A (curriedTensor _) (ComplexShape.up ℤ) p q n h) :=
    fun p q n h => ι_mapBifunctorDesc _ p q h
  have hιOZ : ∀ (p q n : ℤ),
      ιMapBifunctorOrZero Q AU (curriedTensor _) (ComplexShape.up ℤ) p q n ≫ fn n =
        proj (Q.X p) (A.X q) ≫ U.map (ιMapBifunctorOrZero QF A (curriedTensor _) (ComplexShape.up ℤ) p q n) := by
    intro p q n
    by_cases h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n
    · rw [ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h, ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h, hι]
    · rw [ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h, ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h,
        zero_comp, Functor.map_zero, comp_zero]
  let φ : Ssrc ⟶ (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj T :=
    { f := fn
      comm' := by
        intro i j _
        apply mapBifunctor.hom_ext
        intro p q h
        have h1 : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
        have h2 : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
        rw [reassoc_of% (hι p q i h), Functor.mapHomologicalComplex_obj_d, ← U.map_comp,
          mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
          mapBifunctor.d_eq, Preadditive.add_comp, Preadditive.comp_add, mapBifunctor.ι_D₁_assoc,
          mapBifunctor.ι_D₂_assoc,
          mapBifunctor.d₁_eq' _ _ _ _ h1, mapBifunctor.d₂_eq' _ _ _ _ _ h2,
          mapBifunctor.d₁_eq' _ _ _ _ h1, mapBifunctor.d₂_eq' _ _ _ _ _ h2]
        simp only [Preadditive.zsmul_comp, Category.assoc, hιOZ, Functor.map_add,
          Units.smul_def, Functor.map_zsmul, Functor.map_comp, Preadditive.comp_add, Preadditive.comp_zsmul,
          curriedTensor_map_app, curriedTensor_obj_map]
        have e1 : QF.d p (p + 1) = F.map (Q.d p (p + 1)) := rfl
        have e2 : AU.d q (q + 1) = U.map (A.d q (q + 1)) := rfl
        rw [e1, e2]
        erw [reassoc_of% (nat_left (Q.d p (p + 1)) (A.X q)),
          reassoc_of% (nat_right (Q.X p) (A.d q (q + 1)))]
        rfl }
  have hiso : ∀ n, IsIso (fn n) := by
    intro n
    let Tb := (((curriedTensor (SheafOfModules.{w} (ringCatSheaf S))).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj QF).obj A
    have hT : IsColimit (Cofan.mk (U.obj (T.X n)) (fun b => U.map (Sigma.ι
        (Tb.toGradedObject.mapObjFun
          (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) n) b))) :=
      isColimitCofanMkObjOfIsColimit U _ _ (coproductIsCoproduct _)
    let ψ : ∀ b : (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⁻¹' {n},
        U.obj (F.obj (Q.X b.1.1) ⊗ A.X b.1.2) ⟶ Ssrc.X n := fun b =>
      inv (proj (Q.X b.1.1) (A.X b.1.2)) ≫
        ιMapBifunctor Q AU (curriedTensor _) (ComplexShape.up ℤ) b.1.1 b.1.2 n b.2
    let g : U.obj (T.X n) ⟶ Ssrc.X n := Cofan.IsColimit.desc hT ψ
    have hfac : ∀ (p q : ℤ) (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (p, q) = n),
        U.map (ιMapBifunctor QF A (curriedTensor _) (ComplexShape.up ℤ) p q n h) ≫ g =
          inv (proj (Q.X p) (A.X q)) ≫
            ιMapBifunctor Q AU (curriedTensor _) (ComplexShape.up ℤ) p q n h := by
      intro p q h
      have := Cofan.IsColimit.fac hT ψ ⟨(p, q), h⟩
      simp only [cofan_mk_inj] at this
      exact this
    refine ⟨g, ?_, ?_⟩
    · apply mapBifunctor.hom_ext
      intro p q h
      rw [reassoc_of% (hι p q n h), hfac, IsIso.hom_inv_id_assoc, Category.comp_id]
    · apply Cofan.IsColimit.hom_ext hT
      rintro ⟨⟨p, q⟩, h⟩
      simp only [cofan_mk_inj]
      erw [reassoc_of% (hfac p q h), hι, IsIso.inv_hom_id_assoc]
      rfl
  have : IsIso φ := HomologicalComplex.Hom.isIso_of_components φ
  exact ⟨asIso φ⟩

end CategoryTheory.Sheaf
