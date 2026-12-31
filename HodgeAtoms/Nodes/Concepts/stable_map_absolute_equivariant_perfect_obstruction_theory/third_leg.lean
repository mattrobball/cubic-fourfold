module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Cotangent.Triangle.BaseChangeLegTensor

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Stacks.PresheafOfModules.ChangeOfRings
open scoped TensorProduct
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- A simplicial ring quasi-isomorphism remains one after pushout along a degreewise flat map. -/
@[blueprint "HodgeAtoms.Stack.towerPushout_quasiIso"]
theorem towerPushout_quasiIso {L Q C D : SimplexCategoryᵒᵖ ⥤ CommRingCat.{u}}
    (p : L ⟶ Q) (q : L ⟶ C) (i : Q ⟶ D) (j : C ⟶ D)
    (h : ∀ n, IsPushout (p.app n) (q.app n) (i.app n) (j.app n))
    (flat : ∀ n, letI := (p.app n).hom.toAlgebra; Module.Flat (L.obj n) (Q.obj n))
    (hq : QuasiIso ((alternatingFaceMapComplex AddCommGrpCat.{u}).map
      (Functor.whiskerRight q (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)))) :
    QuasiIso ((alternatingFaceMapComplex AddCommGrpCat.{u}).map
      (Functor.whiskerRight i (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat))) := by
  let M := (restrictScalars p).obj (PresheafOfModules.unit (ringPresheaf Q))
  let N := (restrictScalars j).obj (PresheafOfModules.unit (ringPresheaf D))
  let leg : M ⟶ (restrictScalars q).obj N :=
    PresheafOfModules.Hom.mk (fun n =>
      ModuleCat.ofHom (R := (ringPresheaf L).obj n)
        (X := M.obj n) (Y := ((restrictScalars q).obj N).obj n)
        { toFun := fun x => (i.app n).hom x
          map_add' := fun x y => map_add (i.app n).hom x y
          map_smul' := fun r x => by
            change (i.app n).hom ((p.app n).hom r * (show Q.obj n from x)) =
              (j.app n).hom ((q.app n).hom r) * (i.app n).hom x
            rw [map_mul]
            exact congrArg (· * (i.app n).hom x)
              (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (h n).w) r) })
      (fun {n m} g => by
        ext x
        exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (i.naturality g)) x))
  let e := counitHom q leg
  let F := PresheafOfModules.toPresheaf (ringPresheaf L)
  let t := F.map ((restrictScalars q).map e)
  let ht : IsIso t := by
    suffices ∀ n, IsIso (t.app n) from NatIso.isIso_of_isIso_app t
    intro n
    rw [ConcreteCategory.isIso_iff_bijective]
    letI := (p.app n).hom.toAlgebra
    letI := (q.app n).hom.toAlgebra
    have h₁ := CommRingCat.isPushout_tensorProduct (L.obj n) (C.obj n) (Q.obj n)
    have h₂ := (h n).flip
    let w := h₁.isoIsPushout _ _ h₂
    have hl : ∀ b : C.obj n, w.hom.hom (Algebra.TensorProduct.includeLeftRingHom b) =
        (j.app n).hom b := fun b =>
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom (h₁.inl_isoIsPushout_hom _ _ h₂)) b
    have hr : ∀ x : Q.obj n, w.hom.hom (Algebra.TensorProduct.includeRight.toRingHom x) =
        (i.app n).hom x := fun x =>
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom (h₁.inr_isoIsPushout_hom _ _ h₂)) x
    have key : ∀ z : C.obj n ⊗[L.obj n] Q.obj n, (e.app n).hom z = w.hom.hom z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add a b ha hb =>
        exact ((map_add (e.app n).hom a b).trans
          (congrArg₂ (· + ·) ha hb)).trans (map_add w.hom.hom a b).symm
      | tmul b x =>
        have hm : (b ⊗ₜ[L.obj n] x) = Algebra.TensorProduct.includeLeftRingHom b *
            Algebra.TensorProduct.includeRight.toRingHom x := by
          change _ = (b ⊗ₜ[L.obj n] (1 : Q.obj n)) * ((1 : C.obj n) ⊗ₜ[L.obj n] x)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        refine (counitApp_tmul q leg n b x).trans ?_
        rw [hm, map_mul, hl, hr]
        rfl
    have hb : Function.Bijective w.hom.hom := ConcreteCategory.bijective_of_isIso w.hom
    refine ⟨fun a b hab => hb.injective ?_, fun y => ?_⟩
    · exact (key a).symm.trans (hab.trans (key b))
    · obtain ⟨z, hz⟩ := hb.surjective y
      exact ⟨z, (key z).trans hz⟩
  have hf : leg = (changeOfRingsAdjunction q).unit.app M ≫ (restrictScalars q).map e := by
    refine PresheafOfModules.hom_ext (fun n => ModuleCat.hom_ext (LinearMap.ext (fun x => ?_)))
    letI := (q.app n).hom.toAlgebra
    change (leg.app n).hom x = (e.app n).hom
      ((((changeOfRingsAdjunction q).unit.app M).app n).hom x)
    rw [changeOfRingsAdjunction_unit_app_apply]
    exact ((counitApp_tmul q leg n 1 x).trans (one_smul _ _)).symm
  have hu := Stacks.SimplicialModules.quasiIso_mooreCochainBaseChange_app q M flat
    ((HomologicalComplex.quasiIso_extendMap_iff _ (ComplexShape.embeddingUpIntLE (0 : ℤ))).mpr hq)
  apply (HomologicalComplex.quasiIso_extendMap_iff _ (ComplexShape.embeddingUpIntLE (0 : ℤ))).mp
  let K := Stacks.AlgebraicTopology.alternatingFaceMapCochainComplex AddCommGrpCat.{u}
  change QuasiIso (K.map (F.map leg))
  rw [hf, F.map_comp, K.map_comp]
  exact quasiIso_comp _ _ (hφ := hu) (hφ' := quasiIso_of_isIso (K.map t))

end HodgeAtoms.Stack
