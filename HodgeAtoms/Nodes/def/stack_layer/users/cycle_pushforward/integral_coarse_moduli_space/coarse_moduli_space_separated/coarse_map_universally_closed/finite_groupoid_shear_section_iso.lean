module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

private theorem finiteGroupoid_shear_piso_projections
    (A B : CommRingCat.{u}) [Algebra (↑A) (↑B)] {P : Scheme.{u}}
    {targetSpec sourceSpec : Spec B ⟶ Spec A}
    (pMap : P ≅ pullback targetSpec sourceSpec)
    (qMap : pullback targetSpec sourceSpec ≅
      pullback
        (Spec.map (CommRingCat.ofHom (algebraMap (↑A) (↑B))))
        (Spec.map (CommRingCat.ofHom (algebraMap (↑A) (↑B)))))
    (σSpec : Spec B ⟶ Spec B) (pF pS : P ⟶ Spec B)
    (hpF : pMap.hom ≫ pullback.fst targetSpec sourceSpec = pF)
    (hqF : qMap.hom ≫ pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap (↑A) (↑B))))
        (Spec.map (CommRingCat.ofHom (algebraMap (↑A) (↑B)))) =
      pullback.fst targetSpec sourceSpec ≫ σSpec)
    (hpS : pMap.hom ≫ pullback.snd targetSpec sourceSpec = pS)
    (hqS : qMap.hom ≫ pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap (↑A) (↑B))))
        (Spec.map (CommRingCat.ofHom (algebraMap (↑A) (↑B)))) =
      pullback.snd targetSpec sourceSpec) :
    (pMap ≪≫ qMap ≪≫ pullbackSpecIso (↑A) (↑B) (↑B)).hom ≫
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
      pF ≫ σSpec ∧
    (pMap ≪≫ qMap ≪≫ pullbackSpecIso (↑A) (↑B) (↑B)).hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight
            (R := ↑A) (A := ↑B) (B := ↑B)).toRingHom) = pS := by
  let pullSpec := pullbackSpecIso (↑A) (↑B) (↑B)
  have hpiso_hom :
      (pMap ≪≫ qMap ≪≫ pullSpec).hom = pMap.hom ≫ qMap.hom ≫ pullSpec.hom := rfl
  constructor
  · calc
      (pMap ≪≫ qMap ≪≫ pullSpec).hom ≫
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
        pMap.hom ≫ (qMap.hom ≫ (pullSpec.hom ≫
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))) := by
          rw [hpiso_hom]
          exact congrArg (fun f => pMap.hom ≫ f)
            (Category.assoc qMap.hom pullSpec.hom
              (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)))
      _ = pMap.hom ≫ (qMap.hom ≫ pullback.fst
            (Spec.map (CommRingCat.ofHom (algebraMap (↑A) (↑B))))
            (Spec.map (CommRingCat.ofHom (algebraMap (↑A) (↑B))))) := by
          rw [pullbackSpecIso_hom_fst]
      _ = pMap.hom ≫ (pullback.fst targetSpec sourceSpec ≫ σSpec) := by
          rw [hqF]
      _ = pF ≫ σSpec := by
          exact congrArg (fun f => f ≫ σSpec) hpF
  · calc
      (pMap ≪≫ qMap ≪≫ pullSpec).hom ≫
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight
              (R := ↑A) (A := ↑B) (B := ↑B)).toRingHom) =
        pMap.hom ≫ (qMap.hom ≫ (pullSpec.hom ≫
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight
              (R := ↑A) (A := ↑B) (B := ↑B)).toRingHom))) := by
          rw [hpiso_hom]
          exact congrArg (fun f => pMap.hom ≫ f)
            (Category.assoc qMap.hom pullSpec.hom
              (Spec.map
                (CommRingCat.ofHom
                  (Algebra.TensorProduct.includeRight
                    (R := ↑A) (A := ↑B) (B := ↑B)).toRingHom)))
      _ = pMap.hom ≫ (qMap.hom ≫ pullback.snd
            (Spec.map (CommRingCat.ofHom (algebraMap (↑A) (↑B))))
            (Spec.map (CommRingCat.ofHom (algebraMap (↑A) (↑B))))) := by
          have h :
              pullSpec.hom ≫
                  Spec.map
                    (CommRingCat.ofHom
                      (Algebra.TensorProduct.includeRight
                        (R := ↑A) (A := ↑B) (B := ↑B)).toRingHom) =
                pullback.snd
                  (Spec.map (CommRingCat.ofHom (algebraMap (↑A) (↑B))))
                  (Spec.map (CommRingCat.ofHom (algebraMap (↑A) (↑B)))) := by
            change (pullbackSpecIso (↑A) (↑B) (↑B)).hom ≫
                Spec.map (CommRingCat.ofHom
                  (Algebra.TensorProduct.includeRight
                    (R := ↑A) (A := ↑B) (B := ↑B)).toRingHom) =
              pullback.snd
                (Spec.map (CommRingCat.ofHom (algebraMap (↑A) (↑B))))
                (Spec.map (CommRingCat.ofHom (algebraMap (↑A) (↑B))))
            convert pullbackSpecIso_hom_snd (↑A) (↑B) (↑B) using 2
            rfl
          rw [h]
      _ = pMap.hom ≫ pullback.snd targetSpec sourceSpec := by
          rw [hqS]
      _ = pS := hpS

/-- The ring of global functions on the scheme of composable pairs of an affine scheme groupoid is
the tensor square of the arrow algebra, via the groupoid's section formula. -/
@[blueprint "finite_groupoid_shear_section_iso"]
theorem finite_groupoid_shear_section_iso
    {V R : Scheme.{u}} [IsAffine V] [IsAffine R]
    (G : AffineSchemeGroupoid V R) :
    let A := Γ(V, ⊤)
    let B := Γ(R, ⊤)
    letI : Algebra A B := G.source.appTop.hom.toAlgebra
    let P := pullback G.target G.source
    ∀ (σ : B ≃+* B), (∀ b : B, σ b = G.inverse.appTop.hom b) →
      ∃ (e : B ⊗[A] B ≃+* Γ(P, ⊤)),
        ∀ x y, e (x ⊗ₜ[A] y) =
          (pullback.fst G.target G.source).appTop.hom (σ x) *
            (pullback.snd G.target G.source).appTop.hom y := by
  dsimp only
  intro ringEquiv hRingEquiv
  let A := Γ(V, ⊤)
  let B := Γ(R, ⊤)
  letI : Algebra A B := G.source.appTop.hom.toAlgebra
  let P := pullback G.target G.source
  let targetSpec : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Spec.map G.target.appTop
  let sourceSpec : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Spec.map G.source.appTop
  have hσsource : ∀ a : A,
      ringEquiv (G.source.appTop.hom a) = G.target.appTop.hom a := by
    intro a
    rw [hRingEquiv]
    change (G.inverse ≫ G.source).appTop.hom a = G.target.appTop.hom a
    rw [G.inverse_source]
  let σRing : CommRingCat.of B ⟶ CommRingCat.of B :=
    CommRingCat.ofHom ringEquiv.toRingHom
  let σRingIso : CommRingCat.of B ≅ CommRingCat.of B :=
    ringEquiv.toCommRingCatIso
  let σSpecIso : Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of B) :=
    Scheme.Spec.mapIso σRingIso.op
  let σSpec : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of B) :=
    σSpecIso.hom
  have htargetRing : G.target.appTop = G.source.appTop ≫ σRing := by
    ext a
    exact (hσsource a).symm
  have htarget : targetSpec = σSpec ≫ sourceSpec := by
    change Spec.map G.target.appTop =
      σSpecIso.hom ≫ Spec.map G.source.appTop
    rw [htargetRing]
    simp [σSpecIso, σRingIso, σRing,
      RingEquiv.toCommRingCatIso_hom, Scheme.Spec.mapIso_hom,
      Spec.map_comp]
  let pMap : P ≅ pullback targetSpec sourceSpec :=
    asIso (pullback.map G.target G.source targetSpec sourceSpec
      R.isoSpec.hom R.isoSpec.hom V.isoSpec.hom
      (Scheme.isoSpec_hom_naturality G.target).symm
      (Scheme.isoSpec_hom_naturality G.source).symm)
  haveI : IsIso σSpecIso.hom := σSpecIso.isIso_hom
  let qMapHom : pullback (σSpec ≫ sourceSpec) sourceSpec ⟶
      pullback sourceSpec sourceSpec :=
    pullback.map (σSpec ≫ sourceSpec) sourceSpec sourceSpec sourceSpec
      σSpec (𝟙 _) (𝟙 _) rfl (by simp)
  have qMapIso : IsIso qMapHom := by
    apply pullback.map_isIso
    <;> simp
  let qMap : pullback targetSpec sourceSpec ≅ pullback sourceSpec sourceSpec :=
    pullback.congrHom htarget rfl ≪≫ asIso qMapHom
  let piso : P ≅ Spec (CommRingCat.of (B ⊗[A] B)) :=
    pMap.trans (qMap.trans
      (@pullbackSpecIso A B B inferInstance inferInstance inferInstance
        (inferInstance) (inferInstance)))
  let tensorSpec := CommRingCat.of (B ⊗[A] B)
  have pisoAppIso : IsIso piso.hom.appTop := by
    refine ⟨⟨piso.inv.appTop, ?_, ?_⟩⟩
    · change Scheme.Hom.appTop piso.hom ≫ Scheme.Hom.appTop piso.inv =
        𝟙 Γ(Spec (CommRingCat.of (B ⊗[A] B)), ⊤)
      have h := congrArg Scheme.Hom.appTop piso.inv_hom_id
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h
      exact h
    · change Scheme.Hom.appTop piso.inv ≫ Scheme.Hom.appTop piso.hom =
        𝟙 Γ(P, ⊤)
      have h := congrArg Scheme.Hom.appTop piso.hom_inv_id
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h
      exact h
  let e0 : (B ⊗[A] B) ≃+* Γ(P, ⊤) :=
    (Scheme.ΓSpecIso tensorSpec).symm.commRingCatIsoToRingEquiv.trans
      (asIso piso.hom.appTop).commRingCatIsoToRingEquiv
  obtain ⟨hpiso_fst, hpiso_snd⟩ :=
    (finiteGroupoid_shear_piso_projections A B pMap qMap σSpec
      (pullback.fst G.target G.source ≫ R.isoSpec.hom)
      (pullback.snd G.target G.source ≫ R.isoSpec.hom)
      (by simp [pMap])
      (by
        change qMap.hom ≫ pullback.fst sourceSpec sourceSpec =
          pullback.fst targetSpec sourceSpec ≫ σSpec
        simp [qMap, qMapHom])
      (by simp [pMap])
      (by
        change qMap.hom ≫ pullback.snd sourceSpec sourceSpec =
          pullback.snd targetSpec sourceSpec
        simp [qMap, qMapHom]))
      |> fun h => by simpa only [piso] using h
  change piso.hom ≫
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
      (pullback.fst G.target G.source ≫ R.isoSpec.hom) ≫ σSpec at hpiso_fst
  change piso.hom ≫
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight
        (R := ↑A) (A := ↑B) (B := ↑B)).toRingHom) =
      pullback.snd G.target G.source ≫ R.isoSpec.hom at hpiso_snd
  have hpiso_fst_appTop :
      (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)).appTop ≫
          piso.hom.appTop =
        σSpec.appTop ≫ R.isoSpec.hom.appTop ≫
          (pullback.fst G.target G.source).appTop := by
    have h := congrArg Scheme.Hom.appTop hpiso_fst
    simpa only [Scheme.Hom.comp_appTop, Category.assoc] using h
  have hpiso_snd_appTop :
      (Spec.map
          (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight
              (R := ↑A) (A := ↑B) (B := ↑B)).toRingHom)).appTop ≫
          piso.hom.appTop =
        R.isoSpec.hom.appTop ≫ (pullback.snd G.target G.source).appTop := by
    have h := congrArg Scheme.Hom.appTop hpiso_snd
    simpa only [Scheme.Hom.comp_appTop, Category.assoc] using h
  have he0_left (x : B) :
      e0 (x ⊗ₜ[A] (1 : B)) =
        (pullback.fst G.target G.source).appTop.hom (ringEquiv x) := by
    change piso.hom.appTop.hom
        ((Scheme.ΓSpecIso tensorSpec).inv.hom (x ⊗ₜ[A] (1 : B))) =
      (pullback.fst G.target G.source).appTop.hom (ringEquiv x)
    have hEval := congrArg
      (fun f : Γ(Spec (CommRingCat.of B), ⊤) ⟶ Γ(P, ⊤) =>
        f.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom x))
      hpiso_fst_appTop
    have hIncl :
        (Scheme.ΓSpecIso tensorSpec).inv.hom
            ((CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom).hom x) =
          (Spec.map (CommRingCat.ofHom
            Algebra.TensorProduct.includeLeftRingHom)).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom x) := by
      exact congrArg
        (fun f : CommRingCat.of B ⟶ Γ(Spec tensorSpec, ⊤) => f.hom x)
        (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
    have hSigma :
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (σRing.hom x) =
          σSpec.appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom x) := by
      have h := congrArg
        (fun f : CommRingCat.of B ⟶
            Γ(Spec (CommRingCat.of B), ⊤) => f.hom x)
        (Scheme.ΓSpecIso_inv_naturality σRing)
      change (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (σRing.hom x) =
        (Spec.map σRing).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom x) at h
      have hσSpec : σSpec = Spec.map σRing := by
        have hσRingIso : σRingIso.hom = σRing := by
          simpa [σRingIso, σRing] using
            RingEquiv.toCommRingCatIso_hom ringEquiv
        simp [σSpec, σSpecIso, hσRingIso,
          CategoryTheory.Functor.mapIso_hom]
      rw [hσSpec]
      exact h
    change
      piso.hom.appTop.hom
          ((Spec.map (CommRingCat.ofHom
            Algebra.TensorProduct.includeLeftRingHom)).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom x)) =
        (pullback.fst G.target G.source).appTop.hom
          (R.isoSpec.hom.appTop.hom
            (σSpec.appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom x))) at hEval
    rw [← hIncl, ← hSigma, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop] at hEval
    have hCancel :
        (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (ringEquiv x)) =
          ringEquiv x := by
      exact congrArg (fun f : CommRingCat.of B ⟶ CommRingCat.of B => f.hom
        (ringEquiv x)) (Scheme.ΓSpecIso (CommRingCat.of B)).inv_hom_id
    change (Scheme.Hom.appTop piso.hom).hom
        ((Scheme.ΓSpecIso tensorSpec).inv.hom
          ((CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom).hom x)) =
      (Scheme.Hom.appTop (pullback.fst G.target G.source)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (ringEquiv x))) at hEval
    rw [hCancel] at hEval
    simpa [tensorSpec, Algebra.TensorProduct.includeLeftRingHom_apply] using hEval
  have he0_right (y : B) :
      e0 ((1 : B) ⊗ₜ[A] y) =
        (pullback.snd G.target G.source).appTop.hom y := by
    change piso.hom.appTop.hom
        ((Scheme.ΓSpecIso tensorSpec).inv.hom ((1 : B) ⊗ₜ[A] y)) =
      (pullback.snd G.target G.source).appTop.hom y
    have hEval := congrArg
      (fun f : Γ(Spec (CommRingCat.of B), ⊤) ⟶ Γ(P, ⊤) =>
        f.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom y))
      hpiso_snd_appTop
    have hIncl :
        (Scheme.ΓSpecIso tensorSpec).inv.hom
            ((CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight
                (R := ↑A) (A := ↑B) (B := ↑B)).toRingHom).hom y) =
          (Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight
                (R := ↑A) (A := ↑B) (B := ↑B)).toRingHom)).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom y) := by
      exact congrArg
        (fun f : CommRingCat.of B ⟶ Γ(Spec tensorSpec, ⊤) => f.hom y)
        (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight
              (R := ↑A) (A := ↑B) (B := ↑B)).toRingHom))
    change
      piso.hom.appTop.hom
          ((Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight
                (R := ↑A) (A := ↑B) (B := ↑B)).toRingHom)).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom y)) =
        (pullback.snd G.target G.source).appTop.hom
          (R.isoSpec.hom.appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom y)) at hEval
    rw [← hIncl, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop] at hEval
    have hCancel :
        (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom y) = y := by
      exact congrArg
        (fun f : CommRingCat.of B ⟶ CommRingCat.of B => f.hom y)
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv_hom_id
    change (Scheme.Hom.appTop piso.hom).hom
        ((Scheme.ΓSpecIso tensorSpec).inv.hom
          ((CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight
              (R := ↑A) (A := ↑B) (B := ↑B)).toRingHom).hom y)) =
      (Scheme.Hom.appTop (pullback.snd G.target G.source)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom y)) at hEval
    rw [hCancel] at hEval
    simpa [tensorSpec, Algebra.TensorProduct.includeRight_apply] using hEval
  exact ⟨e0, fun x y => by
    rw [show x ⊗ₜ[A] y = (x ⊗ₜ[A] (1 : B)) * ((1 : B) ⊗ₜ[A] y) by
      simp, map_mul, he0_left, he0_right]⟩

end HodgeAtoms.Stack
