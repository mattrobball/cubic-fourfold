module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Hironaka.Algebra.SymmetricAlgebra.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.affine_projection_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.chart_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.chart_projection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.symmetric_chart_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module.api

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- Affine charts of the expansion. Where the tautological quotient vanishes on the second
summand, the linear coordinates coming from the second summand vanish. -/
theorem expansionSheaf_affineCharts_vanishing {X : Scheme.{u}} [IsAffine X]
    (I J : X.IdealSheafData) [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation] :
    let R := Γ(X, ⊤)
    let M := expansionModule R (I.sections ⊤) (J.sections ⊤)
    let B := fun s : M => SymmetricAlgebra R M ⧸ Ideal.span {SymmetricAlgebra.ι R M s - 1}
    ∃ j : ∀ s : M, Spec (CommRingCat.of (B s)) ⟶ projectiveBundle X (expansionSheaf X I J),
      (∀ s, IsOpenImmersion (j s)) ∧
      (∀ s, j s ≫ projectiveBundle.projection X (expansionSheaf X I J) ≫ X.isoSpec.hom =
        Spec.map (CommRingCat.ofHom (algebraMap R (B s)))) ∧
      (∀ a b : M, Submodule.span R ({a, b} : Set M) = ⊤ →
        ∀ x, x ∈ Set.range (j a) ∨ x ∈ Set.range (j b)) ∧
      ∀ {T : Scheme.{u}} (z : T ⟶ projectiveBundle X (expansionSheaf X I J)),
        (Scheme.Modules.pullback (z)).map ((Scheme.Modules.pullback
          (projectiveBundle.projection X (expansionSheaf X I J))).map
        (biprod.inr ≫ cokernel.π (expansionSheafMap X I J) ≫
          eqToHom (expansionSheaf_def X I J).symm) ≫
        projectiveBundle.universalQuotient X (expansionSheaf X I J)) = 0 →
        ∀ (x : T) (s : M) (y : Spec (CommRingCat.of (B s))), j s y = z x →
          ∀ g : J.sections ⊤ →ₗ[R] R,
            Ideal.Quotient.mk (Ideal.span {SymmetricAlgebra.ι R M s - 1})
              (SymmetricAlgebra.ι R M (expansionModuleE2 R (I.sections ⊤) (J.sections ⊤) g)) ∈
                y.asIdeal := by
  intro R M B
  obtain ⟨α, β, c, _, _, hc⟩ := expansionSheafSections_affine I J
  obtain ⟨i, hi, hv⟩ := affineProjectionChart_vanishing (expansionSheaf X I J) c
  let U := fun s : M =>
    Proj.basicOpen (SymmetricAlgebra.grading Γ(X, ⊤) M) (SymmetricAlgebra.ι Γ(X, ⊤) M s)
  let k := fun s : M => symmetricAlgebraChartIsoSpec (R := Γ(X, ⊤)) s
  let j := fun s : M => (k s).inv ≫ (U s).ι ≫ i.inv
  refine ⟨j, fun s => ?_, fun s => ?_, ?_, ?_⟩
  · unfold j
    infer_instance
  · unfold j
    rw [Category.assoc, Category.assoc, ← hi, i.inv_hom_id_assoc]
    exact symmetricAlgebraChartIsoSpec_inv_proj (R := Γ(X, ⊤)) s
  · intro a b hab x
    have cover : U a ⊔ U b = ⊤ := twoGenerator_basicOpen_sup_eq_top a b hab
    have hx : i.hom x ∈ U a ⊔ U b := by rw [cover]; trivial
    have lift (s : M) (hs : i.hom x ∈ U s) : x ∈ Set.range (j s) := by
      have hyRange : i.hom x ∈ Set.range (U s).ι := by rw [(U s).range_ι]; exact hs
      obtain ⟨y, hy⟩ := hyRange
      refine ⟨(k s).hom y, ?_⟩
      change ((k s).hom ≫ (k s).inv ≫ (U s).ι ≫ i.inv) y = x
      rw [Iso.hom_inv_id_assoc, Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply,
        i.hom_inv_id]
      rfl
    exact (TopologicalSpace.Opens.mem_sup.mp hx).imp (lift a) (lift b)
  · intro T z hz x s y hy g
    have h1 := hc _ 0 (𝟙 _) (β.symm g)
    have h2 : (biprod.inr ≫ cokernel.π (expansionSheafMap X I J) ≫
        eqToHom (expansionSheaf_def X I J).symm).app ⊤ (β.symm g) =
          c (expansionModuleE2 R (I.sections ⊤) (J.sections ⊤) g) := by
      have h3 : (biprod.lift 0 (𝟙 _) : (ihom J.sheaf).obj (𝟙_ X.Modules) ⟶
          (ihom I.sheaf).obj (𝟙_ X.Modules) ⊞ (ihom J.sheaf).obj (𝟙_ X.Modules)) = biprod.inr := by
        apply biprod.hom_ext <;> simp
      rw [h3] at h1
      have h4 : expansionModuleE2 R (I.sections ⊤) (J.sections ⊤) g =
          Submodule.Quotient.mk (α ((0 : (ihom J.sheaf).obj (𝟙_ X.Modules) ⟶
            (ihom I.sheaf).obj (𝟙_ X.Modules)).app ⊤ (β.symm g)),
              β ((𝟙 ((ihom J.sheaf).obj (𝟙_ X.Modules)) : (ihom J.sheaf).obj (𝟙_ X.Modules) ⟶
            (ihom J.sheaf).obj (𝟙_ X.Modules)).app ⊤ (β.symm g))) := by
        have h5 : α ((0 : (ihom J.sheaf).obj (𝟙_ X.Modules) ⟶
            (ihom I.sheaf).obj (𝟙_ X.Modules)).app ⊤ (β.symm g)) = 0 := map_zero α
        have h6 : β ((𝟙 ((ihom J.sheaf).obj (𝟙_ X.Modules)) : (ihom J.sheaf).obj (𝟙_ X.Modules) ⟶
            (ihom J.sheaf).obj (𝟙_ X.Modules)).app ⊤ (β.symm g)) = g :=
          β.apply_symm_apply g
        rw [h5, h6]
        exact expansionModuleE2_apply R _ _ g
      rw [h4, h1]
      rfl
    have h := hv _ _ _ h2 z hz x
    have hji : i.hom (z x) = ((k s).inv ≫ (U s).ι) y := by
      rw [← hy]
      change (((k s).inv ≫ (U s).ι ≫ i.inv) ≫ i.hom) y = _
      rw [Category.assoc, Category.assoc, i.inv_hom_id, Category.comp_id]
    rw [hji] at h
    exact not_not.mp ((symmetricAlgebraChart_mem_basicOpen_iff s _ y).not.mp h)

/-- The same charts over `Spec R`, written over `R`. -/
theorem expansionSheaf_specCharts_vanishing {R : Type u} [CommRing R]
    (I J : (Spec (CommRingCat.of R)).IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    {M : Type u} [AddCommGroup M] [Module R M]
    (c : M ≃ₗ[R] expansionModule R
      ((I.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)
      ((J.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)) :
    let X := Spec (CommRingCat.of R)
    let B := fun s : M => SymmetricAlgebra R M ⧸ Ideal.span {SymmetricAlgebra.ι R M s - 1}
    ∃ j : ∀ s : M, Spec (CommRingCat.of (B s)) ⟶ projectiveBundle X (expansionSheaf X I J),
      (∀ s, IsOpenImmersion (j s)) ∧
      (∀ s, j s ≫ projectiveBundle.projection X (expansionSheaf X I J) =
        Spec.map (CommRingCat.ofHom (algebraMap R (B s)))) ∧
      (∀ a b : M, Submodule.span R ({a, b} : Set M) = ⊤ →
        ∀ x, x ∈ Set.range (j a) ∨ x ∈ Set.range (j b)) ∧
      ∀ {T : Scheme.{u}} (z : T ⟶ projectiveBundle X (expansionSheaf X I J)),
        (Scheme.Modules.pullback (z)).map ((Scheme.Modules.pullback
          (projectiveBundle.projection X (expansionSheaf X I J))).map
        (biprod.inr ≫ cokernel.π (expansionSheafMap X I J) ≫
          eqToHom (expansionSheaf_def X I J).symm) ≫
        projectiveBundle.universalQuotient X (expansionSheaf X I J)) = 0 →
        ∀ (x : T) (s : M) (y : Spec (CommRingCat.of (B s))), j s y = z x →
          ∀ g, Ideal.Quotient.mk (Ideal.span {SymmetricAlgebra.ι R M s - 1})
              (SymmetricAlgebra.ι R M (c.symm (expansionModuleE2 R _ _ g))) ∈ y.asIdeal := by
  intro X B
  let S := Γ(X, ⊤)
  let e : R ≃+* S := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  let _ := RingHomInvPair.of_ringEquiv e
  let _ := RingHomInvPair.of_ringEquiv_symm e
  let N := expansionModule S (I.sections ⊤) (J.sections ⊤)
  obtain ⟨T, hT⟩ := expansionModule_semilinearEquiv (e : R →+* S) (I.sections ⊤) (J.sections ⊤)
  let E : M ≃ₛₗ[(e : R →+* S)] N := c.trans T
  obtain ⟨j, hj, hp, hc, hv⟩ := expansionSheaf_affineCharts_vanishing I J
  let C := fun t : N => SymmetricAlgebra S N ⧸ Ideal.span {SymmetricAlgebra.ι S N t - 1}
  let p := projectiveBundle.projection X (expansionSheaf X I J)
  have charts (s : M) :
      ∃ φ : B s ≃+* C (E s),
        j (E s) ≫ p = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (B s))) ∧
        ∀ x, φ (Ideal.Quotient.mk _ (SymmetricAlgebra.ι R M x)) =
          Ideal.Quotient.mk _ (SymmetricAlgebra.ι S N (E x)) := by
    obtain ⟨φ, hφ, hφ'⟩ := symmetricChart_semilinearEquiv (e : R →+* S) E s
    refine ⟨φ, ?_, hφ'⟩
    have hh : j (E s) ≫ p ≫ X.isoSpec.hom =
        Spec.map (CommRingCat.ofHom (algebraMap S (C (E s)))) := hp (E s)
    have hring : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
          CommRingCat.ofHom (R := S) (S := C (E s)) (algebraMap S (C (E s))) =
        CommRingCat.ofHom (algebraMap R (B s)) ≫ CommRingCat.ofHom φ.toRingHom := by
      ext r
      exact (hφ r).symm
    calc
      _ = (j (E s) ≫ p ≫ X.isoSpec.hom) ≫ X.isoSpec.inv := by
        rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = _ := by
        rw [hh, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, hring, Spec.map_comp]
  choose φ hφ hφ' using charts
  let k := fun s : M => Spec.map (CommRingCat.ofHom (φ s).toRingHom)
  have hk (s : M) : IsIso (k s) := by
    have : IsIso (CommRingCat.ofHom (φ s).toRingHom) :=
      (φ s).toCommRingCatIso.isIso_hom
    infer_instance
  refine ⟨fun s => inv (k s) ≫ j (E s), fun s => ?_, fun s => ?_, ?_, ?_⟩
  · have := hj (E s)
    infer_instance
  · rw [Category.assoc, hφ, IsIso.inv_hom_id_assoc]
  · intro a b hab x
    have hspan := congrArg (Submodule.map E.toLinearMap) hab
    rw [Submodule.map_span, Set.image_pair, Submodule.map_top,
      LinearMap.range_eq_top.mpr E.surjective] at hspan
    have lift (s : M) (h : x ∈ Set.range (j (E s))) :
        x ∈ Set.range (inv (k s) ≫ j (E s)) := by
      obtain ⟨y, rfl⟩ := h
      refine ⟨k s y, ?_⟩
      rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id_assoc]
    exact (hc (E a) (E b) hspan x).imp (lift a) (lift b)
  · intro W z hz x s y hy g
    let y' := inv (k s) y
    have hy' : k s y' = y := by
      change k s (inv (k s) y) = y
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
      rfl
    obtain ⟨F, G, hF, _, hFG⟩ := hT 0 g
    have hF0 : F = 0 := by
      ext v
      obtain ⟨r, hr⟩ := e.surjective v.1
      have := hF ⟨r, by change e r ∈ I.sections ⊤; rw [hr]; exact v.2⟩
      rw [LinearMap.zero_apply, map_zero] at this
      rw [LinearMap.zero_apply, ← this]
      exact congrArg F (Subtype.ext hr.symm)
    have hE : E (c.symm (expansionModuleE2 R _ _ g)) =
        expansionModuleE2 S (I.sections ⊤) (J.sections ⊤) G := by
      change T (c (c.symm _)) = _
      rw [c.apply_symm_apply]
      rw [expansionModuleE2_apply, expansionModuleE2_apply]
      refine Eq.trans hFG ?_
      rw [hF0]
    have h := hv z hz x (E s) y' (by rw [← hy]; rfl) G
    rw [← hE, ← hφ'] at h
    rw [← hy']
    exact h

end HodgeAtoms.Stack
