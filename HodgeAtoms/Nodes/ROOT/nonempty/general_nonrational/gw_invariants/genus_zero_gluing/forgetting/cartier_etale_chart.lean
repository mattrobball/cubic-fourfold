module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_mark_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_mark_nodal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_ideal_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_etale_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.nodal_etale_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_eval_cartier
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
import Mathlib.RingTheory.Polynomial.Ideal

import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UnitFinitePresentationSite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.section_dual_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.cartier_dual_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_common_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_parameter
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- The contraction near an old mark in a Cartier collision has the polynomial
coordinate expression X ↦ a X and the two sections meet precisely at a = 0. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_etale_chart"]
theorem forgettingCartier_etale_chart {C S : Scheme.{u}} {f : C ⟶ S}
    [PrestableFamily f] {δ μ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) (hμ : μ ≫ f = 𝟙 S)
    [IsClosedImmersion δ] [IsClosedImmersion μ] [δ.ker.sheaf.IsFinitePresentation]
    (J : C.IdealSheafData) [J.sheaf.IsFinitePresentation]
    (s : S) (hmeet : δ s = μ s) (hsm : δ s ∈ f.smoothLocus)
    (V : C.Opens) (hsV : Set.range μ ⊆ V) (hV : J.comap V.ι = μ.ker.comap V.ι)
    (hreg : (δ.ker.comap μ).IsEffectiveCartier)
    (y : S ⟶ projectiveBundle C (expansionSheaf C δ.ker J))
    (hy : y ≫ projectiveBundle.projection _ _ = μ) :
    let p := projectiveBundle.projection C (expansionSheaf C δ.ker J)
    ∃ (A : Type u) (_ : CommRing A) (b : Spec (.of A) ⟶ S) (_ : Etale b) (a : A),
      let X := Spec (CommRingCat.of (Polynomial A))
      let σ (x : A) := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x))
      s ∈ Set.range b.base ∧ ((σ a).ker.comap (σ 0)).IsEffectiveCartier ∧
      (∀ {T : Scheme.{u}} (z : T ⟶ Spec (.of A)), z ≫ b ≫ δ = z ≫ b ≫ μ ↔ z ≫ σ a = z ≫ σ 0) ∧
      ∃ (U W : Scheme.{u}) (t : U ⟶ C) (g : U ⟶ X)
        (e : W ⟶ projectiveBundle C (expansionSheaf C δ.ker J))
        (v : W ⟶ X) (r : W ⟶ U) (l : Spec (.of A) ⟶ W)
        (h : Polynomial A →ₐ[A] Polynomial A),
        Etale t ∧ Etale g ∧ Etale e ∧ Etale v ∧
        t ≫ f = g ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) ≫ b ∧
        e ≫ p = r ≫ t ∧ r ≫ g = v ≫ Spec.map (CommRingCat.ofHom h.toRingHom) ∧
        h Polynomial.X = algebraMap A (Polynomial A) a * Polynomial.X ∧
        l ≫ e = b ≫ y ∧ l ≫ v = σ 0 := by
  intro p
  obtain ⟨A, c, b, hb, a, hcov, U, t, g, l, m, ht, hg, hw, hr, _, _, pl, pm, ql, qm⟩ :=
    exists_etale_markedPolynomialChart_section hδ hμ inferInstance inferInstance s hmeet hsm
  let d := Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A)))
  let σ (x : A) := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x))
  have closed (x : A) : IsClosedImmersion (σ x) := (evalSection_cartier x).1
  have fp (x : A) : (σ x).ker.sheaf.IsFinitePresentation := by
    exact TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
      (R := (Spec (.of (Polynomial A))).ringCatSheaf) (M := (σ x).ker.sheaf)
      (hM := (evalSection_cartier x).2.isInvertible_sheaf)
  have := fp a
  have := fp 0
  have ideal (x : A) : ((σ x).ker.sections ⊤).comap
      (Scheme.ΓSpecIso (.of (Polynomial A))).inv.hom =
        Ideal.span {Polynomial.X - Polynomial.C x} :=
    (expansionIdeal_specMap (CommRingCat.ofHom (Polynomial.evalRingHom x))).trans
      (Polynomial.ker_evalRingHom x)
  have := closed a
  have := closed 0
  have hI : δ.ker.comap t = (σ a).ker.comap g :=
    (δ.ker_eq_comap_of_isPullback_of_flat pl.flip).symm.trans
      ((σ a).ker_eq_comap_of_isPullback_of_flat ql.flip)
  have hJ : μ.ker.comap t = (σ 0).ker.comap g :=
    (μ.ker_eq_comap_of_isPullback_of_flat pm.flip).symm.trans
      ((σ 0).ker_eq_comap_of_isPullback_of_flat qm.flip)
  let i := (t ⁻¹ᵁ V).ι
  have hi : J.comap (i ≫ t) = μ.ker.comap (i ≫ t) := by
    rw [show i ≫ t = (t ∣_ V) ≫ V.ι from (morphismRestrict_ι t V).symm,
      Scheme.IdealSheafData.comap_comp, hV, Scheme.IdealSheafData.comap_comp]
  have hm : m ≫ t = b ≫ μ := pm.w
  have hm0 : m ≫ g = σ 0 := qm.w.trans (Category.id_comp _)
  have hK : ((σ a).ker.comap (σ 0)).IsEffectiveCartier := by
    rw [← hm0, Scheme.IdealSheafData.comap_comp, ← hI, ← Scheme.IdealSheafData.comap_comp,
      hm, Scheme.IdealSheafData.comap_comp]
    exact hreg.comap b
  have hproper : IsProper (projectiveBundle.projection _ (expansionSheaf _ (σ a).ker (σ 0).ker)) := by
    have h₁ := cartierDual_isFinitePresentation (evalSection_cartier a).2
    have h₂ := cartierDual_isFinitePresentation (evalSection_cartier (0 : A)).2
    have hO : (Scheme.Modules.unit (Spec (.of (Polynomial A)))).IsFinitePresentation :=
      Stacks.SheafOfModules.Site.unit_isFinitePresentation (R := (Spec (.of (Polynomial A))).ringCatSheaf)
    have hE : (expansionSheaf _ (σ a).ker (σ 0).ker).IsFinitePresentation := by
      rw [expansionSheaf_def]
      exact Scheme.Modules.isFinitePresentation_cokernel (expansionSheafMap _ (σ a).ker (σ 0).ker)
    exact projectiveBundle.isProper_projection _
  obtain ⟨j, h, hj, hp, hx, hz⟩ := forgettingCartier_shifted_chart A a (σ a).ker (σ 0).ker
    (ideal a) (by simpa only [map_zero, sub_zero] using ideal 0) (evalSection_cartier 0).2
  have hrange : Set.range m ⊆ Set.range i := by
    rintro _ ⟨w,rfl⟩
    have hw : t (m w) ∈ V := by
      change (m ≫ t) w ∈ V
      rw [hm]
      exact hsV ⟨b w,rfl⟩
    exact ⟨⟨m w, hw⟩, rfl⟩
  let m' := IsOpenImmersion.lift i m hrange
  have hm' : m' ≫ i = m := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨W, e, v, r, l, he, hv, heq, hvq, hl, hlv, _⟩ :=
    forgettingCartier_common_chart (i ≫ t) (i ≫ g) δ.ker J (σ a).ker (σ 0).ker
      (by rw [Scheme.IdealSheafData.comap_comp, hI, Scheme.IdealSheafData.comap_comp])
      (by rw [hi, Scheme.IdealSheafData.comap_comp, hJ, Scheme.IdealSheafData.comap_comp])
      m' (b ≫ y) (by rw [Category.assoc, hy, ← Category.assoc, hm', hm]) j (σ 0)
      (by
        intro u hu
        rw [← Category.assoc, hm', hm0] at hu
        simpa only [Category.id_comp] using hz (𝟙 _) (by rwa [Category.id_comp]) u
          (by rwa [Category.id_comp]))
  refine ⟨A, c, b, hb, a, hcov, hK, fun z => forgettingCartier_eval_collision pl hm ql qm z,
    _, W, i ≫ t, i ≫ g, e, v, r, l, h, inferInstance, inferInstance, he, hv,
    ?_, heq, ?_, hx, hl, hlv⟩
  · rw [Category.assoc, hw, Category.assoc]
  · rw [hvq, hp]

end HodgeAtoms.Stack
