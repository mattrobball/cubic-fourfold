module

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

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- At a collision with a smooth marking the expansion has a nodal étale chart
covering the entire inverse image of the collision point. -/
theorem expansionSheaf_markedEtaleChart {C S : Scheme.{u}} {f : C ⟶ S}
    [PrestableFamily f] {δ μ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) (hμ : μ ≫ f = 𝟙 S)
    [IsClosedImmersion δ] [IsClosedImmersion μ] [δ.ker.sheaf.IsFinitePresentation]
    (J : C.IdealSheafData) [J.sheaf.IsFinitePresentation]
    (s : S) (hmeet : δ s = μ s) (hsm : δ s ∈ f.smoothLocus)
    (V : C.Opens) (hsV : δ s ∈ V) (hV : J.comap V.ι = μ.ker.comap V.ι) :
    let p := projectiveBundle.projection C (expansionSheaf C δ.ker J)
    ∃ (W : Scheme.{u}) (e : W ⟶ projectiveBundle C (expansionSheaf C δ.ker J)),
      Etale e ∧ (∀ x, p x = δ s → x ∈ Set.range e) ∧
      AtWorstNodalOfRelativeDimensionOne (e ≫ p ≫ f) := by
  obtain ⟨A, c, b, hb, a, _, U, t, g, l, m, ht, hg, hw, hr, _, _, pl, pm, ql, qm⟩ :=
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
  have hn := expansionSheaf_mark_atWorstNodal A a (σ a).ker (σ 0).ker (ideal a)
    (by simpa only [map_zero, sub_zero] using ideal 0)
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
  obtain ⟨W, e, v, he, hcov, hv, hnod⟩ := expansionSheaf_etaleModel f d b
    (i ≫ t) (i ≫ g) (by rw [Category.assoc, hw, Category.assoc])
    δ.ker J (σ a).ker (σ 0).ker
    (by rw [Scheme.IdealSheafData.comap_comp, hI, Scheme.IdealSheafData.comap_comp])
    (by rw [hi, Scheme.IdealSheafData.comap_comp, hJ, Scheme.IdealSheafData.comap_comp]) hn
  refine ⟨W, e, he, ?_, ?_⟩
  · intro x hx
    rw [hcov, Set.mem_preimage, hx]
    obtain ⟨u, hu⟩ := hr
    exact ⟨⟨u, show t u ∈ V from hu.symm ▸ hsV⟩, hu⟩
  · rw [hv]
    exact atWorstNodal_postcomp_etale hnod b

end HodgeAtoms.Stack
