module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_sheaf_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_common_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.not_smooth_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_node_section_fibre
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.IntegralPushforwardCylinder

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits TauCeti TauCeti.AlgebraicGeometry

/-- Over a geometric point where the section meets a node away from the
marking divisor, the expansion sheaf has a two-dimensional fibre. -/
theorem expansionSheaf_nodalFibre {C S : Scheme.{u}} {f : C ⟶ S}
    (hf : AtWorstNodalOfRelativeDimensionOne f)
    {δ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) [hclosed : IsClosedImmersion δ]
    (J : C.IdealSheafData) [δ.ker.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    {K : Type u} [Field K] [IsAlgClosed K] (z : Spec (.of K) ⟶ S)
    [LocallyOfFinitePresentation f]
    (hn : δ (z default) ∉ f.smoothLocus) (hj : δ (z default) ∉ J.support) :
    Nonempty ((Scheme.Modules.pullback (z ≫ δ)).obj (expansionSheaf C δ.ker J) ≅
      Scheme.Modules.unit (Spec (.of K)) ⊞ Scheme.Modules.unit (Spec (.of K))) := by
  obtain ⟨A, inst, base, hb, a, b, hit, U, t, g, l, ht, hg, hw, _, hl, sq, sq'⟩ :=
    exists_etale_nodalChart_section hf hδ hclosed (z default)
  obtain ⟨s, hs⟩ := hit
  obtain ⟨y, hy⟩ :=
    Stacks.AlgebraicGeometry.exists_lift_of_etale_of_isAlgClosed base z s hs
  let σ := nodeAlgebraSectionSpec A a b
  let D := Spec (.of (NodeAlgebra A (a * b)))
  let d := Spec.map (CommRingCat.ofHom (algebraMap A (NodeAlgebra A (a * b))))
  let u := y ≫ l
  have hut : u ≫ t = z ≫ δ := by
    unfold u
    rw [Category.assoc, hl, ← Category.assoc, hy]
  have hug : u ≫ g = y ≫ σ := by
    unfold u
    rw [Category.assoc, sq'.w, Category.id_comp]
  let k : ↥(Spec (.of K)) := IsLocalRing.closedPoint K
  have hu (k : Spec (.of K)) : t (u k) = δ (z default) := by
    rw [← Scheme.Hom.comp_apply, hut, Scheme.Hom.comp_apply, Subsingleton.elim k default]
  have hns := not_smoothAt_model_of_etaleChart f d base t g hw
    (u k) (by rw [hu]; exact hn)
  rw [← Scheme.Hom.comp_apply, hug] at hns
  have hi : δ.ker.comap t = σ.ker.comap g :=
    (δ.ker_eq_comap_of_isPullback_of_flat sq.flip).symm.trans
      (σ.ker_eq_comap_of_isPullback_of_flat sq'.flip)
  let V := t ⁻¹ᵁ J.support.compl
  have hv : Set.range u ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨k, rfl⟩
    change t (u k) ∉ J.support
    rwa [hu]
  let w := IsOpenImmersion.lift V.ι u hv
  have hw' : w ≫ V.ι = u := IsOpenImmersion.lift_fac _ _ _
  have hσ := nodeSectionIdeal_isFinitePresentation A a b
  have htop := (Scheme.IdealSheafData.isEffectiveCartier_top D).isInvertible_sheaf
  have hfp := Scheme.Modules.isFinitePresentation_of_isInvertible (⊤ : D.IdealSheafData).sheaf
  let e := expansionSheaf_commonChart_pullbackIso (V.ι ≫ t) (V.ι ≫ g) w (z ≫ δ) (y ≫ σ)
    (by rw [← Category.assoc, hw', hut]) (by rw [← Category.assoc, hw', hug])
    δ.ker J σ.ker ⊤
    (by rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hi])
    (by rw [Scheme.IdealSheafData.comap_top]; exact (J.comap_eq_top_iff _).mpr V.ι_preimage_self)
  obtain ⟨c⟩ := expansionSheaf_nodeSection_fibre A a b y hns
  exact ⟨e ≪≫ c⟩

end HodgeAtoms.Stack
