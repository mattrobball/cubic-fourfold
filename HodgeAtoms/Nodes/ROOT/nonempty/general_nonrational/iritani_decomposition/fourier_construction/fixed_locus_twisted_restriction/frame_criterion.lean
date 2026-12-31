module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_criterion
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_local
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_independent

public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- The cone test after pullback is equivalent to local solvability in any covering family of affine conormal frames. -/
theorem bigJFixed_frame_criterion
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    {hX : IsSeparatedDMFiniteType X} {hB : SmoothAlgebraicStackOfDimension B b}
    {p : StackOver.Hom X B} {E : RelativePerfectObstructionTheory p.left hX.1 hB.1}
    {r₁ r₀ : ℕ} {M : StackFiniteLocallyFreeModule X.X}
    (T : BigJFixedConeTest hX hB p E r₁ r₀ M)
    (h : E.ConeHypotheses hX hB p r₁ r₀)
    {ι : Type 1} (F : ι → BigJFixedFrame T)
    (cover : ∀ z : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology z.base,
      ∀ (a : X.X.toSchPseudofunctor.CoGrothendieck) (θ : a ⟶ z), R θ.base →
        ∃ i : ι, Nonempty (a ⟶ (F i).c.point))
    {Z : StackInGroupoids.{0}} (g : StackInGroupoids.Hom Z X.X)
    (z : Z.toSchPseudofunctor.CoGrothendieck)
    (m : M.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj z))) :
    T.holds ((Pseudofunctor.CoGrothendieck.map g).obj z) m ↔
      ∃ R ∈ Scheme.fppfTopology z.base, ∀ (a : Z.toSchPseudofunctor.CoGrothendieck)
        (θ : a ⟶ z), R θ.base → ∃ i : ι, (F i).Solves ((Pseudofunctor.CoGrothendieck.map g).obj a)
          (M.carrier.val.map ((Pseudofunctor.CoGrothendieck.map g).map θ).op m) := by
  obtain ⟨V⟩ := bundleGeometry_totalSpaceExists X.X hX.1 r₁ M T.rank₁
  have hcoverAll : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
      ∀ ⦃S : Scheme.{0}⦄ (f : S ⟶ x.base), R f → ∃ c n w s,
        IsConormalFrame hX.1 hB.1 E.presentation T.P.differential (T.P.iso.hom ≫ E.morphism) M
          T.frameIso₁ c w s ∧ Nonempty (restrictPoint x f ⟶ c.point) :=
    fun x => exists_isConormalFrame hX.1 hB.1
      (fun T' t => ((sliceModel_baseChange p.left (Over.w p) hX.1 hX.2.2 hB.1).1 T' t).2)
      E.presentation T.P E.morphism M T.frameIso₁ x
  have hcoverF : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
      ∀ ⦃S : Scheme.{0}⦄ (f : S ⟶ x.base), R f →
        ∃ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (s : Fin n → M.carrier.val.obj (op c.point)),
          (∃ i, (F i).c = c ∧ (F i).n = n ∧ HEq (F i).w w ∧ HEq (F i).s s) ∧
            Nonempty (restrictPoint x f ⟶ c.point) := by
    intro x
    obtain ⟨R, hR, hR'⟩ := cover x
    refine ⟨R, hR, fun {_} f hf => ?_⟩
    obtain ⟨i, ⟨φ⟩⟩ := hR' (restrictPoint x f) (restrictPointMap x f) hf
    exact ⟨(F i).c, (F i).n, (F i).w, (F i).s, ⟨i, rfl, rfl, HEq.rfl, HEq.rfl⟩, ⟨φ⟩⟩
  have himpF : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
      (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
      (s : Fin n → M.carrier.val.obj (op c.point)),
      (∃ i, (F i).c = c ∧ (F i).n = n ∧ HEq (F i).w w ∧ HEq (F i).s s) →
      IsConormalFrame hX.1 hB.1 E.presentation T.P.differential (T.P.iso.hom ≫ E.morphism) M
        T.frameIso₁ c w s := by
    intro c n w s hi
    obtain ⟨i, hc, hn, hw, hs⟩ := hi
    subst hc
    subst hn
    obtain rfl := eq_of_heq hw
    obtain rfl := eq_of_heq hs
    exact (F i).good
  let Good := fun (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
      (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
      (s : Fin n → M.carrier.val.obj (op c.point)) =>
    ∃ i, (F i).c = c ∧ (F i).n = n ∧ HEq (F i).w w ∧ HEq (F i).s s
  rw [T.holds_iff]
  refine (regularSpecialization_frameIndependent hX hB p E h M T.M₀ T.δ T.P.differential
    T.P.neg_locallyFree T.P.zero_locallyFree T.P.iso _ rfl T.frameIso₀ T.frameIso₁ T.frameIsoEq V
    (fun c _ w s => IsConormalFrame hX.1 hB.1 E.presentation T.P.differential
      (T.P.iso.hom ≫ E.morphism) M T.frameIso₁ c w s) (fun _ _ _ _ hh => hh) hcoverAll
    Good himpF hcoverF _ m).trans ?_
  constructor
  · intro hS
    refine ⟨conePointSieve T.δ Good _ m, hS, fun a θ hθ => ?_⟩
    obtain ⟨c, n, w, s, ⟨i, hc, hn, hw, hs⟩, φ, hEq⟩ :=
      (conePointSieve_apply (δ := T.δ) (Good := Good) (m := m) θ.base).mp hθ
    subst hc
    subst hn
    obtain rfl := eq_of_heq hw
    obtain rfl := eq_of_heq hs
    obtain ⟨σ, hσ⟩ := exists_restrictPoint_lift
      ((Pseudofunctor.CoGrothendieck.map g).map θ) θ.base (𝟙 a.base) (Category.id_comp _)
    refine ⟨i, (BigJFixedFrame.Solves_iff (F i) _ _).mpr ⟨σ ≫ φ, ?_⟩⟩
    have hr := hEq.restrict σ
    rwa [← PresheafOfModules.map_comp_apply, ← op_comp, hσ] at hr
  · rintro ⟨R, hR, hR'⟩
    refine GrothendieckTopology.superset_covering _ ?_ hR
    intro S f hf
    obtain ⟨i, hSol⟩ := hR' (restrictPoint z f) (restrictPointMap z f) hf
    obtain ⟨φ', hEq⟩ := (BigJFixedFrame.Solves_iff (F i) _ _).mp hSol
    exact conePointSieve_of_hom (δ := T.δ) (Good := Good) (m := m)
      ((Pseudofunctor.CoGrothendieck.map g).map (restrictPointMap z f))
      (c := (F i).c) (w := (F i).w) (s := (F i).s) ⟨i, rfl, rfl, HEq.rfl, HEq.rfl⟩ hEq

end HodgeAtoms
