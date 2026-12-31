module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.rational_cap_two
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.iso
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.tensor_product
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.proper_projection
import HodgeAtoms.Nodes.«def».chow.cycle_eq_sum_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical

namespace HodgeAtoms

section Defs

variable (Y : Over (Spec (CommRingCat.of ℂ)))
  [AlgebraicGeometry.IsIntegral Y.left] [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
  [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
  (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
  [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
  (L : InvertibleSheaf Y.left) (m : ℕ)

/-- The rational cycle class of an integral Chow class. -/
noncomputable def integralCycleClass (m : ℕ) : ChowGroup Y.left (m : ℤ) →+
    AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint Y)) (2 * m) :=
  (show TensorProduct ℤ ℚ (ChowGroup Y.left (m : ℤ)) →ₗ[ℚ]
      AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint Y)) (2 * m) from
    projectiveCycleClass Y (m : ℤ)).toAddMonoidHom.comp
      (TensorProduct.mk ℤ ℚ (ChowGroup Y.left (m : ℤ)) 1).toAddMonoidHom

omit [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)] in
theorem integralCycleClass_apply (m : ℕ) (a : ChowGroup Y.left (m : ℤ)) :
    integralCycleClass Y m a = projectiveCycleClass Y (m : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] a) := (rfl)

/-- The divisor operator of an invertible sheaf on Chow groups of natural degree. -/
noncomputable def chernCapNat : ChowGroup Y.left ((m + 1 : ℕ) : ℤ) →+ ChowGroup Y.left (m : ℤ) :=
  haveI := L.property
  HodgeAtoms.Chow.ChowGroup.chernCap ℂ L.obj (n := (m : ℤ))

omit [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom] [T2Space (ComplexPoint Y)]
  [SecondCountableTopology (ComplexPoint Y)] in
theorem chernCapNat_apply (a : ChowGroup Y.left ((m + 1 : ℕ) : ℤ)) :
    haveI := L.property
    chernCapNat Y L m a = HodgeAtoms.Chow.ChowGroup.chernCap ℂ L.obj (n := (m : ℤ)) a := (rfl)

/-- The cycle class turns the divisor operator of `L` on `a` into the cap product with the first
Chern class of `L`. -/
def ChernCapCompatible (a : ChowGroup Y.left ((m + 1 : ℕ) : ℤ)) : Prop :=
  integralCycleClass Y m (chernCapNat Y L m a) =
    rationalCapTwo _ m (algebraicLineBundleFirstChernClass Y d L) (integralCycleClass Y (m + 1) a)

theorem chernCapCompatible_iff (a : ChowGroup Y.left ((m + 1 : ℕ) : ℤ)) :
    ChernCapCompatible Y d L m a ↔ integralCycleClass Y m (chernCapNat Y L m a) =
      rationalCapTwo _ m (algebraicLineBundleFirstChernClass Y d L)
        (integralCycleClass Y (m + 1) a) := Iff.rfl

end Defs

section Lemmas

variable {Y : Over (Spec (CommRingCat.of ℂ))}
  [AlgebraicGeometry.IsIntegral Y.left] [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
  [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
  {d : ℕ} [SmoothOfRelativeDimension d Y.hom]
  [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
  {L M : InvertibleSheaf Y.left} {m : ℕ}

theorem ChernCapCompatible.of_sum {ι : Type*} (s : Finset ι) (n : ι → ℤ)
    (a : ι → ChowGroup Y.left ((m + 1 : ℕ) : ℤ))
    (h : ∀ i ∈ s, ChernCapCompatible Y d L m (a i)) :
    ChernCapCompatible Y d L m (∑ i ∈ s, n i • a i) := by
  rw [chernCapCompatible_iff]
  simp only [map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i hi => congrArg (n i • ·) ((chernCapCompatible_iff ..).mp (h i hi))

/-- It is enough to check the classes of integral closed subvarieties. -/
theorem ChernCapCompatible.of_points [CompactSpace Y.left]
    (h : ∀ (x : Y.left) (hx : x ∈ pointsOfDimension Y.left ((m + 1 : ℕ) : ℤ)),
      ChernCapCompatible Y d L m
        (cycleClass ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩))
    (a : ChowGroup Y.left ((m + 1 : ℕ) : ℤ)) : ChernCapCompatible Y d L m a := by
  obtain ⟨γ, rfl⟩ := cycleClass_surjective a
  obtain ⟨s, hs, hγ⟩ := HodgeAtoms.Chow.cyclesOfDimension_eq_sum_single γ
  have hc : cycleClass γ = ∑ x ∈ s.attach, γ.val x.1 • cycleClass
      ⟨Function.locallyFinsuppWithin.single x.1 (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension (hs x.1 x.2)⟩ := by
    conv_lhs => rw [hγ]
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => map_zsmul _ _ _
  rw [hc]
  exact ChernCapCompatible.of_sum _ _ _ fun x _ => h x.1 (hs x.1 x.2)

omit [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom] [T2Space (ComplexPoint Y)]
  [SecondCountableTopology (ComplexPoint Y)] in
private theorem chernCapNat_tensor (a : ChowGroup Y.left ((m + 1 : ℕ) : ℤ)) :
    chernCapNat Y (L.tensorProduct M) m a = chernCapNat Y L m a + chernCapNat Y M m a :=
  HodgeAtoms.Chow.ChowGroup.chernCap_tensorProduct ℂ L M (n := (m : ℤ)) a

/-- Cancellation: compatibility for `L ⊗ M` and `M` gives it for `L`. -/
theorem ChernCapCompatible.of_tensor {a : ChowGroup Y.left ((m + 1 : ℕ) : ℤ)}
    (h : ChernCapCompatible Y d (L.tensorProduct M) m a) (hM : ChernCapCompatible Y d M m a) :
    ChernCapCompatible Y d L m a := by
  rw [chernCapCompatible_iff] at h hM ⊢
  rw [chernCapNat_tensor, map_add, algebraicLineBundleFirstChernClass_tensor, rationalCapTwo_add,
    hM] at h
  exact add_right_cancel h

/-- Compatibility depends only on the isomorphism class of the sheaf. -/
theorem ChernCapCompatible.of_iso (e : Nonempty (L.obj ≅ M.obj))
    {a : ChowGroup Y.left ((m + 1 : ℕ) : ℤ)} (h : ChernCapCompatible Y d L m a) :
    ChernCapCompatible Y d M m a := by
  have hc : chernCapNat Y L m a = chernCapNat Y M m a := by
    have := L.property
    have := M.property
    exact HodgeAtoms.Chow.ChowGroup.chernCap_iso ℂ L.obj M.obj e.some (n := (m : ℤ)) a
  rw [chernCapCompatible_iff] at h ⊢
  rwa [← hc, ← algebraicLineBundleFirstChernClass_of_iso Y d e]

variable {Z : Over (Spec (CommRingCat.of ℂ))}
  [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
  [LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of ℂ))]
  {e : ℕ} [SmoothOfRelativeDimension e Z.hom]
  [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]

omit [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
  [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)] in
/-- The rational cycle class commutes with proper pushforward. -/
theorem integralCycleClass_map (g : Z ⟶ Y) [IsProper g.left] (n : ℕ)
    (a : ChowGroup Z.left (n : ℤ)) :
    integralCycleClass Y n (HodgeAtoms.Chow.ChowGroup.map ℂ g.left a) =
      AlgebraicTopology.Singular.homologyMap ℚ (2 * n) (complexAnalytification.map g)
        (integralCycleClass Z n a) := by
  have h := (Classical.choose_spec rationalEquivalenceAndProperPushforward Z Y n g 1 a).1
  rw [one_smul] at h
  rw [integralCycleClass_apply, integralCycleClass_apply, projectiveCycleClass_ofNat,
    projectiveCycleClass_ofNat]
  exact h

omit [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom] [T2Space (ComplexPoint Y)]
  [SecondCountableTopology (ComplexPoint Y)] [AlgebraicGeometry.IsIntegral Z.left]
  [IsProjective Z.hom] [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)] in
private theorem chernCapNat_map (g : Z ⟶ Y) [IsProper g.left]
    (a : ChowGroup Z.left ((m + 1 : ℕ) : ℤ)) :
    chernCapNat Y L m (HodgeAtoms.Chow.ChowGroup.map ℂ g.left a) =
      HodgeAtoms.Chow.ChowGroup.map ℂ g.left
        (chernCapNat Z ((InvertibleSheaf.pullback g.left).obj L) m a) := by
  have := L.property
  obtain ⟨α, rfl⟩ := cycleClass_surjective a
  rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass]
  exact ((HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass ℂ L.obj (n := (m : ℤ)) _).trans
    (HodgeAtoms.Chow.FirstChernCapCommute.properChowPushforward_cyclesChernCap_pullback ℂ g.left
      L.obj (n := (m : ℤ)) α).symm).trans
    (congrArg _ (HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass ℂ
      ((Scheme.Modules.pullback g.left).obj L.obj) (n := (m : ℤ)) α).symm)

/-- **Projection formula**: compatibility is preserved by proper pushforward. -/
theorem ChernCapCompatible.map (g : Z ⟶ Y) [IsProper g.left]
    {a : ChowGroup Z.left ((m + 1 : ℕ) : ℤ)}
    (h : ChernCapCompatible Z e ((InvertibleSheaf.pullback g.left).obj L) m a) :
    ChernCapCompatible Y d L m (HodgeAtoms.Chow.ChowGroup.map ℂ g.left a) := by
  rw [chernCapCompatible_iff] at h ⊢
  rw [chernCapNat_map, integralCycleClass_map, h, integralCycleClass_map,
    ← algebraicLineBundleFirstChernClass_pullback Z Y e d g L]
  exact homologyMap_rationalCapTwo _ m _ _

end Lemmas

end HodgeAtoms
