module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.transfer_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.comparison_elim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support.square_extra
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Retain universality when extracting an extra predicate from a stable map square. -/
theorem bigJFixed_universal_elim {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {P : ∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B → StackInGroupoids.Hom C B → Prop}
    {R : Prop} (h : stableMapUniversalSquareWith Y n β (some P))
    (k : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B), P p q →
      (∀ U : ∀ {D E : StackInGroupoids.{0}}, StackInGroupoids.Hom
        (stableMapDMRealization Y n β).X D → StackInGroupoids.Hom E D → Prop,
        U p q → stableMapUniversalSquareWith Y n β (some U)) → R) : R := by
  have hc := stableMapUniversalSquareWith_transfer_of_extra
    (Q := fun {_ _} p q _ _ _ => P p q)
    (fun _ _ _ _ _ hp _ _ _ _ _ _ _ _ _ => hp) h
  by_contra hn
  have he := stableMapUniversalSquareWith_elimComparison (Q := fun {_ _} _ _ => False)
    hc (fun p q _ _ _ hp hu => hn (k p q hp hu))
  exact stableMapUniversalSquareWith_extra_elim _ he (fun _ _ h => h)

seal stableMapDMRealization TauCeti.Stack.twoFiberProduct.fst TauCeti.Stack.twoFiberProduct.snd in
set_option cleanup.letToHave false in
/-- Choose the prestable theory from the very square that realizes the virtual
class, keeping the cone witness and its degree support together. -/
theorem bigJFixed_prestable_ranked (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let M := stableMapDMRealization Y n β
    let hM := stableMapDMRealization_dm Y n β
    ∃ (A : PrestableTheory Y n β) (h : _),
      let k : StackOver.Hom M A.base := StackOver.Hom.mk' A.p h
      ∃ (hD : SmoothAlgebraicStackOfDimension A.base ((n : ℤ) - 3))
        (r₁ r₀ : ℕ) (J : BehrendFantechiConeWitness (E := A.theory.pot) hM hD k r₁ r₀),
        gwVirtualDimension Y n β = ((n : ℤ) - 3) + (r₀ : ℤ) - r₁ ∧
        virtualFundamentalClass Y n β (((n : ℤ) - 3) + (r₀ : ℤ) - r₁) =
          behrendFantechiVirtualClass hM hD k A.theory.pot J ∧
        ∀ l, l ≠ ((n : ℤ) - 3) + (r₀ : ℤ) - r₁ → virtualFundamentalClass Y n β l = 0 := by
  intro M hM
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  let : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  have h : StableMapVirtualClassWithDegree.{0, 0} Y hd.choose n β
      (virtualFundamentalClass Y n β) :=
    (expectedDimensionAndChowDegree.{0, 0} Y hd.choose n β).choose_spec
  rw [StableMapVirtualClassWithDegree_eq] at h
  change stableMapUniversalSquareWith Y n β (some (fun {_B _C} p q =>
    IsVirtualFundamentalClassOnSlice Y hd.choose n β (stableMapDMRealization Y n β) p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
      (twoFibreProductComm p q) (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
      (virtualFundamentalClass Y n β))) at h
  refine bigJFixed_universal_elim h fun {B C} p q hP hu => ?_
  refine Exists.elim ( bigJFixed_central_slice Y hd.choose n β _
    (stableMapDMRealization_dm Y n β) p q _ _ _ _ _ hP) fun D hd₀ => ?_
  let A : PrestableTheory Y n β :=
    { B := B, C := C, p := p, q := q, theory := D, universal := hu }
  let w := fun T (x : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj (.mk (Opposite.op T))) =>
    (congrArg (fun f : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B =>
      (⟨B,D.b⟩ : StackOver (Spec (CommRingCat.of ℂ))).str ((f.app (.mk (Opposite.op T))).toFunctor.obj x))
      D.hpOver.symm).trans (StackOver.Hom.str_app D.pOver T x)
  exact ⟨A, w, D.hB_dim, hd₀⟩

seal stableMapDMRealization TauCeti.Stack.twoFiberProduct.fst TauCeti.Stack.twoFiberProduct.snd in
set_option cleanup.letToHave false in
/-- Choose the prestable theory from the very square that realizes the virtual
class, keeping the cone witness and its degree support together. -/
theorem bigJFixed_prestable_central (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let M := stableMapDMRealization Y n β
    let hM := stableMapDMRealization_dm Y n β
    ∃ (A : PrestableTheory Y n β) (h : _),
      let k : StackOver.Hom M A.base := StackOver.Hom.mk' A.p h
      ∃ (hD : SmoothAlgebraicStackOfDimension A.base ((n : ℤ) - 3))
        (r₁ r₀ : ℕ) (J : BehrendFantechiConeWitness (E := A.theory.pot) hM hD k r₁ r₀),
        virtualFundamentalClass Y n β (((n : ℤ) - 3) + (r₀ : ℤ) - r₁) =
          behrendFantechiVirtualClass hM hD k A.theory.pot J ∧
        ∀ l, l ≠ ((n : ℤ) - 3) + (r₀ : ℤ) - r₁ → virtualFundamentalClass Y n β l = 0 := by
  obtain ⟨A,h,hD,r₁,r₀,J,_,hv,hs⟩ := bigJFixed_prestable_ranked Y n β
  exact ⟨A,h,hD,r₁,r₀,J,hv,hs⟩

end HodgeAtoms.Stack
