module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_finite_locally_free_push_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flags
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.key_multiplicity

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_lift_virtual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flags_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_push_pull
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open CategoryTheory.Limits Finset
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A fixed functional evaluated on all the ordered matching summands
counts every ordering once. Each summand may have its own splitting atlas,
degree, and presentation of the fixed virtual class. -/
theorem bigJFixed_tuple_virtual_degree {τ : Type} [Fintype τ]
    {M : Type*} [AddCommGroup M] [Module ℚ M]
    (fixed : M) (piece : τ → M) (I : τ → Type) [∀ t, Fintype (I t)]
    (h : ∀ t, piece t = 0 ∧ IsEmpty (I t) ∨
      ∃ (B Z : StackOver S) (hB : IsSeparatedDMFiniteType B) (hZ : IsSeparatedDMFiniteType Z)
        (q : StackOver.Hom B Z) (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      ∃ R : SpaceRep q.left p,
      Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I t => 𝟙 U)) ≅ Over.mk R.toBase) ∧
      ∃ (A : StackOver S) (a : ℤ) (r₁ r₀ : ℕ) (hA : SmoothAlgebraicStackOfDimension A a)
        (z : StackOver.Hom Z A) (w : StackOver.Hom B A)
        (c : (q.left ≫ z.left : B.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅
          w.left ≫ (𝟙 A.X : StackInGroupoids.Hom A.X A.X))
        (E : RelativePerfectObstructionTheory z.left hZ.1 hA.1)
        (E' : RelativePerfectObstructionTheory w.left hB.1 hA.1),
        E.IsBaseChangeCompatible E' q.left (𝟙 A.X) c ∧
        ∃ (hE : BehrendFantechiConeWitness (E := E) hZ hA z r₁ r₀)
          (hE' : BehrendFantechiConeWitness (E := E') hB hA w r₁ r₀)
          (v : rationalChowGroup Z.X (a + r₀ - r₁) →ₗ[ℚ] M),
          fixed = v (behrendFantechiVirtualClass hZ hA z E hE) ∧
          ∀ hp : IsProperMorphismDMStacks hB hZ q,
          piece t = v (chowProperPushforward ℂ (a + r₀ - r₁) hB hZ q hp
            (behrendFantechiVirtualClass hB hA w E' hE'))) :
    ∑ t, piece t = (Fintype.card (Σ t, I t) : ℚ) • fixed := by
  rw [Fintype.card_sigma,Nat.cast_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro t _
  rcases h t with ⟨ht,he⟩ | ⟨B,Z,hB,hZ,q,U,p,hp,hs,R,hR,A,a,r₁,r₀,hA,z,w,c,E,E',hc,hE,hE',v₀,hfix,ht⟩
  · simp [ht,Fintype.card_eq_zero]
  obtain ⟨proper,flat,pure,fin⟩ := bigJFixed_flags_of_fintype hB hZ q (I t) p hp hs R hR
  have lift := (bigJFixed_flags_lift z w q (I t) p hp hs R hR c).2
  have eq := behrendFantechiVirtualClass_etaleLift (s := 0) hZ hB hA hA z w q
    (𝟙 (StackOver.toOver A)) c lift identity_isRepresentableWith_flat
    flat pure (by omega) E E' hc hE hE'
  have hd := chowProperPushforward_flatPullback_of_finiteLocallyFree hB hZ q proper flat pure
    (Fintype.card (I t)) fin _ (behrendFantechiVirtualClass hZ hA z E hE)
  have transport {l n : ℤ} (hl : l = n) (x : rationalChowGroup B.X l) :
      rationalChowReindex (X := Z.X) hl (chowProperPushforward ℂ l hB hZ q proper x) =
        chowProperPushforward ℂ n hB hZ q proper (rationalChowReindex (X := B.X) hl x) := by
    subst n
    rw [rationalChowReindex_rfl,rationalChowReindex_rfl]
  let v := a + (r₀ : ℤ) - r₁
  have tr := transport (show v + ((0 : ℕ) : ℤ) = v by omega)
    (rationalChowFlatPullback hB hZ q flat 0 pure v (behrendFantechiVirtualClass hZ hA z E hE))
  have step := tr.trans (congrArg (chowProperPushforward ℂ v hB hZ q proper) eq)
  rw [ht proper,hfix,← map_smul]
  exact congrArg v₀ (step.symm.trans hd)
end HodgeAtoms
