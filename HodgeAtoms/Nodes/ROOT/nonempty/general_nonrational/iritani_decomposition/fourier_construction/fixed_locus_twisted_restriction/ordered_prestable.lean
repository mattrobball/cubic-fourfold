module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prestable_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flags_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_lift_virtual
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- On a split cover the projected source triangle computes the flat
pullback of the fixed virtual class, including for Artin prestable bases. -/
theorem bigJFixed_ordered_prestable
    {K : Type} [Field K] {S : Scheme.{0}}
    (u : StackInGroupoids.Hom (schemeStack S) (schemeStack (Spec (CommRingCat.of K))))
    {X C : StackOver (Spec (CommRingCat.of K))} {b c : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack S, u⟩ b)
    (hC : SmoothAlgebraicStackOfDimension C c)
    (p : StackOver.Hom X ⟨schemeStack S, u⟩)
    (g : StackOver.Hom X C) (h : StackOver.Hom C ⟨schemeStack S, u⟩)
    (hSm : IsSmoothOver ⟨C.X, h.left⟩)
    (hf : p.left = g.left.vcomp h.left)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := schemeStack S) p.left hX.1 hB.1)
    (HE : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (R : RelativePerfectObstructionTheory (X := X.X) (Y := C.X) g.left hX.1 hC.1)
    (H : BehrendFantechiConeWitness hX hC g R s₁ s₀)
    (T : StackCotangentTransitivityForComposite (X := X.X) (B := C.X) (S := schemeStack S)
      g.left h.left hX.1 hC.1 hB.1 R.presentation (hf ▸ E.presentation))
    {Y : StackOver (Spec (CommRingCat.of K))} (hY : IsSeparatedDMFiniteType Y)
    (z : StackOver.Hom Y ⟨schemeStack S, u⟩) (l : StackOver.Hom X Y)
    (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) Y.X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (rep : SpaceRep l.left v)
    (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk rep.toBase))
    (e : (l.left ≫ z.left : X.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S) : StackInGroupoids.Hom (schemeStack S) (schemeStack S)))
    (G : RelativePerfectObstructionTheory z.left hY.1 hB.1)
    (HG : BehrendFantechiConeWitness hY hB z G r₁ r₀)
    (hc : G.IsBaseChangeCompatible E l.left (𝟙 (schemeStack S)) e)
    (flat : IsFlatMorphismDMStacks l.left) (pure : IsPureRelativeDimensionDMStacks l.left 0)
    {U M Z : D[X.X]} {a : U ⟶ M} {d : M ⟶ Z} {δ : Z ⟶ U⟦(1 : ℤ)⟧}
    (tri : Triangle.mk a d δ ∈ distTriang _)
    (P : Retract (DerivedCategory.Q.obj E.resolution) U)
    (L : Retract (DerivedCategory.Q.obj R.resolution) M)
    (N : Retract (T.pullback⟦(1 : ℤ)⟧) Z)
    (ha : a ≫ L.r ≫ L.i = P.r ≫ P.i ≫ a)
    (hb : d ≫ N.r ≫ N.i = L.r ≫ L.i ≫ d)
    (hδ : δ ≫ P.r⟦(1 : ℤ)⟧' ≫ P.i⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ δ)
    (hm : L.i ≫ d ≫ N.r = R.morphism ≫ T.transitivity)
    (hd : c + (s₀ : ℤ) - s₁ = b + (r₀ : ℤ) - r₁) :
    rationalChowReindex (X := X.X) hd (behrendFantechiVirtualClass hX hC g R H) =
      rationalChowReindex (X := X.X) (show b + (r₀ : ℤ) - r₁ + ((0 : ℕ) : ℤ) = b + r₀ - r₁ by omega)
        (rationalChowFlatPullback hX hY l flat 0 pure _ (behrendFantechiVirtualClass hY hB z G HG)) := by
  have ht := bigJFixed_retract_triangle tri P L N ha hb hδ
  rw [hm] at ht
  have lift := (bigJFixed_flags_lift z p l I v hv hs rep split e).2
  exact (bigJFixed_prestable_class u hX hB hC p g h hSm hf E HE R H T _ _ ht hd).trans
    (behrendFantechiVirtualClass_etaleLift (s := 0) hY hX hB hB z p l
      (𝟙 (StackOver.toOver ⟨schemeStack S, u⟩)) e lift identity_isRepresentableWith_flat flat pure
      (by omega) G E hc HG HE).symm

end HodgeAtoms.Stack
