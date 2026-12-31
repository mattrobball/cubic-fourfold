module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_sum_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stack_product

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The obstruction theory `E` on the product `P` of two stacks of stable maps, over a product `D` of
their stacks of prestable curves, is the sum of the two theories. -/
structure IsPrestableProduct {Y : SmoothProjectiveComplexVariety} {n₁ n₂ : ℕ}
    {β₁ β₂ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (T₁ : PrestableTheory Y n₁ β₁) (T₂ : PrestableTheory Y n₂ β₂)
    {P D : StackOver (Spec (.of ℂ))} (x : StackOver.Hom P (stableMapDMRealization Y n₁ β₁))
    (y : StackOver.Hom P (stableMapDMRealization Y n₂ β₂)) {hP : IsDeligneMumford P.X}
    {hD : IsAlgebraicStack D.X} (a₁ : StackOver.Hom D T₁.base) (a₂ : StackOver.Hom D T₂.base)
    (p : StackOver.Hom P D)
    (E : RelativePerfectObstructionTheory (X := P.X) (Y := D.X) p.left hP hD) : Prop where
  cartesian : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase
  atlas : ∃ a : SmoothAtlas D.X.toSchPseudofunctor, E.presentation = .ofSmoothAtlas hP hD a
  exists_sum : ∃ (e₁ : Cell(P.X, T₁.B; x.left.vcomp T₁.p, p.left.vcomp a₁.left))
    (e₂ : Cell(P.X, T₂.B; y.left.vcomp T₂.p, p.left.vcomp a₂.left))
    (i : (dmStackDerivedPullback x.left T₁.theory.hM hP).obj
          (DerivedCategory.Q.obj T₁.theory.pot.resolution) ⊞
        (dmStackDerivedPullback y.left T₂.theory.hM hP).obj
          (DerivedCategory.Q.obj T₂.theory.pot.resolution) ≅ DerivedCategory.Q.obj E.resolution),
    i.hom ≫ E.morphism = biprod.desc
      ((dmStackDerivedPullback x.left T₁.theory.hM hP).map T₁.theory.pot.morphism ≫
        (RelativeDmCotangentDescent T₁.theory.hM hP T₁.theory.hB hD T₁.p p.left x.left a₁.left e₁
          T₁.theory.pot.presentation E.presentation).val)
      ((dmStackDerivedPullback y.left T₂.theory.hM hP).map T₂.theory.pot.morphism ≫
        (RelativeDmCotangentDescent T₂.theory.hM hP T₂.theory.hB hD T₂.p p.left y.left a₂.left e₂
          T₂.theory.pot.presentation E.presentation).val)

/-- **The product of two virtual classes.** On the product of two stacks of stable maps the exterior
product of the virtual classes is the Behrend–Fantechi class of the sum of the two obstruction
theories, over the product of the stacks of prestable curves. -/
theorem exists_prestableProduct {Y : SmoothProjectiveComplexVariety} {n₁ n₂ : ℕ}
    {β₁ β₂ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (h₁ : IsSeparatedDMFiniteType (stableMapDMRealization Y n₁ β₁))
    (h₂ : IsSeparatedDMFiniteType (stableMapDMRealization Y n₂ β₂))
    {P : StackOver (Spec (.of ℂ))} (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P (stableMapDMRealization Y n₁ β₁))
    (y : StackOver.Hom P (stableMapDMRealization Y n₂ β₂))
    (xy : IsTwoCartesian x.left y.left (stableMapDMRealization Y n₁ β₁).toBase
      (stableMapDMRealization Y n₂ β₂).toBase) :
    ∃ (T₁ : PrestableTheory Y n₁ β₁) (T₂ : PrestableTheory Y n₂ β₂) (D : StackOver (Spec (.of ℂ)))
      (hD : SmoothAlgebraicStackOfDimension D ((n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3))) (a₁ : StackOver.Hom D T₁.base)
      (a₂ : StackOver.Hom D T₂.base) (p : StackOver.Hom P D)
      (E : RelativePerfectObstructionTheory (X := P.X) (Y := D.X) p.left hP.1 hD.1)
      (_ : IsPrestableProduct T₁ T₂ x y a₁ a₂ p E) (r₁ r₀ : ℕ)
      (W : BehrendFantechiConeWitness (E := E) hP hD p r₁ r₀)
      (hd : (n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3) + (r₀ : ℤ) - r₁ =
        descendantCycleDim Y n₁ (fun _ => 0) β₁ + descendantCycleDim Y n₂ (fun _ => 0) β₂),
      (bigJFixed_chow_product h₁ h₂ hP x y xy _ _).exists.choose
          (virtualFundamentalClass Y n₁ β₁ (descendantCycleDim Y n₁ (fun _ => 0) β₁))
          (virtualFundamentalClass Y n₂ β₂ (descendantCycleDim Y n₂ (fun _ => 0) β₂)) =
        rationalChowReindex hd (behrendFantechiVirtualClass hP hD p E W) := by
  obtain ⟨T₁, r, r₀, W₁, hd₁, hc₁⟩ := PrestableTheory.exists_virtualClass Y n₁ β₁ h₁
  obtain ⟨T₂, s, s₀, W₂, hd₂, hc₂⟩ := PrestableTheory.exists_virtualClass Y n₂ β₂ h₂
  obtain ⟨D, a₁, a₂, hD, uv, lift⟩ := exists_stackProduct T₁.theory.hB_dim T₂.theory.hB_dim
  obtain ⟨p, ⟨e₁⟩, ⟨e₂⟩⟩ := lift P
    (@CategoryStruct.comp _ _ P.toOver (stableMapDMRealization Y n₁ β₁).toOver T₁.base.toOver x T₁.map)
    (@CategoryStruct.comp _ _ P.toOver (stableMapDMRealization Y n₂ β₂).toOver T₂.base.toOver y T₂.map)
  obtain ⟨E, atlas, W, sum, hsum, hclass⟩ := exists_sum_virtualClass h₁ h₂ hP x y xy T₁.theory.hB_dim
    T₂.theory.hB_dim hD T₁.map T₂.map p T₁.theory.pot T₂.theory.pot W₁ W₂ a₁ a₂ uv e₁ e₂
  have hd : (n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3) + ((r₀ + s₀ : ℕ) : ℤ) - ((r + s : ℕ) : ℤ) =
      descendantCycleDim Y n₁ (fun _ => 0) β₁ + descendantCycleDim Y n₂ (fun _ => 0) β₂ := by
    rw [← hd₁, ← hd₂]
    push_cast
    ring
  refine ⟨T₁, T₂, D, hD, a₁, a₂, p, E, ⟨uv, atlas, e₁, e₂, sum, hsum⟩, r + s, r₀ + s₀, W, hd, ?_⟩
  rw [hc₁, hc₂]
  exact hclass _ _ hd₁ hd₂ hd

end HodgeAtoms.Stack
