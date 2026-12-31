module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Sites.LeftExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.yoneda_extension_finite_limits.covering_flat_implies_left_exact

/-!
# Finite-limit preservation of the Yoneda extension into a sheaf topos

If `u : C ⥤ Sheaf K (Type w)` preserves binary products and pullbacks and the
coproduct of the objects `u(c)` covers the terminal sheaf, then Mathlib's
pointwise left Kan extension of `u` along `uliftYoneda` preserves finite limits.
The missing step is Mac Lane–Moerdijk VII.9.1: a covering-flat functor into a
Grothendieck topos has a left-exact Yoneda extension.
-/

public noncomputable section

open CategoryTheory Category Limits

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {K : GrothendieckTopology D}
variable (u : C ⥤ Sheaf K (Type w))


variable [HasBinaryProducts C] [HasPullbacks C]
variable [PreservesLimitsOfShape (Discrete WalkingPair) u]
variable [PreservesLimitsOfShape WalkingCospan u]

/-- The Yoneda extension `L_u = uliftYoneda.leftKanExtension u` preserves finite
limits when `u` preserves binary products and pullbacks and the coproduct of the
`u(c)` covers the terminal sheaf. No terminal object of `C` and no topology on
`C` are assumed. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.yoneda_extension_finite_limits"]
theorem yoneda_extension_finite_limits
    [HasTerminal (Sheaf K (Type w))]
    [HasBinaryProducts (Sheaf K (Type w))]
    [HasEqualizers (Sheaf K (Type w))]
    [HasCoproduct fun c : C => u.obj c]
    [∀ (c d : C), HasCoproduct fun p : (Σ e : C, (e ⟶ c) × (e ⟶ d)) => u.obj p.1]
    [∀ {c d : C} (f g : c ⟶ d),
      HasCoproduct fun p : (Σ e : C, { h : e ⟶ c // h ≫ f = h ≫ g }) => u.obj p.1]
    [uliftYoneda.{w}.HasLeftKanExtension u]
    [Epi (Sigma.desc fun c : C => terminal.from (u.obj c))] :
    PreservesFiniteLimits (uliftYoneda.{w}.leftKanExtension u) := by
  have : HasEqualizers C :=
    hasEqualizers_of_hasPullbacks_and_binary_products (C := C)
  have : PreservesLimitsOfShape WalkingParallelPair u :=
    preservesEqualizers_of_preservesPullbacks_and_binaryProducts (G := u)
  refine yoneda_extension_preservesFiniteLimits_of_covering_flat (u := u) ?cover ?prod ?eq
  · infer_instance
  · intro c d
    have : Epi (prodComparison u c d) := inferInstance
    let fam := fun p : (Σ e : C, (e ⟶ c) × (e ⟶ d)) =>
      prod.lift (u.map p.2.1) (u.map p.2.2)
    let x : (Σ e : C, (e ⟶ c) × (e ⟶ d)) := ⟨prod c d, (prod.fst, prod.snd)⟩
    exact epi_of_epi_fac
      (show Sigma.ι (fun p : (Σ e : C, (e ⟶ c) × (e ⟶ d)) => u.obj p.1) x ≫ Sigma.desc fam =
          prodComparison u c d from
        (Sigma.ι_comp_desc fam x).trans (by dsimp [fam, x, prodComparison]))
  · intro c d f g
    have : Epi (equalizerComparison f g u) := inferInstance
    let fam := fun p : (Σ e : C, { h : e ⟶ c // h ≫ f = h ≫ g }) =>
      (equalizer.lift (u.map p.2.1) (by rw [← u.map_comp, ← u.map_comp, p.2.2]) :
        u.obj p.1 ⟶ equalizer (u.map f) (u.map g))
    let x : (Σ e : C, { h : e ⟶ c // h ≫ f = h ≫ g }) :=
      ⟨equalizer f g, ⟨equalizer.ι f g, equalizer.condition f g⟩⟩
    exact epi_of_epi_fac
      (show Sigma.ι (fun p : (Σ e : C, { h : e ⟶ c // h ≫ f = h ≫ g }) => u.obj p.1) x ≫
            Sigma.desc fam =
          equalizerComparison f g u from
        (Sigma.ι_comp_desc fam x).trans (by
          apply equalizer.hom_ext
          rw [equalizer.lift_ι, equalizerComparison_comp_π]))
