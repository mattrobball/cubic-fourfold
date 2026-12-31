module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_fibre

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

/-- A scalar times zero is zero in a bundled module. -/
theorem moduleCat_smul_zero {R : RingCat.{0}} (M : ModuleCat.{0} R) (r : R) : r • (0 : M) = 0 := smul_zero r

/-- A zero scalar times an element of a bundled module is zero. -/
theorem moduleCat_zero_smul {R : RingCat.{0}} (M : ModuleCat.{0} R) (r : R) (h : r = 0) (m : M) :
    r • m = 0 := by
  rw [h, zero_smul]

/-- The value of the zero section of the conormal module at a point of the normal cone is zero. -/
theorem normalConeSectionValue_zero {U P : Scheme.{0}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    (T : Over U) (ν : T ⟶ Over.mk i.normalConeToBase) :
    normalConeSectionValue i T ν 0 = 0 := by
  rw [normalConeSectionValue_def, conePointSectionValue_eq, map_zero]
  exact map_zero _

/-- Two sections of a sum of bundles agree when their components agree. -/
theorem stackFiniteLocallyFree_biprod_section_eq_iff {M N : StackFiniteLocallyFreeModule X}
    {x : X.toSchPseudofunctor.CoGrothendieck}
    (a b : (stackFiniteLocallyFree_biprod M N).carrier.val.obj (op x)) :
    a = b ↔ (stackFiniteLocallyFree_biprod_fst M N).val.app (op x) a =
        (stackFiniteLocallyFree_biprod_fst M N).val.app (op x) b ∧
      (stackFiniteLocallyFree_biprod_snd M N).val.app (op x) a =
        (stackFiniteLocallyFree_biprod_snd M N).val.app (op x) b := by
  obtain ⟨e, h1, h2, -⟩ := stackFiniteLocallyFree_biprod_sections_equiv M N
  rw [← h1, ← h1, ← h2, ← h2, ← Prod.ext_iff, (e (op x)).apply_eq_iff_eq]

/-- A map of bundles sends the right hand side of the equation of the cone to that of the images. -/
theorem coneEquation_rhs_map {M N : StackFiniteLocallyFreeModule X} (g : M.carrier ⟶ N.carrier)
    {n : ℕ} {x y : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ y)
    (v : Fin n → (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
        X.isGroupoid)).obj.obj (op x))
    (s : Fin n → M.carrier.val.obj (op y)) (m : M.carrier.val.obj (op x)) :
    g.val.app (op x) (-(∑ k, v k • (show M.carrier.val.obj (op x) from M.carrier.val.map φ.op (s k))) - m) =
      -(∑ k, v k • (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op (g.val.app (op y) (s k)))) -
        g.val.app (op x) m := by
  rw [map_sub, map_neg, map_sum]
  refine congrArg (fun t => -t - g.val.app (op x) m) (Finset.sum_congr rfl fun k _ => ?_)
  refine (map_smul (g.val.app (op x)).hom (v k) _).trans ?_
  exact congrArg (fun t : N.carrier.val.obj (op x) => v k • t)
    (PresheafOfModules.naturality_apply g.val φ.op (s k))

/-- Add to a frame of the cone equation sections of a second bundle with zero conormal values. The
equation for the sum of the bundles is the equation for the first component together with the vanishing
of the second. -/
theorem conePointEquationAt_append_zero {N₀ M N : StackFiniteLocallyFreeModule X}
    {δ : N₀.carrier ⟶ M.carrier} {δ' : N₀.carrier ⟶ (stackFiniteLocallyFree_biprod M N).carrier}
    (h1 : δ' ≫ stackFiniteLocallyFree_biprod_fst M N = δ)
    (h2 : δ' ≫ stackFiniteLocallyFree_biprod_snd M N = 0)
    (c : RelativeConeEmbeddingChart p) {l r : ℕ}
    (w : letI := c.isClosedImmersion; Fin l → Γ(c.i.conormal.obj, ⊤))
    (s : Fin l → M.carrier.val.obj (op c.point)) (t : Fin r → N.carrier.val.obj (op c.point))
    (s' : Fin (l + r) → (stackFiniteLocallyFree_biprod M N).carrier.val.obj (op c.point))
    (hs1 : ∀ k, (stackFiniteLocallyFree_biprod_fst M N).val.app (op c.point) (s' k) =
      Fin.append s (fun _ : Fin r => 0) k)
    (hs2 : ∀ k, (stackFiniteLocallyFree_biprod_snd M N).val.app (op c.point) (s' k) =
      Fin.append (fun _ : Fin l => 0) t k)
    {x : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ c.point)
    (m : (stackFiniteLocallyFree_biprod M N).carrier.val.obj (op x)) :
    letI := c.isClosedImmersion
    ConePointEquationAt c (Fin.append w (fun _ : Fin r => (0 : Γ(c.i.conormal.obj, ⊤)))) δ' s' φ m ↔
      ConePointEquationAt c w δ s φ ((stackFiniteLocallyFree_biprod_fst M N).val.app (op x) m) ∧
        (stackFiniteLocallyFree_biprod_snd M N).val.app (op x) m = 0 := by
  letI := c.isClosedImmersion
  subst h1
  have e2 : ∀ a : N₀.carrier.val.obj (op x),
      (stackFiniteLocallyFree_biprod_snd M N).val.app (op x) (δ'.val.app (op x) a) = 0 := fun a =>
    congrArg (fun g : N₀.carrier ⟶ N.carrier => g.val.app (op x) a) h2
  have key : ∀ (ν : Over.mk (c.pointBase φ) ⟶ Over.mk c.i.normalConeToBase) (a : N₀.carrier.val.obj (op x)),
      δ'.val.app (op x) a = -(∑ k, (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
          X.isGroupoid)).obj.obj (op x) from normalConeSectionValue c.i (Over.mk (c.pointBase φ)) ν
            (Fin.append w (fun _ : Fin r => (0 : Γ(c.i.conormal.obj, ⊤))) k)) •
          (show (stackFiniteLocallyFree_biprod M N).carrier.val.obj (op x) from
            (stackFiniteLocallyFree_biprod M N).carrier.val.map φ.op (s' k))) - m ↔
      (δ' ≫ stackFiniteLocallyFree_biprod_fst M N).val.app (op x) a =
        -(∑ k, (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
          X.isGroupoid)).obj.obj (op x) from normalConeSectionValue c.i (Over.mk (c.pointBase φ)) ν (w k)) •
          (show M.carrier.val.obj (op x) from M.carrier.val.map φ.op (s k))) -
            (stackFiniteLocallyFree_biprod_fst M N).val.app (op x) m ∧
        (stackFiniteLocallyFree_biprod_snd M N).val.app (op x) m = 0 := by
    intro ν a
    rw [stackFiniteLocallyFree_biprod_section_eq_iff, coneEquation_rhs_map, coneEquation_rhs_map, e2]
    refine and_congr (Eq.congr rfl ?_) ?_
    · refine congrArg (fun t => -t - (stackFiniteLocallyFree_biprod_fst M N).val.app (op x) m) ?_
      rw [Fin.sum_univ_add]
      simp only [hs1, Fin.append_left, Fin.append_right, map_zero]
      refine (congrArg₂ (· + ·) rfl (Finset.sum_eq_zero fun k _ =>
        moduleCat_smul_zero (M.carrier.val.obj (op x)) _)).trans (add_zero _)
    · rw [Fin.sum_univ_add]
      simp only [hs2, Fin.append_left, Fin.append_right, map_zero, normalConeSectionValue_zero]
      have h0 : ∀ b : N.carrier.val.obj (op x), (0 : N.carrier.val.obj (op x)) = -(0 + 0) - b ↔ b = 0 := by
        intro b
        rw [add_zero, neg_zero, zero_sub, eq_comm, neg_eq_zero]
      refine Iff.trans (Eq.congr rfl ?_) (h0 _)
      refine congrArg (fun t => -t - (stackFiniteLocallyFree_biprod_snd M N).val.app (op x) m) ?_
      exact congrArg₂ (· + ·) (Finset.sum_eq_zero fun k _ => moduleCat_smul_zero (N.carrier.val.obj (op x)) _)
        (Finset.sum_eq_zero fun k _ => moduleCat_zero_smul (N.carrier.val.obj (op x)) _ rfl _)
  rw [conePointEquationAt_iff, conePointEquationAt_iff]
  constructor
  · rintro ⟨ν, a, h⟩
    exact ⟨⟨ν, a, ((key ν a).mp h).1⟩, ((key ν a).mp h).2⟩
  · rintro ⟨⟨ν, a, h⟩, h'⟩
    exact ⟨ν, a, (key ν a).mpr ⟨h, h'⟩⟩

end HodgeAtoms.Stack
