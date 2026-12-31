module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.flatness.scheme_step
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The 2-cells of the cube comparing the two ways from the common cover to the test scheme. -/
private theorem cover_chase {B : Type*} [Bicategory B] {P W F F₁ F₂ U Q T : B} (δ : P ⟶ W)
    (w₁ : W ⟶ F₁) (w₂ : W ⟶ U) (n₁ : F₁ ⟶ F) (a : U ⟶ F) (l : F ⟶ T) (ε : F₁ ⟶ F₂)
    (n₂ : F₂ ⟶ Q) (κ : Q ⟶ T) (π : P ⟶ U) (h₁ : w₁ ≫ n₁ ≅ w₂ ≫ a) (h₂ : δ ≫ w₂ ≅ π)
    (h₃ : ε ≫ n₂ ≫ κ ≅ n₁ ≫ l) :
    Nonempty (((((δ ≫ w₁) ≫ ε) ≫ n₂) ≫ κ) ≅ π ≫ a ≫ l) :=
  ⟨α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso (δ ≫ w₁) h₃ ≪≫ (α_ _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso δ h₁ ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso h₂ a) l ≪≫ α_ _ _ _⟩

/-- Let `E ⟶ M` and `Y ⟶ N` pull back along maps from schemes to smooth surjections of relative
dimensions `s` and `r`, and let a square `E ⟶ M ⟶ N`, `E ⟶ Y ⟶ N` commute with `E ⟶ Y` flat of
pure relative dimension `d`. Then every étale atlas of a base change of `M ⟶ N` to a scheme is
flat over that scheme of pure relative dimension `d + r - s`. -/
theorem flat_pure_of_torsor_square {E M Y N : StackInGroupoids.{u}}
    (qE : StackInGroupoids.Hom E M) (p : StackInGroupoids.Hom E Y) (y : StackInGroupoids.Hom Y N)
    (g : StackInGroupoids.Hom M N)
    (ic : @Iso (E.toSchPseudofunctor ⟶ N.toSchPseudofunctor) _ (qE ≫ g) (p ≫ y)) {d r s : ℕ}
    (hE : ∀ {B : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack B) M),
      ∃ (P : Scheme.{u}) (π : P ⟶ B) (b : StackInGroupoids.Hom (schemeStack P) E),
        Surjective π ∧ SmoothOfRelativeDimension s π ∧ IsTwoCartesian b (schemeStackMap π) qE a)
    (hY : ∀ {B : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack B) N),
      ∃ (P : Scheme.{u}) (π : P ⟶ B) (b : StackInGroupoids.Hom (schemeStack P) Y),
        Surjective π ∧ SmoothOfRelativeDimension r π ∧ IsTwoCartesian b (schemeStackMap π) y a)
    (fp : IsFlatMorphismDMStacks p) (dp : IsPureRelativeDimensionDMStacks p d)
    (lp : ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans
        Y.toSchPseudofunctor) (U : Scheme.{u})
      (a : (schemeStack U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)),
      IsRepresentableWith (HoldsViaSome @Etale) a →
      IsRepresentableWith (HoldsViaSome @Surjective) a →
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U)
        (Y := yoneda.obj T) (a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)))))
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) N) {F : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom F M) (l : StackInGroupoids.Hom F (schemeStack T))
    (hF : IsTwoCartesian f l g t) {U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) F)
    (ae : IsRepresentableWith (HoldsViaSome @Etale) a)
    (as : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (lσ : LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U)
      (Y := yoneda.obj T) (a.vcomp l)))) :
    Flat (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (a.vcomp l))) ∧
      PureRelativeDimension (d + r - s) (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U)
        (Y := yoneda.obj T) (a.vcomp l))) ∧
      (Nonempty U → s ≤ d + r) := by
  obtain ⟨Q, κ, y₀, -, hκ, sqQ⟩ := hY t
  -- the base change of `E ⟶ N` to `T`, computed over `Y`
  let F₂ := twoFibreProductStack p y₀
  let m₂ : StackInGroupoids.Hom F₂ E := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p y₀
  let n₂ : StackInGroupoids.Hom F₂ (schemeStack Q) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y₀
  have sq₂ : IsTwoCartesian m₂ n₂ p y₀ :=
    ⟨stackTwoFibreProductCartesianSquare p y₀, rfl, HEq.rfl, HEq.rfl⟩
  have o₂ : IsTwoCartesian (n₂.vcomp (schemeStackMap κ)) m₂ t (p.vcomp y) :=
    isTwoCartesian_paste_left (isTwoCartesian_swap sqQ) (isTwoCartesian_swap sq₂) rfl rfl
  -- the same base change, computed over `M`
  let F₁ := twoFibreProductStack qE f
  let m₁ : StackInGroupoids.Hom F₁ E := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qE f
  let n₁ : StackInGroupoids.Hom F₁ F := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qE f
  have sq₁ : IsTwoCartesian m₁ n₁ qE f :=
    ⟨stackTwoFibreProductCartesianSquare qE f, rfl, HEq.rfl, HEq.rfl⟩
  have o₁ : IsTwoCartesian (n₁.vcomp l) m₁ t (p.vcomp y) :=
    isTwoCartesian_of_iso_bottom ic
      (isTwoCartesian_paste_left (isTwoCartesian_swap hF) (isTwoCartesian_swap sq₁) rfl rfl)
  obtain ⟨ε, hε, -, ⟨jε, hjε⟩⟩ := exists_apex_equivalence_both_edges o₁ o₂
  obtain ⟨iε⟩ := nonempty_iso_of_modification_isIso jε hjε
  -- the cover of `F₁` by the torsor over the atlas
  let W := twoFibreProductStack n₁ a
  let w₁ : StackInGroupoids.Hom W F₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} n₁ a
  let w₂ : StackInGroupoids.Hom W (schemeStack U) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} n₁ a
  have sqW : IsTwoCartesian w₁ w₂ n₁ a :=
    ⟨stackTwoFibreProductCartesianSquare n₁ a, rfl, HEq.rfl, HEq.rfl⟩
  obtain ⟨P, π, b, sπ, hπ, sqP⟩ := hE (a.vcomp f)
  have oW : IsTwoCartesian (w₁.vcomp m₁) w₂ qE (a.vcomp f) :=
    isTwoCartesian_paste_left sq₁ sqW rfl rfl
  obtain ⟨δ, hδ, ⟨jδ, hjδ⟩, -⟩ := exists_apex_equivalence_both_edges sqP oW
  obtain ⟨iδ⟩ := nonempty_iso_of_modification_isIso jδ hjδ
  have hδ' : ∀ V, (δ.app V).toFunctor.IsEquivalence := fun V => hδ V.as
  have hε' : ∀ V, (ε.app V).toFunctor.IsEquivalence := fun V => hε V.as
  let eδ := δ.equivalenceOfIsEquivalence
  let eε := ε.equivalenceOfIsEquivalence
  let c : StackInGroupoids.Hom (schemeStack P) F₂ := (δ.vcomp w₁).vcomp ε
  have hc {R : BaseHomProperty.{u}} (h : IsRepresentableWith R a) : IsRepresentableWith R c :=
    (isRepresentableWith_vcomp_equivalence_hom_iff R eε _).mp
      ((isRepresentableWith_fst_of_isTwoCartesian sqW h).comp_equivalence eδ)
  obtain ⟨iW⟩ := sqW.twoCell
  let μ := yoneda.preimage (homOfStrongTrans (X := yoneda.obj P) (Y := yoneda.obj Q) (c.vcomp n₂))
  let σ := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T) (a.vcomp l))
  have hμ : c.vcomp n₂ = schemeStackMap μ := delta_flat_strongTrans_eq_schemeStackMap _
  have hσ : a.vcomp l = schemeStackMap σ := delta_flat_strongTrans_eq_schemeStackMap _
  have h : μ ≫ κ = π ≫ σ := by
    obtain ⟨j⟩ := cover_chase (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) δ w₁ w₂ n₁ a l
      ε n₂ (schemeStackMap κ) (schemeStackMap π) iW iδ iε
    have e₁ : schemeStackMap (μ ≫ κ) = (c.vcomp n₂).vcomp (schemeStackMap κ) := by
      rw [schemeStackMap_comp_eq, hμ]
    have e₂ : schemeStackMap (π ≫ σ) = (schemeStackMap π).vcomp (a.vcomp l) := by
      rw [schemeStackMap_comp_eq, hσ]
    exact eq_of_schemeStackMap_iso (eqToIso e₁ ≪≫ j ≪≫ eqToIso e₂.symm)
  exact flat_pure_of_smooth_square μ κ π σ h (fp Q y₀ P c (hc ae) (hc as))
    ((dp Q y₀).2 P c (hc ae) (hc as)) (lp Q y₀ P c (hc ae) (hc as)) hκ sπ hπ lσ

end HodgeAtoms.Stack
