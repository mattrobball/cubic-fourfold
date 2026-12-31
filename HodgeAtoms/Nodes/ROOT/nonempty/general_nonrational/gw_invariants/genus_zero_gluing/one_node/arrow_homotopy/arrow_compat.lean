module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Ps" => StackInGroupoids.toSchPseudofunctor

/-- If an arrow to a cotangent complex pulls back to another one over a square, it still does when the two
horizontal maps of the square are replaced by isomorphic maps. -/
theorem cotangentArrow_congr
    {X B X' B' : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'} {p : Ps X ⟶ Ps B} {p' : Ps X' ⟶ Ps B'}
    {P : RelativeDmCotangentPresentation p} {P' : RelativeDmCotangentPresentation p'}
    {M : DerivedCategory (DifferentialStackModules X)} {M' : DerivedCategory (DifferentialStackModules X')}
    {a : M ⟶ P.cotangentObject hX hB} {a' : M' ⟶ P'.cotangentObject hX' hB'}
    {g g₂ : Ps X' ⟶ Ps X} {i i₂ : Ps B' ⟶ Ps B} {e : g ≫ p ≅ p' ≫ i} (γ : g ≅ g₂) (δ : i ≅ i₂)
    (h : ∃ c : (dmStackDerivedPullback g hX hX').obj M ≅ M', c.hom ≫ a' =
      (dmStackDerivedPullback g hX hX').map a ≫
        (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e P P').val) :
    ∃ (e₂ : g₂ ≫ p ≅ p' ≫ i₂) (c : (dmStackDerivedPullback g₂ hX hX').obj M ≅ M'), c.hom ≫ a' =
      (dmStackDerivedPullback g₂ hX hX').map a ≫
        (RelativeDmCotangentDescent hX hX' hB hB' p p' g₂ i₂ e₂ P P').val := by
  obtain ⟨c, hc⟩ := h
  let e₁ : g ≫ p ≅ p' ≫ i₂ := e ≪≫ Bicategory.whiskerLeftIso p' δ
  let e₂ : g₂ ≫ p ≅ p' ≫ i₂ := (Bicategory.whiskerRightIso γ p).symm ≪≫ e₁
  have hb := relativeDmCotangentDescent_val_congr_bottom _ _ _ P P' hX hX' hB hB' (rfl :
    e ≪≫ Bicategory.whiskerLeftIso p' δ = e₁)
  have he : Bicategory.whiskerRightIso γ p ≪≫ e₂ = e₁ := by
    change _ ≪≫ (_ ≪≫ _) = _
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  have hl := relativeDmCotangentDescent_val_congr_left g i₂ e₁ P P' hX hX' hB hB' he
  let T := dmEtaleDerivedTwoMorphism hX hX' γ
  refine ⟨e₂, (T.app _).symm ≪≫ c, ?_⟩
  have hn := T.hom.naturality a
  refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq (T.app _)).mpr ?_)
  refine hc.trans ((congrArg (_ ≫ ·) (hb.trans hl.symm)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _))

/-- Let `D'` be a pullback of the obstruction theory `D` with cotangent presentation `P'`, and let `M` be
isomorphic to the complex of `D'`. Then `M` has an arrow to the cotangent complex of `P'` which is invertible
on `H⁰` and surjective on `H⁻¹` and to which the arrow of `D` pulls back. -/
theorem exists_secondArrow
    {X B X' B' : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'} {p : Ps X ⟶ Ps B} {p' : Ps X' ⟶ Ps B'}
    (D : RelativePerfectObstructionTheory (X := X) (Y := B) p hX hB)
    (D' : RelativePerfectObstructionTheory (X := X') (Y := B') p' hX' hB')
    {g : Ps X' ⟶ Ps X} {i : Ps B' ⟶ Ps B} {e : g ≫ p ≅ p' ≫ i}
    (compat : D.IsBaseChangeCompatible (X := X) (B := B) (X' := X') (B' := B') D' g i e)
    {P' : RelativeDmCotangentPresentation p'} (hP : D'.presentation = P')
    {M : DerivedCategory (DifferentialStackModules X')} (m : M ≅ DerivedCategory.Q.obj D'.resolution) :
    ∃ φ : M ⟶ P'.cotangentObject hX' hB',
      IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules X') 0).map φ) ∧
      Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X') (-1)).map φ) ∧
      ∃ c : (dmStackDerivedPullback g hX hX').obj (DerivedCategory.Q.obj D.resolution) ≅ M,
        c.hom ≫ φ = (dmStackDerivedPullback g hX hX').map D.morphism ≫
          (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e D.presentation P').val := by
  subst hP
  obtain ⟨c, hc⟩ := compat
  refine ⟨m.hom ≫ D'.morphism, ?_, ?_, c ≪≫ m.symm, ?_⟩
  · haveI := D'.isoH0
    rw [Functor.map_comp]
    infer_instance
  · haveI := D'.epiHMinus1
    rw [Functor.map_comp]
    infer_instance
  · refine (Category.assoc _ _ _).trans ((congrArg (c.hom ≫ ·) ?_).trans hc)
    exact m.inv_hom_id_assoc _

/-- Let the arrow of `D` over `X ⟶ B` pull back to `a` over `X' ⟶ B'`, let `ψ` be a second arrow with the
same ends, and let the obstruction theory `G` over `U ⟶ B'` be the restriction of `ψ` along `j`. If `ψ` and
`a` have the same pullback along `g` followed by `j`, then a pullback of `G` along `g` is a pullback of `D`. -/
theorem isBaseChangeCompatible_of_common_arrow
    {X B X' B' U Q C : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hU : IsDeligneMumford U} {hQ : IsDeligneMumford Q}
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'} {hC : IsAlgebraicStack C}
    {p : Ps X ⟶ Ps B} {p' : Ps X' ⟶ Ps B'} {q : Ps U ⟶ Ps B'} {f : Ps Q ⟶ Ps C}
    (D : RelativePerfectObstructionTheory (X := X) (Y := B) p hX hB)
    (P' : RelativeDmCotangentPresentation p')
    (G : RelativePerfectObstructionTheory (X := U) (Y := B') q hU hB')
    (F : RelativePerfectObstructionTheory (X := Q) (Y := C) f hQ hC)
    {M : DerivedCategory (DifferentialStackModules X')} (a ψ : M ⟶ P'.cotangentObject hX' hB')
    {s : Ps X' ⟶ Ps X} {i : Ps B' ⟶ Ps B} {j : Ps U ⟶ Ps X'} {g : Ps Q ⟶ Ps U} {k : Ps C ⟶ Ps B'}
    {e : s ≫ p ≅ p' ≫ i} {e₁ : j ≫ p' ≅ q ≫ 𝟙 (Ps B')} {e₂ : g ≫ q ≅ f ≫ k}
    (ha : ∃ c : (dmStackDerivedPullback s hX hX').obj (DerivedCategory.Q.obj D.resolution) ≅ M,
      c.hom ≫ a = (dmStackDerivedPullback s hX hX').map D.morphism ≫
        (RelativeDmCotangentDescent hX hX' hB hB' p p' s i e D.presentation P').val)
    (hG : ∃ c : (dmStackDerivedPullback j hX' hU).obj M ≅ DerivedCategory.Q.obj G.resolution,
      c.hom ≫ G.morphism = (dmStackDerivedPullback j hX' hU).map ψ ≫
        (RelativeDmCotangentDescent hX' hU hB' hB' p' q j (𝟙 (Ps B')) e₁ P' G.presentation).val)
    (hF : G.IsBaseChangeCompatible (X := U) (B := B') (X' := Q) (B' := C) F g k e₂)
    (h : (dmStackDerivedPullback (g ≫ j) hX' hQ).map ψ = (dmStackDerivedPullback (g ≫ j) hX' hQ).map a) :
    ∃ e₃ : (g ≫ (j ≫ s)) ≫ p ≅ f ≫ (k ≫ i),
      D.IsBaseChangeCompatible (X := X) (B := B) (X' := Q) (B' := C) F (g ≫ (j ≫ s)) (k ≫ i) e₃ := by
  obtain ⟨c, hc⟩ := cotangentArrow_paste hG hF
  rw [h] at hc
  exact cotangentArrow_congr (α_ g j s) (Bicategory.whiskerRightIso (ρ_ k) i)
    (cotangentArrow_paste ha ⟨c, hc⟩)

end HodgeAtoms.Stack
