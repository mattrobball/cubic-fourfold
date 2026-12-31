module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_good_quotient
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange

/-!
# The quotient of an open subscheme over a chart of the quotient
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- An equivariant morphism whose image lies in that of an equivariant open immersion lifts to an
equivariant morphism. -/
theorem exists_modHom_lift_of_range_subset {S : Scheme.{0}} (G : Over S) [GrpObj G]
    {V V' W : Over S} [ModObj G V] [ModObj G V'] [ModObj G W] (i : V ⟶ W) [IsModHom G i]
    [IsOpenImmersion i.left] (k : V' ⟶ W) [IsModHom G k]
    (h : Set.range k.left ⊆ Set.range i.left) : ∃ f : V' ⟶ V, IsModHom G f ∧ f ≫ i = k := by
  have h1 : IsOpenImmersion.lift i.left k.left h ≫ i.left = k.left := IsOpenImmersion.lift_fac _ _ _
  let f : V' ⟶ V := Over.homMk (IsOpenImmersion.lift i.left k.left h) (by
    rw [← Over.w i, ← Category.assoc, h1, Over.w k])
  have hf : f ≫ i = k := Over.OverMorphism.ext h1
  have hmonoi : Mono i := Over.mono_of_mono_left _
  refine ⟨f, ?_, hf⟩
  rw [TauCeti.isModHom_iff_map_smul]
  intro T t y
  rw [← cancel_mono i, Category.assoc, hf, IsModHom.map_smul, IsModHom.map_smul, Category.assoc, hf]

/-- Let `q : X ⟶ Q` be a morphism from a scheme with an action of `G`, let the equivariant open
subscheme `V` be the preimage of the open subscheme `QV` of `Q`, and let the equivariant open
subscheme `E` have the good quotient `P` over `Q`. Then the intersection `V'` of `V` and `E` has a
good quotient `P'`, which is the preimage of `QV` in `P`. -/
theorem exists_quotient_over_chart {S : Scheme.{0}} (G : Over S) [GrpObj G]
    {X Q V QV E P : Over S} [ModObj G X] [ModObj G V] [actE : ModObj G E] {q : X ⟶ Q} {i : V ⟶ X}
    [IsModHom G i] [IsOpenImmersion i.left] {j : QV ⟶ Q} [IsOpenImmersion j.left] {π : V ⟶ QV}
    (hsq : IsPullback i.left π.left q.left j.left) (e : E ⟶ X) [IsModHom G e]
    [IsOpenImmersion e.left] (p : E ⟶ P) (hp : actE.smul ≫ p = snd G E ≫ p)
    (hgood : affineGoodQuotient G E P actE p hp) (r : P ⟶ Q) (hr : p ≫ r = e ≫ q) :
    ∃ (V' P' : Over S) (actV' : ModObj G V') (p' : V' ⟶ P')
      (hp' : actV'.smul ≫ p' = snd G V' ≫ p') (i' : V' ⟶ V) (e' : V' ⟶ E) (a : P' ⟶ QV)
      (k : P' ⟶ P), affineGoodQuotient G V' P' actV' p' hp' ∧ IsModHom G i' ∧
      IsOpenImmersion i'.left ∧ IsOpenImmersion k.left ∧ IsPullback k.left a.left r.left j.left ∧
      p' ≫ a = i' ≫ π ∧ p' ≫ k = e' ≫ p ∧ e' ≫ e = i' ≫ i ∧
      ∀ z, z ∈ Set.range i'.left ↔ i.left z ∈ Set.range e.left := by
  have hrange : i.left.opensRange = q.left ⁻¹ᵁ j.left.opensRange :=
    Stacks.Cech.opensRange_eq_preimage_of_isPullback hsq.flip
  have hrq : ∀ x, r.left (p.left x) = q.left (e.left x) := fun x => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← Over.comp_left, hr]
  let O : P.left.Opens := r.left ⁻¹ᵁ j.left.opensRange
  obtain ⟨act', iY, iQ, p', hp', hiY, hiQ, hmod, hcompat, hp'l, -⟩ :=
    modObjRestrict_openPreimage G E P actE p hp O
  have hgood' := affineGoodQuotient_restrict_open G E P actE p hp hgood O act' iY hiY iQ hiQ p' hp'
    hmod hcompat hp'l
  have oY : IsOpenImmersion iY.left := by
    rw [hiY]
    infer_instance
  have oQ : IsOpenImmersion iQ.left := by
    rw [hiQ]
    infer_instance
  have hrY : ∀ x, x ∈ Set.range iY.left ↔ r.left (p.left x) ∈ Set.range j.left := fun x => by
    rw [hiY]
    exact (Set.ext_iff.mp (Scheme.Opens.range_ι _) x)
  have hrQ : iQ.left.opensRange = O := by
    refine TopologicalSpace.Opens.ext ?_
    change Set.range iQ.left = _
    rw [hiQ]
    exact Scheme.Opens.range_ι _
  have hrs : Set.range (iQ ≫ r).left ⊆ Set.range j.left := by
    rintro _ ⟨x, rfl⟩
    have h1 : iQ.left x ∈ iQ.left.opensRange := ⟨x, rfl⟩
    rw [hrQ] at h1
    rw [Over.comp_left, Scheme.Hom.comp_apply]
    exact h1
  have ha₀ : IsOpenImmersion.lift j.left (iQ ≫ r).left hrs ≫ j.left = (iQ ≫ r).left :=
    IsOpenImmersion.lift_fac _ _ _
  let a : Over.mk (O.ι ≫ P.hom) ⟶ QV := Over.homMk (IsOpenImmersion.lift j.left (iQ ≫ r).left hrs)
    (by rw [← Over.w j, ← Category.assoc, ha₀, Over.w])
  have ha : a ≫ j = iQ ≫ r := Over.OverMorphism.ext ha₀
  have hmodk : IsModHom G (iY ≫ e) := inferInstance
  obtain ⟨i', hi', hi'i⟩ := exists_modHom_lift_of_range_subset G i (iY ≫ e) (by
    rintro _ ⟨x, rfl⟩
    have h1 := (hrY (iY.left x)).mp ⟨x, rfl⟩
    rw [hrq] at h1
    change (iY ≫ e).left x ∈ i.left.opensRange
    rw [hrange, Over.comp_left, Scheme.Hom.comp_apply]
    exact h1)
  have hi'l : i'.left ≫ i.left = iY.left ≫ e.left := congrArg Over.Hom.left hi'i
  have oi' : IsOpenImmersion i'.left := by
    have : IsOpenImmersion (i'.left ≫ i.left) := by
      rw [hi'l]
      infer_instance
    exact .of_comp _ i.left
  have hmonoj : Mono j := Over.mono_of_mono_left _
  have hπ : π ≫ j = i ≫ q := Over.OverMorphism.ext hsq.w.symm
  refine ⟨_, _, act', p', hp', i', iY, a, iQ, hgood', hi', oi', oQ, ?_, ?_, hcompat, hi'i.symm,
    fun z => ⟨?_, ?_⟩⟩
  · exact isPullback_of_opensRange_eq_preimage iQ.left a.left r.left j.left
      (congrArg Over.Hom.left ha).symm hrQ.ge
  · rw [← cancel_mono j, Category.assoc, ha, Category.assoc, hπ, ← Category.assoc, hcompat,
      Category.assoc, hr, ← Category.assoc i', hi'i, Category.assoc]
  · rintro ⟨y, rfl⟩
    refine ⟨iY.left y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hi'l]
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := (hrY x).mpr (by
      rw [hrq, hx]
      have h1 : i.left z ∈ i.left.opensRange := ⟨z, rfl⟩
      rw [hrange] at h1
      exact h1)
    refine ⟨y, i.left.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hi'l, Scheme.Hom.comp_apply, hy, hx]

end HodgeAtoms
