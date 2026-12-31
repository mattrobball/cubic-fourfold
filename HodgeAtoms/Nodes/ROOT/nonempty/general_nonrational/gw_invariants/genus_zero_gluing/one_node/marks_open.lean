module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.intro.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open TauCeti.Stack.twoFiberProduct (fst snd)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

variable {Y : SmoothProjectiveComplexVariety}

/-- The marks of the stable maps are compatible with the maps of curves. -/
theorem stableMapCurveMark_natural {n : ℕ} {β : H₂(Y)} (b : Fin n)
    {z w : CoGrothendieck M(Y,n,β).X.toSchPseudofunctor} (f : z ⟶ w) :
    (stableMapCurveMark b z).1 ≫ (stableMapCurve Y n β).map f =
      f.base ≫ (stableMapCurveMark b w).1 := by
  have := degreeStableMapProperty_isClosed Y n β
  have k := sliceExtensionTotalComparison_map_base_left
    (degreeStableMapProperty Y n β).fullsubcategory f
  have h := (markedMapCurveMap_cartesian ((stableMapFamily Y n β).map f)).2.1 b
  have e {A A' B B' X : Scheme.{0}} (p : A = A') (q : B = B') {u : A ⟶ B} {v : A' ⟶ B'}
      (h : eqToHom p.symm ≫ u ≫ eqToHom q = v) (m : B ⟶ X) :
      eqToHom p.symm ≫ u ≫ m = v ≫ eqToHom q.symm ≫ m := by
    subst p q h
    simp
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (e (stableMapFamily_base z) (stableMapFamily_base w) k _))

/-- Different marks of a stable map have no common point. -/
theorem stableMapCurveMark_ne {n : ℕ} {β : H₂(Y)} {b c : Fin n} (h : b ≠ c)
    (z : CoGrothendieck M(Y,n,β).X.toSchPseudofunctor) (s s' : z.base) :
    (stableMapCurveMark b z).1 s ≠ (stableMapCurveMark c z).1 s' := by
  intro e
  have k (a : Fin n) (r : z.base) : stableMapCurveBase z ((stableMapCurveMark a z).1 r) = r := by
    rw [← Scheme.Hom.comp_apply, (stableMapCurveMark a z).2]
    rfl
  obtain rfl : s = s' := (k b s).symm.trans ((congrArg (stableMapCurveBase z) e).trans (k c s'))
  exact PointedPrestableFamily.marking_apply_ne _ h (eqToHom (stableMapFamily_base z).symm s) e

private theorem exists_marks_open_aux {n₁ n₂ k : ℕ} {β₁ β₂ β : H₂(Y)} {Q : StackInGroupoids.{0}}
    (x : Q.toSchPseudofunctor ⟶ M(Y,n₁,β₁).X.toSchPseudofunctor)
    (y : Q.toSchPseudofunctor ⟶ M(Y,n₂,β₂).X.toSchPseudofunctor)
    (g : Q.toSchPseudofunctor ⟶ M(Y,k,β).X.toSchPseudofunctor)
    {U₁ U₂ : StackInGroupoids.{0}}
    (π₁ : U₁.toSchPseudofunctor ⟶ M(Y,n₁,β₁).X.toSchPseudofunctor)
    (π₂ : U₂.toSchPseudofunctor ⟶ M(Y,k,β).X.toSchPseudofunctor)
    (σ₁ : M(Y,n₁,β₁).X.toSchPseudofunctor ⟶ U₁.toSchPseudofunctor)
    (σ₂ : M(Y,k,β).X.toSchPseudofunctor ⟶ U₂.toSchPseudofunctor)
    (r₁ : σ₁ ≫ π₁ ≅ 𝟙 _) (r₂ : σ₂ ≫ π₂ ≅ 𝟙 _)
    (A₁ : SectionStack (stableMapCurve Y n₁ β₁) stableMapCurveBase stableMapCurve_isPullback π₁)
    (A₂ : SectionStack (stableMapCurve Y k β) stableMapCurveBase stableMapCurve_isPullback π₂)
    (t : Fin n₁) (j : Fin k)
    (e₁ : ∀ (T : Scheme.{0}) (m : M(Y,n₁,β₁).X.toSchPseudofunctor.obj ⟨op T⟩)
      (θ : m ≅ (π₁.app ⟨op T⟩).toFunctor.obj ((σ₁.app ⟨op T⟩).toFunctor.obj m)),
      (stableMapCurveMark t (CoGrothendieck.mk T m)).1 ≫
          (stableMapCurve Y n₁ β₁).map ((CoGrothendieck.ι _ T).map θ.hom) =
        (A₁.point (CoGrothendieck.mk T ((σ₁.app ⟨op T⟩).toFunctor.obj m))).1)
    (e₂ : ∀ (T : Scheme.{0}) (m : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op T⟩)
      (θ : m ≅ (π₂.app ⟨op T⟩).toFunctor.obj ((σ₂.app ⟨op T⟩).toFunctor.obj m)),
      (stableMapCurveMark j (CoGrothendieck.mk T m)).1 ≫
          (stableMapCurve Y k β).map ((CoGrothendieck.ι _ T).map θ.hom) =
        (A₂.point (CoGrothendieck.mk T ((σ₂.app ⟨op T⟩).toFunctor.obj m))).1)
    (L : CoGrothendieck.map x ⋙ stableMapCurve Y n₁ β₁ ⟶ CoGrothendieck.map g ⋙ stableMapCurve Y k β)
    (R : CoGrothendieck.map y ⋙ stableMapCurve Y n₂ β₂ ⟶ CoGrothendieck.map g ⋙ stableMapCurve Y k β)
    (hL : ∀ z, L.app z ≫ stableMapCurveBase ((CoGrothendieck.map g).obj z) =
      stableMapCurveBase ((CoGrothendieck.map x).obj z))
    (hR : ∀ z, R.app z ≫ stableMapCurveBase ((CoGrothendieck.map g).obj z) =
      stableMapCurveBase ((CoGrothendieck.map y).obj z))
    (cL : ∀ z, IsClosedImmersion (L.app z)) (cR : ∀ z, IsClosedImmersion (R.app z))
    (i₁ : Fin n₁) (i₂ : Fin n₂)
    (po : ∀ z, IsPushout (stableMapCurveMark i₁ ((CoGrothendieck.map x).obj z)).1
      (stableMapCurveMark i₂ ((CoGrothendieck.map y).obj z)).1 (L.app z) (R.app z))
    (ht : t ≠ i₁)
    (hk : ∀ z, (stableMapCurveMark t ((CoGrothendieck.map x).obj z)).1 ≫ L.app z =
      (stableMapCurveMark j ((CoGrothendieck.map g).obj z)).1) :
    ∃ (t₁ : Q.toSchPseudofunctor ⟶ (twoFibreProductStack x π₁).toSchPseudofunctor)
      (t₂ : Q.toSchPseudofunctor ⟶ (twoFibreProductStack g π₂).toSchPseudofunctor)
      (A : StackInGroupoids.{0})
      (u₁ : A.toSchPseudofunctor ⟶ (twoFibreProductStack x π₁).toSchPseudofunctor)
      (u₂ : A.toSchPseudofunctor ⟶ (twoFibreProductStack g π₂).toSchPseudofunctor)
      (s : Q.toSchPseudofunctor ⟶ A.toSchPseudofunctor),
      representableOpenImmersion (twoFibreProductStack x π₁).toSchPseudofunctor
        A.toSchPseudofunctor u₁ ∧
      representableOpenImmersion (twoFibreProductStack g π₂).toSchPseudofunctor
        A.toSchPseudofunctor u₂ ∧
      Nonempty (u₁ ≫ fst.{1, 0} x π₁ ≅ u₂ ≫ fst.{1, 0} g π₂) ∧ Nonempty (s ≫ u₁ ≅ t₁) ∧
      Nonempty (s ≫ u₂ ≅ t₂) ∧ Nonempty (t₁ ≫ snd.{1, 0} x π₁ ≅ x ≫ σ₁) ∧
      Nonempty (t₂ ≫ snd.{1, 0} g π₂ ≅ g ≫ σ₂) := by
  have cm {n : ℕ} {β : H₂(Y)} (b : Fin n) (z : CoGrothendieck M(Y,n,β).X.toSchPseudofunctor) :
      IsClosedImmersion (stableMapCurveMark b z).1 :=
    inferInstanceAs (IsClosedImmersion (eqToHom _ ≫ PointedPrestableFamily.marking _ b))
  exact exists_marked_open x g π₁ π₂ σ₁ σ₂ r₁ r₂
    (stableMapCurve Y n₁ β₁) stableMapCurveBase stableMapCurve_isPullback
    (stableMapCurve Y k β) stableMapCurveBase stableMapCurve_isPullback A₁ A₂
    (stableMapCurveMark t) (stableMapCurveMark j) e₁ e₂
    (CoGrothendieck.map y ⋙ stableMapCurve Y n₂ β₂)
    (fun z => stableMapCurveBase ((CoGrothendieck.map y).obj z))
    (fun f => stableMapCurve_isPullback ((CoGrothendieck.map y).map f)) L R hL hR
    (stableMapCurveMark i₁) (fun z => (stableMapCurveMark i₂ ((CoGrothendieck.map y).obj z)).1)
    (stableMapCurveMark_natural i₁) (cm i₁) (fun z => cm i₂ _) cL cR po (fun T q => hk (CoGrothendieck.mk T q))
    (stableMapCurveMark_ne ht)

/-- **The common open part of the universal curves of a glued stable map and of a piece.** Let `x`,
`y`, `g` be maps from a stack `Q` to stacks of stable maps, such that the curves of `g` are glued from
those of `x` and `y` along the marks `i₁` and `i₂`, naturally over `Q`, and the mark `t ≠ i₁` of `x` is the
mark `j` of `g`. Then the pullbacks to `Q` of the universal curves of `x` and `g` have a common open
part through which both marks pass. -/
theorem exists_marks_open {n₁ n₂ k : ℕ} {β₁ β₂ β : H₂(Y)} {Q : StackInGroupoids.{0}}
    (x : Q.toSchPseudofunctor ⟶ M(Y,n₁,β₁).X.toSchPseudofunctor)
    (y : Q.toSchPseudofunctor ⟶ M(Y,n₂,β₂).X.toSchPseudofunctor)
    (g : Q.toSchPseudofunctor ⟶ M(Y,k,β).X.toSchPseudofunctor)
    {hX : IsDeligneMumford M(Y,n₁,β₁).X} {hM : IsDeligneMumford M(Y,k,β).X}
    (p : StableMapMarkedCotangentPresentation Y n₁ β₁ hX)
    (q : StableMapMarkedCotangentPresentation Y k β hM)
    (L : CoGrothendieck.map x ⋙ stableMapCurve Y n₁ β₁ ⟶ CoGrothendieck.map g ⋙ stableMapCurve Y k β)
    (R : CoGrothendieck.map y ⋙ stableMapCurve Y n₂ β₂ ⟶ CoGrothendieck.map g ⋙ stableMapCurve Y k β)
    (hL : ∀ z, L.app z ≫ stableMapCurveBase ((CoGrothendieck.map g).obj z) =
      stableMapCurveBase ((CoGrothendieck.map x).obj z))
    (hR : ∀ z, R.app z ≫ stableMapCurveBase ((CoGrothendieck.map g).obj z) =
      stableMapCurveBase ((CoGrothendieck.map y).obj z))
    (cL : ∀ z, IsClosedImmersion (L.app z)) (cR : ∀ z, IsClosedImmersion (R.app z))
    (i₁ : Fin n₁) (i₂ : Fin n₂)
    (po : ∀ z, IsPushout (stableMapCurveMark i₁ ((CoGrothendieck.map x).obj z)).1
      (stableMapCurveMark i₂ ((CoGrothendieck.map y).obj z)).1 (L.app z) (R.app z))
    (t : Fin n₁) (ht : t ≠ i₁) (j : Fin k)
    (hk : ∀ z, (stableMapCurveMark t ((CoGrothendieck.map x).obj z)).1 ≫ L.app z =
      (stableMapCurveMark j ((CoGrothendieck.map g).obj z)).1) :
    ∃ (t₁ : Q.toSchPseudofunctor ⟶ (twoFibreProductStack x p.π).toSchPseudofunctor)
      (t₂ : Q.toSchPseudofunctor ⟶ (twoFibreProductStack g q.π).toSchPseudofunctor)
      (A : StackInGroupoids.{0})
      (u₁ : A.toSchPseudofunctor ⟶ (twoFibreProductStack x p.π).toSchPseudofunctor)
      (u₂ : A.toSchPseudofunctor ⟶ (twoFibreProductStack g q.π).toSchPseudofunctor)
      (s : Q.toSchPseudofunctor ⟶ A.toSchPseudofunctor),
      representableOpenImmersion (twoFibreProductStack x p.π).toSchPseudofunctor
        A.toSchPseudofunctor u₁ ∧
      representableOpenImmersion (twoFibreProductStack g q.π).toSchPseudofunctor
        A.toSchPseudofunctor u₂ ∧
      Nonempty (u₁ ≫ fst.{1, 0} x p.π ≅ u₂ ≫ fst.{1, 0} g q.π) ∧ Nonempty (s ≫ u₁ ≅ t₁) ∧
      Nonempty (s ≫ u₂ ≅ t₂) ∧ Nonempty (t₁ ≫ snd.{1, 0} x p.π ≅ x ≫ p.σ t) ∧
      Nonempty (t₂ ≫ snd.{1, 0} g q.π ≅ g ≫ q.σ j) := by
  obtain ⟨A₁, e₁, -⟩ := exists_presentation_sections p
  obtain ⟨A₂, e₂, -⟩ := exists_presentation_sections q
  obtain ⟨r₁⟩ := p.section_comp_proj_iso t
  obtain ⟨r₂⟩ := q.section_comp_proj_iso j
  exact exists_marks_open_aux x y g p.π q.π (p.σ t) (q.σ j) r₁ r₂ A₁ A₂ t j
    (fun T m θ => e₁ T m t θ) (fun T m θ => e₂ T m j θ) L R hL hR cL cR i₁ i₂ po ht hk

end HodgeAtoms
