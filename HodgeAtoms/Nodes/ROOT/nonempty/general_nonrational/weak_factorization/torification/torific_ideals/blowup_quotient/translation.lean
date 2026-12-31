module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.separated
public import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.invariant_functions

/-!
# Translations and the charts of a normalized blow-up

Let the rank-one torus act on `X` and on the normalized blow-up `X'` of an ideal sheaf. If two
functions of the ideal are multiplied by the same unit under every translation, the charts of
these functions are stable and their quotient is an invariant function.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

omit [IsAlgClosed K] in
/-- An invariant morphism is invariant under translations. -/
theorem translation_comp_of_invariant {X : Scheme} (x : X ⟶ Spec (CommRingCat.of K))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk x)]
    {Q : Over (Spec (CommRingCat.of K))} (p : Over.mk x ⟶ Q)
    (hp : γ[𝐆, Over.mk x] ≫ p = snd 𝐆 (Over.mk x) ≫ p) (u : Kˣ) :
    (translation x u).hom ≫ p = p := by
  have h : (translation x u).hom =
      lift (toUnit (Over.mk x) ≫ pointsEquiv.symm u) (𝟙 (Over.mk x)) ≫ γ[𝐆, Over.mk x] := by
    rw [← Category.id_comp (translation x u).hom, translation, TauCeti.comp_translation_hom,
      Hom.smul_def]
  rw [h, Category.assoc, hp, lift_snd_assoc, Category.id_comp]

section

variable {X X' : Scheme} (x : X ⟶ Spec (CommRingCat.of K))
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk x)]
  {I : X.IdealSheafData} {f : X' ⟶ X}
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk (f ≫ x))]

omit [IsAlgClosed K] in
private theorem translation_comp (hfe : IsModHom 𝐆 (Over.homMk f rfl : Over.mk (f ≫ x) ⟶ Over.mk x))
    (u : Kˣ) : (translation (f ≫ x) u).hom.left ≫ f = f ≫ (translation x u).hom.left :=
  congrArg Over.Hom.left (TauCeti.translation_hom_comp (pointsEquiv.symm u)
    (Over.homMk f rfl : Over.mk (f ≫ x) ⟶ Over.mk x))

private theorem ideal_stable (V : X.affineOpens) {S : Set Γ(X, V.1)}
    (hS : Ideal.span S = I.ideal V) (e : X ⟶ X) (hV : V.1 ≤ e ⁻¹ᵁ V.1) (w : Γ(X, V.1))
    (hm : ∀ m ∈ S, e.appLE V.1 V.1 hV m = w * m) (n : Γ(X, V.1)) (hn : n ∈ I.ideal V) :
    e.appLE V.1 V.1 hV n ∈ I.ideal V := by
  have hle : Ideal.span S ≤ (I.ideal V).comap (e.appLE V.1 V.1 hV).hom := by
    rw [Ideal.span_le]
    intro m hmS
    change e.appLE V.1 V.1 hV m ∈ I.ideal V
    rw [hm m hmS]
    exact Ideal.mul_mem_left _ _ (hS ▸ Ideal.subset_span hmS)
  exact hle (hS.ge hn)

omit [IsAlgClosed K] in
/-- The chart of a function that every translation multiplies by a unit is stable under
translations. -/
theorem translation_mem_generatorLocus
    (hfe : IsModHom 𝐆 (Over.homMk f rfl : Over.mk (f ≫ x) ⟶ Over.mk x)) (V : X.affineOpens)
    (hV : ∀ u : Kˣ, V.1 ≤ (translation x u).hom.left ⁻¹ᵁ V.1) {S : Set Γ(X, V.1)}
    (hS : Ideal.span S = I.ideal V) (w : Kˣ → Γ(X, V.1)) (hw : ∀ u, IsUnit (w u))
    (hSw : ∀ u, ∀ m ∈ S, (translation x u).hom.left.appLE V.1 V.1 (hV u) m = w u * m)
    {m : Γ(X, V.1)} (hm : m ∈ S) (u : Kˣ) (y : X') (hy : y ∈ generatorLocus I f V m) :
    (translation (f ≫ x) u).hom.left y ∈ generatorLocus I f V m :=
  generatorLocus_of_isIso I f V _ _ (translation_comp x hfe u) (hV u)
    (ideal_stable V hS _ (hV u) (w u) (hSw u)) (w u) (hw u) (hSw u m hm) y hy

/-- The quotient of the pullbacks of two functions that are multiplied by the same unit is fixed. -/
private theorem appLE_ratio_eq {X X' : Scheme} [IsIntegral X'] (f : X' ⟶ X) (e' : X' ⟶ X')
    (e : X ⟶ X) (hcomm : e' ≫ f = f ≫ e) {V : X.Opens} (hV : V ≤ e ⁻¹ᵁ V) {O : X'.Opens}
    (hO : O ≤ e' ⁻¹ᵁ O) (hle : O ≤ f ⁻¹ᵁ V) {w m n : Γ(X, V)} (hw : IsUnit w)
    (hm : e.appLE V V hV m = w * m) (hn : e.appLE V V hV n = w * n) {s : Γ(X', O)}
    (hs : f.appLE V O hle n = s * f.appLE V O hle m)
    (h0 : (O : Set X').Nonempty → f.appLE V O hle m ≠ 0) : e'.appLE O O hO s = s := by
  by_cases hne : (O : Set X').Nonempty
  · have hcongr : ∀ {a b : X' ⟶ X} (_ : a = b) (h₁ : O ≤ a ⁻¹ᵁ V) (h₂ : O ≤ b ⁻¹ᵁ V)
        (t : Γ(X, V)), a.appLE V O h₁ t = b.appLE V O h₂ t := by
      intro a b hab h₁ h₂ t
      subst hab
      rfl
    have hpull : ∀ t : Γ(X, V), e'.appLE O O hO (f.appLE V O hle t) =
        f.appLE V O hle (e.appLE V V hV t) := by
      intro t
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      exact hcongr hcomm _ _ t
    have h1 := congrArg (e'.appLE O O hO) hs
    rw [map_mul, hpull, hpull, hm, hn, map_mul, map_mul, hs] at h1
    have hne' : Nonempty O := hne.to_subtype
    have hdom : IsDomain Γ(X', O) := inferInstance
    have h2 : f.appLE V O hle w ≠ 0 := (hw.map (f.appLE V O hle).hom).ne_zero
    refine mul_right_cancel₀ (mul_ne_zero h2 (h0 hne)) ?_
    rw [← h1]
    ring
  · have hbot : O = ⊥ := TopologicalSpace.Opens.ext (Set.not_nonempty_iff_eq_empty.mp hne)
    have hsub : Subsingleton Γ(X', O) := by
      rw [hbot]
      infer_instance
    exact Subsingleton.elim _ _

/-- The quotient of the pullbacks of two functions that every translation multiplies by the same
unit is an invariant function on the chart of the denominator. -/
theorem sectionsAgree_ratio [IsIntegral X] [LocallyOfFiniteType (f ≫ x)]
    (hf : IsNormalizedBlowUp I f)
    (hfe : IsModHom 𝐆 (Over.homMk f rfl : Over.mk (f ≫ x) ⟶ Over.mk x)) (V : X.affineOpens)
    (hV : ∀ u : Kˣ, V.1 ≤ (translation x u).hom.left ⁻¹ᵁ V.1) (w : Kˣ → Γ(X, V.1))
    (hw : ∀ u, IsUnit (w u)) {m n : Γ(X, V.1)} (hmI : m ∈ I.ideal V)
    (hm : ∀ u, (translation x u).hom.left.appLE V.1 V.1 (hV u) m = w u * m)
    (hn : ∀ u, (translation x u).hom.left.appLE V.1 V.1 (hV u) n = w u * n) {O : X'.Opens}
    (hO : (O : Set X') ⊆ generatorLocus I f V m)
    (hOs : ∀ u, O ≤ (translation (f ≫ x) u).hom.left ⁻¹ᵁ O) (hle : O ≤ f ⁻¹ᵁ V.1)
    (s : Γ(X', O)) (hs : f.appLE V.1 O hle n = s * f.appLE V.1 O hle m) :
    SectionsAgree (γ[𝐆, Over.mk (f ≫ x)]).left (snd 𝐆 (Over.mk (f ≫ x))).left s := by
  have hint : IsIntegral X' := ((isNormalizedBlowUp_iff I f).mp hf).1
  exact sectionsAgree_of_translation (f ≫ x) s hOs fun u =>
    appLE_ratio_eq f _ _ (translation_comp x hfe u) (hV u) (hOs u) hle (hw u) (hm u) (hn u) hs
      fun hne => hf.appLE_ne_zero V hmI hO hne hle

end

end HodgeAtoms
