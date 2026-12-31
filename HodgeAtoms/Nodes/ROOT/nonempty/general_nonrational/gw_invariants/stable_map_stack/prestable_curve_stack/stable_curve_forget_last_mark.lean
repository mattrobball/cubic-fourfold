module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.invertible_sheaf_projective_bundle_pi_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The identity of a scheme is projective: the scheme is the projective bundle of its own
structure sheaf. -/
theorem isGrothendieckProjective_id (S : Scheme.{u}) : IsGrothendieckProjective (𝟙 S) := by
  let L := InvertibleSheaf.trivial S
  have : TauCeti.SheafOfModules.IsInvertible.{u} L.obj := L.property
  have := invertibleSheaf_projectiveBundleπ_isIso L
  exact ⟨L.obj, inferInstance, inferInstance, inv L.obj.projectiveBundleπ, inferInstance,
    IsIso.inv_hom_id _⟩

/-- Forgetting the last mark of a stable genus-zero map with `r + 1` marks, `r ≥ 3`, to a projective
target: a stable map with the first `r` marks and a contraction onto it exist, and the pair is unique
up to a unique isomorphism. -/
theorem exists_forgetLastMark_map {S V : Scheme.{u}} (q : V ⟶ S) [IsSeparated q]
    [IsGrothendieckProjective q] {r : ℕ} (hr : 3 ≤ r) (F : PrestableMap q (r + 1))
    (hg : GenusZero F.curve.toBase) (hF : F.IsStableMap) :
    ∃ (G : PrestableMap q r) (c : F.curve.total ⟶ G.curve.total)
      (hc : c ≫ G.curve.toBase = F.curve.toBase),
      GenusZero G.curve.toBase ∧ G.IsStableMap ∧
      (∀ i : Fin r, F.curve.marking i.castSucc ≫ c = G.curve.marking i) ∧ c ≫ G.map = F.map ∧
      IsForgottenMarkFiberContraction F G (Fin.last r) c hc ∧
      ∀ (G' : PrestableMap q r) (c' : F.curve.total ⟶ G'.curve.total)
        (hc' : c' ≫ G'.curve.toBase = F.curve.toBase),
        GenusZero G'.curve.toBase →
        (∀ i : Fin r, F.curve.marking i.castSucc ≫ c' = G'.curve.marking i) →
        c' ≫ G'.map = F.map →
        IsForgottenMarkFiberContraction F G' (Fin.last r) c' hc' →
        ∃! e : G ≅ G', c ≫ e.hom.curve.hom = c' := by
  have hrange : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      3 ≤ r ∨ ¬ (Set.range (F.pullback s).map).Subsingleton := fun _ _ _ _ => Or.inl hr
  obtain ⟨c, hgC, -, -⟩ := forgetOne_stabilization q r F hF hg hrange
  have hfiber := isForgottenMarkFiberContraction_of_stableMapFamilyContraction q r F hF hg hrange c
  exact ⟨c.target, c.c.curve.hom, c.c.curve.hom_comp_toBase, hgC, c.stable,
    c.c.curve.marking_comp_hom, c.c.hom_comp_map, hfiber,
    fun G' c' hc' hgC' hmarks' hmap' hfiber' =>
      existsUnique_iso_of_isForgottenMarkFiberContraction F hg (Fin.last r) hgC hgC' hfiber hfiber'
        c.c.hom_comp_map hmap' (fun i => F.curve.marking i.castSucc) c.c.curve.marking_comp_hom
        hmarks'⟩

/-- **Forgetting the last mark of a stable genus-zero curve.** Let `D` be a stable genus-zero curve
with `r + 1` marks over any base scheme, `r ≥ 3`. There are a stable genus-zero curve `C` with `r`
marks over the same base and a morphism `c : D ⟶ C` over the base that carries the first `r` marks
to the marks of `C` and that, on every geometric fibre, is an isomorphism or contracts exactly the
component through the last mark, which has three special points. The pair `(C, c)` is unique up to a
unique isomorphism. -/
@[blueprint "stable_curve_forget_last_mark"]
theorem exists_forgetLastMark {S : Scheme.{u}} {r : ℕ} (hr : 3 ≤ r)
    (D : PointedPrestableFamily S (r + 1)) (hg : GenusZero D.toBase)
    (hD : (⟨D, D.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 S) (r + 1)).IsStableMap) :
    ∃ (C : PointedPrestableFamily S r) (c : D.total ⟶ C.total) (hc : c ≫ C.toBase = D.toBase),
      GenusZero C.toBase ∧
      (⟨C, C.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 S) r).IsStableMap ∧
      (∀ i : Fin r, D.marking i.castSucc ≫ c = C.marking i) ∧
      IsForgottenMarkFiberContraction
        (⟨D, D.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 S) (r + 1))
        (⟨C, C.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 S) r) (Fin.last r) c hc ∧
      ∀ (C' : PointedPrestableFamily S r) (c' : D.total ⟶ C'.total)
        (hc' : c' ≫ C'.toBase = D.toBase),
        GenusZero C'.toBase →
        (∀ i : Fin r, D.marking i.castSucc ≫ c' = C'.marking i) →
        IsForgottenMarkFiberContraction
          (⟨D, D.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 S) (r + 1))
          (⟨C', C'.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 S) r) (Fin.last r) c' hc' →
        ∃! e : C ≅ C', c ≫ e.hom.hom = c' := by
  have := isGrothendieckProjective_id S
  obtain ⟨G, c, hc, hgG, hstable, hmarks, -, hfiber, huniq⟩ :=
    exists_forgetLastMark_map (𝟙 S) hr ⟨D, D.toBase, Category.comp_id _⟩ hg hD
  obtain ⟨C, m, hm⟩ := G
  obtain rfl : m = C.toBase := by simpa only [Category.comp_id] using hm
  refine ⟨C, c, hc, hgG, hstable, hmarks, hfiber, fun C' c' hc' hgC' hmarks' hfiber' => ?_⟩
  obtain ⟨e, he, heu⟩ := huniq ⟨C', C'.toBase, Category.comp_id _⟩ c' hc' hgC' hmarks' hc' hfiber'
  refine ⟨PrestableMap.toCurve.mapIso e, he, fun e' he' => ?_⟩
  obtain ⟨e₀, h₀⟩ : ∃ e₀ : (⟨C, C.toBase, hm⟩ : PrestableMap (𝟙 S) r) ≅
      ⟨C', C'.toBase, Category.comp_id _⟩, e₀.hom.curve = e'.hom :=
    ⟨PrestableMap.isoMk (F := ⟨C, C.toBase, hm⟩) (G := ⟨C', C'.toBase, Category.comp_id _⟩) e'
        e'.hom.hom_comp_toBase,
      PrestableMap.isoMk_hom_curve (F := ⟨C, C.toBase, hm⟩)
        (G := ⟨C', C'.toBase, Category.comp_id _⟩) e' e'.hom.hom_comp_toBase⟩
  have h : e₀ = e := heu e₀ (by
    show c ≫ e₀.hom.curve.hom = c'
    rw [h₀]
    exact he')
  rw [← h]
  apply Iso.ext
  rw [Functor.mapIso_hom, PrestableMap.toCurve_map, h₀]

end HodgeAtoms.Stack
