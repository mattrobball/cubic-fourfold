module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.positive_tree_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.very_ample_component_map_degree_dichotomy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.fibrewise_very_ample_rigidity

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- A very ample invertible sheaf on a genus-zero prestable curve over an algebraically closed
field has vanishing first cohomology, and its space of sections has dimension one more than its
degree. -/
theorem genusZeroCurve_cohomology_of_isVeryAmple {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) n) (hgenus : Stack.GenusZero P.toBase)
    (L : InvertibleSheaf P.total) (hL : IsVeryAmple K P.total L) :
    Subsingleton (Scheme.Modules.Cohomology L.obj 1) ∧
      (Module.finrank K (Scheme.Modules.Cohomology L.obj 0) : ℤ) =
        InvertibleSheaf.eulerDegree K L + 1 := by
  have : PrestableFamily (P.total ↘ Spec (.of K)) := P.prestableFamily
  refine genusZeroCurve_cohomology_of_componentDegree_pos (K := K) (X := P.total) hgenus L ?_
  intro v hv
  have h := veryAmple_componentMap_degree_dichotomy (K := K) (Y := P.total) n P (𝟙 P.total)
    (Category.id_comp _) L hL v hv
  dsimp only at h ⊢
  rw [Category.comp_id] at h
  rcases h with ⟨hcon, -⟩ | ⟨-, h⟩
  · exfalso
    have hsub : v.Subsingleton := by
      have h1 := hcon.subsingleton_image
      change ((𝟙 P.total : P.total ⟶ P.total) '' v).Subsingleton at h1
      simpa using h1
    have : PrestableFamily P.toBase := P.prestableFamily
    have hpure : PureRelativeDimension 1 P.toBase :=
      PureRelativeDimension.of_syntomicOfRelativeDimension _
    have hdim : topologicalKrullDim v = (1 : ℕ) :=
      TauCeti.isPureDimensional_iff.mp
        ((pureRelativeDimension_iff_of_field (K := K) (d := 1) P.toBase).mp hpure).2 v hv
    have : Subsingleton v := hsub.coe_sort
    have : Nonempty v := hv.1.nonempty.to_subtype
    have h0 := topologicalKrullDim_zero_of_discreteTopology v
    rw [hdim] at h0
    exact absurd h0 (by norm_num)
  · exact h

/-- For a stable-map polarization system and a stable map of degree `d` over a complex base, a
morphism `c` of the source curve over the base, together with an isomorphism from the pullback of
the polarization along `c` to the polarization inducing the identity on its direct image, is the
identity. -/
theorem polarization_eq_id_of_pushforward_action
    {B : Scheme.{0}} {Y : Over B} {H : InvertibleSheaf Y.left}
    {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      IsVeryAmple K (Limits.pullback Y.hom s)
        ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
    {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : Stack.StableMapPolarizationData Y H hH n d hd)
    (S : Over B) (v : Stack.MarkedMapObject Y.hom S.hom n)
    (v_stable : PrestableMap.IsStableMap v.of.obj)
    (v_deg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := Limits.pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback
          (p_C ≫ (v.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ))
    (c : v.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (h : c ≫ v.of.obj.curve.toBase = v.of.obj.curve.toBase)
    (α : (Scheme.Modules.pullback c).obj (pol.sheaf S v).obj ⟶ (pol.sheaf S v).obj) [IsIso α]
    (hact : (Scheme.Modules.pushforward v.of.obj.curve.toBase).map
        ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (pol.sheaf S v).obj ≫
          (Scheme.Modules.pushforward c).map α) ≫
        (Scheme.Modules.pushforwardComp c v.of.obj.curve.toBase).hom.app (pol.sheaf S v).obj ≫
        (Scheme.Modules.pushforwardCongr h).hom.app (pol.sheaf S v).obj =
      𝟙 ((Scheme.Modules.pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)) :
    c = 𝟙 v.of.obj.curve.total := by
  refine eq_id_of_fibrewiseVeryAmple_pushforward_action v.of.obj.curve (pol.sheaf S v)
    (3 * d + n - 2 + 1) ?_ c h α hact
  intro K _ _ s
  dsimp only
  obtain ⟨-, hva, hdeg⟩ := pol.fiber_veryAmple_and_degree S v v_stable v_deg K s
  have hgenus : Stack.GenusZero (v.of.obj.pullback s).curve.toBase :=
    v.of.property.of_isPullback (IsPullback.of_hasPullback v.of.obj.curve.toBase s)
  have hcoh := genusZeroCurve_cohomology_of_isVeryAmple (v.of.obj.pullback s).curve hgenus
    ((InvertibleSheaf.pullback (Limits.pullback.fst v.of.obj.curve.toBase s)).obj (pol.sheaf S v))
    hva
  refine ⟨_, hva, ⟨Iso.refl _⟩, hcoh.1, ?_⟩
  have h2 := hcoh.2.trans (congrArg (· + 1) hdeg)
  exact_mod_cast h2

end HodgeAtoms
