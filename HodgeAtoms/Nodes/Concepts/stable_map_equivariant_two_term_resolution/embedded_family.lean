module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.graph
public import StacksFrontier.AlgebraicGeometry.Quot.PolarizedHilbertFunctionComparison
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.quot_quasi_affine
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.twisted_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.correspondence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.local_representable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change

public section
universe u
open CategoryTheory Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.ProjectiveQuot
open HodgeAtoms.BihomogeneousHilbert

namespace HodgeAtoms.Stack

/-- The map of fibre products over `V` induced by a map `a` to `H` over `V`. -/
local notation3 "bc[" h ", " w ", " a ", " e "]" =>
  pullback.lift (f := h) (g := w) (pullback.fst _ w ≫ a) (pullback.snd _ w)
    ((Category.assoc _ _ _).trans ((congrArg (fun k => pullback.fst _ w ≫ k) e).trans
      pullback.condition))

variable {V W : Scheme.{u}} (w : W ⟶ V) {n : ℕ}
  (i : W ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n V) [IsClosedImmersion i]
  (hi : i ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n V ↘ V) = w)

/-- The pullback of an ideal sheaf on the fibre product with `W` is the restriction of the pullback
of its image on projective space. -/
theorem comap_lift_eq_comap_graphEmbedding {H T : Scheme.{u}} (h : H ⟶ V)
    (J : (pullback h w).IdealSheafData) (t : T ⟶ V) (c : T ⟶ H) (hc : c ≫ h = t) :
    J.comap (bc[h, w, c, hc] : pullback t w ⟶ pullback h w) =
      ((J.map (graphEmbedding w i hi h)).comap (projectiveSpaceOverMap n c)).comap
        (graphEmbedding w i hi t) := by
  have hci := isClosedImmersion_graphEmbedding w i hi h
  exact (congrArg (fun I => Scheme.IdealSheafData.comap I
      (bc[h, w, c, hc] : pullback t w ⟶ pullback h w))
    (HodgeAtoms.BihomogeneousHilbert.comap_map_of_isClosedImmersion J
      (graphEmbedding w i hi h)).symm).trans
    (comap_graphEmbedding_pullback_map w i hi (T' := Over.mk t) (T := Over.mk h)
      (Over.homMk c hc) (J.map (graphEmbedding w i hi h)))

include hi in
/-- If the pullbacks of the family of quotients on projective space given by a flat family of
closed subschemes of `W` agree, then the pullbacks of the ideal sheaf agree. -/
theorem comap_eq_of_baseChange_eq {H T : Scheme.{u}} (h : H ⟶ V)
    (J : (pullback h w).IdealSheafData) [Flat (J.subschemeι ≫ pullback.fst h w)]
    [LocallyOfFinitePresentation (J.subschemeι ≫ pullback.fst h w)] (t : T ⟶ V) (a b : T ⟶ H)
    (ha : a ≫ h = t) (hb : b ≫ h = t)
    (hab : baseChange a (familyOfClosedImmersion (J.map (graphEmbedding w i hi h)).subschemeι) =
      baseChange b (familyOfClosedImmersion (J.map (graphEmbedding w i hi h)).subschemeι)) :
    J.comap (bc[h, w, a, ha] : pullback t w ⟶ pullback h w) =
      J.comap (bc[h, w, b, hb] : pullback t w ⟶ pullback h w) := by
  have hci := isClosedImmersion_graphEmbedding w i hi h
  have hfl := (props_map_graphEmbedding_iff w i hi h J).1.mp inferInstance
  have hfp := (props_map_graphEmbedding_iff w i hi h J).2.1.mp inferInstance
  have hm := familyOfClosedImmersion_mem' (J.map (graphEmbedding w i hi h))
  have hI : ∀ (I : (Stacks.AlgebraicGeometry.projectiveSpaceOver n T).IdealSheafData)
      (K : Subobject (freeModule n 1 T)) (hK : (quotient K).IsFinitePresentation),
      K = familyOfClosedImmersion I.subschemeι → idealSheafDataOfFamily K hK = I := by
    rintro I K hK rfl
    exact (idealSheafDataOfFamily_familyOfClosedImmersion' I.subschemeι hK).trans
      I.ker_subschemeι
  have hK := (baseChange_mem_families a hm).1
  have e₁ := hI _ _ hK
    (baseChange_familyOfClosedImmersion_idealSheaf a (J.map (graphEmbedding w i hi h)))
  have e₂ := hI _ _ hK (hab.trans
    (baseChange_familyOfClosedImmersion_idealSheaf b (J.map (graphEmbedding w i hi h))))
  exact (comap_lift_eq_comap_graphEmbedding w i hi h J t a ha).trans
    ((congrArg (fun I => Scheme.IdealSheafData.comap I (graphEmbedding w i hi t))
      (e₁.symm.trans e₂)).trans (comap_lift_eq_comap_graphEmbedding w i hi h J t b hb).symm)

/-- The quotient on projective space given by the pullback of a flat family of closed subschemes
of `W` is the direct image of the structure sheaf of the pulled back closed subscheme. -/
theorem nonempty_quotient_baseChange_iso {H U C : Scheme.{u}} (h : H ⟶ V)
    (J : (pullback h w).IdealSheafData) [Flat (J.subschemeι ≫ pullback.fst h w)]
    [LocallyOfFinitePresentation (J.subschemeι ≫ pullback.fst h w)] (t : U ⟶ V) (g : U ⟶ H)
    (hg : g ≫ h = t) (c : C ⟶ pullback t w) [IsClosedImmersion c]
    (hc : c.ker = J.comap (bc[h, w, g, hg] : pullback t w ⟶ pullback h w)) :
    Nonempty (quotient (baseChange g
        (familyOfClosedImmersion (J.map (graphEmbedding w i hi h)).subschemeι)) ≅
      (Scheme.Modules.pushforward (c ≫ graphEmbedding w i hi t)).obj
        (Stacks.Ample.unitModule C)) := by
  have hci := isClosedImmersion_graphEmbedding w i hi h
  have hct := isClosedImmersion_graphEmbedding w i hi t
  have hfl := (props_map_graphEmbedding_iff w i hi h J).1.mp inferInstance
  have hfp := (props_map_graphEmbedding_iff w i hi h J).2.1.mp inferInstance
  have h1 := comap_lift_eq_comap_graphEmbedding w i hi h J t g hg
  have hk : (c ≫ graphEmbedding w i hi t).ker =
      (J.map (graphEmbedding w i hi h)).comap (projectiveSpaceOverMap n g) := by
    rw [Scheme.Hom.ker_comp, hc]
    refine (congrArg (fun I => Scheme.IdealSheafData.map I (graphEmbedding w i hi t)) h1).trans ?_
    refine map_comap_graphEmbedding w i hi t _ ?_
    rw [← hg, ← projectiveSpaceOverMap_comp n g h, Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _ (le_map_graphEmbedding w i hi h J)
  obtain ⟨θ, hθ⟩ := exists_iso_subscheme_of_ker_eq (c ≫ graphEmbedding w i hi t) _ hk
  rw [baseChange_familyOfClosedImmersion_idealSheaf g (J.map (graphEmbedding w i hi h))]
  exact ⟨quotientFamilyOfClosedImmersionIso _ ≪≫
    (Scheme.Modules.pushforward _).mapIso (pushforwardUnitIsoOfIso θ).symm ≪≫
    (Scheme.Modules.pushforwardComp θ.hom _).app _ ≪≫
    (Scheme.Modules.pushforwardCongr hθ).app _⟩

end HodgeAtoms.Stack
