module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.degree_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci
import HodgeAtoms.Nodes.def.stack_layer.users.degree_substack.finite_type_model_existence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.descended_degree_open_top
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_base_change.pushout_of_sections
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_clutch_diagram.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_clutch_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_pullback_maps
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api.markedMapPull_ev_fst
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.marked_map_pull_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.pushout_legs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

public section
open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- If the descended degree-β open of a family is the whole base, every complex fibre has
class β. -/
theorem oneNode_fibreDegree_of_descendedDegreeOpen_top (Y : SmoothProjectiveComplexVariety)
    {n : ℕ} {T : Over (Spec (.of ℂ))}
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj (LocallyDiscrete.mk (op T)))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : markedMapDescendedDegreeOpen Y.structureMap n T ξ β = ⊤)
    (s : ComplexPoint T) :
    markedMapFibreDegree Y.scheme Y.structureMap n
        (((markedMapSlicePseudofunctor Y.structureMap n).map s.op.toLoc).toFunctor.obj ξ) = β := by
  -- over a point, the fibre-degree locus is everything
  have hpoint : ∀ η : (markedMapSlicePseudofunctor Y.structureMap n).obj
        (LocallyDiscrete.mk (op (Over.mk (𝟙 (Spec (.of ℂ)))))),
      markedMapDescendedDegreeOpen Y.structureMap n (Over.mk (𝟙 (Spec (.of ℂ)))) η
        (markedMapFibreDegree Y.scheme Y.structureMap n η) = ⊤ := by
    intro η
    haveI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
    haveI : QuasiCompact (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (QuasiCompact (𝟙 (Spec (.of ℂ))))
    refine descendedDegreeOpen_top_of_fibreDegree Y.structureMap n
      (Over.mk (𝟙 (Spec (.of ℂ)))) η _ (fun s' => ?_)
    have hs' : s' = 𝟙 _ := by
      ext
      simpa using s'.w
    rw [hs']
    exact markedMapFibreDegree_eq_of_iso Y.scheme Y.structureMap n
      ((Cat.Hom.toNatIso ((markedMapSlicePseudofunctor Y.structureMap n).mapId
        (LocallyDiscrete.mk (op (Over.mk (𝟙 (Spec (.of ℂ)))))))).app η)
  set η := ((markedMapSlicePseudofunctor Y.structureMap n).map s.op.toLoc).toFunctor.obj ξ with hη
  set δ := markedMapFibreDegree Y.scheme Y.structureMap n η with hδ
  have hδtop : markedMapDescendedDegreeOpen Y.structureMap n
      (Over.mk (𝟙 (Spec (.of ℂ)))) η δ = ⊤ := hpoint η
  have hbase := (homdeg_base_loci.{0} Y n T ξ).2.2.2.2.1 _ s
  have hδ' : markedMapDescendedDegreeOpen Y.structureMap n
      (Over.mk (𝟙 (Spec (.of ℂ)))) η δ = s.left ⁻¹ᵁ
      markedMapDescendedDegreeOpen Y.structureMap n T ξ δ := (hbase.1 δ).1
  have hβ' : markedMapDescendedDegreeOpen Y.structureMap n
      (Over.mk (𝟙 (Spec (.of ℂ)))) η β = s.left ⁻¹ᵁ
      markedMapDescendedDegreeOpen Y.structureMap n T ξ β := (hbase.1 β).1
  rw [hβ, Scheme.Hom.preimage_top] at hβ'
  by_contra hne
  have hdisj := (homdeg_base_loci.{0} Y n (Over.mk (𝟙 (Spec (.of ℂ)))) η).2.1 hne
  dsimp only at hdisj
  rw [hδtop, hβ'] at hdisj
  exact absurd (Set.disjoint_iff_inter_eq_empty.mp hdisj)
    (by simp)

/-- Pulling a one-node gluing pushout back along any base change stays a pushout, with the
pulled-back inclusions over the base and compatible with the maps. -/
theorem oneNode_pullback_pushout (Y : SmoothProjectiveComplexVariety) {m₁ m₂ m₃ : ℕ}
    {T₀ S₀ : Over (Spec (.of ℂ))} (g : T₀ ⟶ S₀)
    (A₀ : (markedMapSlicePseudofunctor Y.structureMap m₁).obj (LocallyDiscrete.mk (op S₀)))
    (B₀ : (markedMapSlicePseudofunctor Y.structureMap m₂).obj (LocallyDiscrete.mk (op S₀)))
    (G₀ : (markedMapSlicePseudofunctor Y.structureMap m₃).obj (LocallyDiscrete.mk (op S₀)))
    (i₁ : Fin m₁) (i₂ : Fin m₂)
    (a₀ : A₀.of.obj.curve.total ⟶ G₀.of.obj.curve.total)
    (b₀ : B₀.of.obj.curve.total ⟶ G₀.of.obj.curve.total)
    (h₀ : IsPushout (A₀.of.obj.curve.marking i₁) (B₀.of.obj.curve.marking i₂) a₀ b₀)
    (ha₀ : a₀ ≫ G₀.of.obj.map = A₀.of.obj.map)
    (hb₀ : b₀ ≫ G₀.of.obj.map = B₀.of.obj.map) :
    ∃ (a' : (((markedMapSlicePseudofunctor Y.structureMap m₁).map g.op.toLoc).toFunctor.obj
        A₀).of.obj.curve.total ⟶
      (((markedMapSlicePseudofunctor Y.structureMap m₃).map g.op.toLoc).toFunctor.obj
        G₀).of.obj.curve.total)
      (b' : (((markedMapSlicePseudofunctor Y.structureMap m₂).map g.op.toLoc).toFunctor.obj
        B₀).of.obj.curve.total ⟶
      (((markedMapSlicePseudofunctor Y.structureMap m₃).map g.op.toLoc).toFunctor.obj
        G₀).of.obj.curve.total),
      IsPushout
        ((((markedMapSlicePseudofunctor Y.structureMap m₁).map g.op.toLoc).toFunctor.obj
          A₀).of.obj.curve.marking i₁)
        ((((markedMapSlicePseudofunctor Y.structureMap m₂).map g.op.toLoc).toFunctor.obj
          B₀).of.obj.curve.marking i₂) a' b' ∧
      a' ≫ (((markedMapSlicePseudofunctor Y.structureMap m₃).map g.op.toLoc).toFunctor.obj
          G₀).of.obj.curve.toBase
        = (((markedMapSlicePseudofunctor Y.structureMap m₁).map g.op.toLoc).toFunctor.obj
          A₀).of.obj.curve.toBase ∧
      b' ≫ (((markedMapSlicePseudofunctor Y.structureMap m₃).map g.op.toLoc).toFunctor.obj
          G₀).of.obj.curve.toBase
        = (((markedMapSlicePseudofunctor Y.structureMap m₂).map g.op.toLoc).toFunctor.obj
          B₀).of.obj.curve.toBase ∧
      a' ≫ (((markedMapSlicePseudofunctor Y.structureMap m₃).map g.op.toLoc).toFunctor.obj
          G₀).of.obj.map
        = (((markedMapSlicePseudofunctor Y.structureMap m₁).map g.op.toLoc).toFunctor.obj
          A₀).of.obj.map ∧
      b' ≫ (((markedMapSlicePseudofunctor Y.structureMap m₃).map g.op.toLoc).toFunctor.obj
          G₀).of.obj.map
        = (((markedMapSlicePseudofunctor Y.structureMap m₂).map g.op.toLoc).toFunctor.obj
          B₀).of.obj.map := by
  obtain ⟨q₁, hq₁, -, -⟩ := markedMapPullback_exists (Over.mk Y.structureMap) m₁
  obtain ⟨q₂, hq₂, -, -⟩ := markedMapPullback_exists (Over.mk Y.structureMap) m₂
  obtain ⟨q₃, hq₃, -, -⟩ := markedMapPullback_exists (Over.mk Y.structureMap) m₃
  have eA : ((markedMapSlicePseudofunctor Y.structureMap m₁).map g.op.toLoc).toFunctor.obj A₀
      = (markedMapPull Y.structureMap m₁ g).obj A₀ :=
    markedMapSlicePseudofunctor_map_obj Y.structureMap m₁ g A₀
  have eB : ((markedMapSlicePseudofunctor Y.structureMap m₂).map g.op.toLoc).toFunctor.obj B₀
      = (markedMapPull Y.structureMap m₂ g).obj B₀ :=
    markedMapSlicePseudofunctor_map_obj Y.structureMap m₂ g B₀
  have eG : ((markedMapSlicePseudofunctor Y.structureMap m₃).map g.op.toLoc).toFunctor.obj G₀
      = (markedMapPull Y.structureMap m₃ g).obj G₀ :=
    markedMapSlicePseudofunctor_map_obj Y.structureMap m₃ g G₀
  have ha₀base : a₀ ≫ G₀.of.obj.curve.toBase = A₀.of.obj.curve.toBase := by
    rw [← PrestableMap.w, ← Category.assoc, ha₀, PrestableMap.w]
  have hb₀base : b₀ ≫ G₀.of.obj.curve.toBase = B₀.of.obj.curve.toBase := by
    rw [← PrestableMap.w, ← Category.assoc, hb₀, PrestableMap.w]
  haveI hcl := isClosedImmersion_of_isPushout_legs h₀
  haveI : IsClosedImmersion a₀ := hcl.1
  haveI : IsClosedImmersion b₀ := hcl.2
  have hX : IsPullback (q₁ g A₀)
      (((markedMapSlicePseudofunctor Y.structureMap m₁).map g.op.toLoc).toFunctor.obj
        A₀).of.obj.curve.toBase (a₀ ≫ G₀.of.obj.curve.toBase) g.left := by
    rw [ha₀base]
    exact (hq₁ g A₀).1
  have hY : IsPullback (q₂ g B₀)
      (((markedMapSlicePseudofunctor Y.structureMap m₂).map g.op.toLoc).toFunctor.obj
        B₀).of.obj.curve.toBase (b₀ ≫ G₀.of.obj.curve.toBase) g.left := by
    rw [hb₀base]
    exact (hq₂ g B₀).1
  have hP : IsPullback (q₃ g G₀)
      (((markedMapSlicePseudofunctor Y.structureMap m₃).map g.op.toLoc).toFunctor.obj
        G₀).of.obj.curve.toBase G₀.of.obj.curve.toBase g.left := (hq₃ g G₀).1
  have hs : (A₀.of.obj.curve.marking i₁ ≫ a₀) ≫ G₀.of.obj.curve.toBase = 𝟙 S₀.left := by
    rw [Category.assoc, ha₀base, A₀.of.obj.curve.marking_comp_toBase]
  let a' := hP.lift (q₁ g A₀ ≫ a₀)
    (((markedMapSlicePseudofunctor Y.structureMap m₁).map g.op.toLoc).toFunctor.obj
      A₀).of.obj.curve.toBase (by
      rw [Category.assoc, ha₀base]
      exact (hq₁ g A₀).1.w)
  let b' := hP.lift (q₂ g B₀ ≫ b₀)
    (((markedMapSlicePseudofunctor Y.structureMap m₂).map g.op.toLoc).toFunctor.obj
      B₀).of.obj.curve.toBase (by
      rw [Category.assoc, hb₀base]
      exact (hq₂ g B₀).1.w)
  have haf : a' ≫ q₃ g G₀ = q₁ g A₀ ≫ a₀ := hP.lift_fst _ _ _
  have has : a' ≫ (((markedMapSlicePseudofunctor Y.structureMap m₃).map
        g.op.toLoc).toFunctor.obj G₀).of.obj.curve.toBase
      = (((markedMapSlicePseudofunctor Y.structureMap m₁).map g.op.toLoc).toFunctor.obj
        A₀).of.obj.curve.toBase := hP.lift_snd _ _ _
  have hbf : b' ≫ q₃ g G₀ = q₂ g B₀ ≫ b₀ := hP.lift_fst _ _ _
  have hbs : b' ≫ (((markedMapSlicePseudofunctor Y.structureMap m₃).map
        g.op.toLoc).toFunctor.obj G₀).of.obj.curve.toBase
      = (((markedMapSlicePseudofunctor Y.structureMap m₂).map g.op.toLoc).toFunctor.obj
        B₀).of.obj.curve.toBase := hP.lift_snd _ _ _
  have ha'map : a' ≫ (((markedMapSlicePseudofunctor Y.structureMap m₃).map
        g.op.toLoc).toFunctor.obj G₀).of.obj.map
      = (((markedMapSlicePseudofunctor Y.structureMap m₁).map g.op.toLoc).toFunctor.obj
        A₀).of.obj.map := by
    have h3 : q₃ g G₀ ≫ G₀.of.obj.map ≫ pullback.fst Y.structureMap S₀.hom
        = (((markedMapSlicePseudofunctor Y.structureMap m₃).map
            g.op.toLoc).toFunctor.obj G₀).of.obj.map
          ≫ pullback.fst Y.structureMap T₀.hom := (hq₃ g G₀).2.2
    have h1 : q₁ g A₀ ≫ A₀.of.obj.map ≫ pullback.fst Y.structureMap S₀.hom
        = (((markedMapSlicePseudofunctor Y.structureMap m₁).map
            g.op.toLoc).toFunctor.obj A₀).of.obj.map
          ≫ pullback.fst Y.structureMap T₀.hom := (hq₁ g A₀).2.2
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (a' ≫ ·) h3.symm).trans
          ((congrArg (a' ≫ ·) (Category.assoc _ _ _)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ (G₀.of.obj.map ≫ pullback.fst Y.structureMap S₀.hom)) haf).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (q₁ g A₀ ≫ ·) (Category.assoc _ _ _).symm).trans
                    ((congrArg (q₁ g A₀ ≫ ·)
                      (congrArg (· ≫ pullback.fst Y.structureMap S₀.hom) ha₀)).trans
                      ((Category.assoc _ _ _).symm.trans h1))))))))
    · exact (Category.assoc _ _ _).trans
        ((congrArg _ (PrestableMap.w _)).trans (has.trans (PrestableMap.w _).symm))
  have hb'map : b' ≫ (((markedMapSlicePseudofunctor Y.structureMap m₃).map
        g.op.toLoc).toFunctor.obj G₀).of.obj.map
      = (((markedMapSlicePseudofunctor Y.structureMap m₂).map g.op.toLoc).toFunctor.obj
        B₀).of.obj.map := by
    have h3 : q₃ g G₀ ≫ G₀.of.obj.map ≫ pullback.fst Y.structureMap S₀.hom
        = (((markedMapSlicePseudofunctor Y.structureMap m₃).map
            g.op.toLoc).toFunctor.obj G₀).of.obj.map
          ≫ pullback.fst Y.structureMap T₀.hom := (hq₃ g G₀).2.2
    have h2 : q₂ g B₀ ≫ B₀.of.obj.map ≫ pullback.fst Y.structureMap S₀.hom
        = (((markedMapSlicePseudofunctor Y.structureMap m₂).map
            g.op.toLoc).toFunctor.obj B₀).of.obj.map
          ≫ pullback.fst Y.structureMap T₀.hom := (hq₂ g B₀).2.2
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (b' ≫ ·) h3.symm).trans
          ((congrArg (b' ≫ ·) (Category.assoc _ _ _)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ (G₀.of.obj.map ≫ pullback.fst Y.structureMap S₀.hom)) hbf).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (q₂ g B₀ ≫ ·) (Category.assoc _ _ _).symm).trans
                    ((congrArg (q₂ g B₀ ≫ ·)
                      (congrArg (· ≫ pullback.fst Y.structureMap S₀.hom) hb₀)).trans
                      ((Category.assoc _ _ _).symm.trans h2))))))))
    · exact (Category.assoc _ _ _).trans
        ((congrArg _ (PrestableMap.w _)).trans (hbs.trans (PrestableMap.w _).symm))
  have hsf : (((markedMapSlicePseudofunctor Y.structureMap m₁).map
        g.op.toLoc).toFunctor.obj A₀).of.obj.curve.marking i₁ ≫ q₁ g A₀
      = g.left ≫ A₀.of.obj.curve.marking i₁ := (hq₁ g A₀).2.1 i₁
  have htf : (((markedMapSlicePseudofunctor Y.structureMap m₂).map
        g.op.toLoc).toFunctor.obj B₀).of.obj.curve.marking i₂ ≫ q₂ g B₀
      = g.left ≫ B₀.of.obj.curve.marking i₂ := (hq₂ g B₀).2.1 i₂
  refine ⟨a', b', isPushout_sections_baseChange h₀ G₀.of.obj.curve.toBase g.left hs
    hX hY hP hsf
    ((((markedMapSlicePseudofunctor Y.structureMap m₁).map g.op.toLoc).toFunctor.obj
      A₀).of.obj.curve.marking_comp_toBase i₁)
    htf
    ((((markedMapSlicePseudofunctor Y.structureMap m₂).map g.op.toLoc).toFunctor.obj
      B₀).of.obj.curve.marking_comp_toBase i₂)
    haf has hbf hbs, has, hbs, ha'map, hb'map⟩

/-- Classes add for a glued family over a base for which both pieces admit finite-type models:
glue the models over the closed locus of the product of their bases where the node evaluations
agree, read the fibre classes from the descended loci, and compare with the given glued family
by uniqueness of pushouts. -/
theorem oneNode_familyDegree_of_finiteTypeModels (Y : SmoothProjectiveComplexVariety)
    {n₁ n₂ k : ℕ} {S : Over (Spec (.of ℂ))}
    (A : (markedMapSlicePseudofunctor Y.structureMap n₁).obj (LocallyDiscrete.mk (op S)))
    (B : (markedMapSlicePseudofunctor Y.structureMap n₂).obj (LocallyDiscrete.mk (op S)))
    (G : (markedMapSlicePseudofunctor Y.structureMap k).obj (LocallyDiscrete.mk (op S)))
    (i₁ : Fin n₁) (i₂ : Fin n₂)
    (β₁ β₂ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hA : markedMapDescendedDegreeOpen Y.structureMap n₁ S A β₁ = ⊤)
    (hB : markedMapDescendedDegreeOpen Y.structureMap n₂ S B β₂ = ⊤)
    (a : A.of.obj.curve.total ⟶ G.of.obj.curve.total)
    (b : B.of.obj.curve.total ⟶ G.of.obj.curve.total)
    (h : IsPushout (A.of.obj.curve.marking i₁) (B.of.obj.curve.marking i₂) a b)
    (ha : a ≫ G.of.obj.map = A.of.obj.map) (hb : b ≫ G.of.obj.map = B.of.obj.map)
    (mA : FiniteTypeModelData Y.structureMap n₁ S A)
    (mB : FiniteTypeModelData Y.structureMap n₂ S B) :
    markedMapDescendedDegreeOpen Y.structureMap k S G (β₁ + β₂) = ⊤ := by
  -- base-change and iso-invariance of descended loci, in the form used below
  have hbc : ∀ {n : ℕ} {T T' : Over (Spec (.of ℂ))} (g : T' ⟶ T)
      (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj (LocallyDiscrete.mk (op T)))
      (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)),
      markedMapDescendedDegreeOpen Y.structureMap n T'
          (((markedMapSlicePseudofunctor Y.structureMap n).map g.op.toLoc).toFunctor.obj ξ) γ
        = g.left ⁻¹ᵁ markedMapDescendedDegreeOpen Y.structureMap n T ξ γ := by
    intro n T T' g ξ γ
    exact (((homdeg_base_loci.{0} Y n T ξ).2.2.2.2.1 T' g).1 γ).1
  have hiso : ∀ {n : ℕ} {T : Over (Spec (.of ℂ))}
      {ξ ξ' : (markedMapSlicePseudofunctor Y.structureMap n).obj (LocallyDiscrete.mk (op T))}
      (e : Nonempty (ξ ≅ ξ'))
      (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)),
      markedMapDescendedDegreeOpen Y.structureMap n T ξ γ
        = markedMapDescendedDegreeOpen Y.structureMap n T ξ' γ := by
    intro n T ξ ξ' e γ
    exact (homdeg_base_loci.{0} Y n T ξ).2.2.2.1 ξ' e γ
  -- evaluation to Y, and its transport laws
  have ePull : ∀ {n : ℕ} {T T' : Over (Spec (.of ℂ))} (g : T' ⟶ T)
      (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj (LocallyDiscrete.mk (op T)))
      (j : Fin n),
      (((markedMapSlicePseudofunctor Y.structureMap n).map g.op.toLoc).toFunctor.obj
          ξ).of.obj.ev j ≫ pullback.fst Y.structureMap T'.hom
        = g.left ≫ (ξ.of.obj.ev j ≫ pullback.fst Y.structureMap T.hom) := by
    intro n T T' g ξ j
    rw [markedMapSlicePseudofunctor_map_obj]
    exact markedMapPull_ev_fst Y.structureMap n g ξ j
  have eIso : ∀ {n : ℕ} {T : Over (Spec (.of ℂ))}
      {ξ ξ' : (markedMapSlicePseudofunctor Y.structureMap n).obj (LocallyDiscrete.mk (op T))}
      (e : Nonempty (ξ ≅ ξ')) (j : Fin n),
      ξ.of.obj.ev j ≫ pullback.fst Y.structureMap T.hom
        = ξ'.of.obj.ev j ≫ pullback.fst Y.structureMap T.hom := by
    intro n T ξ ξ' e j
    obtain ⟨e⟩ := e
    exact congrArg (· ≫ pullback.fst Y.structureMap T.hom)
      (PrestableMap.ev_eq_of_hom ((ObjectProperty.ι _).mapIso e.hom.iso).hom j)
  have eReindex : ∀ {n m : ℕ} {T : Over (Spec (.of ℂ))}
      (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj (LocallyDiscrete.mk (op T)))
      (e : Fin m ↪ Fin n) (j : Fin m),
      (⟨⟨ξ.of.obj.reindex e, ξ.of.property⟩⟩ :
        (markedMapSlicePseudofunctor Y.structureMap m).obj
          (LocallyDiscrete.mk (op T))).of.obj.ev j
          ≫ pullback.fst Y.structureMap T.hom
        = ξ.of.obj.ev (e j) ≫ pullback.fst Y.structureMap T.hom := by
    intro n m T ξ e j
    exact congrArg (· ≫ pullback.fst Y.structureMap T.hom)
      (PrestableMap.reindex_ev ξ.of.obj e j)
  -- the two evaluations at the node agree on the glued family
  have hkey : A.of.obj.ev i₁ ≫ pullback.fst Y.structureMap S.hom
      = B.of.obj.ev i₂ ≫ pullback.fst Y.structureMap S.hom := by
    rw [← PrestableMap.marking_comp_map, ← PrestableMap.marking_comp_map]
    simp only [Category.assoc, ← ha, ← hb]
    rw [← Category.assoc (A.of.obj.curve.marking i₁) a,
      ← Category.assoc (B.of.obj.curve.marking i₂) b, h.w]
  -- destructure the finite-type models
  obtain ⟨TA, hTAft, ηA, φA, θA⟩ := mA
  obtain ⟨TB, hTBft, ηB, φB, θB⟩ := mB
  haveI : LocallyOfFiniteType TA.hom := hTAft.1
  haveI : QuasiCompact TA.hom := hTAft.2
  haveI : LocallyOfFiniteType TB.hom := hTBft.1
  haveI : QuasiCompact TB.hom := hTBft.2
  -- the classifying maps land in the degree loci
  have hφA : φA.left ⁻¹ᵁ markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁ = ⊤ := by
    have h1 := hbc φA ηA β₁
    rw [hiso ⟨θA⟩ β₁, hA] at h1
    exact h1.symm
  have hφB : φB.left ⁻¹ᵁ markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂ = ⊤ := by
    have h1 := hbc φB ηB β₂
    rw [hiso ⟨θB⟩ β₂, hB] at h1
    exact h1.symm
  obtain ⟨ψA, hψA⟩ := (((homdeg_base_loci.{0} Y n₁ TA ηA).2.2.2.2.1 S φA).2 β₁).mp
    (show markedMapDescendedDegreeOpen Y.structureMap n₁ S
      (((markedMapSlicePseudofunctor Y.structureMap n₁).map φA.op.toLoc).toFunctor.obj
        ηA) β₁ = ⊤ from by rw [hiso ⟨θA⟩ β₁]; exact hA) |>.exists
  obtain ⟨ψB, hψB⟩ := (((homdeg_base_loci.{0} Y n₂ TB ηB).2.2.2.2.1 S φB).2 β₂).mp
    (show markedMapDescendedDegreeOpen Y.structureMap n₂ S
      (((markedMapSlicePseudofunctor Y.structureMap n₂).map φB.op.toLoc).toFunctor.obj
        ηB) β₂ = ⊤ from by rw [hiso ⟨θB⟩ β₂]; exact hB) |>.exists
  -- restrict the models to their degree loci
  set ηA' := ((markedMapSlicePseudofunctor Y.structureMap n₁).map
      ((Over.homMk (markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι rfl :
        Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
          ⟶ TA).op.toLoc)).toFunctor.obj ηA with hηA'def
  set ηB' := ((markedMapSlicePseudofunctor Y.structureMap n₂).map
      ((Over.homMk (markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι rfl :
        Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom)
          ⟶ TB).op.toLoc)).toFunctor.obj ηB with hηB'def
  have hηA' : markedMapDescendedDegreeOpen Y.structureMap n₁
      (Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)) ηA' β₁
      = ⊤ := by
    rw [hbc]
    apply top_unique
    intro x _
    exact x.2
  have hηB' : markedMapDescendedDegreeOpen Y.structureMap n₂
      (Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom)) ηB' β₂
      = ⊤ := by
    rw [hbc]
    apply top_unique
    intro x _
    exact x.2
  haveI hclA : IsClosedImmersion
      (markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι :=
    ((homdeg_base_loci.{0} Y n₁ TA ηA).1 β₁).2.1
  haveI hclB : IsClosedImmersion
      (markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι :=
    ((homdeg_base_loci.{0} Y n₂ TB ηB).1 β₂).2.1
  -- the product of the two restricted bases
  set P : Over (Spec (.of ℂ)) := Over.mk (pullback.fst
      ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
      ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom) ≫
    ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)) with hPdef
  set πA_P : P ⟶ Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom) :=
    Over.homMk (pullback.fst
      ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
      ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom)) rfl with hπA_Pdef
  set πB_P : P ⟶ Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom) :=
    Over.homMk (pullback.snd
      ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
      ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom))
      pullback.condition.symm with hπB_Pdef
  set ηA_P := ((markedMapSlicePseudofunctor Y.structureMap n₁).map
    πA_P.op.toLoc).toFunctor.obj ηA' with hηA_Pdef
  set ηB_P := ((markedMapSlicePseudofunctor Y.structureMap n₂).map
    πB_P.op.toLoc).toFunctor.obj ηB' with hηB_Pdef
  have hηA_P : markedMapDescendedDegreeOpen Y.structureMap n₁ P ηA_P β₁ = ⊤ := by
    rw [hbc, hηA', Scheme.Hom.preimage_top]
  have hηB_P : markedMapDescendedDegreeOpen Y.structureMap n₂ P ηB_P β₂ = ⊤ := by
    rw [hbc, hηB', Scheme.Hom.preimage_top]
  -- evaluations to Y over the product agree over the diagonal pullback
  have hevY : ∀ {m : ℕ} {T : Over (Spec (.of ℂ))}
      (ξ : (markedMapSlicePseudofunctor Y.structureMap m).obj (LocallyDiscrete.mk (op T)))
      (j : Fin m),
      (ξ.of.obj.ev j ≫ pullback.fst Y.structureMap T.hom) ≫ Y.structureMap = T.hom := by
    intro m T ξ j
    rw [Category.assoc, pullback.condition, ← Category.assoc, PrestableMap.ev_comp,
      Category.id_comp]
  haveI : IsSeparated Y.structureMap := inferInstance
  haveI : IsClosedImmersion (pullback.diagonal Y.structureMap) :=
    IsSeparated.isClosedImmersion_diagonal
  set pairP : P.left ⟶ pullback Y.structureMap Y.structureMap :=
    pullback.lift (ηA_P.of.obj.ev i₁ ≫ pullback.fst Y.structureMap P.hom)
      (ηB_P.of.obj.ev i₂ ≫ pullback.fst Y.structureMap P.hom)
      (by rw [hevY, hevY]) with hpairPdef
  set E : Over (Spec (.of ℂ)) :=
    Over.mk (pullback.fst pairP (pullback.diagonal Y.structureMap) ≫ P.hom) with hEdef
  set ιE : E.left ⟶ P.left := pullback.fst pairP (pullback.diagonal Y.structureMap) with hιEdef
  haveI : IsClosedImmersion ιE := inferInstance
  have hevE : ιE ≫ (ηA_P.of.obj.ev i₁ ≫ pullback.fst Y.structureMap P.hom)
      = ιE ≫ (ηB_P.of.obj.ev i₂ ≫ pullback.fst Y.structureMap P.hom) := by
    have h1 : ιE ≫ pairP = pullback.snd pairP (pullback.diagonal Y.structureMap) ≫
        pullback.diagonal Y.structureMap := pullback.condition
    have hfst : pairP ≫ pullback.fst Y.structureMap Y.structureMap
        = ηA_P.of.obj.ev i₁ ≫ pullback.fst Y.structureMap P.hom :=
      pullback.lift_fst _ _ _
    have hsnd : pairP ≫ pullback.snd Y.structureMap Y.structureMap
        = ηB_P.of.obj.ev i₂ ≫ pullback.fst Y.structureMap P.hom :=
      pullback.lift_snd _ _ _
    calc ιE ≫ (ηA_P.of.obj.ev i₁ ≫ pullback.fst Y.structureMap P.hom)
        = ιE ≫ pairP ≫ pullback.fst Y.structureMap Y.structureMap :=
          congrArg _ hfst.symm
      _ = pullback.snd pairP (pullback.diagonal Y.structureMap) := by
          rw [← Category.assoc ιE pairP, h1, Category.assoc, pullback.diagonal_fst,
            Category.comp_id]
      _ = ιE ≫ pairP ≫ pullback.snd Y.structureMap Y.structureMap := by
          rw [← Category.assoc ιE pairP, h1, Category.assoc, pullback.diagonal_snd,
            Category.comp_id]
      _ = ιE ≫ (ηB_P.of.obj.ev i₂ ≫ pullback.fst Y.structureMap P.hom) :=
          congrArg _ hsnd
  -- S maps to the product of the restricted bases, then to the diagonal locus
  set pairS : S.left ⟶ P.left := pullback.lift ψA.left ψB.left (ψA.w.trans ψB.w.symm) with hpairSdef
  have hψAleft : ψA.left ≫
      (Over.homMk (markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι rfl :
        Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
          ⟶ TA).left = φA.left := by
    have h := congrArg (fun f => f.left) hψA
    simpa using h
  have hψBleft : ψB.left ≫
      (Over.homMk (markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι rfl :
        Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom)
          ⟶ TB).left = φB.left := by
    have h := congrArg (fun f => f.left) hψB
    simpa using h
  have hpairSπA : pairS ≫ πA_P.left = ψA.left := pullback.lift_fst _ _ _
  have hpairSπB : pairS ≫ πB_P.left = ψB.left := pullback.lift_snd _ _ _
  set σ_left : S.left ⟶ E.left := pullback.lift pairS
    (A.of.obj.ev i₁ ≫ pullback.fst Y.structureMap S.hom) (by
      apply pullback.hom_ext
      · have hfstP : pairP ≫ pullback.fst Y.structureMap Y.structureMap
            = ηA_P.of.obj.ev i₁ ≫ pullback.fst Y.structureMap P.hom :=
          pullback.lift_fst _ _ _
        calc (pairS ≫ pairP) ≫ pullback.fst Y.structureMap Y.structureMap
            = pairS ≫ (ηA_P.of.obj.ev i₁ ≫ pullback.fst Y.structureMap P.hom) := by
              rw [Category.assoc, hfstP]
          _ = ψA.left ≫ (ηA'.of.obj.ev i₁ ≫
                pullback.fst Y.structureMap
                  ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)) := by
              rw [ePull πA_P ηA' i₁, ← Category.assoc, hpairSπA]
              simp only [Over.mk_hom]
          _ = φA.left ≫ (ηA.of.obj.ev i₁ ≫ pullback.fst Y.structureMap TA.hom) := by
              have eA' := ePull (Over.homMk
                (markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι rfl :
                Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
                  ⟶ TA) ηA i₁
              simp only [Over.mk_hom] at eA'
              rw [eA', ← Category.assoc, hψAleft]
          _ = A.of.obj.ev i₁ ≫ pullback.fst Y.structureMap S.hom := by
              rw [← ePull φA ηA i₁, eIso ⟨θA⟩ i₁]
          _ = (A.of.obj.ev i₁ ≫ pullback.fst Y.structureMap S.hom) ≫
                pullback.diagonal Y.structureMap ≫
                pullback.fst Y.structureMap Y.structureMap := by
              rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      · have hsndP : pairP ≫ pullback.snd Y.structureMap Y.structureMap
            = ηB_P.of.obj.ev i₂ ≫ pullback.fst Y.structureMap P.hom :=
          pullback.lift_snd _ _ _
        calc (pairS ≫ pairP) ≫ pullback.snd Y.structureMap Y.structureMap
            = pairS ≫ (ηB_P.of.obj.ev i₂ ≫ pullback.fst Y.structureMap P.hom) := by
              rw [Category.assoc, hsndP]
          _ = ψB.left ≫ (ηB'.of.obj.ev i₂ ≫
                pullback.fst Y.structureMap
                  ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom)) := by
              rw [ePull πB_P ηB' i₂, ← Category.assoc, hpairSπB]
              simp only [Over.mk_hom]
          _ = φB.left ≫ (ηB.of.obj.ev i₂ ≫ pullback.fst Y.structureMap TB.hom) := by
              have eB' := ePull (Over.homMk
                (markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι rfl :
                Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom)
                  ⟶ TB) ηB i₂
              simp only [Over.mk_hom] at eB'
              rw [eB', ← Category.assoc, hψBleft]
          _ = B.of.obj.ev i₂ ≫ pullback.fst Y.structureMap S.hom := by
              rw [← ePull φB ηB i₂, eIso ⟨θB⟩ i₂]
          _ = A.of.obj.ev i₁ ≫ pullback.fst Y.structureMap S.hom := hkey.symm
          _ = (A.of.obj.ev i₁ ≫ pullback.fst Y.structureMap S.hom) ≫
                pullback.diagonal Y.structureMap ≫
                pullback.snd Y.structureMap Y.structureMap := by
              rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]) with hσ_leftdef
  set σ : S ⟶ E := Over.homMk σ_left (by
    show σ_left ≫ (ιE ≫ (pullback.fst
        ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
        ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom) ≫
      ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom))) = S.hom
    rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, ← Category.assoc,
      pullback.lift_fst, Category.assoc]
    exact ψA.w) with hσdef
  set πA_E : E ⟶ Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom) :=
    Over.homMk (ιE ≫ pullback.fst
      ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
      ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom))
      (Category.assoc _ _ _) with hπA_Edef
  set πB_E : E ⟶ Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom) :=
    Over.homMk (ιE ≫ pullback.snd
      ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
      ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom))
      ((Category.assoc _ _ _).trans (congrArg _ pullback.condition.symm)) with hπB_Edef
  have hσπA : σ ≫ πA_E = ψA := by
    ext
    show σ_left ≫ (ιE ≫ pullback.fst
        ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
        ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom)) = ψA.left
    rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]
  have hσπB : σ ≫ πB_E = ψB := by
    ext
    show σ_left ≫ (ιE ≫ pullback.snd
        ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
        ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom)) = ψB.left
    rw [← Category.assoc, pullback.lift_fst, pullback.lift_snd]
  -- pull the restricted models back to E and reindex to the single node marking
  set ηA_E := ((markedMapSlicePseudofunctor Y.structureMap n₁).map
    πA_E.op.toLoc).toFunctor.obj ηA' with hηA_Edef
  set ηB_E := ((markedMapSlicePseudofunctor Y.structureMap n₂).map
    πB_E.op.toLoc).toFunctor.obj ηB' with hηB_Edef
  have hηA_E : markedMapDescendedDegreeOpen Y.structureMap n₁ E ηA_E β₁ = ⊤ := by
    have h1 := hbc πA_E ηA' β₁
    rw [hηA', Scheme.Hom.preimage_top] at h1
    exact h1
  have hηB_E : markedMapDescendedDegreeOpen Y.structureMap n₂ E ηB_E β₂ = ⊤ := by
    have h1 := hbc πB_E ηB' β₂
    rw [hηB', Scheme.Hom.preimage_top] at h1
    exact h1
  set e₁ : Fin (0 + 1) ↪ Fin n₁ :=
    ⟨fun _ => i₁, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩ with he₁def
  set e₂ : Fin (0 + 1) ↪ Fin n₂ :=
    ⟨fun _ => i₂, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩ with he₂def
  set ηA_E1 : (markedMapSlicePseudofunctor Y.structureMap (0 + 1)).obj
      (LocallyDiscrete.mk (op E)) := ⟨⟨ηA_E.of.obj.reindex e₁, ηA_E.of.property⟩⟩ with hηA_E1def
  set ηB_E1 : (markedMapSlicePseudofunctor Y.structureMap (0 + 1)).obj
      (LocallyDiscrete.mk (op E)) := ⟨⟨ηB_E.of.obj.reindex e₂, ηB_E.of.property⟩⟩ with hηB_E1def
  have hηA_E1 : markedMapDescendedDegreeOpen Y.structureMap (0 + 1) E ηA_E1 β₁ = ⊤ := by
    rw [hηA_E1def, oneNode_degree_reindex Y E ηA_E e₁ β₁]
    exact hηA_E
  have hηB_E1 : markedMapDescendedDegreeOpen Y.structureMap (0 + 1) E ηB_E1 β₂ = ⊤ := by
    rw [hηB_E1def, oneNode_degree_reindex Y E ηB_E e₂ β₂]
    exact hηB_E
  have hev : ηA_E1.of.obj.ev (Fin.last 0) = ηB_E1.of.obj.ev (Fin.last 0) := by
    apply pullback.hom_ext
    · calc ηA_E1.of.obj.ev (Fin.last 0) ≫ pullback.fst Y.structureMap E.hom
          = ηA_E.of.obj.ev i₁ ≫ pullback.fst Y.structureMap E.hom := eReindex ηA_E e₁ _
        _ = ιE ≫ (ηA_P.of.obj.ev i₁ ≫ pullback.fst Y.structureMap P.hom) :=
            (ePull πA_E ηA' i₁).trans ((Category.assoc _ _ _).trans
              (congrArg _ (ePull πA_P ηA' i₁).symm))
        _ = ιE ≫ (ηB_P.of.obj.ev i₂ ≫ pullback.fst Y.structureMap P.hom) := hevE
        _ = ηB_E.of.obj.ev i₂ ≫ pullback.fst Y.structureMap E.hom :=
            ((congrArg _ (ePull πB_P ηB' i₂)).trans (Category.assoc _ _ _).symm).trans
              (ePull πB_E ηB' i₂).symm
        _ = ηB_E1.of.obj.ev (Fin.last 0) ≫ pullback.fst Y.structureMap E.hom :=
            (eReindex ηB_E e₂ _).symm
    · rw [PrestableMap.ev_comp, PrestableMap.ev_comp]
  -- glue over E
  obtain ⟨aE, bE, hpE, haEbase, hbEbase, haEmap, hbEmap⟩ :=
    seidelClutchDiagram ηA_E1.of.obj ηB_E1.of.obj hev
  set G_E : (markedMapSlicePseudofunctor Y.structureMap (0 + 0)).obj
      (LocallyDiscrete.mk (op E)) :=
    ⟨⟨prestableMapGluing ηA_E1.of.obj ηB_E1.of.obj hev,
      (seidelClutchMap ηA_E1.of.obj ηB_E1.of.obj ηA_E1.of.property
        ηB_E1.of.property hev).1⟩⟩ with hG_Edef
  haveI : LocallyOfFiniteType E.hom := inferInstanceAs
    (LocallyOfFiniteType (ιE ≫ (pullback.fst
      ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
      ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom) ≫
      ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom))))
  haveI : QuasiCompact E.hom := inferInstanceAs
    (QuasiCompact (ιE ≫ (pullback.fst
      ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
      ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom) ≫
      ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom))))
  have hfibre : ∀ s : ComplexPoint E,
      markedMapFibreDegree Y.scheme Y.structureMap (0 + 0)
          (((markedMapSlicePseudofunctor Y.structureMap (0 + 0)).map
            s.op.toLoc).toFunctor.obj G_E) = β₁ + β₂ := by
    intro s
    obtain ⟨a_s, b_s, hp_s, -, -, ha_s, hb_s⟩ := oneNode_pullback_pushout Y s
      ηA_E1 ηB_E1 G_E (Fin.last 0) (Fin.last 0) aE bE hpE haEmap hbEmap
    have hfib : markedMapFibreDegree Y.scheme Y.structureMap (0 + 0)
          (((markedMapSlicePseudofunctor Y.structureMap (0 + 0)).map
            s.op.toLoc).toFunctor.obj G_E)
        = markedMapFibreDegree Y.scheme Y.structureMap (0 + 1)
            (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
              s.op.toLoc).toFunctor.obj ηA_E1)
          + markedMapFibreDegree Y.scheme Y.structureMap (0 + 1)
            (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
              s.op.toLoc).toFunctor.obj ηB_E1) :=
      oneNode_fibreDegree (Over.mk Y.structureMap) _ _ _ (Fin.last 0) (Fin.last 0)
        a_s b_s hp_s ha_s hb_s
    rw [oneNode_fibreDegree_of_descendedDegreeOpen_top Y ηA_E1 β₁ hηA_E1 s,
      oneNode_fibreDegree_of_descendedDegreeOpen_top Y ηB_E1 β₂ hηB_E1 s] at hfib
    exact hfib
  have hGE : markedMapDescendedDegreeOpen Y.structureMap (0 + 0) E G_E (β₁ + β₂) = ⊤ :=
    descendedDegreeOpen_top_of_fibreDegree Y.structureMap (0 + 0) E G_E (β₁ + β₂) hfibre
  obtain ⟨a_σ, b_σ, hp_σ, ha_σbase, hb_σbase, ha_σ, hb_σ⟩ :=
    oneNode_pullback_pushout Y σ ηA_E1 ηB_E1 G_E (Fin.last 0) (Fin.last 0)
      aE bE hpE haEmap hbEmap
  have hGσ : markedMapDescendedDegreeOpen Y.structureMap (0 + 0) S
      (((markedMapSlicePseudofunctor Y.structureMap (0 + 0)).map
        σ.op.toLoc).toFunctor.obj G_E) (β₁ + β₂) = ⊤ := by
    rw [hbc, hGE, Scheme.Hom.preimage_top]
  -- identify the σ-pullback of ηA_E with A, hence of ηA_E1 with the reindex of A
  have step1 : (((markedMapSlicePseudofunctor Y.structureMap n₁).map
        ψA.op.toLoc).toFunctor.obj ηA')
      ≅ (((markedMapSlicePseudofunctor Y.structureMap n₁).map
        σ.op.toLoc).toFunctor.obj ηA_E) := by
    have h := (Cat.Hom.toNatIso ((markedMapSlicePseudofunctor Y.structureMap n₁).mapComp
      πA_E.op.toLoc σ.op.toLoc)).app ηA'
    rw [show πA_E.op.toLoc ≫ σ.op.toLoc = ψA.op.toLoc by exact congrArg (fun f => f.op.toLoc) hσπA] at h
    exact h
  have step2 : (((markedMapSlicePseudofunctor Y.structureMap n₁).map
        φA.op.toLoc).toFunctor.obj ηA)
      ≅ (((markedMapSlicePseudofunctor Y.structureMap n₁).map
        ψA.op.toLoc).toFunctor.obj ηA') := by
    have h := (Cat.Hom.toNatIso ((markedMapSlicePseudofunctor Y.structureMap n₁).mapComp
      (Over.homMk (markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι rfl :
        Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
          ⟶ TA).op.toLoc ψA.op.toLoc)).app ηA
    rw [show (Over.homMk (markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι rfl :
          Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₁ TA ηA β₁).ι ≫ TA.hom)
            ⟶ TA).op.toLoc ≫ ψA.op.toLoc = φA.op.toLoc by exact congrArg (fun f => f.op.toLoc) hψA] at h
    exact h
  have stepB1 : (((markedMapSlicePseudofunctor Y.structureMap n₂).map
        ψB.op.toLoc).toFunctor.obj ηB')
      ≅ (((markedMapSlicePseudofunctor Y.structureMap n₂).map
        σ.op.toLoc).toFunctor.obj ηB_E) := by
    have h := (Cat.Hom.toNatIso ((markedMapSlicePseudofunctor Y.structureMap n₂).mapComp
      πB_E.op.toLoc σ.op.toLoc)).app ηB'
    rw [show πB_E.op.toLoc ≫ σ.op.toLoc = ψB.op.toLoc by exact congrArg (fun f => f.op.toLoc) hσπB] at h
    exact h
  have stepB2 : (((markedMapSlicePseudofunctor Y.structureMap n₂).map
        φB.op.toLoc).toFunctor.obj ηB)
      ≅ (((markedMapSlicePseudofunctor Y.structureMap n₂).map
        ψB.op.toLoc).toFunctor.obj ηB') := by
    have h := (Cat.Hom.toNatIso ((markedMapSlicePseudofunctor Y.structureMap n₂).mapComp
      (Over.homMk (markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι rfl :
        Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom)
          ⟶ TB).op.toLoc ψB.op.toLoc)).app ηB
    rw [show (Over.homMk (markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι rfl :
          Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n₂ TB ηB β₂).ι ≫ TB.hom)
            ⟶ TB).op.toLoc ≫ ψB.op.toLoc = φB.op.toLoc by exact congrArg (fun f => f.op.toLoc) hψB] at h
    exact h
  set uAσ : (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
        σ.op.toLoc).toFunctor.obj ηA_E1)
      ≅ (⟨⟨A.of.obj.reindex e₁, A.of.property⟩⟩ :
        (markedMapSlicePseudofunctor Y.structureMap (0 + 1)).obj
          (LocallyDiscrete.mk (op S))) :=
    eqToIso (by
      rw [markedMapSlicePseudofunctor_map_obj]) ≪≫
    Core.isoMk (ObjectProperty.isoMk _
      ((PrestableMap.reindexFunctor e₁).mapIso
        ((ObjectProperty.ι _).mapIso (step1.symm.trans (step2.symm.trans θA)).hom.iso)))
    with huAσdef
  set uBσ : (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
        σ.op.toLoc).toFunctor.obj ηB_E1)
      ≅ (⟨⟨B.of.obj.reindex e₂, B.of.property⟩⟩ :
        (markedMapSlicePseudofunctor Y.structureMap (0 + 1)).obj
          (LocallyDiscrete.mk (op S))) :=
    eqToIso (by
      rw [markedMapSlicePseudofunctor_map_obj]) ≪≫
    Core.isoMk (ObjectProperty.isoMk _
      ((PrestableMap.reindexFunctor e₂).mapIso
        ((ObjectProperty.ι _).mapIso (stepB1.symm.trans (stepB2.symm.trans θB)).hom.iso)))
    with huBσdef
  set uA_total := (ObjectProperty.ι _).mapIso uAσ.hom.iso with huA_totaldef
  set uB_total := (ObjectProperty.ι _).mapIso uBσ.hom.iso with huB_totaldef
  haveI : IsIso uA_total.hom.curve :=
    (PrestableMap.isIso_iff_isIso_curve _).mp (Iso.isIso_hom uA_total)
  haveI : IsIso uB_total.hom.curve :=
    (PrestableMap.isIso_iff_isIso_curve _).mp (Iso.isIso_hom uB_total)
  set e₂A : (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
        σ.op.toLoc).toFunctor.obj ηA_E1).of.obj.curve.total
      ≅ A.of.obj.curve.total :=
    ⟨uA_total.hom.curve.hom, uA_total.inv.curve.hom,
    congrArg (fun f => f.curve.hom) (Iso.hom_inv_id uA_total),
    congrArg (fun f => f.curve.hom) (Iso.inv_hom_id uA_total)⟩ with he₂Adef
  set e₂B : (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
        σ.op.toLoc).toFunctor.obj ηB_E1).of.obj.curve.total
      ≅ B.of.obj.curve.total :=
    ⟨uB_total.hom.curve.hom, uB_total.inv.curve.hom,
    congrArg (fun f => f.curve.hom) (Iso.hom_inv_id uB_total),
    congrArg (fun f => f.curve.hom) (Iso.inv_hom_id uB_total)⟩ with he₂Bdef
  set e₀ : Fin 0 ↪ Fin k := ⟨Fin.elim0, fun i => Fin.elim0 i⟩ with he₀def
  set G0 : (markedMapSlicePseudofunctor Y.structureMap (0 + 0)).obj
      (LocallyDiscrete.mk (op S)) := ⟨⟨G.of.obj.reindex e₀, G.of.property⟩⟩ with hG0def
  set a' : (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
        σ.op.toLoc).toFunctor.obj ηA_E1).of.obj.curve.total
      ⟶ G.of.obj.curve.total := e₂A.hom ≫ a with ha'def
  set b' : (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
        σ.op.toLoc).toFunctor.obj ηB_E1).of.obj.curve.total
      ⟶ G.of.obj.curve.total := e₂B.hom ≫ b with hb'def
  have hmA : (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
        σ.op.toLoc).toFunctor.obj ηA_E1).of.obj.curve.marking (Fin.last 0) ≫ e₂A.hom
      = A.of.obj.curve.marking i₁ := by
    have h1 := uA_total.hom.curve.marking_comp_hom (Fin.last 0)
    exact h1
  have hmB : (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
        σ.op.toLoc).toFunctor.obj ηB_E1).of.obj.curve.marking (Fin.last 0) ≫ e₂B.hom
      = B.of.obj.curve.marking i₂ := by
    have h1 := uB_total.hom.curve.marking_comp_hom (Fin.last 0)
    exact h1
  have hpG0 : IsPushout
      ((((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map σ.op.toLoc).toFunctor.obj
        ηA_E1).of.obj.curve.marking (Fin.last 0))
      ((((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map σ.op.toLoc).toFunctor.obj
        ηB_E1).of.obj.curve.marking (Fin.last 0)) a' b' :=
    h.of_iso' (Iso.refl _) e₂A e₂B (Iso.refl _)
      (by rw [Iso.refl_hom, Category.id_comp]; exact hmA.symm)
      (by rw [Iso.refl_hom, Category.id_comp]; exact hmB.symm)
      (by rw [ha'def, Iso.refl_hom, Category.comp_id])
      (by rw [hb'def, Iso.refl_hom, Category.comp_id])
  -- compare the two pushouts over S
  set Eiso := hp_σ.isoIsPushout _ _ hpG0 with hEisodef
  have hinl : a_σ ≫ Eiso.hom = a' := hp_σ.inl_isoIsPushout_hom _ _ hpG0
  have hinr : b_σ ≫ Eiso.hom = b' := hp_σ.inr_isoIsPushout_hom _ _ hpG0
  have haBase : a ≫ G.of.obj.curve.toBase = A.of.obj.curve.toBase := by
    rw [← PrestableMap.w, ← Category.assoc, ha, PrestableMap.w]
  have hbBase : b ≫ G.of.obj.curve.toBase = B.of.obj.curve.toBase := by
    rw [← PrestableMap.w, ← Category.assoc, hb, PrestableMap.w]
  have hbase : Eiso.hom ≫ G0.of.obj.curve.toBase
      = (((markedMapSlicePseudofunctor Y.structureMap (0 + 0)).map
          σ.op.toLoc).toFunctor.obj G_E).of.obj.curve.toBase := by
    apply hp_σ.hom_ext
    · calc a_σ ≫ Eiso.hom ≫ G0.of.obj.curve.toBase
          = a' ≫ G.of.obj.curve.toBase :=
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ G0.of.obj.curve.toBase) hinl)
        _ = (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
              σ.op.toLoc).toFunctor.obj ηA_E1).of.obj.curve.toBase :=
            ((Category.assoc _ _ _).trans (congrArg _ haBase)).trans
              uA_total.hom.curve.hom_comp_toBase
        _ = a_σ ≫ (((markedMapSlicePseudofunctor Y.structureMap (0 + 0)).map
              σ.op.toLoc).toFunctor.obj G_E).of.obj.curve.toBase := ha_σbase.symm
    · calc b_σ ≫ Eiso.hom ≫ G0.of.obj.curve.toBase
          = b' ≫ G.of.obj.curve.toBase :=
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ G0.of.obj.curve.toBase) hinr)
        _ = (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
              σ.op.toLoc).toFunctor.obj ηB_E1).of.obj.curve.toBase :=
            ((Category.assoc _ _ _).trans (congrArg _ hbBase)).trans
              uB_total.hom.curve.hom_comp_toBase
        _ = b_σ ≫ (((markedMapSlicePseudofunctor Y.structureMap (0 + 0)).map
              σ.op.toLoc).toFunctor.obj G_E).of.obj.curve.toBase := hb_σbase.symm
  set curveIso : (((markedMapSlicePseudofunctor Y.structureMap (0 + 0)).map
        σ.op.toLoc).toFunctor.obj G_E).of.obj.curve ≅ G0.of.obj.curve :=
    PointedPrestableFamily.isoMk Eiso hbase (fun i => Fin.elim0 i) with hcurveIsodef
  have ha'mapG : a' ≫ G.of.obj.map
      = (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
          σ.op.toLoc).toFunctor.obj ηA_E1).of.obj.map := by
    rw [ha'def, Category.assoc, ha]
    exact uA_total.hom.hom_comp_map
  have hb'mapG : b' ≫ G.of.obj.map
      = (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
          σ.op.toLoc).toFunctor.obj ηB_E1).of.obj.map := by
    rw [hb'def, Category.assoc, hb]
    exact uB_total.hom.hom_comp_map
  have hcurveIso_hom : curveIso.hom.hom = Eiso.hom :=
    PointedPrestableFamily.isoMk_hom_hom _ _ _
  have hmap : curveIso.hom.hom ≫ G0.of.obj.map
      = (((markedMapSlicePseudofunctor Y.structureMap (0 + 0)).map
          σ.op.toLoc).toFunctor.obj G_E).of.obj.map := by
    rw [hcurveIso_hom]
    apply pullback.hom_ext
    · apply hp_σ.hom_ext
      · calc a_σ ≫ Eiso.hom ≫ G0.of.obj.map ≫ pullback.fst Y.structureMap S.hom
            = a' ≫ G.of.obj.map ≫ pullback.fst Y.structureMap S.hom :=
              (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (G0.of.obj.map ≫ pullback.fst Y.structureMap S.hom)) hinl)
          _ = (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
                σ.op.toLoc).toFunctor.obj ηA_E1).of.obj.map
                ≫ pullback.fst Y.structureMap S.hom :=
              (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst Y.structureMap S.hom) ha'mapG)
          _ = a_σ ≫ (((markedMapSlicePseudofunctor Y.structureMap (0 + 0)).map
                σ.op.toLoc).toFunctor.obj G_E).of.obj.map
                ≫ pullback.fst Y.structureMap S.hom :=
              (congrArg (· ≫ pullback.fst Y.structureMap S.hom) ha_σ.symm).trans (Category.assoc _ _ _)
      · calc b_σ ≫ Eiso.hom ≫ G0.of.obj.map ≫ pullback.fst Y.structureMap S.hom
            = b' ≫ G.of.obj.map ≫ pullback.fst Y.structureMap S.hom :=
              (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (G0.of.obj.map ≫ pullback.fst Y.structureMap S.hom)) hinr)
          _ = (((markedMapSlicePseudofunctor Y.structureMap (0 + 1)).map
                σ.op.toLoc).toFunctor.obj ηB_E1).of.obj.map
                ≫ pullback.fst Y.structureMap S.hom :=
              (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst Y.structureMap S.hom) hb'mapG)
          _ = b_σ ≫ (((markedMapSlicePseudofunctor Y.structureMap (0 + 0)).map
                σ.op.toLoc).toFunctor.obj G_E).of.obj.map
                ≫ pullback.fst Y.structureMap S.hom :=
              (congrArg (· ≫ pullback.fst Y.structureMap S.hom) hb_σ.symm).trans (Category.assoc _ _ _)
    · exact (Category.assoc _ _ _).trans
        ((congrArg _ (PrestableMap.w _)).trans (hbase.trans (PrestableMap.w _).symm))
  set objIso : (((markedMapSlicePseudofunctor Y.structureMap (0 + 0)).map
        σ.op.toLoc).toFunctor.obj G_E) ≅ G0 :=
    Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk curveIso hmap)) with hobjIsodef
  have hG0top : markedMapDescendedDegreeOpen Y.structureMap (0 + 0) S G0 (β₁ + β₂) = ⊤ := by
    have h1 := hiso ⟨objIso⟩ (β₁ + β₂)
    rw [hGσ] at h1
    exact h1.symm
  rw [← oneNode_degree_reindex Y S G e₀ (β₁ + β₂)]
  exact hG0top

/-- Classes add in every family of genus-zero maps glued along one marking of each piece. -/
theorem oneNode_familyDegree (Y : SmoothProjectiveComplexVariety) {n₁ n₂ k : ℕ}
    (S : Over (Spec (.of ℂ)))
    (A : (markedMapSlicePseudofunctor Y.structureMap n₁).obj (LocallyDiscrete.mk (op S)))
    (B : (markedMapSlicePseudofunctor Y.structureMap n₂).obj (LocallyDiscrete.mk (op S)))
    (G : (markedMapSlicePseudofunctor Y.structureMap k).obj (LocallyDiscrete.mk (op S)))
    (i₁ : Fin n₁) (i₂ : Fin n₂)
    (β₁ β₂ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hA : markedMapDescendedDegreeOpen Y.structureMap n₁ S A β₁ = ⊤)
    (hB : markedMapDescendedDegreeOpen Y.structureMap n₂ S B β₂ = ⊤)
    (a : A.of.obj.curve.total ⟶ G.of.obj.curve.total)
    (b : B.of.obj.curve.total ⟶ G.of.obj.curve.total)
    (h : IsPushout (A.of.obj.curve.marking i₁) (B.of.obj.curve.marking i₂) a b)
    (ha : a ≫ G.of.obj.map = A.of.obj.map) (hb : b ≫ G.of.obj.map = B.of.obj.map) :
    markedMapDescendedDegreeOpen Y.structureMap k S G (β₁ + β₂) = ⊤ := by
  haveI : IsGrothendieckProjective Y.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  -- test the degree on the jointly surjective family of affine bases over S
  refine ((homdeg_base_loci.{1} Y k S G).2.2.2.2.2 (β₁ + β₂)
    (Σ (AAlg : Type) (_ : CommRing AAlg) (alg : Algebra ℂ AAlg),
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ AAlg))) ⟶ S))
    (fun i : Σ (AAlg : Type) (_ : CommRing AAlg) (alg : Algebra ℂ AAlg),
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ AAlg))) ⟶ S) =>
      letI := i.2.1; letI := i.2.2.1
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ i.1))))
    (fun i : Σ (AAlg : Type) (_ : CommRing AAlg) (alg : Algebra ℂ AAlg),
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ AAlg))) ⟶ S) => i.2.2.2) ?_).mpr ?_
  · intro s
    obtain ⟨U, hUaff, hsU⟩ : ∃ U : S.left.Opens, IsAffineOpen U ∧ s ∈ U := by
      obtain ⟨V, ⟨U, hU, rfl⟩, hxV, -⟩ :=
        (Scheme.isBasis_affineOpens S.left).exists_subset_of_mem_open (Set.mem_univ s)
          isOpen_univ
      exact ⟨U, hU, hxV⟩
    have hi : U ≤ S.hom ⁻¹ᵁ ⊤ := by
      rw [Scheme.Hom.preimage_top]; exact le_top
    let φ : ℂ →+* Γ(S.left, U) :=
      (S.hom.appLE ⊤ U hi).hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    letI algI : Algebra ℂ Γ(S.left, U) := φ.toAlgebra
    refine ⟨⟨Γ(S.left, U), inferInstance, algI, Over.homMk hUaff.fromSpec ?_⟩,
      hUaff.isoSpec.hom ⟨s, hsU⟩, ?_⟩
    · show hUaff.fromSpec ≫ S.hom = Spec.map (CommRingCat.ofHom ((S.hom.appLE ⊤ U hi).hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom))
      have key := AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec S.hom
        (isAffineOpen_top _) hUaff hi
      rw [← key, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
      simp [Scheme.Hom.appLE]
    · show hUaff.fromSpec (hUaff.isoSpec.hom ⟨s, hsU⟩) = s
      rw [← hUaff.isoSpec_inv_ι, Scheme.Hom.comp_apply]
      exact congrArg U.ι (congrArg (fun f => f.base ⟨s, hsU⟩) (Iso.hom_inv_id hUaff.isoSpec))
  · intro i
    obtain ⟨mA⟩ := @exists_finite_type_model ℂ _ Y.scheme Y.structureMap _ _ _ _ n₁ i.1
      i.2.1 i.2.2.1
      (((markedMapSlicePseudofunctor Y.structureMap n₁).map
        i.2.2.2.op.toLoc).toFunctor.obj A)
    obtain ⟨mB⟩ := @exists_finite_type_model ℂ _ Y.scheme Y.structureMap _ _ _ _ n₂ i.1
      i.2.1 i.2.2.1
      (((markedMapSlicePseudofunctor Y.structureMap n₂).map
        i.2.2.2.op.toLoc).toFunctor.obj B)
    obtain ⟨a', b', hp', -, -, ha', hb'⟩ := oneNode_pullback_pushout Y i.2.2.2 A B G
      i₁ i₂ a b h ha hb
    have hA' : markedMapDescendedDegreeOpen Y.structureMap n₁ _
        (((markedMapSlicePseudofunctor Y.structureMap n₁).map
          i.2.2.2.op.toLoc).toFunctor.obj A) β₁ = ⊤ := by
      rw [(((homdeg_base_loci.{0} Y n₁ S A).2.2.2.2.1 _ i.2.2.2).1 β₁).1, hA,
        Scheme.Hom.preimage_top]
    have hB' : markedMapDescendedDegreeOpen Y.structureMap n₂ _
        (((markedMapSlicePseudofunctor Y.structureMap n₂).map
          i.2.2.2.op.toLoc).toFunctor.obj B) β₂ = ⊤ := by
      rw [(((homdeg_base_loci.{0} Y n₂ S B).2.2.2.2.1 _ i.2.2.2).1 β₂).1, hB,
        Scheme.Hom.preimage_top]
    show markedMapDescendedDegreeOpen Y.structureMap k _
        (((markedMapSlicePseudofunctor Y.structureMap k).map
          i.2.2.2.op.toLoc).toFunctor.obj G) (β₁ + β₂) = ⊤
    exact oneNode_familyDegree_of_finiteTypeModels Y _ _ _ i₁ i₂ β₁ β₂ hA' hB'
      a' b' hp' ha' hb' mA mB

end HodgeAtoms
