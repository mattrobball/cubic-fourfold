module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_unique
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_relative_data
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.whiskerLeft_open_immersion
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

public noncomputable section


open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "E[" s "]" => HodgeAtoms.Stack.QuotientStackObj.E (EdidinGrahamGoodPair.torsorObject (standardBorelPair s))

/-- An equivariant morphism induces a morphism of finite models, compatible with the fibres and with
the topological finite models. It is smooth or a closed immersion when the given morphism is. -/
@[blueprint "HodgeAtoms.StandardBorelStage.exists_map"]
theorem StandardBorelStage.exists_map {s : ℕ} {b : StandardBorelBase s}
    {W W' : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    [ModObj (T₁).X W'.over] [MulAction ℂˣ (ComplexPoint W'.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W'.over)]
    (hW : IsRankOneTorusAction W) (hW' : IsRankOneTorusAction W')
    (V : StandardBorelStage b W) (V' : StandardBorelStage b W') (g : W.over ⟶ W'.over)
    (gc : C(ComplexPoint W.over, ComplexPoint W'.over)) (hgc : ∀ x, gc x = Point.map g x)
    (hg : ∀ (t : ℂˣ) x, gc (t • x) = t • gc x) :
    ∃ G : V.variety.over ⟶ V'.variety.over,
      (∀ w, V.fibre w ≫ G = g ≫ V'.fibre w) ∧
      G.left ≫ V'.bundle.hom = V.bundle.hom ∧
      (∀ z, V'.points (Point.map G z) = (borelApproximationMap gc hg s).hom (V.points z)) ∧
      (Smooth g.left → Smooth G.left) ∧ (IsClosedImmersion g.left → IsClosedImmersion G.left) := by
  classical
  have hgm := smul_comp_of_points hW hW' g (fun t x => by
    rw [← hgc, ← hgc]
    exact hg t x)
  let := (standardBorelPair s).torsorObject.act
  have : HodgeAtoms.Stack.IsFppfGTorsor (G := (T₁).X) (standardBorelPair s).torsorObject.π :=
    (standardBorelPair s).torsorObject.isTorsor
  let h : E[s] ⊗ W.over ⟶ (Over.map (standardBorelPair s).quotient.hom).obj V'.bundle := E[s] ◁ g ≫ V'.cover
  have hinv' := ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp V'.associated).2
  obtain ⟨φ, hφ, -⟩ := isAlgebraicAssociatedBundle_existsUnique_hom V.associated (Z := V'.bundle) h
    (by
      rw [Category.assoc, ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp V'.associated).1.w,
        ← Category.assoc, whiskerLeft_fst])
    (by
      have h1 := congrArg ((T₁).X ◁ (E[s] ◁ g) ≫ ·) hinv'
      simp only [← Category.assoc] at h1
      change _ ≫ E[s] ◁ g ≫ V'.cover = _ ≫ E[s] ◁ g ≫ V'.cover
      simp only [← Category.assoc]
      refine Eq.trans (congrArg (· ≫ V'.cover) ?_) (h1.trans (congrArg (· ≫ V'.cover) ?_))
      · apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerLeft_fst, lift_fst, ← whiskerLeft_comp_assoc]
        · simp only [Category.assoc, whiskerLeft_snd, lift_snd, lift_snd_assoc, ← whiskerLeft_comp_assoc, hgm]
      · rw [whiskerLeft_snd])
  let G : V.variety.over ⟶ V'.variety.over := (Over.map (standardBorelPair s).quotient.hom).map φ
  have hcov : (show E[s] ⊗ W.over ⟶ V.variety.over from V.cover) ≫ G =
      E[s] ◁ g ≫ (show E[s] ⊗ W'.over ⟶ V'.variety.over from V'.cover) := hφ
  have hfib : ∀ w, V.fibre w ≫ G = g ≫ V'.fibre w := fun w => by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcov).trans ?_)
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ (show E[s] ⊗ W'.over ⟶ V'.variety.over from V'.cover)) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, lift_fst, Category.assoc, lift_fst]
      apply Over.OverMorphism.ext
      change W.over.hom ≫ w.left = g.left ≫ W'.over.hom ≫ w.left
      rw [← Category.assoc, g.w]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.assoc, lift_snd, Category.id_comp,
        Category.comp_id]
  have hb : G.left ≫ V'.bundle.hom = V.bundle.hom := φ.w.trans rfl
  have sq := ((V.map_isPullback V' g G hfib hb).map (Over.forget S)).flip
  have sq' := (isPullback_whiskerLeft_snd E[s] g).flip.map (Over.forget S)
  refine ⟨G, hfib, hb, fun z => ?_, fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨u, x, rfl⟩ := V.chart.cover_surjective z
    have h1 : Point.map G (Point.map V.cover (lift u x)) = Point.map V'.cover (lift u (gc x)) := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcov).trans ?_)
      rw [← Category.assoc]
      refine congrArg (· ≫ (show E[s] ⊗ W'.over ⟶ V'.variety.over from V'.cover)) ?_
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
      · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd, hgc]
        rfl
    refine (congrArg V'.points h1).trans ((((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp V'.chart).2 u).2 (gc x) |>.trans ?_)
    exact (borelApproximationMap_mk gc hg s _ x).symm.trans
      (congrArg (borelApproximationMap gc hg s).hom ((((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp V.chart).2 u).2 x).symm)
  · have : IsZariskiLocalAtTarget (@Smooth : MorphismProperty Scheme.{0}) :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth) (Q := RingHom.Smooth)
    have : MorphismProperty.DescendsAlong (@Smooth : MorphismProperty Scheme.{0})
        (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
      MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation (@Smooth)
    exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) sq V'.cover_fppf
      (MorphismProperty.of_isPullback (P := @Smooth) sq' hs)
  · have : MorphismProperty.DescendsAlong (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{0})
        (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
      MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation (@AlgebraicGeometry.IsClosedImmersion)
    exact MorphismProperty.of_isPullback_of_descendsAlong (P := @AlgebraicGeometry.IsClosedImmersion)
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) sq V'.cover_fppf
      (MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsClosedImmersion) sq' hs)

/-- Maps of finite models over the base are determined by their restrictions to the fibres. -/
@[blueprint "HodgeAtoms.StandardBorelStage.map_ext"]
theorem StandardBorelStage.map_ext {s : ℕ} {b : StandardBorelBase s}
    {W W' : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    [ModObj (T₁).X W'.over] [MulAction ℂˣ (ComplexPoint W'.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W'.over)]
    (V : StandardBorelStage b W) (V' : StandardBorelStage b W')
    (G G' : V.variety.over ⟶ V'.variety.over) (h : ∀ w, V.fibre w ≫ G = V.fibre w ≫ G') :
    G = G' := by
  exact V.hom_ext_fibre V' G G' h

/-- A Cartesian square of equivariant morphisms gives Cartesian squares of finite models. -/
@[blueprint "HodgeAtoms.StandardBorelStage.isPullback"]
theorem StandardBorelStage.isPullback {s : ℕ} {b : StandardBorelBase s}
    {W₁ W₂ W₃ W₄ : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X W₁.over] [MulAction ℂˣ (ComplexPoint W₁.over)]
    [ModObj (T₁).X W₂.over] [MulAction ℂˣ (ComplexPoint W₂.over)]
    [ModObj (T₁).X W₃.over] [MulAction ℂˣ (ComplexPoint W₃.over)]
    [ModObj (T₁).X W₄.over] [MulAction ℂˣ (ComplexPoint W₄.over)]
    (V₁ : StandardBorelStage b W₁) (V₂ : StandardBorelStage b W₂)
    (V₃ : StandardBorelStage b W₃) (V₄ : StandardBorelStage b W₄)
    (g₁₂ : W₁.over ⟶ W₂.over) (g₁₃ : W₁.over ⟶ W₃.over)
    (g₂₄ : W₂.over ⟶ W₄.over) (g₃₄ : W₃.over ⟶ W₄.over) (sq : IsPullback g₁₂ g₁₃ g₂₄ g₃₄)
    (G₁₂ : V₁.variety.over ⟶ V₂.variety.over) (G₁₃ : V₁.variety.over ⟶ V₃.variety.over)
    (G₂₄ : V₂.variety.over ⟶ V₄.variety.over) (G₃₄ : V₃.variety.over ⟶ V₄.variety.over)
    (h₁₂ : ∀ w, V₁.fibre w ≫ G₁₂ = g₁₂ ≫ V₂.fibre w)
    (h₁₃ : ∀ w, V₁.fibre w ≫ G₁₃ = g₁₃ ≫ V₃.fibre w)
    (h₂₄ : ∀ w, V₂.fibre w ≫ G₂₄ = g₂₄ ≫ V₄.fibre w)
    (h₃₄ : ∀ w, V₃.fibre w ≫ G₃₄ = g₃₄ ≫ V₄.fibre w)
    (b₁₂ : G₁₂.left ≫ V₂.bundle.hom = V₁.bundle.hom)
    (b₁₃ : G₁₃.left ≫ V₃.bundle.hom = V₁.bundle.hom)
    (b₂₄ : G₂₄.left ≫ V₄.bundle.hom = V₂.bundle.hom)
    (b₃₄ : G₃₄.left ≫ V₄.bundle.hom = V₃.bundle.hom) :
    IsPullback G₁₂ G₁₃ G₂₄ G₃₄ := by
  have s₁₂ := (V₁.map_isPullback V₂ g₁₂ G₁₂ h₁₂ b₁₂).map (Over.forget S)
  have s₁₃ := (V₁.map_isPullback V₃ g₁₃ G₁₃ h₁₃ b₁₃).map (Over.forget S)
  have s₂₄ := (V₂.map_isPullback V₄ g₂₄ G₂₄ h₂₄ b₂₄).map (Over.forget S)
  have s₃₄ := (V₃.map_isPullback V₄ g₃₄ G₃₄ h₃₄ b₃₄).map (Over.forget S)
  have top : IsPullback (E[s] ◁ g₁₂) (E[s] ◁ g₁₃) (E[s] ◁ g₂₄) (E[s] ◁ g₃₄) :=
    isPullback_whiskerLeft E[s] sq
  have hcomm : G₁₂ ≫ G₂₄ = G₁₃ ≫ G₃₄ := by
    refine V₁.hom_ext_fibre V₄ _ _ fun w => ?_
    have e₁ : V₁.fibre w ≫ G₁₂ ≫ G₂₄ = (g₁₂ ≫ g₂₄) ≫ V₄.fibre w := by
      rw [← Category.assoc, h₁₂, Category.assoc, h₂₄, ← Category.assoc]
    have e₂ : V₁.fibre w ≫ G₁₃ ≫ G₃₄ = (g₁₃ ≫ g₃₄) ≫ V₄.fibre w := by
      rw [← Category.assoc, h₁₃, Category.assoc, h₃₄, ← Category.assoc]
    rw [e₁, e₂, sq.w]
  have hcomm' : G₁₂.left ≫ G₂₄.left = G₁₃.left ≫ G₃₄.left := congrArg (fun m => m.left) hcomm
  let φ : V₁.variety.over.left ⟶ Limits.pullback G₂₄.left G₃₄.left := Limits.pullback.lift _ _ hcomm'
  have h := isPullback_comparison_of_cover (top.map (Over.forget S)) (IsPullback.of_hasPullback G₂₄.left G₃₄.left)
    s₁₂ s₁₃.w s₂₄ s₃₄ φ (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)
  have : MorphismProperty.DescendsAlong (MorphismProperty.isomorphisms Scheme.{0})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation _
  have hφ : MorphismProperty.isomorphisms Scheme.{0} φ :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) h.1.flip
      (fppf_of_smooth_surjective _
        (MorphismProperty.of_isPullback (P := @Smooth) h.2.flip V₄.cover_smooth_surjective.1)
        (MorphismProperty.of_isPullback (P := @Surjective) h.2.flip V₄.cover_smooth_surjective.2)) (inferInstanceAs (IsIso (𝟙 _)))
  have : IsIso φ := hφ
  exact IsPullback.of_map (Over.forget S) hcomm (IsPullback.of_iso_pullback ⟨hcomm'⟩ (asIso φ)
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _))

end HodgeAtoms
