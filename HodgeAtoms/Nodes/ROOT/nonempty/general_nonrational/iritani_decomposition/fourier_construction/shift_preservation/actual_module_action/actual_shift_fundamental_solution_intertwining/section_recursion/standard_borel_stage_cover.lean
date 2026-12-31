module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_relative_data
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.ComplexPoint
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "E[" s "]" => HodgeAtoms.Stack.QuotientStackObj.E (EdidinGrahamGoodPair.torsorObject (standardBorelPair s))
/-- The quotient morphism of a finite model, with values in its variety. -/
local notation "cov(" V ")" => (show E[_] ⊗ _ ⟶ (StandardBorelStage.variety V).over from StandardBorelStage.cover V)
/-- The projection of a finite model to the base. -/
local notation "prj(" V ")" => (show (StandardBorelStage.variety V).over ⟶ (standardBorelPair _).quotient from
  Over.homMk (StandardBorelStage.bundle V).hom rfl)

/-- If a commutative square becomes Cartesian after base change along `c₄`, then the comparison morphism with a fibre
product becomes an isomorphism after base change along a base change of `c₄`. -/
theorem isPullback_comparison_of_cover {C : Type*} [Category C] {X₁ X₂ X₃ X₄ V₁ V₂ V₃ V₄ P : C}
    {c₁ : X₁ ⟶ V₁} {c₂ : X₂ ⟶ V₂} {c₃ : X₃ ⟶ V₃} {c₄ : X₄ ⟶ V₄}
    {g₁₂ : X₁ ⟶ X₂} {g₁₃ : X₁ ⟶ X₃} {g₂₄ : X₂ ⟶ X₄} {g₃₄ : X₃ ⟶ X₄}
    {G₁₂ : V₁ ⟶ V₂} {G₁₃ : V₁ ⟶ V₃} {G₂₄ : V₂ ⟶ V₄} {G₃₄ : V₃ ⟶ V₄} {p₂ : P ⟶ V₂} {p₃ : P ⟶ V₃}
    (top : IsPullback g₁₂ g₁₃ g₂₄ g₃₄) (hP : IsPullback p₂ p₃ G₂₄ G₃₄)
    (h₁₂ : IsPullback c₁ g₁₂ G₁₂ c₂) (h₁₃ : c₁ ≫ G₁₃ = g₁₃ ≫ c₃)
    (h₂₄ : IsPullback c₂ g₂₄ G₂₄ c₄) (h₃₄ : IsPullback c₃ g₃₄ G₃₄ c₄)
    (φ : V₁ ⟶ P) (h₂ : φ ≫ p₂ = G₁₂) (h₃ : φ ≫ p₃ = G₁₃) :
    IsPullback c₁ (𝟙 X₁) φ (c₁ ≫ φ) ∧ IsPullback (c₁ ≫ φ) (g₁₂ ≫ g₂₄) (p₂ ≫ G₂₄) c₄ := by
  have hA : IsPullback (c₁ ≫ φ) g₁₂ p₂ c₂ := by
    refine IsPullback.of_right ?_ ?_ hP.flip
    · rw [Category.assoc, h₃, h₁₃, h₂₄.w]
      exact top.flip.paste_horiz h₃₄
    · rw [Category.assoc, h₂, h₁₂.w]
  refine ⟨IsPullback.of_bot ?_ (by rw [Category.id_comp]) hA, hA.paste_vert h₂₄⟩
  rw [Category.id_comp, h₂]
  exact h₁₂

/-- The inclusion of the fibre of a product over a point is a base change of the point. -/
theorem isPullback_lift_point {C : Type*} [Category C] [CartesianMonoidalCategory C] {A X : C}
    (w : 𝟙_ C ⟶ A) (a : X ⟶ A) (ha : a = toUnit X ≫ w) :
    IsPullback (lift a (𝟙 X)) (toUnit X) (fst A X) w :=
  ⟨⟨(lift_fst _ _).trans ha⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ snd A X)
    (fun s => by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ha, ← Category.assoc, s.condition]
        exact congrArg (· ≫ w) (toUnit_unique _ _)
      · rw [Category.assoc, lift_snd, Category.comp_id])
    (fun s => toUnit_unique _ _)
    (fun s m h₁ _ => by rw [← h₁, Category.assoc, lift_snd, Category.comp_id])⟩⟩

/-- The product of smooth schemes is smooth. -/
theorem smooth_tensor_hom (A B : Over S₀) [Smooth A.hom] [Smooth B.hom] : Smooth (A ⊗ B).hom := by
  change Smooth (pullback.fst A.hom B.hom ≫ A.hom)
  infer_instance

/-- A smooth surjective morphism is a covering for the flat topology. -/
theorem fppf_of_smooth_surjective {X Y : Scheme.{0}} (f : X ⟶ Y) (h₁ : Smooth f) (h₂ : Surjective f) :
    (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{0}) f :=
  ⟨⟨h₂, (inferInstance : Flat f)⟩, (inferInstance : LocallyOfFinitePresentation f)⟩

/-- A morphism of smooth projective varieties which is equivariant on complex points is equivariant. -/
theorem smul_comp_of_points {W W' : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ModObj (T₁).X W'.over] [MulAction ℂˣ (ComplexPoint W'.over)]
    (hW : IsRankOneTorusAction W) (hW' : IsRankOneTorusAction W') (g : W.over ⟶ W'.over)
    (hg : ∀ (t : ℂˣ) x, Point.map g (t • x) = t • Point.map g x) :
    γ[(T₁).X, W.over] ≫ g = (T₁).X ◁ g ≫ γ[(T₁).X, W'.over] := by
  have : Smooth (T₁).X.hom := splitTorus_smooth 1
  have : Smooth W.over.hom := W.smooth
  have := smooth_tensor_hom (T₁).X W.over
  refine SeidelVarietyHelpers.hom_ext_points _ _ fun p => ?_
  let : MulAction (𝟙_ (Over S₀) ⟶ (T₁).X) (ComplexPoint W.over) := Hom.mulAction (𝟙_ (Over S₀))
  let : MulAction (𝟙_ (Over S₀) ⟶ (T₁).X) (ComplexPoint W'.over) := Hom.mulAction (𝟙_ (Over S₀))
  have hp : p = lift (p ≫ fst _ _) (p ≫ snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
    · rw [lift_snd]
  have h1 := hW (p ≫ fst _ _) (p ≫ snd _ _)
  have h2 := hW' (p ≫ fst _ _) (Point.map g (p ≫ snd _ _))
  have h3 := hg (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ p ≫ fst _ _) ⟨0⟩) (p ≫ snd _ _)
  have h4 := (congrArg (Point.map g) h1).symm.trans (h3.trans h2)
  have h5 : (p ≫ fst (T₁).X W.over) • (show ComplexPoint W.over from p ≫ snd (T₁).X W.over) =
      p ≫ γ[(T₁).X, W.over] := (Hom.smul_def _ _ _).trans (congrArg (· ≫ γ[(T₁).X, W.over]) hp.symm)
  have h6 : (p ≫ fst (T₁).X W.over) • (show ComplexPoint W'.over from
      Point.map g (p ≫ snd (T₁).X W.over)) = p ≫ (T₁).X ◁ g ≫ γ[(T₁).X, W'.over] := by
    refine (Hom.smul_def _ _ _).trans ?_
    rw [← Category.assoc]
    refine congrArg (· ≫ γ[(T₁).X, W'.over]) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, whiskerLeft_fst]
    · rw [lift_snd, Category.assoc, whiskerLeft_snd, ← Category.assoc]
      rfl
  refine Eq.trans ?_ (h4.trans h6)
  rw [h5, ← Category.assoc]
  rfl

namespace StandardBorelStage

variable {s : ℕ} {b : StandardBorelBase s} {W W' : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ModObj (T₁).X W'.over] [MulAction ℂˣ (ComplexPoint W'.over)]

/-- The value of the inclusion of a fibre at a complex point. -/
theorem point_comp_fibre (V : StandardBorelStage b W) (u : ComplexPoint E[s]) (x : ComplexPoint W.over) :
    x ≫ V.fibre u = lift u x ≫ cov(V) := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ cov(V)) ?_)
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, lift_fst]
    apply Over.OverMorphism.ext
    have hx : x.left ≫ W.over.hom = 𝟙 _ := x.w.trans rfl
    change x.left ≫ W.over.hom ≫ u.left = u.left
    rw [← Category.assoc, hx, Category.id_comp]
  · rw [Category.assoc, lift_snd, lift_snd, Category.comp_id]

/-- The square of the quotient morphism over the free space is Cartesian. -/
theorem cover_isPullback (V : StandardBorelStage b W) :
    IsPullback cov(V) (fst E[s] W.over) prj(V) (standardBorelPair s).torsorObject.π :=
  ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp V.associated).1

/-- The free space is a smooth covering of the base. -/
theorem torsor_smooth_surjective (s : ℕ) : Smooth (standardBorelPair s).torsorObject.π.left ∧
    Surjective (standardBorelPair s).torsorObject.π.left :=
  let h := goodPairTorsor_smoothSurjective (mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega))
  ⟨h.1, h.2.1⟩

/-- The quotient morphism of a finite model is smooth and surjective. -/
theorem cover_smooth_surjective (V : StandardBorelStage b W) :
    Smooth cov(V).left ∧ Surjective cov(V).left := by
  have h := (V.cover_isPullback.map (Over.forget S₀)).flip
  exact ⟨MorphismProperty.of_isPullback (P := @Smooth) h (torsor_smooth_surjective s).1,
    MorphismProperty.of_isPullback (P := @Surjective) h (torsor_smooth_surjective s).2⟩

/-- The quotient morphism of a finite model is a covering for the flat topology. -/
theorem cover_fppf (V : StandardBorelStage b W) :
    (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{0}) cov(V).left := by
  exact fppf_of_smooth_surjective _ V.cover_smooth_surjective.1 V.cover_smooth_surjective.2

/-- The inclusion of a fibre is a closed immersion. -/
theorem fibre_left_isClosedImmersion (V : StandardBorelStage b W) (w : ComplexPoint E[s]) :
    AlgebraicGeometry.IsClosedImmersion (V.fibre w).left := by
  have h1 := isPullback_lift_point w (Over.homMk (W.over.hom ≫ w.left) (by
    rw [Category.assoc, w.w]; exact Category.comp_id _)) (Over.OverMorphism.ext rfl)
  have h2 := (h1.paste_horiz V.cover_isPullback).map (Over.forget S₀)
  have hsep := (standardBorelPair s).separated
  have hsec : AlgebraicGeometry.IsClosedImmersion (w ≫ (standardBorelPair s).torsorObject.π).left := by
    have h3 : (w ≫ (standardBorelPair s).torsorObject.π).left ≫ (standardBorelPair s).quotient.hom = 𝟙 _ :=
      (w ≫ (standardBorelPair s).torsorObject.π).w.trans rfl
    have : AlgebraicGeometry.IsClosedImmersion ((w ≫ (standardBorelPair s).torsorObject.π).left ≫
        (standardBorelPair s).quotient.hom) := by rw [h3]; infer_instance
    exact AlgebraicGeometry.IsClosedImmersion.of_comp _ (standardBorelPair s).quotient.hom
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsClosedImmersion) h2.flip hsec

/-- Morphisms of finite models which agree on the fibres are equal. -/
theorem hom_ext_fibre (V : StandardBorelStage b W) (V' : StandardBorelStage b W')
    (G G' : V.variety.over ⟶ V'.variety.over) (h : ∀ w, V.fibre w ≫ G = V.fibre w ≫ G') : G = G' := by
  have : Smooth V.variety.over.hom := V.variety.smooth
  have : AlgebraicGeometry.IsProjective V'.variety.over.hom := V'.isProjective
  have : IsProper V'.variety.over.hom := inferInstance
  refine SeidelVarietyHelpers.hom_ext_points _ _ fun y => ?_
  obtain ⟨u, x, hy⟩ := V.chart.cover_surjective y
  have h1 := (V.point_comp_fibre u x).trans hy
  rw [← h1]
  exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (h u)).trans (Category.assoc _ _ _).symm)

/-- A morphism of finite models which is `g` on the fibres is covered by the product with `g`. -/
theorem cover_comp (V : StandardBorelStage b W) (V' : StandardBorelStage b W') (g : W.over ⟶ W'.over)
    (G : V.variety.over ⟶ V'.variety.over) (h : ∀ w, V.fibre w ≫ G = g ≫ V'.fibre w) :
    cov(V) ≫ G = E[s] ◁ g ≫ cov(V') := by
  have := V.cover_smooth_surjective.1
  have : Smooth V.variety.over.hom := V.variety.smooth
  have : AlgebraicGeometry.IsProjective V'.variety.over.hom := V'.isProjective
  have : IsProper V'.variety.over.hom := inferInstance
  have : Smooth (E[s] ⊗ W.over).hom := by
    rw [← Over.w cov(V)]
    infer_instance
  refine SeidelVarietyHelpers.hom_ext_points _ _ fun p => ?_
  have hp : p = lift (p ≫ fst _ _) (p ≫ snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
    · rw [lift_snd]
  have h1 := V.point_comp_fibre (p ≫ fst _ _) (p ≫ snd _ _)
  have h2 := V'.point_comp_fibre (p ≫ fst _ _) ((p ≫ snd _ _) ≫ g)
  rw [← hp] at h1
  rw [← Category.assoc, ← h1, Category.assoc, h, ← Category.assoc, h2, ← Category.assoc]
  refine congrArg (· ≫ cov(V')) ?_
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, whiskerLeft_fst]
  · rw [lift_snd, Category.assoc, Category.assoc, whiskerLeft_snd]

/-- A morphism of finite models over the base which is `g` on the fibres becomes the product with `g` after base
change to the free space. -/
theorem map_isPullback (V : StandardBorelStage b W) (V' : StandardBorelStage b W') (g : W.over ⟶ W'.over)
    (G : V.variety.over ⟶ V'.variety.over) (h : ∀ w, V.fibre w ≫ G = g ≫ V'.fibre w)
    (hb : G.left ≫ V'.bundle.hom = V.bundle.hom) :
    IsPullback cov(V) (E[s] ◁ g) G cov(V') := by
  have hG : G ≫ prj(V') = prj(V) := Over.OverMorphism.ext hb
  refine IsPullback.of_bot ?_ (V.cover_comp V' g G h) V'.cover_isPullback
  rw [whiskerLeft_fst, hG]
  exact V.cover_isPullback

end StandardBorelStage

end HodgeAtoms
