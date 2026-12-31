module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension

public section

open CategoryTheory Topology TopologicalSpace AlgebraicGeometry

/-- Let `S` be a smooth connected projective surface over `ℂ` (an integral scheme whose structure
morphism to `Spec ℂ` is projective and smooth of relative dimension `2`), and let `C` be an
integral scheme of Krull dimension `1` with a closed immersion `i : C ⟶ S`, i.e. an integral
closed subscheme of `S` of dimension `1`, with generic point `ξ = i (genericPoint C)`. Then `ξ`
has coheight one in `S` (the irreducible closed subset `C` has codimension one), and the local
ring `𝒪_{S,ξ}` has Krull dimension `1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.integral_curve_cartier.curve_codimension_one"]
theorem HodgeAtoms.curve_codimension_one
    (S : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral S.left] [IsProjective S.hom]
    [SmoothOfRelativeDimension 2 S.hom]
    (C : Scheme) [AlgebraicGeometry.IsIntegral C] (i : C ⟶ S.left) [IsClosedImmersion i]
    (hC : topologicalKrullDim C = 1) :
    Order.coheight (i (genericPoint C)) = 1 ∧
      ringKrullDim (S.left.presheaf.stalk (i (genericPoint C))) = 1 := by
  set ξ : S.left := i (genericPoint C) with hξ
  -- the closed subset `C` is the closure of its generic point
  have hrange : Set.range i = closure {ξ} := by
    have h1 : closure (i '' {genericPoint C}) = i '' closure {genericPoint C} :=
      i.isClosedEmbedding.closure_image_eq _
    rw [genericPoint_spec C, Set.image_univ] at h1
    rw [← h1, Set.image_singleton]
  -- `C` is order isomorphic to the points specializing from `ξ`
  have hmem : ∀ c : C, i c ≤ ξ := by
    intro c
    rw [Scheme.le_iff_specializes, specializes_iff_mem_closure, ← hrange]
    exact Set.mem_range_self c
  let e : C ≃o Set.Iic ξ :=
    { toEquiv := Equiv.ofBijective (fun c => ⟨i c, hmem c⟩)
        ⟨fun a b h => i.isClosedEmbedding.injective (congrArg Subtype.val h), fun y => by
          have hy : (y : S.left) ∈ Set.range i := by
            rw [hrange, ← specializes_iff_mem_closure, ← Scheme.le_iff_specializes]
            exact y.2
          obtain ⟨c, hc⟩ := hy
          exact ⟨c, Subtype.ext hc⟩⟩
      map_rel_iff' := by
        intro a b
        change i a ≤ i b ↔ a ≤ b
        rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
        exact i.isClosedEmbedding.isInducing.specializes_iff }
  -- so the height of `ξ` is `dim C = 1`
  have hheight : Order.height ξ = 1 := by
    have h : (Order.height ξ : WithBot ℕ∞) = 1 := by
      rw [Order.height_eq_krullDim_Iic, ← Order.krullDim_eq_of_orderIso e,
        ← Scheme.topologicalKrullDim_eq_orderKrullDim, hC]
    exact_mod_cast h
  -- `ξ` is not the generic point of `S`, since `dim S = 2`
  have hnotmax : ¬ IsMax ξ := by
    intro hmax
    have hη : ∀ y : S.left, y ≤ genericPoint S.left := by
      intro y
      rw [Scheme.le_iff_specializes, specializes_iff_mem_closure,
        genericPoint_spec S.left]
      trivial
    have hξη : ξ ≤ genericPoint S.left := hη ξ
    have hall : Set.Iic ξ = Set.univ := by
      ext y
      exact ⟨fun _ => trivial, fun _ => (hη y).trans (hmax hξη)⟩
    have h2 : (Order.height ξ : WithBot ℕ∞) = 2 := by
      rw [Order.height_eq_krullDim_Iic, Order.krullDim_eq_of_orderIso
        ((Set.orderIsoOfEq _ _ hall).trans OrderIso.Set.univ),
        SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := S.hom) (d := 2)]
      rfl
    rw [hheight] at h2
    have h3 : (1 : ℕ∞) = 2 := WithBot.coe_injective h2
    exact absurd h3 (by decide)
  have hle : Order.coheight ξ ≤ 1 := by
    have h := SmoothOfRelativeDimension.height_add_coheight_le_complex
      (f := S.hom) (d := 2) ξ
    rw [hheight] at h
    have h' : (1 : ℕ∞) + Order.coheight ξ ≤ 1 + 1 := by simpa [one_add_one_eq_two] using h
    exact (ENat.add_le_add_iff_left (by simp)).mp h'
  have hcoh : Order.coheight ξ = 1 := by
    have hpos : 0 < Order.coheight ξ := Order.coheight_pos.mpr hnotmax
    exact le_antisymm hle (Order.one_le_iff_pos.mpr hpos)
  refine ⟨hcoh, ?_⟩
  rw [ringKrullDim_stalk_eq_coheight ξ, hcoh]
  rfl
