module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.wedge_type_additive
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local irreducible] complexDeRhamComparison

/-- The class of a closed smooth form of type `(p,q)` lies in the Hodge component `H^{p,q}`. -/
theorem deRhamClass_mem_hodge
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (p q : ℕ) (η : (HodgeAtoms.smoothKForms (E := E) Y).1 (p + q))
    (hT : η ∈ ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms p q).comap
        (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap)
    (hZ : η ∈ (HodgeAtoms.closedForms E Y).1 (p + q)) :
    HodgeAtoms.deRhamClassMap (E := E) Y (p + q) ⟨η, hZ⟩ ∈ (deRhamClass (E := E) Y).2 p q := by
  let I := 𝓘(ℝ, E)
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y
  let φ : TauCeti.complexClosedForms I Y (p + q) := ⟨η, hZ⟩
  let G := complexDeRhamComparison I Y (p + q)
  have hType : φ.val.IsOfType J p q := (J.mem_typeForms p q φ.val).mp hT
  rw [HodgeAtoms.deRhamClassMap_eq, HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece]
  change G (TauCeti.complexDeRhamCohomology.mk I (p + q) φ) ∈
    (TauCeti.complexDeRhamCohomology.hodgePiece J (p + q) p q).map G
  exact ⟨_, TauCeti.complexDeRhamCohomology.mk_mem_hodgePiece J hType, rfl⟩

/-- Every class in the Hodge component `H^{p,q}` is the class of a closed smooth form of
type `(p,q)`. -/
theorem exists_form_of_mem_hodge
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (p q : ℕ)
    (x : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (p + q)).obj
      (Opposite.op (TopCat.of Y)))
    (hx : x ∈ (deRhamClass (E := E) Y).2 p q) :
    ∃ (η : (HodgeAtoms.smoothKForms (E := E) Y).1 (p + q))
      (_ : η ∈ ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms p q).comap
        (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap)
      (hZ : η ∈ (HodgeAtoms.closedForms E Y).1 (p + q)),
      HodgeAtoms.deRhamClassMap (E := E) Y (p + q) ⟨η, hZ⟩ = x := by
  let I := 𝓘(ℝ, E)
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y
  let G := complexDeRhamComparison I Y (p + q)
  rw [HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece] at hx
  change x ∈ (TauCeti.complexDeRhamCohomology.hodgePiece J (p + q) p q).map G at hx
  obtain ⟨c, hc, hcx⟩ := hx
  obtain ⟨φ, hφ, rfl⟩ := (TauCeti.complexDeRhamCohomology.mem_hodgePiece_iff J rfl c).mp hc
  exact ⟨φ.val, (J.mem_typeForms p q _).mpr hφ, φ.property,
    by rw [HodgeAtoms.deRhamClassMap_eq]; exact hcx⟩

/-- Reindexing a closed form along `m = p + q` keeps its class in `H^{p,q}` when the reindexed
form has type `(p,q)`. -/
theorem cast_deRhamClass_mem_hodge
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (m p q : ℕ) (h : m = p + q) (η : (HodgeAtoms.smoothKForms (E := E) Y).1 m)
    (hZ : η ∈ (HodgeAtoms.closedForms E Y).1 m)
    (hT : (h ▸ η : (HodgeAtoms.smoothKForms (E := E) Y).1 (p + q)) ∈
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms p q).comap
        (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap)
    (x : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m).obj
      (Opposite.op (TopCat.of Y)))
    (hx : HodgeAtoms.deRhamClassMap (E := E) Y m ⟨η, hZ⟩ = x) :
    (h ▸ x :
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (p + q)).obj
        (Opposite.op (TopCat.of Y))) ∈ (deRhamClass (E := E) Y).2 p q := by
  subst h
  subst hx
  exact deRhamClass_mem_hodge Y p q η hT hZ

/-- The cup product of the classes of a closed form of type `(p,q)` and a closed form of type
`(r,s)` lies in `H^{p+r,q+s}`. -/
theorem cup_class_mem_hodge
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y]
    (p q r s : ℕ) (α : (HodgeAtoms.smoothKForms (E := E) Y).1 (p + q))
    (hαT : α ∈ ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms p q).comap
        (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap)
    (hαZ : α ∈ (HodgeAtoms.closedForms E Y).1 (p + q))
    (β : (HodgeAtoms.smoothKForms (E := E) Y).1 (r + s))
    (hβT : β ∈ ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms r s).comap
        (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (r + s)).toLinearMap)
    (hβZ : β ∈ (HodgeAtoms.closedForms E Y).1 (r + s)) :
    Nat.add_add_add_comm p q r s ▸
      (TopCat.of Y).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom (p + q) (r + s) (p + q + (r + s)) rfl
        (HodgeAtoms.deRhamClassMap (E := E) Y (p + q) ⟨α, hαZ⟩)
        (HodgeAtoms.deRhamClassMap (E := E) Y (r + s) ⟨β, hβZ⟩) ∈
      (deRhamClass (E := E) Y).2 (p + r) (q + s) := by
  obtain ⟨⟨hclosed, hcl⟩, -⟩ := deRhamMultiplicative Y (p + q) (r + s) ⟨α, hαZ⟩ ⟨β, hβZ⟩
  have hwedge : (Nat.add_add_add_comm p q r s ▸
      ((HodgeAtoms.wedgeAlgebra (𝓘(ℝ, E)) Y).1 (p + q) (r + s) α β :
        (HodgeAtoms.smoothKForms (E := E) Y).1 (p + q + (r + s))) :
      (HodgeAtoms.smoothKForms (E := E) Y).1 ((p + r) + (q + s))) ∈
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms (p + r) (q + s)).comap
        (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y ((p + r) + (q + s))).toLinearMap := by
    obtain ⟨w, hw, hrest⟩ := wedge_type_additive Y p q r s ⟨α, hαT⟩ ⟨β, hβT⟩
    obtain ⟨hprod, -⟩ := hrest
    have hwe : w (p + q) (r + s) α β =
        (HodgeAtoms.wedgeAlgebra (𝓘(ℝ, E)) Y).1 (p + q) (r + s) α β :=
      Subtype.ext (funext fun y => (hw _ _ α β y).trans
        ((HodgeAtoms.wedgeAlgebra (𝓘(ℝ, E)) Y).2.1 _ _ α β y).symm)
    rw [hwe] at hprod
    exact hprod
  exact cast_deRhamClass_mem_hodge Y (p + q + (r + s)) (p + r) (q + s)
    (Nat.add_add_add_comm p q r s)
    ((HodgeAtoms.wedgeAlgebra (𝓘(ℝ, E)) Y).1 (p + q) (r + s) α β) hclosed
    hwedge _ hcl

/-- The cup product of a class in `H^{p,q}` and a class in `H^{r,s}` lies in
`H^{p+r,q+s}`. -/
theorem cup_mem_deRhamHodge
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y]
    (p q r s : ℕ)
    (a : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (p + q)).obj
      (Opposite.op (TopCat.of Y)))
    (ha : a ∈ (deRhamClass (E := E) Y).2 p q)
    (b : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r + s)).obj
      (Opposite.op (TopCat.of Y)))
    (hb : b ∈ (deRhamClass (E := E) Y).2 r s) :
    Nat.add_add_add_comm p q r s ▸
      (TopCat.of Y).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom (p + q) (r + s) (p + q + (r + s)) rfl a b ∈
      (deRhamClass (E := E) Y).2 (p + r) (q + s) := by
  obtain ⟨α, hαT, hαZ, rfl⟩ := exists_form_of_mem_hodge Y p q a ha
  obtain ⟨β, hβT, hβZ, rfl⟩ := exists_form_of_mem_hodge Y r s b hb
  exact cup_class_mem_hodge Y p q r s α hαT hαZ β hβT hβZ

/-- The unit class in degree zero lies in the Hodge component `H^{0,0}`. -/
theorem unit_mem_deRhamHodge
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y] :
    ((TopCat.of Y).singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
      ((TopCat.of Y).constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ))) ∈
      (deRhamClass (E := E) Y).2 0 0 := by
  obtain ⟨-, -, -, -, htop, -⟩ := wedge_type_additive (E := E) Y 0 0 0 0
    ⟨0, Submodule.zero_mem _⟩ ⟨0, Submodule.zero_mem _⟩
  obtain ⟨-, unitForm, -, hunit, hcl⟩ := deRhamMultiplicative (E := E) Y 0 0
    ⟨0, Submodule.zero_mem _⟩ ⟨0, Submodule.zero_mem _⟩
  have hT := Submodule.eq_top_iff'.mp htop unitForm
  have h := deRhamClass_mem_hodge Y 0 0 unitForm hT hunit
  rw [hcl] at h
  exact h

/-- On a compact complex manifold, the cup product of singular cohomology adds Hodge bidegree:
the cup of a class of type `(p,q)` with a class of type `(r,s)` has type `(p+r,q+s)`.
In particular the cup-power square `(1 ∪ a) ∪ a` of a class of type `(1,1)` has type `(2,2)`,
where `1` is the class of the constant singular `0`-cochain. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive"]
theorem cup_type_additive
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y] :
    let hodge := (deRhamClass (E := E) Y).2
    let X := TopCat.of Y
    let BC := ModuleCat.of ℂ ℂ
    let cup (k l : ℕ)
        (x : (TauCeti.singularCohomologyFunctor BC ℂ BC k).obj (Opposite.op X))
        (y : (TauCeti.singularCohomologyFunctor BC ℂ BC l).obj (Opposite.op X)) :=
      X.singularCup ℂ (R := BC) (S := BC) (T := BC) (M := BC) (N := BC) (P := BC)
        (λ_ _).inv (λ_ _).hom k l (k + l) rfl x y
    let one : (TauCeti.singularCohomologyFunctor BC ℂ BC 0).obj (Opposite.op X) :=
      (X.singularCochainComplex BC ℂ BC).homologyπ 0 (X.constSingularCocycle ℂ (𝟙 BC))
    (∀ (p q r s : ℕ) (a : hodge p q) (b : hodge r s),
      Nat.add_add_add_comm p q r s ▸ cup (p + q) (r + s) (a : _) (b : _) ∈
        hodge (p + r) (q + s)) ∧
    (∀ a : hodge 1 1,
      cup 2 2 (cup 0 2 one (a : _)) (a : _) ∈ hodge 2 2) := by
  intro hodge X BC cup one
  have part1 : ∀ (p q r s : ℕ) (a : hodge p q) (b : hodge r s),
      Nat.add_add_add_comm p q r s ▸ cup (p + q) (r + s) (a : _) (b : _) ∈
        hodge (p + r) (q + s) :=
    fun p q r s a b => cup_mem_deRhamHodge Y p q r s _ a.2 _ b.2
  have hone : one ∈ hodge 0 0 := unit_mem_deRhamHodge Y
  refine ⟨part1, fun a => ?_⟩
  have h1 := part1 0 0 1 1 ⟨one, hone⟩ a
  exact part1 1 1 1 1 ⟨_, h1⟩ a

end HodgeAtoms
