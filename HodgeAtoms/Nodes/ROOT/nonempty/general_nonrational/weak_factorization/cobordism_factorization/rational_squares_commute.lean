module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.quotient_sequence

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- Let `U₁` and `U₂` be open subsets of `V`, with maps `q₁ : U₁ → W₁` and
`q₂ : U₂ → W₂`, a common map `p : V → X₂`, and a partial isomorphism
`f : W₁.partialIso W₂`. If the image of `U₁ ∩ U₂` under `q₁` is the source
of `f`, if `f` carries the `q₁` map on the overlap to the `q₂` map, if
`q₁` and `q₂` are maps over `v : V → Spec C` by way of `s₁ : W₁ → X₂`,
`s₂ : W₂ → X₂` and `x₂ : X₂ → Spec C`, and if `q₁` and `q₂` are maps over
`p`, with the source of `f` reduced and `x₂` separated, then `f` is over
`s₁`, `s₂`. -/
lemma partialIso_isOver_of_overlap
    {V X₂ : Scheme.{0}} (v : V ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    {U₁ U₂ : V.Opens} {W₁ W₂ : Scheme.{0}}
    (f : W₁.PartialIso W₂) (s₁ : W₁ ⟶ X₂) (s₂ : W₂ ⟶ X₂)
    (q₁ : U₁.toScheme ⟶ W₁) (q₂ : U₂.toScheme ⟶ W₂)
    (p : V ⟶ X₂)
    (hRange : Set.range ⇑(V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ q₁)
      = Set.range ⇑f.source.ι)
    (hEq : IsOpenImmersion.lift f.source.ι (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ q₁)
        (le_of_eq hRange) ≫ f.iso.hom ≫ f.target.ι
      = (V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ q₂))
    (hh₁ : q₁ ≫ (s₁ ≫ x₂) = U₁.ι ≫ v) (hh₂ : q₂ ≫ (s₂ ≫ x₂) = U₂.ι ≫ v)
    (hq₁ : q₁ ≫ s₁ = U₁.ι ≫ p) (hq₂ : q₂ ≫ s₂ = U₂.ι ≫ p)
    [IsReduced f.source.toScheme] [IsSeparated x₂] :
    f.IsOver s₁ s₂ := by
  let πM := V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ q₁
  let πP := V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ q₂
  let L := IsOpenImmersion.lift f.source.ι πM (le_of_eq hRange)
  have hπMdef : πM = V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ q₁ := rfl
  have hπPdef : πP = V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ q₂ := rfl
  have hEq' : L ≫ (f.iso.hom ≫ f.target.ι) = πP := hEq
  have hEqL : (L ≫ f.iso.hom) ≫ f.target.ι = πP := (Category.assoc _ _ _).trans hEq'
  have hC1 : L ≫ f.source.ι = πM :=
    IsOpenImmersion.lift_fac f.source.ι πM (le_of_eq hRange)
  have hdense : Dense (Set.range ⇑(V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ q₁)) := by
    rw [hRange, Scheme.Opens.range_ι]
    exact f.dense_source
  have hdπM : IsDominant πM := ⟨hdense⟩
  have hdcomp : IsDominant (L ≫ f.source.ι) := by
    rw [hC1]
    exact hdπM
  haveI : IsDominant L := IsDominant.of_comp_of_isOpenImmersion L f.source.ι (H := hdcomp)
  have e1 : L ≫ ((f.source.ι ≫ s₁) ≫ x₂) = (U₁ ⊓ U₂).ι ≫ v := by
    calc L ≫ ((f.source.ι ≫ s₁) ≫ x₂)
        = (((L ≫ f.source.ι) ≫ s₁) ≫ x₂) := by simp only [← Category.assoc]
      _ = ((πM ≫ s₁) ≫ x₂) := by rw [hC1]
      _ = (((V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ q₁) ≫ s₁) ≫ x₂) := by rw [hπMdef]
      _ = (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ (q₁ ≫ (s₁ ≫ x₂))) := by
          rw [Category.assoc, Category.assoc]
      _ = (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ (U₁.ι ≫ v)) := by rw [hh₁]
      _ = ((V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ U₁.ι) ≫ v) := by simp only [← Category.assoc]
      _ = ((U₁ ⊓ U₂).ι ≫ v) := by rw [Scheme.homOfLE_ι]
  have e2 : L ≫ ((f.iso.hom ≫ ((f.target.ι ≫ s₂)) ≫ x₂)) = (U₁ ⊓ U₂).ι ≫ v := by
    calc L ≫ ((f.iso.hom ≫ ((f.target.ι ≫ s₂)) ≫ x₂))
        = ((((L ≫ f.iso.hom) ≫ f.target.ι) ≫ s₂) ≫ x₂) := by
          simp only [← Category.assoc]
      _ = ((πP ≫ s₂) ≫ x₂) := by rw [hEqL]
      _ = (((V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ q₂) ≫ s₂) ≫ x₂) := by rw [hπPdef]
      _ = (V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ (q₂ ≫ (s₂ ≫ x₂))) := by
          rw [Category.assoc, Category.assoc]
      _ = (V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ (U₂.ι ≫ v)) := by rw [hh₂]
      _ = ((V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ U₂.ι) ≫ v) := by simp only [← Category.assoc]
      _ = ((U₁ ⊓ U₂).ι ≫ v) := by rw [Scheme.homOfLE_ι]
  have hU' : L ≫ ((f.source.ι ≫ s₁) ≫ x₂)
      = L ≫ ((f.iso.hom ≫ ((f.target.ι ≫ s₂)) ≫ x₂)) := by
    rw [e1, e2]
  have hAx : ((f.source.ι ≫ s₁) ≫ x₂) = ((f.iso.hom ≫ ((f.target.ι ≫ s₂)) ≫ x₂)) :=
    ext_of_isDominant_of_isSeparated (CategoryTheory.Limits.terminal.from 𝐒)
      ((CategoryTheory.Limits.terminal.comp_from _).trans (CategoryTheory.Limits.terminal.comp_from _).symm)
      L hU'
  have g1 : L ≫ (f.source.ι ≫ s₁) = (U₁ ⊓ U₂).ι ≫ p := by
    calc L ≫ (f.source.ι ≫ s₁)
        = ((L ≫ f.source.ι) ≫ s₁) := by simp only [← Category.assoc]
      _ = (πM ≫ s₁) := by rw [hC1]
      _ = ((V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ q₁) ≫ s₁) := by rw [hπMdef]
      _ = (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ (q₁ ≫ s₁)) := by
          rw [Category.assoc]
      _ = (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ (U₁.ι ≫ p)) := by rw [hq₁]
      _ = ((V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ U₁.ι) ≫ p) := by simp only [← Category.assoc]
      _ = ((U₁ ⊓ U₂).ι ≫ p) := by rw [Scheme.homOfLE_ι]
  have g2 : L ≫ (f.iso.hom ≫ (f.target.ι ≫ s₂)) = (U₁ ⊓ U₂).ι ≫ p := by
    calc L ≫ (f.iso.hom ≫ (f.target.ι ≫ s₂))
        = (((L ≫ f.iso.hom) ≫ f.target.ι) ≫ s₂) := by simp only [← Category.assoc]
      _ = (πP ≫ s₂) := by rw [hEqL]
      _ = ((V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ q₂) ≫ s₂) := by rw [hπPdef]
      _ = (V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ (q₂ ≫ s₂)) := by
          rw [Category.assoc]
      _ = (V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ (U₂.ι ≫ p)) := by rw [hq₂]
      _ = ((V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ U₂.ι) ≫ p) := by simp only [← Category.assoc]
      _ = ((U₁ ⊓ U₂).ι ≫ p) := by rw [Scheme.homOfLE_ι]
  have hU : L ≫ (f.source.ι ≫ s₁) = L ≫ (f.iso.hom ≫ (f.target.ι ≫ s₂)) := by
    rw [g1, g2]
  exact (ext_of_isDominant_of_isSeparated x₂ hAx L hU).symm

/-- In the compactified cobordism quotient sequence, each adjacent birational map
commutes with the descents of the invariant projection over `X₂`: for every
`1 ≤ i ≤ m`, `wᵢ ∘ φᵢ = wᵢ₋₁` as rational maps `Wᵢ₋₁ ⤏ X₂`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rational_squares_commute"]
theorem rational_squares_commute
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D m a)
    (S : CobordismQuotientSequence v normal x₁ x₂ φ hφ B D χ m a c) :
    ∀ j : Fin m,
      (S.2.1 j).IsOver ((S.1 j.castSucc).2.1).hom ((S.1 j.succ).2.1).hom := by
  intro j
  have hrange := (S.2.2.2.2.2.2.2 j).choose
  have hRest := (S.2.2.2.2.2.2.2 j).choose_spec
  have hh₁ := ((S.2.2.2.2.1 j.castSucc).choose_spec).1
  have hgeom₁ := ((S.2.2.2.2.1 j.castSucc).choose_spec).2
  have hh₂ := ((S.2.2.2.2.1 j.succ).choose_spec).1
  haveI : IsIntegral (S.1 j.castSucc).2.1.left := hgeom₁.1
  haveI : IsReduced (S.2.1 j).source.toScheme := inferInstance
  exact partialIso_isOver_of_overlap v x₂ (hRange := hrange) (hEq := hRest.2)
    (hh₁ := hh₁) (hh₂ := hh₂) (hq₁ := (S.1 j.castSucc).2.2.w) (hq₂ := (S.1 j.succ).2.2.w)
    (p := D.nativeCompactification.compactification.j ≫ D.nativeCompactification.pi₂.left)

end

end HodgeAtoms
