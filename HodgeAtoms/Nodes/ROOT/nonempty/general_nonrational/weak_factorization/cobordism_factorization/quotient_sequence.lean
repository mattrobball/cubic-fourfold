module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece
public import Mathlib.CategoryTheory.Triangulated.Adjunction

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The quotient sequence of a compactified cobordism, indexed by its ranked pieces. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.quotient_sequence"]
def CobordismQuotientSequence
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D m a) :
    Type 1 :=
  let family := rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ
  let C := D.nativeCompactification
  letI := C.actionVbar
  letI := C.actionX₂
  let e : splitTorusOver 𝐒 (Fin 1) ≅ TauCeti.SplitTorus.groupScheme ℂ (Fin 1) :=
    splitTorusOverSpecIso ℂ (Fin 1)
  let eX : (splitTorusOver 𝐒 (Fin 1)).X ≅ 𝐆 := (Grp.forget _).mapIso e
  haveI : IsMonHom eX.hom := show IsMonHom e.hom.hom.hom from inferInstance
  letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk C.compactification.p) :=
    Mod.scalarRestriction eX.hom (Over.mk C.compactification.p)
  letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk x₂) :=
    Mod.scalarRestriction eX.hom (Over.mk x₂)
  letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  let D₀ : QuasicoherentSheaf X₂ := ⟨C.E, inferInstance⟩
  let E₂ : X₂.Modules := (SheafOfModules.symmetricPower X₂.sheaf 2).obj C.E
  let D₂ : QuasicoherentSheaf X₂ := ⟨E₂, inferInstance⟩
  letI : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
  letI : SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
    AlgebraicGeometry.Scheme.isCoherent_unit X₂
  let i₂ : C.compactification.Xbar ⟶ Scheme.Modules.projectiveBundle (D₂.obj : X₂.Modules) :=
    C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀
  let i : C.compactification.Xbar ⟶ ((gradedSymmetricAlgebra X₂).obj D₂).obj.relativeProj :=
    i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom
  haveI : IsClosedImmersion C.projectiveEmbedding.left :=
    C.projectiveEmbedding_closedImmersion
  haveI : IsClosedImmersion (quadraticVeroneseMap D₀) :=
    quadraticVeroneseMap_isClosedImmersion D₀
  haveI : IsClosedImmersion i₂ :=
    inferInstanceAs (IsClosedImmersion
      (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀))
  haveI : IsClosedImmersion i :=
    inferInstanceAs (IsClosedImmersion
      (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom))
  let chamberData := c.1.2
  let Q := fun (r : ℤ) (hr : r ∈ chamberData.chamber.twists) =>
    Over.mk (chamberData.coordinateChamber r hr).coordinateAlgebra.obj.relativeProjToBase
  let plusTwist (j : Fin m) : a j + 1 ∈ chamberData.chamber.twists := by
    rw [chamberData.selectedTwists]
    exact ⟨j, Or.inr (Or.inl rfl)⟩
  let minusTwist (j : Fin m) : a j - 1 ∈ chamberData.chamber.twists := by
    rw [chamberData.selectedTwists]
    exact ⟨j, Or.inl rfl⟩
  let w₀ := B.kappa1.hom ≫ C.endpoint₁.left ≫ C.pi₂.left
  let wₘ := B.kappa2.hom
  let jB := C.compactification.j
  let p := C.pi₂.left
  let restrict (P : V.Opens) : Over X₂ := Over.mk (P.ι ≫ jB ≫ p)
  let Term : Type 1 := Σ P : V.Opens, Σ W : Over X₂, restrict P ⟶ W
  let term₀ : Term := ⟨B.sourceOpen, Over.mk w₀, Over.homMk B.piMinus.left C.pi₂_sourceOpen.symm⟩
  let termₘ : Term := ⟨B.targetOpen, Over.mk wₘ, Over.homMk B.piPlus.left C.pi₂_targetOpen.symm⟩
  let semistable (r : ℤ) (hr : r ∈ chamberData.chamber.twists) :=
    chamberData.chamber.semistableLocus r hr
  let chamberTerm (r : ℤ) (hr : r ∈ chamberData.chamber.twists) : Term :=
    let S := semistable r hr
    let P := jB ⁻¹ᵁ S
    let toSemistable : restrict P ⟶ Over.mk (S.ι ≫ p) :=
      Over.homMk (jB.resLE S P le_rfl) (by
        change jB.resLE S P le_rfl ≫ (S.ι ≫ p) = P.ι ≫ jB ≫ p
        simp)
    ⟨P, Q r hr, toSemistable ≫ chamberData.coordinateQuotientMap r hr⟩
  let plus (j : Fin m) := chamberTerm (a j + 1) (plusTwist j)
  let minus (j : Fin m) := chamberTerm (a j - 1) (minusTwist j)
  let term (k : Fin (m + 1)) : Term :=
    if hk₀ : k = 0 then term₀
    else if hkₘ : k = Fin.last m then termₘ
    else plus ⟨k.val - 1, by
      have h := k.isLt
      have hn : k.val ≠ m := fun he => hkₘ (Fin.ext he)
      omega⟩
  Σ terms : (Fin (m + 1) → Term),
    let U (k : Fin (m + 1)) := (terms k).1
    let W (k : Fin (m + 1)) := (terms k).2.1
    let q (k : Fin (m + 1)) := (terms k).2.2
    let identifies (T T' : Term) : Prop :=
      ∃ (h : T.1 = T'.1) (e : T.2.1 ≅ T'.2.1),
        T.2.2.left ≫ e.hom.left = (V.isoOfEq h).hom ≫ T'.2.2.left
    let geometric (k : Fin (m + 1)) : Prop :=
      letI := ClosedPointAction.action v
      ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ U k → (t • x).val ∈ U k)
        (h : (q k).left ≫ (W k).hom ≫ x₂ = (U k).ι ≫ v),
        (quotients v normal).2.2.1 (U k) stable ((W k).hom ≫ x₂)
          (Over.homMk (q k).left h)
    let L := (OrbitLimits.construction v normal).val.2.2.2.2.2.1
    { maps : ∀ j : Fin m, (W j.castSucc).left.PartialIso (W j.succ).left //
      terms = term ∧
      (∃ hm : m = family.1,
        ∀ j : Fin m,
          let piece := family.2.2 (Fin.cast hm j)
          (family.2.1 (Fin.cast hm j) = none → m = 1 ∧ piece = ⊤) ∧
          (∀ r : ℤ, family.2.1 (Fin.cast hm j) = some r → r = a j) ∧
          (∀ x : closedPoints V,
            (x.val ∈ U j.castSucc ↔ x.val ∈ piece ∧
              ¬∃ y : closedPoints V, y.val ∈ piece ∧ L false x y) ∧
            (x.val ∈ U j.succ ↔ x.val ∈ piece ∧
              ¬∃ y : closedPoints V, y.val ∈ piece ∧ L true x y)) ∧
          (m = 1 → family.2.1 (Fin.cast hm j) ≠ none →
            semistable (a j - 1) (minusTwist j) = jB.opensFunctor.obj B.sourceOpen ∧
            semistable (a j + 1) (plusTwist j) = jB.opensFunctor.obj B.targetOpen ∧
            identifies (minus j) term₀ ∧ identifies (plus j) termₘ)) ∧
      (∀ k, geometric k) ∧
      (∀ j : Fin m, j.val + 1 < m →
        semistable (a j + 1) (plusTwist j) = jB.opensFunctor.obj (U j.succ)) ∧
      (∀ j : Fin m, 0 < j.val →
        semistable (a j - 1) (minusTwist j) = jB.opensFunctor.obj (U j.castSucc) ∧
        identifies (minus j) (terms j.castSucc)) ∧
      ∀ j : Fin m,
        let f := maps j
        let overlap := U j.castSucc ⊓ U j.succ
        let πMinus := V.homOfLE (show overlap ≤ U j.castSucc from inf_le_left) ≫ (q j.castSucc).left
        let πPlus := V.homOfLE (show overlap ≤ U j.succ from inf_le_right) ≫ (q j.succ).left
        ∃ (h : Set.range πMinus = Set.range f.source.ι),
          Set.range πPlus = Set.range f.target.ι ∧
          IsOpenImmersion.lift f.source.ι πMinus (le_of_eq h) ≫ f.iso.hom ≫ f.target.ι = πPlus }

end HodgeAtoms
