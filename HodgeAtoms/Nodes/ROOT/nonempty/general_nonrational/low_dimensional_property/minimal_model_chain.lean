module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.minus_one_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain.castelnuovo_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain.minus_one_curve_exceptional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain.point_blowup_second_betti
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public section

open AlgebraicGeometry CategoryTheory

/-- Let `S` be a smooth connected projective surface over `ℂ`. Then there exist an integer
`r ≥ 0` and smooth connected projective surfaces `S_0, …, S_r` over `ℂ` with `S_0 = S`, and, for
each `i < r`, a closed point `p_i` of `S_{i+1}` (a closed immersion `Spec ℂ → S_{i+1}` over `ℂ`,
whose ideal sheaf is the reduced closed subscheme `≅ Spec ℂ`) and a morphism of `ℂ`-schemes
`π_i : S_i → S_{i+1}` which is isomorphic over `S_{i+1}` to the blowup `Bl_{p_i} S_{i+1} → S_{i+1}`
in the sense of `ROOT.nonempty.general_nonrational.blowup`, such that `S_r` contains no
`(-1)`-curve in the sense of
`ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain"]
theorem minimal_model_chain
    (S : SmoothProjectiveComplexVariety)
    [ConnectedSpace S.scheme]
    [SmoothOfRelativeDimension 2 S.structureMap] :
    ∃ (r : ℕ) (T : ℕ → SmoothProjectiveComplexVariety),
      (∀ i ≤ r, ConnectedSpace (T i).scheme ∧
        SmoothOfRelativeDimension 2 (T i).structureMap) ∧
      T 0 = S ∧
      (∀ i < r, ∃ (p : Spec ↧ℂ ⟶ (T (i + 1)).scheme)
          (π : (T i).scheme ⟶ (T (i + 1)).scheme),
        IsClosedImmersion p ∧ p ≫ (T (i + 1)).structureMap = 𝟙 _ ∧
        π ≫ (T (i + 1)).structureMap = (T i).structureMap ∧
        ∃ e : (T i).scheme ≅
            (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
              (T (i + 1)).scheme p.ker).1,
          e.hom ≫ (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
              (T (i + 1)).scheme p.ker).2.1 = π) ∧
      ∀ [SmoothOfRelativeDimension 2 (T r).structureMap]
        (C : Scheme) [AlgebraicGeometry.IsIntegral C] (f : C ⟶ Spec ↧ℂ)
        (j : C ⟶ (T r).scheme) [IsClosedImmersion j]
        (hOver : j ≫ (T r).structureMap = f) (hC : topologicalKrullDim C = 1),
        ¬ HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.IsMinusOneCurve
          ℂ (T r).scheme (T r).structureMap C f j hOver hC := by
  let B : SmoothProjectiveComplexVariety → ℕ := fun V =>
    Module.finrank ℚ
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 2).obj
          (Opposite.op (AlgebraicGeometry.complexAnalytification.obj V.over)))
  have key : ∀ (n : ℕ) (V : SmoothProjectiveComplexVariety)
      [ConnectedSpace V.scheme] [SmoothOfRelativeDimension 2 V.structureMap],
      B V ≤ n →
      ∃ (r : ℕ) (T : ℕ → SmoothProjectiveComplexVariety),
        (∀ i ≤ r, ConnectedSpace (T i).scheme ∧
          SmoothOfRelativeDimension 2 (T i).structureMap) ∧
        T 0 = V ∧
        (∀ i < r, ∃ (p : Spec ↧ℂ ⟶ (T (i + 1)).scheme)
            (π : (T i).scheme ⟶ (T (i + 1)).scheme),
          IsClosedImmersion p ∧ p ≫ (T (i + 1)).structureMap = 𝟙 _ ∧
          π ≫ (T (i + 1)).structureMap = (T i).structureMap ∧
          ∃ e : (T i).scheme ≅
              (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
                (T (i + 1)).scheme p.ker).1,
            e.hom ≫ (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
                (T (i + 1)).scheme p.ker).2.1 = π) ∧
        ∀ [SmoothOfRelativeDimension 2 (T r).structureMap]
          (C : Scheme) [AlgebraicGeometry.IsIntegral C] (f : C ⟶ Spec ↧ℂ)
          (j : C ⟶ (T r).scheme) [IsClosedImmersion j]
          (hOver : j ≫ (T r).structureMap = f) (hC : topologicalKrullDim C = 1),
          ¬ HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.IsMinusOneCurve
            ℂ (T r).scheme (T r).structureMap C f j hOver hC := by
    intro n
    induction n with
    | zero =>
      intro V hconn hdim hB
      classical
      by_cases hE : ∃ (C : Scheme) (_ : AlgebraicGeometry.IsIntegral C) (f : C ⟶ Spec ↧ℂ)
          (j : C ⟶ V.scheme) (_ : IsClosedImmersion j)
          (_hOver : j ≫ V.structureMap = f) (_hCdim : topologicalKrullDim C = 1),
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.IsMinusOneCurve
            ℂ V.scheme V.structureMap C f j _hOver _hCdim
      · obtain ⟨C, hCint, f, j, hjimm, hOver, hCdim, hMinus⟩ := hE
        haveI : AlgebraicGeometry.IsIntegral C := hCint
        haveI : IsClosedImmersion j := hjimm
        have hEx := HodgeAtoms.minusOneCurveExceptional V C f j hOver hCdim hMinus
        obtain ⟨hP1, hNIso⟩ := hEx
        obtain ⟨ι, hιover⟩ := hP1
        have hNIso' := hNIso ι hιover
        have hContract := HodgeAtoms.castelnuovo_contraction V.over C j hCdim
          (show ∃ e : _ ≅ C, e.hom ≫ j ≫ V.over.hom = _ ∧ _ from ⟨ι, by
            have h2 : j ≫ V.over.hom = f := hOver
            rw [h2]
            exact hιover, hNIso'⟩)
        obtain ⟨S', hS'int, hS'proj, hS'smooth, p, hpimm, hpover, π, hpiOver,
          ⟨e', heπ⟩, _⟩ := hContract
        haveI : AlgebraicGeometry.IsIntegral S'.left := hS'int
        haveI : IsProjective S'.hom := hS'proj
        haveI : SmoothOfRelativeDimension 2 S'.hom := hS'smooth
        haveI : Smooth S'.hom := SmoothOfRelativeDimension.smooth 2 S'.hom
        let W : SmoothProjectiveComplexVariety := ⟨S'.left, S'.hom⟩
        have hW : p ≫ W.structureMap = 𝟙 _ := hpover
        have hπW : π ≫ W.structureMap = V.structureMap := hpiOver
        have hdimW : topologicalKrullDim W.scheme = 2 :=
          TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension S'.hom
        have hpoint : Nonempty (p.ker.subscheme ≅ Spec (.of ℂ)) :=
          ⟨(asIso p.toImage).symm⟩
        have hBetti := pointBlowupSecondBetti W hdimW p.ker hpoint V.over e' π heπ.symm hπW
        obtain ⟨_, _, hBeq⟩ := hBetti
        have h : B V = B W + 1 := hBeq
        omega
      · refine ⟨0, fun _ => V, ?_, rfl, ?_, ?_⟩
        · intro i _hi
          exact ⟨hconn, hdim⟩
        · intro i hi
          exact absurd hi (Nat.not_lt_zero _)
        · intro _hd _C _hCint _f _j _hjimm _hOver _hCdim hMinus
          exact hE ⟨_C, _hCint, _f, _j, _hjimm, _hOver, _hCdim, hMinus⟩
    | succ n ih =>
      intro V hconn hdim hB
      classical
      by_cases hE : ∃ (C : Scheme) (_ : AlgebraicGeometry.IsIntegral C) (f : C ⟶ Spec ↧ℂ)
          (j : C ⟶ V.scheme) (_ : IsClosedImmersion j)
          (_hOver : j ≫ V.structureMap = f) (_hCdim : topologicalKrullDim C = 1),
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.IsMinusOneCurve
            ℂ V.scheme V.structureMap C f j _hOver _hCdim
      · obtain ⟨C, hCint, f, j, hjimm, hOver, hCdim, hMinus⟩ := hE
        haveI : AlgebraicGeometry.IsIntegral C := hCint
        haveI : IsClosedImmersion j := hjimm
        have hEx := HodgeAtoms.minusOneCurveExceptional V C f j hOver hCdim hMinus
        obtain ⟨hP1, hNIso⟩ := hEx
        obtain ⟨ι, hιover⟩ := hP1
        have hNIso' := hNIso ι hιover
        have hContract := HodgeAtoms.castelnuovo_contraction V.over C j hCdim
          (show ∃ e : _ ≅ C, e.hom ≫ j ≫ V.over.hom = _ ∧ _ from ⟨ι, by
            have h2 : j ≫ V.over.hom = f := hOver
            rw [h2]
            exact hιover, hNIso'⟩)
        obtain ⟨S', hS'int, hS'proj, hS'smooth, p, hpimm, hpover, π, hpiOver,
          ⟨e', heπ⟩, _⟩ := hContract
        haveI : AlgebraicGeometry.IsIntegral S'.left := hS'int
        haveI : IsProjective S'.hom := hS'proj
        haveI : SmoothOfRelativeDimension 2 S'.hom := hS'smooth
        haveI : Smooth S'.hom := SmoothOfRelativeDimension.smooth 2 S'.hom
        let W : SmoothProjectiveComplexVariety := ⟨S'.left, S'.hom⟩
        have hW : p ≫ W.structureMap = 𝟙 _ := hpover
        have hπW : π ≫ W.structureMap = V.structureMap := hpiOver
        have hWconn : ConnectedSpace W.scheme := inferInstance
        have hWsmooth : SmoothOfRelativeDimension 2 W.structureMap := inferInstance
        have hdimW : topologicalKrullDim W.scheme = 2 :=
          TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension S'.hom
        have hpoint : Nonempty (p.ker.subscheme ≅ Spec (.of ℂ)) :=
          ⟨(asIso p.toImage).symm⟩
        have hBetti := pointBlowupSecondBetti W hdimW p.ker hpoint V.over e' π heπ.symm hπW
        obtain ⟨_, _, hBeq⟩ := hBetti
        have hBWle : B W ≤ n := by
          have h : B V = B W + 1 := hBeq
          omega
        obtain ⟨r', T', hT'conn, hT'0, hT'steps, hT'min⟩ := ih W hBWle
        let T : ℕ → SmoothProjectiveComplexVariety :=
          fun i => if i = 0 then V else T' (i - 1)
        have hT0 : T 0 = V := rfl
        have hTs : ∀ k, T (k + 1) = T' k := fun k => rfl
        refine ⟨r' + 1, T, ?_, hT0, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero =>
            exact ⟨hconn, hdim⟩
          | succ k =>
            have hik : k ≤ r' := by omega
            have h := hT'conn k hik
            rw [hTs k]
            exact h
        · intro i hi
          cases i with
          | zero =>
            rw [hTs 0, hT'0]
            refine ⟨p, π, hpimm, ?_, ?_, e', heπ⟩
            · exact hpover
            · exact hpiOver
          | succ k =>
            rw [hTs (k + 1), hTs k]
            exact hT'steps k (by omega)
        · have h1 : T (r' + 1) = T' r' := hTs r'
          rw [h1]
          intro _hd C hCint f j hjimm hOver hCdim hMinus
          exact hT'min C f j hOver hCdim hMinus
      · refine ⟨0, fun _ => V, ?_, rfl, ?_, ?_⟩
        · intro i _hi
          exact ⟨hconn, hdim⟩
        · intro i hi
          exact absurd hi (Nat.not_lt_zero _)
        · intro _hd _C _hCint _f _j _hjimm _hOver _hCdim hMinus
          exact hE ⟨_C, _hCint, _f, _j, _hjimm, _hOver, _hCdim, hMinus⟩
  exact key (B S) S le_rfl
