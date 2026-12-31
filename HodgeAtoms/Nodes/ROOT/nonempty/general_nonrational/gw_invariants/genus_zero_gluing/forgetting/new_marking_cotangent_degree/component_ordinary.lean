module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_transport
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace HodgeAtoms.Stack

/-- Off the special points, invert the differential at the moving section. -/
theorem newMarkingLine_ordinary_comparison {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (G₀ : PrestableMap sY n)
    (v : Set G₀.curve.total) (hv : v ∈ irreducibleComponents G₀.curve.total) :
    let g := G₀.curve.total.fromSpecResidueField hv.1.genericPoint
    let ν : g.normalization ⟶ G₀.curve.total := g.fromNormalization
    let a := ν ≫ G₀.curve.toBase
    let G := G₀.pullback a
    ∀ (F : PrestableMap (pullback.snd sY a) (n + 1))
      (r : F.curve.total ⟶ G.curve.total) (hbase : r ≫ G.curve.toBase = F.curve.toBase)
      (hδ : (F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 _)
      (_h0 : F.curve.marking 0 ≫ r ≫ pullback.fst G₀.curve.toBase a = ν)
      (_hdesc : extraMarkFiberDescription (Nat.le_add_left 1 n) F G (Iso.refl _) r hbase
        (F.curve.marking 0 ≫ r) hδ),
      letI : g.normalization.Over (Spec (.of ℂ)) := ⟨a⟩
      let X := g.normalization
      let π := F.curve.toBase
      let σ := F.curve.marking 0
      let φ := r ≫ pullback.fst G₀.curve.toBase a
      ∀ [IsIntegral X] [IsNoetherian X] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℂ))]
        (M Ω : InvertibleSheaf X)
        (e : (Scheme.Modules.pullback σ).obj (gwCotangentΩ π) ≅ M.obj)
        (f : X.relativeDifferentials ℂ ≅ Ω.obj),
      ∃ (Us : X.Opens) (_ : Nonempty Us)
        (θ : ∀ W : X.Opens, W ≤ Us → Γ(M.obj, W) → Γ(Ω.obj, W)),
        (∀ (W : X.Opens) (hW : W ≤ Us) (r : Γ(X, W)) (s : Γ(M.obj, W)),
          θ W hW (r • s) = r • θ W hW s) ∧
        (∀ (W W' : X.Opens) (hW : W ≤ Us) (i : W' ⟶ W) (s : Γ(M.obj, W)),
          θ W' (i.le.trans hW) (M.obj.presheaf.map i.op s) = Ω.obj.presheaf.map i.op (θ W hW s)) ∧
        (∀ (W : X.Opens) (hW : W ≤ Us), Function.Surjective (θ W hW)) ∧
        (∀ y : CodimensionOnePoint X, ¬ (ν (y : X) ∉ G₀.curve.toBase.smoothLocus ∨
          ∃ i : Fin n, ν (y : X) ∈ Set.range (G₀.curve.marking i)) → (y : X) ∈ Us) ∧
        ∀ (U : G₀.curve.total.Opens) (x : Γ(G₀.curve.total, U))
          (L : F.curve.total.Opens) (hLU : L ≤ φ ⁻¹ᵁ U)
          (A : X.Opens) (hAL : A ≤ σ ⁻¹ᵁ L) (hAU : A ≤ ν ⁻¹ᵁ U)
          (W : X.Opens) (i : W ⟶ A) (hW : W ≤ Us),
          θ W hW (M.obj.presheaf.map i.op (e.hom.app A (σ.pullbackSectionsLE (gwCotangentΩ π)
            L A hAL ((gwUniversalDerivation π).d (φ.appLE U L hLU x))))) =
          Ω.obj.presheaf.map i.op (f.hom.app A ((X.universalDerivation ℂ).d
            (ν.appLE U A hAU x))) := by
  let g := G₀.curve.total.fromSpecResidueField hv.1.genericPoint
  let ν := g.fromNormalization
  let a := ν ≫ G₀.curve.toBase
  refine fun F r hbase hδ h0 hdesc _ _ _ M Ω e f => ?_
  let : g.normalization.Over (Spec (.of ℂ)) := ⟨a⟩
  let φ := r ≫ pullback.fst G₀.curve.toBase a
  obtain ⟨B, hB, ho, hmem, hp⟩ :=
    newMarkingLine_ordinary_square sY n G₀ v hv F r hbase hδ h0 hdesc
  obtain ⟨c, hc⟩ := newMarkingLine_chart_comparison G₀.curve.toBase ν F.curve.toBase φ
    (F.curve.marking 0) (F.curve.marking_comp_toBase 0) h0 B hp rfl M.obj Ω.obj e f
  obtain ⟨θ, hsmul, hmap, hsurj, hθ⟩ := newMarkingLine_sections B M.obj Ω.obj c
  exact ⟨B, hB, θ, hsmul, hmap, hsurj, fun y => (hmem y).mpr,
    fun U x L hLU A hAL hAU => hθ A _ _ (hc U x L hLU A hAL hAU)⟩

end HodgeAtoms.Stack
