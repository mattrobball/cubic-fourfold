module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_ordinary
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The local factor at every special point gives the degree of the moving cotangent
line on a single normalized component. -/
@[blueprint "HodgeAtoms.Stack.newMarkingLine_component_degree"]
theorem newMarkingLine_component_degree {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (G₀ : PrestableMap sY n) (hG₀ : GenusZero G₀.curve.toBase)
    (v : Set G₀.curve.total) (hv : v ∈ irreducibleComponents G₀.curve.total) :
    let g := G₀.curve.total.fromSpecResidueField hv.1.genericPoint
    let ν : g.normalization ⟶ G₀.curve.total := g.fromNormalization
    let a := ν ≫ G₀.curve.toBase
    let G := G₀.pullback a
    ∀ (F : PrestableMap (pullback.snd sY a) (n + 1)) (hF : GenusZero F.curve.toBase)
      (r : F.curve.total ⟶ G.curve.total) (hbase : r ≫ G.curve.toBase = F.curve.toBase)
      (hδ : (F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 _)
      (_h0 : F.curve.marking 0 ≫ r ≫ pullback.fst G₀.curve.toBase a = ν)
      (_hdesc : extraMarkFiberDescription (Nat.le_add_left 1 n) F G (Iso.refl _) r hbase
        (F.curve.marking 0 ≫ r) hδ)
      (_hlocal : ∀ (p : g.normalization) (_hp : IsClosed ({p} : Set g.normalization))
      (_hspec : ν p ∉ G₀.curve.toBase.smoothLocus ∨
        ∃ i : Fin n, ν p ∈ Set.range (G₀.curve.marking i)),
      let φ := r ≫ pullback.fst G₀.curve.toBase a
      let π := F.curve.toBase
      let z := F.curve.marking 0 p
      ∃ (U : G₀.curve.total.Opens) (x : Γ(G₀.curve.total, U)) (V : g.normalization.Opens)
        (hpV : p ∈ V) (hVU : V ≤ ν ⁻¹ᵁ U) (W : F.curve.total.Opens) (hzW : z ∈ W)
        (hWU : W ≤ φ ⁻¹ᵁ U) (hWV : W ≤ π ⁻¹ᵁ V) (h : Γ(F.curve.total, W)),
        Irreducible (g.normalization.presheaf.germ V p hpV (ν.appLE U V hVU x)) ∧
        φ.appLE U W hWU x = π.appLE V W hWV (ν.appLE U V hVU x) * h ∧
        (letI := (π.stalkMap z).hom.toAlgebra
         ∀ s : F.curve.total.presheaf.stalk z, ∃ c : F.curve.total.presheaf.stalk z,
          KaehlerDifferential.D (g.normalization.presheaf.stalk (π z)) _ s =
            c • KaehlerDifferential.D (g.normalization.presheaf.stalk (π z)) _
              (F.curve.total.presheaf.germ W z hzW h))),
      letI : g.normalization.Over (Spec (.of ℂ)) := ⟨a⟩
      let N : InvertibleSheaf g.normalization :=
        ⟨HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine F.curve.toBase (F.curve.marking 0),
          gwMarkedSectionCotangentLine_isInvertible_ofPointed F.curve 0⟩
      InvertibleSheaf.eulerDegree ℂ N =
        -2 + (specialPointCount G₀.curve hv.1.genericPoint : ℤ) := by
  classical
  let g := G₀.curve.total.fromSpecResidueField hv.1.genericPoint
  let ν := g.fromNormalization
  let a := ν ≫ G₀.curve.toBase
  refine fun F _ r hbase hδ h0 hdesc hlocal => ?_
  let : g.normalization.Over (Spec (.of ℂ)) := ⟨a⟩
  let π := F.curve.toBase
  let σ := F.curve.marking 0
  let φ := r ≫ pullback.fst G₀.curve.toBase a
  let M : InvertibleSheaf g.normalization :=
    ⟨HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine π σ,
     gwMarkedSectionCotangentLine_isInvertible_ofPointed F.curve 0⟩
  apply newMarkingLine_degree_of_comparison G₀.curve hG₀ v hv M
  intro hInt hNoeth hSmooth hDVR h B hclosed hB
  let Ω := InvertibleSheaf.relativeDifferentials ℂ g.normalization
  let e : (Scheme.Modules.pullback σ).obj (gwCotangentΩ π) ≅ M.obj :=
    eqToIso (gwMarkedSectionCotangentLine_eq_pullback π σ).symm
  let f : g.normalization.relativeDifferentials ℂ ≅ Ω.obj :=
    eqToIso (InvertibleSheaf.relativeDifferentials_obj ℂ g.normalization).symm
  obtain ⟨Us, hUs, θ, hsmul, hmap, hsurj, hord, hθ⟩ :=
    newMarkingLine_ordinary_comparison sY n G₀ v hv F r hbase hδ h0 hdesc M Ω e f
  refine newMarkingLine_twist_of_frames h B M Ω Us θ hsmul hmap hsurj
    (fun y hy => hord y (mt (hB y).mpr hy)) ?_
  intro y hy
  obtain ⟨U, x, V, hpV, hVU, L, hzL, hLU, hLV, b, hb, hfac, hd⟩ :=
    hlocal y (hclosed y) ((hB y).mp hy)
  have : IsDiscreteValuationRing (g.normalization.presheaf.stalk (y : g.normalization)) := hDVR y
  obtain ⟨A, hpA, hAL, hAU, t, tΩ, hirr, hm, hdΩ⟩ :=
    newMarkingLine_special_frame π σ (F.curve.marking_comp_toBase 0) φ ν h0 M Ω e f
      y (hclosed y) U x V hpV hVU L hzL hLU hLV b hb hfac hd
  refine ⟨A, hpA, t, tΩ, ν.appLE U A hAU x, hirr, ?_⟩
  intro W i hW
  have heq := hθ U x L hLU A hAL hAU W i hW
  rw [hm, hdΩ] at heq
  exact (congrArg (θ W hW) (M.obj.val.map_smul i.op (ν.appLE U A hAU x)
    (AlgebraicGeometry.Scheme.Modules.trivializationGenerator M.obj t))).symm.trans heq

end HodgeAtoms.Stack
