module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.curve_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.fixed_degree_family.ambient_parameter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.fixed_degree_family.closed_target
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
public import Hironaka.AnalyticSpace.KSpace

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- For a fixed degree `d`, the degree-`d` maps `P^1_ℂ → Y` are the fibres of one family
`P^1_T → Y` over a scheme `T` of finite type over `ℂ` (basepoint-free tuples of binary forms
cut down by the closed immersion `Y ↪ P^n`). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.fixed_degree_family"]
theorem binaryFormFixedDegreeFamily
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) [IsProper f]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) {m n : ℕ}
    [IsProper (standardProjectiveO1 n).1.hom]
    [IsNoetherian ℙ(Fin 2; Spec (.of ℂ))]
    (j : Y ⟶ (standardProjectiveO1 n).1.left) (hj : IsClosedImmersion j)
    (hji : j ≫ (standardProjectiveO1 n).1.hom = f)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y)
    (hL : TauCeti.AlgebraicGeometry.LineBundleClass.mk L =
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk A) ^ m)
    (hLiso : Nonempty (L.obj ≅ (Scheme.Modules.pullback j).obj ((standardProjectiveO1 n).2.obj)))
    (d : ℕ) :
    ∃ (T : Scheme.{0}) (q : T ⟶ Spec (.of ℂ)) (_ : LocallyOfFiniteType q) (_ : QuasiCompact q)
      (F : ℙ(Fin 2; T) ⟶ Y), F ≫ f = ProjectiveSpace.toBase (Fin 2) T ≫ q ∧
      ∀ g : ℙ(Fin 2; Spec (.of ℂ)) ⟶ Y,
        g ≫ f = ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) →
        cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
            (standardProjectiveO1 n).1.hom (standardProjectiveO1 n).2 (imageCycle (g ≫ j)) =
          (d : ℤ) →
        ∃ t : Spec (.of ℂ) ⟶ T, t ≫ q = 𝟙 _ ∧
          g = pullback.map (terminal.from (Spec (.of ℂ))) (terminal.from _)
              (terminal.from T) (terminal.from _) t (𝟙 _) (𝟙 _)
              (terminal.hom_ext _ _) (terminal.hom_ext _ _) ≫ F := by
  let S := Spec (.of ℂ)
  let P := standardProjectiveO1 n
  let p := ProjectiveSpace.toBase (Fin 2) S
  let _ : (ℙ(Fin 2; S)).Over S := ⟨p⟩
  let _ : P.1.left.Over S := ⟨P.1.hom⟩
  let _ : (ℙ(Fin 2; S)).IsCurveOver ℂ := projectiveLine_isCurveOver
  let _ : IsProper (P.1.left ↘ S) := ‹IsProper (standardProjectiveO1 n).1.hom›
  let _ : IsClosedImmersion j := hj
  obtain ⟨U, hUft, hUqc, G, hG, hcover⟩ := binaryFormAmbientParameter n d
  obtain ⟨T, i, hi, F, hF, hlift⟩ := binaryFormClosedTarget (k := ℂ) G j
  let qU : U.toScheme ⟶ S := U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ _))
  let q := i ≫ qU
  let iP : ℙ(Fin 2; T) ⟶ ℙ(Fin 2; U.toScheme) :=
    pullback.map (terminal.from T) (terminal.from _) (terminal.from U.toScheme)
      (terminal.from _) i (𝟙 _) (𝟙 _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  have hiP : iP ≫ ProjectiveSpace.toBase (Fin 2) U.toScheme =
      ProjectiveSpace.toBase (Fin 2) T ≫ i := by
    dsimp only [iP, ProjectiveSpace.toBase, pullback.map]
    exact pullback.lift_fst _ _ _
  change F ≫ j = iP ≫ G at hF
  change G ≫ P.1.hom = ProjectiveSpace.toBase (Fin 2) U.toScheme ≫ qU at hG
  refine ⟨T, q, inferInstance, inferInstance, F, ?_, ?_⟩
  · calc
      F ≫ f = (F ≫ j) ≫ P.1.hom := by rw [Category.assoc, hji]
      _ = iP ≫ (G ≫ P.1.hom) := by rw [hF, Category.assoc]
      _ = (iP ≫ ProjectiveSpace.toBase (Fin 2) U.toScheme) ≫ qU := by
        rw [hG, Category.assoc]
      _ = ProjectiveSpace.toBase (Fin 2) T ≫ q := by
        rw [hiP, Category.assoc]
  · intro g hg hdegree
    have hgj : (g ≫ j) ≫ P.1.hom = p := by
      rw [Category.assoc, hji]
      exact hg
    have hpair := curveImageCyclePairing (ℙ(Fin 2; S)) P.1.left (g ≫ j) hgj P.2
    obtain ⟨b, hb, hbg⟩ := hcover (g ≫ j) hgj (hpair.symm.trans hdegree)
    obtain ⟨t, ht, htg⟩ := hlift b g hbg
    refine ⟨t, ?_, htg⟩
    simpa only [q, qU, ← Category.assoc, ht] using hb

end HodgeAtoms
