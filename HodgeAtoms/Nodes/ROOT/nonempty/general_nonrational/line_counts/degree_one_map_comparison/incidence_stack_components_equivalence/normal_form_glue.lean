module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.projective_chart_normalized_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_proportional
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))
local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- On an affine open of `C`, the isomorphism with the spectrum of its sections is compatible
with the structure map to `Spec A`. -/
theorem isoSpec_hom_base
    {A : Type} [CommRing A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (V : C.affineOpens) :
    letI : Algebra A Γ(C, V.1) := π.sectionsAlgebra V.1
    V.2.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, V.1))) =
      V.1.ι ≫ π := by
  letI : Algebra A Γ(C, V.1) := π.sectionsAlgebra V.1
  have hfs := Scheme.Hom.fromSpec_toSpec (π := π) V.2
  calc
    V.2.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, V.1)))
        = V.2.isoSpec.hom ≫ (V.2.fromSpec ≫ π) := by rw [hfs]
    _ = (V.2.isoSpec.hom ≫ V.2.fromSpec) ≫ π := by rw [Category.assoc]
    _ = V.1.ι ≫ π := by rw [V.2.isoSpec_hom_fromSpec]

/-- A morphism between spectra of algebras over `A` which is compatible with the structure maps
comes from an `A`-algebra homomorphism. -/
theorem exists_algHom_of_specMap_over
    {A B_V B : Type} [CommRing A] [CommRing B_V] [CommRing B]
    [Algebra A B_V] [Algebra A B]
    (a : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of B_V))
    (ha : a ≫ Spec.map (CommRingCat.ofHom (algebraMap A B_V)) =
      Spec.map (CommRingCat.ofHom (algebraMap A B))) :
    ∃ φ : B_V →ₐ[A] B,
      Spec.map (CommRingCat.ofHom φ.toRingHom) = a := by
  classical
  let e := Spec.homEquivAlgHom (R := A) (A := B_V) (B := B)
  refine ⟨e ⟨a, ha⟩, ?_⟩
  have h := e.symm_apply_apply ⟨a, ha⟩
  have hval : (e.symm (e ⟨a, ha⟩)).val = a := congrArg Subtype.val h
  have hmap := Spec.homEquivAlgHom_symm_apply_val (R := A) (A := B_V) (B := B) (e ⟨a, ha⟩)
  exact hmap.symm.trans hval

/-- An `A`-algebra homomorphism is also a `ℂ`-algebra homomorphism when both sides are
compatible `ℂ`-algebras. -/
noncomputable def algHom_over_of_tower
    {𝕜 A B_V B : Type} [CommRing 𝕜] [CommRing A] [CommRing B_V] [CommRing B]
    [Algebra 𝕜 A] [Algebra A B_V] [Algebra A B]
    [Algebra 𝕜 B_V] [Algebra 𝕜 B]
    [IsScalarTower 𝕜 A B_V] [IsScalarTower 𝕜 A B]
    (φ : B_V →ₐ[A] B) : B_V →ₐ[𝕜] B :=
  { toRingHom := φ.toRingHom
    commutes' := fun c => by
      calc
        φ (algebraMap 𝕜 B_V c)
            = φ (algebraMap A B_V (algebraMap 𝕜 A c)) := by
                rw [IsScalarTower.algebraMap_apply 𝕜 A B_V]
        _ = algebraMap A B (algebraMap 𝕜 A c) := φ.commutes _
        _ = algebraMap 𝕜 B c := (IsScalarTower.algebraMap_apply 𝕜 A B c).symm }


/-- The local affine chart maps agree on the intersections of the affine cover. -/
theorem affineChartMap_compat
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ P5)
    (hf : f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (V W : C.affineOpens) (i j : Fin 6) (r s : Fin 2)
    (hV : V.1 ≤ curveChartOpen f (normalFormChartCoord i j r))
    (hW : W.1 ≤ curveChartOpen f (normalFormChartCoord i j s)) :
    pullback.fst V.1.ι W.1.ι ≫ affineChartMap π f hf V i j r hV =
      pullback.snd V.1.ι W.1.ι ≫ affineChartMap π f hf W i j s hW := by
  classical
  let I : C.Opens := V.1 ⊓ W.1
  let hIV : I ≤ V.1 := inf_le_left
  let hIW : I ≤ W.1 := inf_le_right
  have hpb := isPullback_opens_inf (X := C) V.1 W.1
  suffices hI : C.homOfLE hIV ≫ affineChartMap π f hf V i j r hV =
      C.homOfLE hIW ≫ affineChartMap π f hf W i j s hW by
    calc
      pullback.fst V.1.ι W.1.ι ≫ affineChartMap π f hf V i j r hV
          = (hpb.isoPullback.inv ≫ C.homOfLE hIV) ≫
              affineChartMap π f hf V i j r hV := by
                rw [hpb.isoPullback_inv_fst]
      _ = hpb.isoPullback.inv ≫
            (C.homOfLE hIV ≫ affineChartMap π f hf V i j r hV) := by
              rw [Category.assoc]
      _ = hpb.isoPullback.inv ≫
            (C.homOfLE hIW ≫ affineChartMap π f hf W i j s hW) := by rw [hI]
      _ = (hpb.isoPullback.inv ≫ C.homOfLE hIW) ≫
              affineChartMap π f hf W i j s hW := by rw [Category.assoc]
      _ = pullback.snd V.1.ι W.1.ι ≫ affineChartMap π f hf W i j s hW := by
            rw [hpb.isoPullback_inv_snd]
  refine Scheme.hom_ext_of_forall_spec_over (R := A) (p := I.ι ≫ π) ?_
  intro B _ _ a ha
  letI : Algebra ℂ B := ((algebraMap A B).comp (algebraMap ℂ A)).toAlgebra
  haveI : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  letI : Algebra A Γ(C, V.1) := π.sectionsAlgebra V.1
  letI : Algebra ℂ Γ(C, V.1) :=
    (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra V.1
  haveI : IsScalarTower ℂ A Γ(C, V.1) := sectionsAlgebra_isScalarTower π V.1 V.2
  letI : Algebra A Γ(C, W.1) := π.sectionsAlgebra W.1
  letI : Algebra ℂ Γ(C, W.1) :=
    (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra W.1
  haveI : IsScalarTower ℂ A Γ(C, W.1) := sectionsAlgebra_isScalarTower π W.1 W.2
  let kV : Spec (CommRingCat.of B) ⟶ V.1.toScheme := a ≫ C.homOfLE hIV
  let aV : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of Γ(C, V.1)) :=
    kV ≫ V.2.isoSpec.hom
  have haV : aV ≫ Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, V.1))) =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
    calc
      aV ≫ Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, V.1)))
          = a ≫ C.homOfLE hIV ≫
              (V.2.isoSpec.hom ≫
                Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, V.1)))) := by
                dsimp only [aV, kV]
                simp only [Category.assoc]
      _ = a ≫ C.homOfLE hIV ≫ (V.1.ι ≫ π) := by
            rw [isoSpec_hom_base π V]
      _ = (a ≫ (C.homOfLE hIV ≫ V.1.ι)) ≫ π := by
            simp only [Category.assoc]
      _ = (a ≫ I.ι) ≫ π := by rw [Scheme.homOfLE_ι C hIV]
      _ = a ≫ (I.ι ≫ π) := by rw [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (algebraMap A B)) := ha
  obtain ⟨φV, hφV⟩ := exists_algHom_of_specMap_over
    (A := A) (B_V := Γ(C, V.1)) (B := B) aV haV
  let kW : Spec (CommRingCat.of B) ⟶ W.1.toScheme := a ≫ C.homOfLE hIW
  let aW : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of Γ(C, W.1)) :=
    kW ≫ W.2.isoSpec.hom
  have haW : aW ≫ Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, W.1))) =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
    calc
      aW ≫ Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, W.1)))
          = a ≫ C.homOfLE hIW ≫
              (W.2.isoSpec.hom ≫
                Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, W.1)))) := by
                dsimp only [aW, kW]
                simp only [Category.assoc]
      _ = a ≫ C.homOfLE hIW ≫ (W.1.ι ≫ π) := by
            rw [isoSpec_hom_base π W]
      _ = (a ≫ (C.homOfLE hIW ≫ W.1.ι)) ≫ π := by
            simp only [Category.assoc]
      _ = (a ≫ I.ι) ≫ π := by rw [Scheme.homOfLE_ι C hIW]
      _ = a ≫ (I.ι ≫ π) := by rw [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (algebraMap A B)) := ha
  obtain ⟨φW, hφW⟩ := exists_algHom_of_specMap_over
    (A := A) (B_V := Γ(C, W.1)) (B := B) aW haW
  let zV : Fin 6 → Γ(C, V.1) :=
    normalizedChartCoords π f hf V.1 V.2 (normalFormChartCoord i j r) hV
  let zW : Fin 6 → Γ(C, W.1) :=
    normalizedChartCoords π f hf W.1 W.2 (normalFormChartCoord i j s) hW
  have hzVspec := normalizedChartCoords_spec π f hf V.1 V.2 (normalFormChartCoord i j r) hV
  obtain ⟨hzVs, hzVspan, hzVpoint⟩ := hzVspec
  have hzWspec := normalizedChartCoords_spec π f hf W.1 W.2 (normalFormChartCoord i j s) hW
  obtain ⟨hzWs, hzWspan, hzWpoint⟩ := hzWspec
  let φVℂ : Γ(C, V.1) →ₐ[ℂ] B := algHom_over_of_tower (𝕜 := ℂ) φV
  let φWℂ : Γ(C, W.1) →ₐ[ℂ] B := algHom_over_of_tower (𝕜 := ℂ) φW
  have hspanVℂ : Ideal.span (Set.range fun l => φVℂ (zV l)) = ⊤ :=
    ideal_span_range_algHom_eq_top (R := ℂ) φVℂ hzVspan
  have hspanWℂ : Ideal.span (Set.range fun l => φWℂ (zW l)) = ⊤ :=
    ideal_span_range_algHom_eq_top (R := ℂ) φWℂ hzWspan
  have hP5V : kV ≫ V.1.ι ≫ f =
      projectiveCoordinatePoint (R := ℂ) (fun l => φVℂ (zV l)) hspanVℂ := by
    have hιV : V.1.ι ≫ f = V.2.isoSpec.hom ≫ (V.2.fromSpec ≫ f) := by
      rw [← Category.assoc, V.2.isoSpec_hom_fromSpec]
    calc
      kV ≫ V.1.ι ≫ f
          = kV ≫ (V.2.isoSpec.hom ≫ (V.2.fromSpec ≫ f)) := by rw [hιV]
      _ = aV ≫ (V.2.fromSpec ≫ f) := by
            simp only [aV, Category.assoc]
      _ = aV ≫ projectiveCoordinatePoint (R := ℂ) zV hzVspan := by rw [hzVpoint]
      _ = Spec.map (CommRingCat.ofHom φV.toRingHom) ≫
            projectiveCoordinatePoint (R := ℂ) zV hzVspan := by rw [hφV]
      _ = Spec.map (CommRingCat.ofHom φVℂ.toRingHom) ≫
            projectiveCoordinatePoint (R := ℂ) zV hzVspan := rfl
      _ = projectiveCoordinatePoint (R := ℂ) (fun l => φVℂ (zV l)) hspanVℂ :=
            projectiveCoordinatePoint_map (R := ℂ) φVℂ zV hzVspan hspanVℂ
  have hP5W : kW ≫ W.1.ι ≫ f =
      projectiveCoordinatePoint (R := ℂ) (fun l => φWℂ (zW l)) hspanWℂ := by
    have hιW : W.1.ι ≫ f = W.2.isoSpec.hom ≫ (W.2.fromSpec ≫ f) := by
      rw [← Category.assoc, W.2.isoSpec_hom_fromSpec]
    calc
      kW ≫ W.1.ι ≫ f
          = kW ≫ (W.2.isoSpec.hom ≫ (W.2.fromSpec ≫ f)) := by rw [hιW]
      _ = aW ≫ (W.2.fromSpec ≫ f) := by
            simp only [aW, Category.assoc]
      _ = aW ≫ projectiveCoordinatePoint (R := ℂ) zW hzWspan := by rw [hzWpoint]
      _ = Spec.map (CommRingCat.ofHom φW.toRingHom) ≫
            projectiveCoordinatePoint (R := ℂ) zW hzWspan := by rw [hφW]
      _ = Spec.map (CommRingCat.ofHom φWℂ.toRingHom) ≫
            projectiveCoordinatePoint (R := ℂ) zW hzWspan := rfl
      _ = projectiveCoordinatePoint (R := ℂ) (fun l => φWℂ (zW l)) hspanWℂ :=
            projectiveCoordinatePoint_map (R := ℂ) φWℂ zW hzWspan hspanWℂ
  have hP5eq : kV ≫ V.1.ι ≫ f = kW ≫ W.1.ι ≫ f := by
    calc
      kV ≫ V.1.ι ≫ f = (a ≫ C.homOfLE hIV) ≫ V.1.ι ≫ f := by rfl
      _ = a ≫ ((C.homOfLE hIV ≫ V.1.ι) ≫ f) := by simp only [Category.assoc]
      _ = a ≫ (I.ι ≫ f) := by rw [Scheme.homOfLE_ι C hIV]
      _ = a ≫ ((C.homOfLE hIW ≫ W.1.ι) ≫ f) := by rw [Scheme.homOfLE_ι C hIW]
      _ = (a ≫ C.homOfLE hIW) ≫ W.1.ι ≫ f := by simp only [Category.assoc]
      _ = kW ≫ W.1.ι ≫ f := by rfl
  have hPX : projectiveCoordinatePoint (R := ℂ) (fun l => φVℂ (zV l)) hspanVℂ =
      projectiveCoordinatePoint (R := ℂ) (fun l => φWℂ (zW l)) hspanWℂ := by
    rw [← hP5V, ← hP5W]
    exact hP5eq
  obtain ⟨c, hc⟩ := projective_coordinate_proportional (R := ℂ)
    (fun l => φVℂ (zV l)) (fun l => φWℂ (zW l))
    hspanVℂ hspanWℂ hPX
  have hc' : ∀ l, φW (zW l) = (c : B) * φV (zV l) := by
    intro l
    simpa [φVℂ, φWℂ, algHom_over_of_tower] using hc l
  have ha_norm : (fun l => φV (zV l)) (normalFormChartCoord i j r) = 1 := by
    dsimp only
    dsimp only [zV]
    rw [hzVs, map_one]
  have hb_norm : (fun l => φW (zW l)) (normalFormChartCoord i j s) = 1 := by
    dsimp only
    dsimp only [zW]
    rw [hzWs, map_one]
  have hP1eq := projectiveCoordinatePoint_p1ChartCoords_of_proportional
    (A := A) (B := B) (fun l => φV (zV l)) (fun l => φW (zW l))
    i j r s ha_norm hb_norm ⟨c, hc'⟩
  have hvalV := affineChartMap_comp_eq π f hf V i j r hV kV φV (by
    simpa only [aV] using hφV.symm)
  have hvalW := affineChartMap_comp_eq π f hf W i j s hW kW φW (by
    simpa only [aW] using hφW.symm)
  have hcoordV : p1ChartCoords (fun k => φV (zV k)) i j r =
      fun l => φV (p1ChartCoords zV i j r l) :=
    p1ChartCoords_map φV.toRingHom zV i j r
  have hcoordW : p1ChartCoords (fun k => φW (zW k)) i j s =
      fun l => φW (p1ChartCoords zW i j s l) :=
    p1ChartCoords_map φW.toRingHom zW i j s
  have hvalV' : kV ≫ affineChartMap π f hf V i j r hV =
      projectiveCoordinatePoint (R := A)
        (p1ChartCoords (fun k => φV (zV k)) i j r)
        (p1ChartCoords_span_top (fun k => φV (zV k)) i j r) := by
    calc
      kV ≫ affineChartMap π f hf V i j r hV
          = projectiveCoordinatePoint (R := A)
              (fun l => φV (p1ChartCoords zV i j r l))
              (ideal_span_range_algHom_eq_top (R := A) φV
                (p1ChartCoords_span_top zV i j r)) := hvalV
      _ = projectiveCoordinatePoint (R := A)
              (p1ChartCoords (fun k => φV (zV k)) i j r)
              (p1ChartCoords_span_top (fun k => φV (zV k)) i j r) := by
            refine projectiveCoordinatePoint_congr _ _ _ _ ?_
            exact hcoordV.symm
  have hvalW' : kW ≫ affineChartMap π f hf W i j s hW =
      projectiveCoordinatePoint (R := A)
        (p1ChartCoords (fun k => φW (zW k)) i j s)
        (p1ChartCoords_span_top (fun k => φW (zW k)) i j s) := by
    calc
      kW ≫ affineChartMap π f hf W i j s hW
          = projectiveCoordinatePoint (R := A)
              (fun l => φW (p1ChartCoords zW i j s l))
              (ideal_span_range_algHom_eq_top (R := A) φW
                (p1ChartCoords_span_top zW i j s)) := hvalW
      _ = projectiveCoordinatePoint (R := A)
              (p1ChartCoords (fun k => φW (zW k)) i j s)
              (p1ChartCoords_span_top (fun k => φW (zW k)) i j s) := by
            refine projectiveCoordinatePoint_congr _ _ _ _ ?_
            exact hcoordW.symm
  calc
    a ≫ (C.homOfLE hIV ≫ affineChartMap π f hf V i j r hV)
        = kV ≫ affineChartMap π f hf V i j r hV := by
          dsimp only [kV]
          rw [Category.assoc]
    _ = projectiveCoordinatePoint (R := A)
          (p1ChartCoords (fun k => φV (zV k)) i j r)
          (p1ChartCoords_span_top (fun k => φV (zV k)) i j r) := hvalV'
    _ = projectiveCoordinatePoint (R := A)
          (p1ChartCoords (fun k => φW (zW k)) i j s)
          (p1ChartCoords_span_top (fun k => φW (zW k)) i j s) := hP1eq
    _ = kW ≫ affineChartMap π f hf W i j s hW := hvalW'.symm
    _ = a ≫ (C.homOfLE hIW ≫ affineChartMap π f hf W i j s hW) := by
          dsimp only [kW]
          rw [Category.assoc]


/-- There is a morphism `C → P^1 A` over `Spec A` whose restriction to every affine chart piece
is the local chart map. -/
theorem projectionMap_exists
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ P5)
    (hf : f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (i j : Fin 6)
    (hcover : curveChartOpen f i ⊔ curveChartOpen f j = ⊤) :
    ∃ g : C ⟶ P1 A,
      g ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) = π ∧
      ∀ (V : C.affineOpens) (r : Fin 2)
        (hV : V.1 ≤ curveChartOpen f (normalFormChartCoord i j r)),
        V.1.ι ≫ g = affineChartMap π f hf V i j r hV := by
  classical
  let J := { x : C.affineOpens × Fin 2 //
    x.1.1 ≤ curveChartOpen f (normalFormChartCoord i j x.2) }
  let obj : J → Scheme.{0} := fun x => x.1.1.1.toScheme
  let map : (x : J) → obj x ⟶ C := fun x => x.1.1.1.ι
  have hsurj : ∀ c : C, ∃ x : J, ∃ y : obj x, map x y = c := by
    intro c
    have hc : c ∈ curveChartOpen f i ⊔ curveChartOpen f j := by
      rw [hcover]
      trivial
    rw [TopologicalSpace.Opens.mem_sup] at hc
    rcases hc with hci | hcj
    · obtain ⟨W, hWaff, hcW, hWle⟩ :=
        exists_isAffineOpen_mem_and_subset (X := C) hci
      let V : C.affineOpens := ⟨W, hWaff⟩
      refine ⟨⟨(V, 0), ?_⟩, ⟨c, hcW⟩, ?_⟩
      · simpa [normalFormChartCoord_def] using hWle
      · rfl
    · obtain ⟨W, hWaff, hcW, hWle⟩ :=
        exists_isAffineOpen_mem_and_subset (X := C) hcj
      let V : C.affineOpens := ⟨W, hWaff⟩
      refine ⟨⟨(V, 1), ?_⟩, ⟨c, hcW⟩, ?_⟩
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simpa [normalFormChartCoord_def, h10] using hWle
      · rfl
  let cover : C.OpenCover :=
    Scheme.Cover.mkOfCovers J obj map hsurj
      (by intro x; infer_instance)
  let localMap : (x : J) → obj x ⟶ P1 A := fun x =>
    affineChartMap π f hf x.1.1 i j x.1.2 x.2
  have hcompat : ∀ x y : J,
      pullback.fst (map x) (map y) ≫ localMap x =
        pullback.snd (map x) (map y) ≫ localMap y := by
    intro x y
    exact affineChartMap_compat π f hf x.1.1 y.1.1 i j x.1.2 y.1.2 x.2 y.2
  let g : C ⟶ P1 A := cover.glueMorphisms localMap hcompat
  have hg_restrict : ∀ x : J, map x ≫ g = localMap x := by
    intro x
    exact Scheme.Cover.ι_glueMorphisms cover localMap hcompat x
  have hbase : g ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) = π := by
    refine cover.hom_ext (g ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)))
      π ?_
    intro x
    change J at x
    change map x ≫ (g ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) =
      map x ≫ π
    calc
      map x ≫ (g ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)))
          = (map x ≫ g) ≫
              ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) := by
                rw [Category.assoc]
      _ = localMap x ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) := by
            rw [hg_restrict x]
      _ = map x ≫ π := by
            exact affineChartMap_base π f hf x.1.1 i j x.1.2 x.2
  refine ⟨g, hbase, ?_⟩
  intro V r hV
  let x : J := ⟨(V, r), hV⟩
  have hx := hg_restrict x
  simpa [x, map, localMap] using hx


/-- The preimage of a standard chart of `P^5` under a projective coordinate point is the basic
open where the corresponding coordinate is nonzero. -/
theorem projectiveCoordinatePoint_preimage_p5ChartOpen
    {B : Type} [CommRing B] [Algebra ℂ B]
    (z : Fin 6 → B) (hz : Ideal.span (Set.range z) = ⊤) (s : Fin 6) :
    (projectiveCoordinatePoint (R := ℂ) z hz) ⁻¹ᵁ p5ChartOpen s =
      (Spec (CommRingCat.of B)).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (z s)) := by
  obtain ⟨hf, hp⟩ := projectiveCoordinatePoint_snd (R := ℂ) z hz
  rw [p5ChartOpen_def]
  erw [← Scheme.Hom.comp_preimage]
  rw [hp]
  dsimp only
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ Nat.zero_lt_one
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) s))]
  congr 1
  simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']

/-- If a product is a unit after localization, then each factor is. -/
theorem isUnit_of_mul_isUnit {B B' : Type} [CommRing B] [CommRing B'] [Algebra B B']
    {a b : B} (h : IsUnit (algebraMap B B' (a * b))) :
    IsUnit (algebraMap B B' a) := by
  rw [map_mul] at h
  obtain ⟨u, hu⟩ := h
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap B B' b * ↑u⁻¹, ?_⟩
  calc
    algebraMap B B' a * (algebraMap B B' b * ↑u⁻¹)
        = (algebraMap B B' a * algebraMap B B' b) * ↑u⁻¹ := by ring
    _ = (u : B') * ↑u⁻¹ := by rw [← hu]
    _ = 1 := by simp

end HodgeAtoms
