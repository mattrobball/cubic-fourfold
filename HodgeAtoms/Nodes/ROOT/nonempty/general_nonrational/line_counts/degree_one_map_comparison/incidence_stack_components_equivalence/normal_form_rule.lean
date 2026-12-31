module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_glue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.projective_chart_normalized_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_face_compat
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))
local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- The basic open `D(f)` of `Spec R` defined by a global section `ΓSpecIso.inv f` is the
prime spectrum basic open of `f`. -/
theorem scheme_basicOpen_ΓSpecIso_inv_eq_primeSpectrum_basicOpen
    {B : Type} [CommRing B] (b : B) :
    (Spec (CommRingCat.of B)).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b) =
      PrimeSpectrum.basicOpen b := by
  ext y
  exact mem_basicOpen_spec_ΓSpecIso_inv_iff y b

/-- The glued projection to `P^1 A` satisfies the universal rule on affine test schemes. -/
theorem projectionMap_rule
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ P5)
    (hf : f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (i j : Fin 6)
    (hcover : curveChartOpen f i ⊔ curveChartOpen f j = ⊤)
    (g : C ⟶ P1 A)
    (hg_restrict : ∀ (V : C.affineOpens) (r : Fin 2)
      (hV : V.1 ≤ curveChartOpen f (normalFormChartCoord i j r)),
      V.1.ι ≫ g = affineChartMap π f hf V i j r hV)
    {B : Type} [CommRing B] [Algebra A B] [Algebra ℂ B] [IsScalarTower ℂ A B]
    (h : Spec (CommRingCat.of B) ⟶ C)
    (hh : h ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (z : Fin 6 → B) (hz : Ideal.span (Set.range z) = ⊤)
    (hpt : h ≫ f = projectiveCoordinatePoint (R := ℂ) z hz)
    (hij : Ideal.span (Set.range fun l : Fin 2 =>
      if l = 0 then z i else z j) = ⊤) :
    h ≫ g = projectiveCoordinatePoint (R := A)
      (fun l : Fin 2 => if l = 0 then z i else z j) hij := by
  classical
  have _ := hcover
  let pairCoords : Fin 2 → B := fun l : Fin 2 => if l = 0 then z i else z j
  refine Scheme.hom_ext_of_forall
    (h ≫ g)
    (projectiveCoordinatePoint (R := A)
      (fun l : Fin 2 => if l = 0 then z i else z j) hij) ?_
  intro x
  have hdisj : z i ∉ x.asIdeal ∨ z j ∉ x.asIdeal := by
    by_contra hno
    push_neg at hno
    have hle : Ideal.span (Set.range fun l : Fin 2 =>
        if l = 0 then z i else z j) ≤ x.asIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨l, rfl⟩
      fin_cases l
      · simpa [pairCoords] using hno.1
      · simpa [pairCoords] using hno.2
    rw [hij] at hle
    exact x.isPrime.ne_top (top_le_iff.mp hle)
  have piece : ∀ (s : Fin 2), z (normalFormChartCoord i j s) ∉ x.asIdeal →
      ∃ U : (Spec (CommRingCat.of B)).Opens, x ∈ U ∧
        U.ι ≫ (h ≫ g) = U.ι ≫ projectiveCoordinatePoint (R := A) pairCoords hij := by
    intro s hnot
    let r : B := z (normalFormChartCoord i j s)
    have hx_chart : h x ∈ curveChartOpen f (normalFormChartCoord i j s) := by
      have hmem : x ∈ (h ≫ f) ⁻¹ᵁ p5ChartOpen (normalFormChartCoord i j s) := by
        rw [hpt, projectiveCoordinatePoint_preimage_p5ChartOpen z hz]
        exact (mem_basicOpen_spec_ΓSpecIso_inv_iff x r).mpr hnot
      rw [curveChartOpen_def]
      simpa [r] using hmem
    obtain ⟨Vop, hVaff, hxVmem, hVle⟩ :=
      exists_isAffineOpen_mem_and_subset (X := C) hx_chart
    let V : C.affineOpens := ⟨Vop, hVaff⟩
    have hxV : x ∈ h ⁻¹ᵁ V.1 := hxVmem
    have hVs : V.1 ≤ curveChartOpen f (normalFormChartCoord i j s) := hVle
    let eB := Scheme.ΓSpecIso (CommRingCat.of B)
    let Uchart : (Spec (CommRingCat.of B)).Opens :=
      (Spec (CommRingCat.of B)).basicOpen (eB.inv r)
    have hxUchart : x ∈ Uchart :=
      (mem_basicOpen_spec_ΓSpecIso_inv_iff x r).mpr hnot
    let O : (Spec (CommRingCat.of B)).Opens := (h ⁻¹ᵁ V.1) ⊓ Uchart
    have hxO : x ∈ O := ⟨hxV, hxUchart⟩
    obtain ⟨_, ⟨r0, rfl⟩, hx_r0, hsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show x ∈ (O : Set (Spec (CommRingCat.of B))) from hxO) O.isOpen
    let b : B := r * r0
    have hx_b : x ∈ PrimeSpectrum.basicOpen b := by
      change x ∈ PrimeSpectrum.basicOpen (r * r0)
      rw [PrimeSpectrum.basicOpen_mul]
      exact ⟨(PrimeSpectrum.mem_basicOpen r x).mpr hnot, hx_r0⟩
    have hUb_le_V : PrimeSpectrum.basicOpen b ≤ h ⁻¹ᵁ V.1 := by
      intro y hy
      have hy_r0 : y ∈ PrimeSpectrum.basicOpen r0 := by
        change y ∈ PrimeSpectrum.basicOpen (r * r0) at hy
        rw [PrimeSpectrum.basicOpen_mul] at hy
        exact hy.2
      exact (hsub hy_r0).1
    let B' := Localization.Away b
    let loc : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B) :=
      Spec.map (CommRingCat.ofHom (algebraMap B B'))
    let φAB' : A →+* B' := (algebraMap B B').comp (algebraMap A B)
    letI : Algebra A B' := φAB'.toAlgebra
    letI : Algebra ℂ B' := ((algebraMap A B').comp (algebraMap ℂ A)).toAlgebra
    let algB : B →ₐ[ℂ] B' :=
      { toRingHom := algebraMap B B'
        commutes' := fun c => by
          change algebraMap B B' (algebraMap ℂ B c) = algebraMap ℂ B' c
          rw [IsScalarTower.algebraMap_apply ℂ A B]
          rfl }
    let h' : Spec (CommRingCat.of B') ⟶ C := loc ≫ h
    have h'_over : h' ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A B')) := by
      calc
        h' ≫ π = loc ≫ (h ≫ π) := by
          dsimp only [h']
          rw [Category.assoc]
        _ = loc ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) := by rw [hh]
        _ = Spec.map (CommRingCat.ofHom (algebraMap A B')) := by
          dsimp only [loc]
          rw [← Spec.map_comp]
          rfl
    have hb_unit : IsUnit (algebraMap B B' b) :=
      IsLocalization.Away.algebraMap_isUnit (R := B) (S := B') (x := b)
    have hprod : IsUnit (algebraMap B B' (r * r0)) := by simpa only [b] using hb_unit
    have hzs_unit : IsUnit (algebraMap B B' r) := isUnit_of_mul_isUnit hprod
    let u_s : B'ˣ := hzs_unit.unit
    have hu_s : (u_s : B') = algebraMap B B' r := hzs_unit.unit_spec
    let z'' : Fin 6 → B' := fun l =>
      ((u_s⁻¹ : B'ˣ) : B') * algebraMap B B' (z l)
    have hz''s : z'' (normalFormChartCoord i j s) = 1 := by
      dsimp only [z'']
      change ((u_s⁻¹ : B'ˣ) : B') * algebraMap B B' r = 1
      rw [← hu_s]
      exact Units.inv_mul u_s
    have hzs'' : Ideal.span (Set.range z'') = ⊤ := by
      have hmem : (1 : B') ∈ Ideal.span (Set.range z'') := by
        rw [← hz''s]
        exact Ideal.subset_span ⟨normalFormChartCoord i j s, rfl⟩
      exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
    have hrange : Set.range (loc ≫ h).base ⊆ Set.range V.1.ι.base := by
      intro zpt hzpt
      obtain ⟨y, rfl⟩ := hzpt
      have hyloc : loc y ∈ PrimeSpectrum.basicOpen b := by
        have hpt : (loc y : PrimeSpectrum B) =
            PrimeSpectrum.comap (algebraMap B B') (y : PrimeSpectrum B') :=
          Spec.map_apply (CommRingCat.ofHom (algebraMap B B')) y
        rw [hpt]
        exact (PrimeSpectrum.mem_basicOpen b
          (PrimeSpectrum.comap (algebraMap B B') (y : PrimeSpectrum B'))).mpr (by
          intro hb
          have hunit : IsUnit (algebraMap B B' b) :=
            IsLocalization.Away.algebraMap_isUnit (R := B) (S := B') (x := b)
          exact (y : PrimeSpectrum B').isPrime.ne_top
            (Ideal.eq_top_of_isUnit_mem _ hb hunit))
      have hmemV : loc y ∈ h ⁻¹ᵁ V.1 := hUb_le_V hyloc
      rw [Scheme.Opens.range_ι]
      simpa using hmemV
    let k : Spec (CommRingCat.of B') ⟶ V.1.toScheme :=
      IsOpenImmersion.lift V.1.ι (loc ≫ h) hrange
    have hk : k ≫ V.1.ι = loc ≫ h := IsOpenImmersion.lift_fac _ _ _
    letI : Algebra A Γ(C, V.1) := π.sectionsAlgebra V.1
    letI : Algebra ℂ Γ(C, V.1) :=
      (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).sectionsAlgebra V.1
    haveI : IsScalarTower ℂ A Γ(C, V.1) := sectionsAlgebra_isScalarTower π V.1 V.2
    have hkV_spec : (k ≫ V.2.isoSpec.hom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, V.1))) =
        Spec.map (CommRingCat.ofHom (algebraMap A B')) := by
      calc
        (k ≫ V.2.isoSpec.hom) ≫ Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, V.1))) =
            k ≫ (V.2.isoSpec.hom ≫
              Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, V.1)))) := by
              rw [Category.assoc]
        _ = k ≫ (V.1.ι ≫ π) := by rw [isoSpec_hom_base π V]
        _ = (k ≫ V.1.ι) ≫ π := by rw [Category.assoc]
        _ = (loc ≫ h) ≫ π := by rw [hk]
        _ = Spec.map (CommRingCat.ofHom (algebraMap A B')) := h'_over
    obtain ⟨φV, hφV⟩ := exists_algHom_of_specMap_over
      (A := A) (B_V := Γ(C, V.1)) (B := B') (k ≫ V.2.isoSpec.hom) hkV_spec
    let zV : Fin 6 → Γ(C, V.1) :=
      normalizedChartCoords π f hf V.1 V.2 (normalFormChartCoord i j s) hVs
    have hzVspec := normalizedChartCoords_spec π f hf V.1 V.2 (normalFormChartCoord i j s) hVs
    obtain ⟨hzVs_raw, hzVspan, hzVpoint⟩ := hzVspec
    have hzVs : zV (normalFormChartCoord i j s) = 1 := hzVs_raw
    let φVℂ : Γ(C, V.1) →ₐ[ℂ] B' :=
      { toRingHom := φV.toRingHom
        commutes' := fun c => by
          have hΓ : algebraMap ℂ Γ(C, V.1) c =
              algebraMap A Γ(C, V.1) (algebraMap ℂ A c) :=
            IsScalarTower.algebraMap_apply ℂ A Γ(C, V.1) c
          rw [hΓ]
          exact φV.commutes (algebraMap ℂ A c) }
    have hspanVℂ : Ideal.span (Set.range fun l => φVℂ (zV l)) = ⊤ :=
      ideal_span_range_algHom_eq_top (R := ℂ) φVℂ hzVspan
    have hP5V : (loc ≫ h) ≫ f =
        projectiveCoordinatePoint (R := ℂ) (fun l => φVℂ (zV l)) hspanVℂ := by
      have hιV : V.1.ι ≫ f = V.2.isoSpec.hom ≫ (V.2.fromSpec ≫ f) := by
        rw [← Category.assoc, V.2.isoSpec_hom_fromSpec]
      calc
        (loc ≫ h) ≫ f = (k ≫ V.1.ι) ≫ f := by rw [hk]
        _ = k ≫ (V.1.ι ≫ f) := by rw [Category.assoc]
        _ = k ≫ (V.2.isoSpec.hom ≫ (V.2.fromSpec ≫ f)) := by rw [hιV]
        _ = (k ≫ V.2.isoSpec.hom) ≫ (V.2.fromSpec ≫ f) := by rw [Category.assoc]
        _ = (k ≫ V.2.isoSpec.hom) ≫ projectiveCoordinatePoint (R := ℂ) zV hzVspan := by
              rw [hzVpoint]
        _ = Spec.map (CommRingCat.ofHom φV.toRingHom) ≫
              projectiveCoordinatePoint (R := ℂ) zV hzVspan := by rw [hφV]
        _ = Spec.map (CommRingCat.ofHom φVℂ.toRingHom) ≫
              projectiveCoordinatePoint (R := ℂ) zV hzVspan := rfl
        _ = projectiveCoordinatePoint (R := ℂ) (fun l => φVℂ (zV l)) hspanVℂ :=
              projectiveCoordinatePoint_map (R := ℂ) φVℂ zV hzVspan hspanVℂ
    have hspan_alg : Ideal.span (Set.range fun l => algebraMap B B' (z l)) = ⊤ :=
      ideal_span_range_algHom_eq_top (R := ℂ) algB hz
    have hu_inv : (u_s : B') * ((u_s⁻¹ : B'ˣ) : B') = 1 := by
      simpa using congrArg (fun x : B'ˣ => (x : B')) (Units.mul_inv u_s)
    have hu_mul : ∀ l, algebraMap B B' (z l) = (u_s : B') * z'' l := by
      intro l
      dsimp only [z'']
      calc
        algebraMap B B' (z l)
            = ((u_s : B') * ((u_s⁻¹ : B'ˣ) : B')) *
                algebraMap B B' (z l) := by rw [hu_inv, one_mul]
        _ = (u_s : B') * (((u_s⁻¹ : B'ˣ) : B') * algebraMap B B' (z l)) := by
              rw [mul_assoc]
    have hP5_alg : (loc ≫ h) ≫ f =
        projectiveCoordinatePoint (R := ℂ)
          (fun l => algebraMap B B' (z l)) hspan_alg := by
      calc
        (loc ≫ h) ≫ f = loc ≫ (h ≫ f) := by rw [Category.assoc]
        _ = loc ≫ projectiveCoordinatePoint (R := ℂ) z hz := by rw [hpt]
        _ = projectiveCoordinatePoint (R := ℂ)
              (fun l => algebraMap B B' (z l)) hspan_alg := by
              dsimp only [loc]
              exact projectiveCoordinatePoint_map (R := ℂ) algB z hz hspan_alg
    have hP5_z'' : (loc ≫ h) ≫ f =
        projectiveCoordinatePoint (R := ℂ) z'' hzs'' := by
      calc
        (loc ≫ h) ≫ f = projectiveCoordinatePoint (R := ℂ)
            (fun l => algebraMap B B' (z l)) hspan_alg := hP5_alg
        _ = projectiveCoordinatePoint (R := ℂ) z'' hzs'' :=
              projectiveCoordinatePoint_eq_of_unit_rescaling (R := ℂ)
                (fun l => algebraMap B B' (z l)) z'' hspan_alg hzs'' u_s hu_mul
    have hcoord_norm : (fun l => φVℂ (zV l)) (normalFormChartCoord i j s) = 1 := by
      dsimp only
      rw [hzVs, map_one]
    have hpoint_eq : projectiveCoordinatePoint (R := ℂ) (fun l => φVℂ (zV l)) hspanVℂ =
        projectiveCoordinatePoint (R := ℂ) z'' hzs'' :=
      hP5V.symm.trans hP5_z''
    have hfun : (fun l => φVℂ (zV l)) = z'' :=
      projectiveCoordinatePoint_eq_of_eq_at (R := ℂ)
        (fun l => φVℂ (zV l)) z'' hspanVℂ hzs'' (normalFormChartCoord i j s)
        hcoord_norm hz''s hpoint_eq
    have hfunA : ∀ l, φV (zV l) = z'' l := by
      intro l
      have := congrFun hfun l
      simpa [φVℂ] using this
    have hspan_pair'' : Ideal.span (Set.range fun l : Fin 2 =>
        if l = 0 then z'' i else z'' j) = ⊤ := by
      rw [← p1ChartCoords_eq_pairCoords z'' i j s hz''s]
      exact p1ChartCoords_span_top z'' i j s
    have hval := affineChartMap_comp_eq π f hf V i j s hVs k φV hφV.symm
    have hg_eq : (loc ≫ h) ≫ g = projectiveCoordinatePoint (R := A)
        (fun l : Fin 2 => if l = 0 then z'' i else z'' j) hspan_pair'' := by
      calc
        (loc ≫ h) ≫ g = (k ≫ V.1.ι) ≫ g := by rw [hk]
        _ = k ≫ (V.1.ι ≫ g) := by rw [Category.assoc]
        _ = k ≫ affineChartMap π f hf V i j s hVs := by rw [hg_restrict V s hVs]
        _ = projectiveCoordinatePoint (R := A)
              (fun l => φV (p1ChartCoords zV i j s l))
              (ideal_span_range_algHom_eq_top (R := A) φV
                (p1ChartCoords_span_top zV i j s)) := hval
        _ = projectiveCoordinatePoint (R := A)
              (p1ChartCoords (fun l => φV (zV l)) i j s)
              (p1ChartCoords_span_top (fun l => φV (zV l)) i j s) :=
            projectiveCoordinatePoint_congr
              (fun l => φV (p1ChartCoords zV i j s l))
              (p1ChartCoords (fun l => φV (zV l)) i j s)
              (ideal_span_range_algHom_eq_top (R := A) φV
                (p1ChartCoords_span_top zV i j s))
              (p1ChartCoords_span_top (fun l => φV (zV l)) i j s)
              (p1ChartCoords_map φV.toRingHom zV i j s).symm
        _ = projectiveCoordinatePoint (R := A)
              (p1ChartCoords z'' i j s)
              (p1ChartCoords_span_top z'' i j s) :=
            projectiveCoordinatePoint_congr
              (p1ChartCoords (fun l => φV (zV l)) i j s)
              (p1ChartCoords z'' i j s)
              (p1ChartCoords_span_top (fun l => φV (zV l)) i j s)
              (p1ChartCoords_span_top z'' i j s)
              (by rw [show (fun k : Fin 6 => φV (zV k)) = z'' from funext hfunA])
        _ = projectiveCoordinatePoint (R := A)
              (fun l : Fin 2 => if l = 0 then z'' i else z'' j) hspan_pair'' :=
            projectiveCoordinatePoint_congr
              (p1ChartCoords z'' i j s)
              (fun l : Fin 2 => if l = 0 then z'' i else z'' j)
              (p1ChartCoords_span_top z'' i j s)
              hspan_pair''
              (p1ChartCoords_eq_pairCoords z'' i j s hz''s)
    let algB_A : B →ₐ[A] B' :=
      { toRingHom := algebraMap B B'
        commutes' := fun a => rfl }
    have hspan_alg_pair : Ideal.span (Set.range fun l : Fin 2 =>
        algB_A (pairCoords l)) = ⊤ :=
      ideal_span_range_algHom_eq_top (R := A) algB_A hij
    have htarget : loc ≫ projectiveCoordinatePoint (R := A) pairCoords hij =
        projectiveCoordinatePoint (R := A)
          (fun l : Fin 2 => if l = 0 then z'' i else z'' j) hspan_pair'' := by
      calc
        loc ≫ projectiveCoordinatePoint (R := A) pairCoords hij
            = projectiveCoordinatePoint (R := A)
                (fun l : Fin 2 => algB_A (pairCoords l)) hspan_alg_pair := by
                dsimp only [loc]
                exact projectiveCoordinatePoint_map (R := A) algB_A pairCoords hij hspan_alg_pair
        _ = projectiveCoordinatePoint (R := A)
              (fun l : Fin 2 => if l = 0 then z'' i else z'' j) hspan_pair'' := by
              refine projectiveCoordinatePoint_eq_of_unit_rescaling (R := A)
                (fun l : Fin 2 => algB_A (pairCoords l))
                (fun l : Fin 2 => if l = 0 then z'' i else z'' j)
                hspan_alg_pair hspan_pair'' u_s ?_
              intro l
              fin_cases l
              · simpa [algB_A, pairCoords] using hu_mul i
              · simpa [algB_A, pairCoords] using hu_mul j
    have hB'_eq : (loc ≫ h) ≫ g =
        loc ≫ projectiveCoordinatePoint (R := A) pairCoords hij :=
      hg_eq.trans htarget.symm
    let U_b : (Spec (CommRingCat.of B)).Opens := PrimeSpectrum.basicOpen b
    let eAway := AlgebraicGeometry.basicOpenIsoSpecAway (R := CommRingCat.of B) b
    have heAway : eAway.hom ≫ loc = U_b.ι := by
      simpa [eAway, loc, U_b] using
        AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of B) b
    have hx_basic : x ∈ U_b := hx_b
    refine ⟨U_b, hx_basic, ?_⟩
    calc
      U_b.ι ≫ (h ≫ g) = eAway.hom ≫ ((loc ≫ h) ≫ g) := by
        rw [← heAway]
        simp only [Category.assoc]
      _ = eAway.hom ≫ projectiveCoordinatePoint (R := A)
            (fun l : Fin 2 => if l = 0 then z'' i else z'' j) hspan_pair'' := by
        rw [hg_eq]
      _ = eAway.hom ≫ (loc ≫ projectiveCoordinatePoint (R := A) pairCoords hij) := by
        rw [htarget]
      _ = U_b.ι ≫ projectiveCoordinatePoint (R := A) pairCoords hij := by
        rw [← Category.assoc, heAway]
  rcases hdisj with hzi | hzj
  · refine piece 0 ?_
    simpa [normalFormChartCoord_def] using hzi
  · refine piece 1 ?_
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simpa [normalFormChartCoord_def, h10] using hzj

end HodgeAtoms
