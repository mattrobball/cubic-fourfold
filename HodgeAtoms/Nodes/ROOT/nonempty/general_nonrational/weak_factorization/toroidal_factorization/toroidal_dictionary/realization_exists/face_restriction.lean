module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.chart_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.face_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.toric_unit_twist

/-!
# Pullbacks of the toric morphism at a cell where the coordinates outside a face are units

Let `d` be a face of a cell `c`. Where the coordinates of a morphism to the affine space of `c`
outside `d` are units, the pullback of the toric morphism of a subdivision at `c` is the pullback of
its toric morphism at `d` along the coordinates of `d`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.Toric Multiplicative

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

variable {K : ConeComplex.{0}}

open Classical in
/-- Under the toric morphism of affine spaces given by extension by zero from a face `d` of `c`, the
coordinate of a ray of `d` pulls back to the same coordinate and every other coordinate to `1`. -/
private lemma coord_faceMap {c d : K.Cell} (h : K.rays d ⊆ K.rays c) [Fintype (K.rays c)]
    [Fintype (K.rays d)] {hd : IsIntegralLattice (K.cellLattice d)}
    {hc : IsIntegralLattice (K.cellLattice c)}
    (j₀ : FanHom (Fan.affineSpace (Pi.basisFun ℤ (K.rays d)) hd)
      (Fan.affineSpace (Pi.basisFun ℤ (K.rays c)) hc))
    (hj : ∀ w, j₀.latticeMap w = ConeComplex.faceExtendInt h w) (r : K.rays c) :
    (j₀.algebraicMap ≫ (Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c)) hc).hom).appTop
        (AffineSpace.coord _ r) =
      if hr : r.1 ∈ K.rays d then
        (Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays d)) hd).hom.appTop
          (AffineSpace.coord _ ⟨r.1, hr⟩)
      else 1 := by
  let bd := Pi.basisFun ℤ (K.rays d)
  let bc := Pi.basisFun ℤ (K.rays c)
  let σd := Fan.affineSpaceMaximalCone bd hd
  let σc := Fan.affineSpaceMaximalCone bc hc
  let ed := (Fan.affineSpace bd hd).affineToricChartι σd
  let ec := (Fan.affineSpace bc hc).affineToricChartι σc
  have : IsIso ed := inferInstanceAs (IsIso ((Fan.affineSpace bd hd).affineToricChartι
    (Fan.affineSpaceMaximalCone bd hd)))
  have hmaps : Set.MapsTo j₀.realMap (σd.val : Set (K.rays d → ℝ)) (σc.val : Set _) := by
    intro v hv
    obtain ⟨τ, hτ, hle⟩ := j₀.map_cone σd.property
    exact ((Fan.mem_ofCone_cones _ _).1 hτ).le (hle ⟨v, hv, rfl⟩)
  let φ := affineCoordinateRingMap hd hc j₀.latticeMap j₀.realMap j₀.map_lattice hmaps
  let m : dualSemigroup hc σc.val := ⟨(bc.coord r).toAddMonoidHom,
    Fan.coord_mem_dualSemigroup_affineSpace bc hc r σc⟩
  have h1 : ed ≫ j₀.algebraicMap = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ec :=
    (j₀.affineToricChartι_comp_algebraicMap_of_mapsTo σd σc hmaps).trans
      (congrArg (· ≫ ec) (affineToricSchemeMap_def hd hc _ _ _ hmaps))
  have h2 : ed.appTop ((j₀.algebraicMap ≫ (Fan.affineSpaceAlgebraicIso bc hc).hom).appTop
      (AffineSpace.coord _ r)) =
      (Scheme.ΓSpecIso _).inv (MonoidAlgebra.single (ofAdd
        (dualSemigroupMap hd hc j₀.latticeMap j₀.realMap j₀.map_lattice hmaps m)) (1 : ℂ)) := by
    have h3 : ed ≫ j₀.algebraicMap ≫ (Fan.affineSpaceAlgebraicIso bc hc).hom =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ec ≫ (Fan.affineSpaceAlgebraicIso bc hc).hom := by
      rw [← Category.assoc, h1, Category.assoc]
    have h4 := congrArg (fun g => g.appTop (AffineSpace.coord _ r)) h3
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h4
    refine h4.trans ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    refine (congrArg _ (Fan.affineToricChartι_comp_affineSpaceAlgebraicIso_hom_appTop_coord
      bc hc r)).trans ?_
    refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom φ.toRingHom)) _).symm.trans ?_
    refine (CommRingCat.comp_apply _ _ _).trans ?_
    exact congrArg (fun z : affineCoordinateRing hd σd.val =>
      (Scheme.ΓSpecIso (CommRingCat.of (affineCoordinateRing hd σd.val))).inv z)
      (affineCoordinateRingMap_single hd hc j₀.latticeMap j₀.realMap j₀.map_lattice hmaps m 1)
  have hid : ed.appTop ≫ (CategoryTheory.inv ed).appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop]
  have hinj : Function.Injective ed.appTop := fun x y hxy => by
    have e1 := congrArg (CategoryTheory.inv ed).appTop hxy
    rwa [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, hid, CommRingCat.id_apply,
      CommRingCat.id_apply] at e1
  apply hinj
  refine h2.trans ?_
  by_cases hr : r.1 ∈ K.rays d
  · rw [dite_eq_left hr]
    refine Eq.trans ?_ ((congrArg (fun g => g (AffineSpace.coord _ (⟨r.1, hr⟩ : K.rays d)))
      (Scheme.Hom.comp_appTop ed (Fan.affineSpaceAlgebraicIso bd hd).hom)).symm.trans
        rfl).symm
    refine Eq.trans ?_ (Fan.affineToricChartι_comp_affineSpaceAlgebraicIso_hom_appTop_coord
      bd hd ⟨r.1, hr⟩).symm
    refine congrArg (fun k : dualSemigroup hd σd.val =>
      (Scheme.ΓSpecIso (CommRingCat.of (affineCoordinateRing hd σd.val))).inv
        (MonoidAlgebra.single (ofAdd k) (1 : ℂ) : affineCoordinateRing hd σd.val)) ?_
    apply Subtype.ext
    rw [coe_dualSemigroupMap]
    refine AddMonoidHom.ext fun w => ?_
    show bc.coord r (j₀.latticeMap w) = bd.coord ⟨r.1, hr⟩ w
    rw [hj]
    simp [bc, bd, ConeComplex.faceExtendInt_apply, hr]
  · rw [dite_eq_right hr, map_one]
    have hm : dualSemigroupMap hd hc j₀.latticeMap j₀.realMap j₀.map_lattice hmaps m = 0 := by
      apply Subtype.ext
      rw [coe_dualSemigroupMap]
      refine AddMonoidHom.ext fun w => ?_
      show bc.coord r (j₀.latticeMap w) = 0
      rw [hj]
      simp [bc, ConeComplex.faceExtendInt_apply, hr]
    rw [hm]
    exact map_one _

/-- Let `d` be a face of a cell `c`, and let `b`, `b'` be morphisms from `V` to the affine spaces on
the rays of `c` and of `d` with the same coordinates on the rays of `d`, such that the other
coordinates of `b` are units. A pullback over `V` of the toric morphism of a subdivision at `c`
along `b` is also a pullback of its toric morphism at `d` along `b'`. -/
theorem exists_isPullback_toricMap_face (Δ : K.Subdivision) {c d : K.Cell}
    (h : K.rays d ⊆ K.rays c) (hface : K.faceLE d c) [Fintype (K.rays c)] [Fintype (K.rays d)]
    {V P : Scheme.{0}} {p : P ⟶ V} {q : P ⟶ (Δ.fan c).algebraicRealization}
    {b : V ⟶ 𝔸(K.rays c; 𝐒)} {b' : V ⟶ 𝔸(K.rays d; 𝐒)}
    (hS : b ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒) = b' ≫ (𝔸(K.rays d; 𝐒) ↘ 𝐒))
    (hcoord : ∀ r : K.rays d, b'.appTop (AffineSpace.coord _ r) =
      b.appTop (AffineSpace.coord _ ⟨r.1, h r.2⟩))
    (hunit : ∀ r : K.rays c, r.1 ∉ K.rays d → IsUnit (b.appTop (AffineSpace.coord _ r)))
    (hq : IsPullback p q b (Δ.toricMap c).left) :
    ∃ q' : P ⟶ (Δ.fan d).algebraicRealization, IsPullback p q' b' (Δ.toricMap d).left ∧
      ∀ (σ : (Δ.fan d).cones) (σ' : (Δ.fan c).cones), σ'.1 = σ.1.map (ConeComplex.faceExtend h) →
        ∀ x : P, q' x ∈ Set.range ((Δ.fan d).affineToricChartι σ) ↔
          q x ∈ Set.range ((Δ.fan c).affineToricChartι σ') := by
  classical
  obtain ⟨j, j₀, hj, hjr, hsq⟩ := exists_isPullback_face_square Δ h hface
  let Ic := Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c)) (Δ.fan c).lattice
  let Id := Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays d)) (Δ.fan d).lattice
  let s : 𝔸(K.rays d; 𝐒) ⟶ 𝔸(K.rays c; 𝐒) := Id.inv ≫ j₀.algebraicMap ≫ Ic.hom
  have hs : IsPullback j.algebraicMap (Δ.toricMap d).left (Δ.toricMap c).left s := by
    refine IsPullback.of_iso hsq (Iso.refl _) (Iso.refl _) Id Ic ?_ ?_ ?_ ?_
    · simp
    · exact (Δ.toricMap_left d).symm.trans (Category.id_comp _).symm
    · exact (Δ.toricMap_left c).symm.trans (Category.id_comp _).symm
    · exact (Iso.hom_inv_id_assoc Id _).symm
  have hsS : s ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒) = 𝔸(K.rays d; 𝐒) ↘ 𝐒 := by
    have e1 : Ic.hom ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒) = _ := comp_over Ic.hom 𝐒
    have e2 : Id.hom ≫ (𝔸(K.rays d; 𝐒) ↘ 𝐒) = _ := comp_over Id.hom 𝐒
    have e3 : j₀.algebraicMap ≫ _ = _ := j₀.algebraicMap_comp_algebraicRealizationStructureMap
    show (Id.inv ≫ j₀.algebraicMap ≫ Ic.hom) ≫ _ = _
    rw [Category.assoc, Category.assoc, e1, Iso.inv_comp_eq, e2]
    exact e3
  have hscoord : ∀ r : K.rays c, (b' ≫ s).appTop (AffineSpace.coord _ r) =
      if r.1 ∈ K.rays d then b.appTop (AffineSpace.coord _ r) else 1 := by
    intro r
    have e1 : b' ≫ s = (b' ≫ Id.inv) ≫ j₀.algebraicMap ≫ Ic.hom := (Category.assoc _ _ _).symm
    have e2 := congrArg (b' ≫ Id.inv).appTop (coord_faceMap h j₀ hj r)
    rw [e1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    refine e2.trans ?_
    by_cases hr : r.1 ∈ K.rays d
    · rw [dite_eq_left hr, ite_eq_left hr, ← hcoord ⟨r.1, hr⟩, ← CommRingCat.comp_apply,
        ← Scheme.Hom.comp_appTop, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [dite_eq_right hr, ite_eq_right hr, map_one]
  let u : K.rays c → Γ(V, ⊤)ˣ := fun r =>
    if hr : r.1 ∈ K.rays d then 1 else (hunit r hr).unit⁻¹
  obtain ⟨q₁, hq₁, hq₁c⟩ := exists_isPullback_toricMap_of_units Δ c (a := b) (a' := b' ≫ s)
    (by rw [Category.assoc, hsS, hS]) u (fun r => by
      rw [hscoord r]
      by_cases hr : r.1 ∈ K.rays d
      · simp [u, hr]
      · simp [u, hr]) hq
  have hl := hs.lift_fst q₁ (p ≫ b') (hq₁.w.symm.trans (Category.assoc _ _ _).symm)
  refine ⟨hs.lift q₁ (p ≫ b') (hq₁.w.symm.trans (Category.assoc _ _ _).symm), ?_,
    fun σ σ' hσ x => ?_⟩
  · refine (IsPullback.of_right (h₁₂ := j.algebraicMap) (h₂₂ := s) (v₁₃ := (Δ.toricMap c).left)
      ?_ ?_ hs).flip
    · exact (congrArg (fun k => IsPullback k p (Δ.toricMap c).left (b' ≫ s)) hl).mpr hq₁.flip
    · exact hs.lift_snd _ _ _
  · have hjr' : j.realMap = ConeComplex.faceExtend h := LinearMap.ext hjr
    rw [← hq₁c σ' x, ← algebraicMap_mem_range_affineToricChartι_iff j
      (by rw [hjr']; exact ConeComplex.faceExtend_injective h) σ σ' (by rw [hjr', hσ])]
    exact iff_of_eq (congrArg (· ∈ Set.range ((Δ.fan c).affineToricChartι σ'))
      (congrArg (fun k : P ⟶ (Δ.fan c).algebraicRealization => k x) hl))

end HodgeAtoms
