module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.affine_lci_chart_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.quotient_restrict
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.CancelEtale
public section
namespace HodgeAtoms
open CategoryTheory AlgebraicGeometry
universe u

/-- Restrict one affine presentation along a base localization away from `s` and a source
localization whose range is the basic open of the image of `k`, where the image of `s`
divides `k`: the new presentation has extension ring the localization away from `k`. -/
theorem commonRefinement_present_restrict
    {S C : Scheme.{u}} {f : C ⟶ S} (E : LCICurveChart f)
    {R R' L L' : Type u} [CommRing R] [CommRing R'] [CommRing L] [CommRing L']
    [Algebra R L] [Algebra R' L'] [Algebra L L'] [Algebra R R']
    {base : Spec (CommRingCat.of R) ⟶ S} {base' : Spec (CommRingCat.of R') ⟶ S}
    [IsOpenImmersion base']
    (T : AffineLCIChartPresentation E (B := L) base)
    (s : R) [IsLocalization.Away s R']
    (hbase : Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ base = base')
    (hcommR : ∀ r : R, algebraMap L L' (algebraMap R L r) =
      algebraMap R' L' (algebraMap R R' r))
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap L L')))]
    (k : T.extension.Ring)
    (hkdiv : algebraMap R T.extension.Ring s ∣ k)
    (hrange : (Spec.map (CommRingCat.ofHom (algebraMap L L'))).opensRange =
      (PrimeSpectrum.basicOpen (algebraMap T.extension.Ring L k) :
        (Spec (CommRingCat.of L)).Opens)) :
    ∃ (T' : AffineLCIChartPresentation E (B := L') base')
      (resT : T.extension.Hom T'.extension),
      Spec.map (CommRingCat.ofHom (algebraMap L L')) ≫ T.source = T'.source ∧
      Spec.map (CommRingCat.ofHom resT.toRingHom) ≫ T.ambient = T'.ambient ∧
      IsUnit (resT.toRingHom k) := by
  obtain ⟨m, hm⟩ := hkdiv
  have hsunitQ : IsUnit
      (algebraMap T.extension.Ring (Localization.Away k) (algebraMap R T.extension.Ring s)) := by
    have h1 : IsUnit (algebraMap T.extension.Ring (Localization.Away k) k) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away k) k
    have h2 : algebraMap T.extension.Ring (Localization.Away k) k =
        algebraMap T.extension.Ring (Localization.Away k) (algebraMap R T.extension.Ring s) *
          algebraMap T.extension.Ring (Localization.Away k) m := by
      rw [hm, map_mul]
    rw [h2] at h1
    exact ((Commute.all _ _).isUnit_mul_iff.mp h1).1
  letI : Algebra R (Localization.Away k) :=
    ((algebraMap T.extension.Ring (Localization.Away k)).comp
      (algebraMap R T.extension.Ring)).toAlgebra
  letI : Algebra R' (Localization.Away k) :=
    (IsLocalization.Away.lift s (g := (algebraMap T.extension.Ring
      (Localization.Away k)).comp (algebraMap R T.extension.Ring)) hsunitQ).toAlgebra
  have hR'Q : ∀ r : R, algebraMap R' (Localization.Away k) (algebraMap R R' r) =
      algebraMap T.extension.Ring (Localization.Away k) (algebraMap R T.extension.Ring r) :=
    fun r => IsLocalization.Away.lift_eq s hsunitQ r
  obtain ⟨π', hπ'surj, hcart, hident⟩ := commonRefinement_quotient_restrict
    (algebraMap T.extension.Ring L) T.extension.algebraMap_surjective k (algebraMap L L') hrange
  have hπ'lin : ∀ r' : R', π' (algebraMap R' (Localization.Away k) r') =
      algebraMap R' L' r' := by
    have hEq : π'.comp (algebraMap R' (Localization.Away k)) = algebraMap R' L' := by
      apply IsLocalization.ringHom_ext (Submonoid.powers s)
      apply RingHom.ext
      intro r
      simp only [RingHom.comp_apply]
      rw [hR'Q, hident, ← IsScalarTower.algebraMap_apply R T.extension.Ring L]
      exact hcommR r
    intro r'
    have hx := congrFun (congrArg DFunLike.coe hEq) r'
    simpa using hx
  let π'ₐ : Localization.Away k →ₐ[R'] L' :=
    { toRingHom := π', commutes' := hπ'lin }
  let ext' := Algebra.Extension.ofSurjective π'ₐ hπ'surj
  have hjopen : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap T.extension.Ring (Localization.Away k)))) := by
    simpa using IsOpenImmersion.of_isLocalization (R := T.extension.Ring)
      (S := Localization.Away k) k
  have hover : (Spec.map (CommRingCat.ofHom
        (algebraMap T.extension.Ring (Localization.Away k))) ≫ T.ambient) ≫ E.p =
      Spec.map (CommRingCat.ofHom (algebraMap R' (Localization.Away k))) ≫ base' := by
    calc (Spec.map (CommRingCat.ofHom
            (algebraMap T.extension.Ring (Localization.Away k))) ≫ T.ambient) ≫ E.p
        = Spec.map (CommRingCat.ofHom
            (algebraMap T.extension.Ring (Localization.Away k))) ≫
          (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring)) ≫ base) := by
          rw [Category.assoc, T.overBase]
      _ = Spec.map (CommRingCat.ofHom
            ((algebraMap T.extension.Ring (Localization.Away k)).comp
              (algebraMap R T.extension.Ring))) ≫ base := by
          simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom
            ((algebraMap R' (Localization.Away k)).comp (algebraMap R R'))) ≫ base := by
          have hhom : (algebraMap T.extension.Ring (Localization.Away k)).comp
                (algebraMap R T.extension.Ring) =
              (algebraMap R' (Localization.Away k)).comp (algebraMap R R') :=
            RingHom.ext fun r => (hR'Q r).symm
          rw [hhom]
      _ = Spec.map (CommRingCat.ofHom (algebraMap R' (Localization.Away k))) ≫
            (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ base) := by
          simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (algebraMap R' (Localization.Away k))) ≫ base' := by
          rw [hbase]
  have hsmooth : Algebra.Smooth R' ext'.Ring := by
    letI := hjopen
    letI := T.ambientOpen
    haveI : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R' (Localization.Away k))) ≫
        base') := by
      rw [← hover]
      infer_instance
    haveI : Etale base' := inferInstance
    have hmap : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R' (Localization.Away k)))) :=
      Stacks.AlgebraicGeometry.Smooth.of_comp_of_etale
        (Spec.map (CommRingCat.ofHom (algebraMap R' (Localization.Away k)))) base'
    have hring : (algebraMap R' (Localization.Away k)).Smooth :=
      (HasRingHomProperty.Spec_iff
        (φ := CommRingCat.ofHom (algebraMap R' (Localization.Away k)))).mp hmap
    exact RingHom.smooth_algebraMap.mp hring
  let resT : T.extension.Hom ext' :=
    { toRingHom := algebraMap T.extension.Ring (Localization.Away k)
      toRingHom_algebraMap := fun r => (hR'Q r).symm
      algebraMap_toRingHom := fun a => hident a }
  let T' : AffineLCIChartPresentation E (B := L') base' :=
    { extension := ext'
      smooth := hsmooth
      ambient := Spec.map (CommRingCat.ofHom
        (algebraMap T.extension.Ring (Localization.Away k))) ≫ T.ambient
      ambientOpen := by
        letI := hjopen
        letI := T.ambientOpen
        exact IsOpenImmersion.comp
          (Spec.map (CommRingCat.ofHom
            (algebraMap T.extension.Ring (Localization.Away k)))) T.ambient
      source := Spec.map (CommRingCat.ofHom (algebraMap L L')) ≫ T.source
      sourceOpen := by
        letI := T.sourceOpen
        exact IsOpenImmersion.comp
          (Spec.map (CommRingCat.ofHom (algebraMap L L'))) T.source
      overBase := hover
      cartesian := hcart.paste_horiz T.cartesian }
  refine ⟨T', resT, rfl, rfl, ?_⟩
  show IsUnit (algebraMap T.extension.Ring (Localization.Away k) k)
  exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away k) k

end HodgeAtoms
