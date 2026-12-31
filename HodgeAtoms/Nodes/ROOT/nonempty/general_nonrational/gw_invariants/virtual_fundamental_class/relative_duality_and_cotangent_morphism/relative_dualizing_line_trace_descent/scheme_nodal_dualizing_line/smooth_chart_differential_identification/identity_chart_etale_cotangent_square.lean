module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.smooth_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.self_etale_cotangent
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_pullback_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.identity_chart_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.etale_affine_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.self_cotangent_square_of_generators

public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct ChangeOfRings

universe u

/-- For identity presentations the étale pullback of differentials agrees,
in affine coordinates, with the map of cotangent spaces of self extensions. -/
theorem identity_chart_etale_cotangent_square {S C : Scheme.{u}} {f : C ⟶ S}
    [TauCeti.AlgebraicGeometry.PrestableFamily f] {A B : LCICurveChart f}
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (V : AffineLCIChartPresentation B (B := L) base)
    [IsOpenImmersion U.source] [IsOpenImmersion V.source]
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e)
    (hcomp : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = V.source ≫ r)
    (δ : (Scheme.Modules.pullback r).obj (schemeDifferentialPair (A.e ≫ f)).1 ≅
      (schemeDifferentialPair (B.e ≫ f)).1)
    (hδ : ∀ (W : A.W.Opens) (a : A.W.sheaf.obj.obj (op W)),
      (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ δ.hom).app W)
          ((schemeDifferentialPair (A.e ≫ f)).2.d a) =
        (schemeDifferentialPair (B.e ≫ f)).2.d (r.c.app (op W) a))
    (hA : SmoothOfRelativeDimension 1 (A.e ≫ f))
    (hB : SmoothOfRelativeDimension 1 (B.e ≫ f))
    (hK : Algebra.Smooth R K) (hL : Algebra.Smooth R L) :
    let IA := smooth_identity_chart A hA
    let IB := smooth_identity_chart B hB
    let UI := smooth_identity_presentation A hA U hK
    let VI := smooth_identity_presentation B hB V hL
    letI : IsOpenImmersion UI.ambient := UI.ambientOpen
    letI : IsClosedImmersion IA.i := IA.regular.1
    letI : IsOpenImmersion VI.ambient := VI.ambientOpen
    letI : IsClosedImmersion IB.i := IB.regular.1
    let M := (schemeDifferentialPair (A.e ≫ f)).1
    let N := (schemeDifferentialPair (B.e ≫ f)).1
    let eU := (affineChartCotangentFactors (i := IA.i) IA.p base UI.extension UI.ambient
      U.source UI.overBase UI.cartesian).1.exists.choose
    let eV := (affineChartCotangentFactors (i := IB.i) IB.p base VI.extension VI.ambient
      V.source VI.overBase VI.cartesian).1.exists.choose
    let eK := (Scheme.Modules.pullback U.source).mapIso
      ((Scheme.Modules.pullbackId A.W).symm.app M) ≪≫ eU
    let eL := (Scheme.Modules.pullback V.source).mapIso
      ((Scheme.Modules.pullbackId B.W).symm.app N) ≪≫ eV
    let φ := CommRingCat.ofHom (algebraMap K L)
    let ρ := Spec.map φ
    let Q := ModuleCat.of K (Algebra.Extension.self R K).CotangentSpace
    let E := ((Scheme.Modules.pullbackComp ρ U.source).app M).symm ≪≫
      (Scheme.Modules.pullback ρ).mapIso eK ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).app Q ≪≫
      (tilde.functor (CommRingCat.of L)).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L) Q)
    let t := (Scheme.Modules.pullbackCongr hcomp).hom.app M ≫
      (Scheme.Modules.pullbackComp V.source r).inv.app M ≫
      (Scheme.Modules.pullback V.source).map δ.hom
    t ≫ eL.hom = E.hom ≫ (tilde.functor (CommRingCat.of L)).map
      (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map
        (self_extension_map (R := R) (K := K) (L := L))).liftBaseChange L)) := by
  intro IA IB UI VI M N eU eV eK eL φ ρ Q E t
  haveI : IsOpenImmersion UI.ambient := UI.ambientOpen
  haveI : IsOpenImmersion VI.ambient := VI.ambientOpen
  let UW := U.source ''ᵁ (⊤ : (Spec (CommRingCat.of K)).Opens)
  let VW := V.source ''ᵁ (⊤ : (Spec (CommRingCat.of L)).Opens)
  have hu : ⊤ ≤ U.source ⁻¹ᵁ UW := (U.source.preimage_image_eq ⊤).ge
  have hv : ⊤ ≤ V.source ⁻¹ᵁ VW := (V.source.preimage_image_eq ⊤).ge
  have hw : VW ≤ r ⁻¹ᵁ UW := by
    rintro _ ⟨z, _, rfl⟩
    exact ⟨ρ z, trivial, by
      change (ρ ≫ U.source) z = (V.source ≫ r) z
      rw [hcomp]⟩
  let κ := (U.source.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  let κL := (V.source.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv
  let dK := fun x : K => (schemeDifferentialPair (A.e ≫ f)).2.d (κ.symm x)
  let dL := fun x : L => (schemeDifferentialPair (B.e ≫ f)).2.d (κL.symm x)
  let a := fun x : K => (ρ ≫ U.source).pullbackSectionsLE M UW ⊤
    (ρ.preimage_top.ge.trans (Set.preimage_mono hu)) (dK x)
  let b := fun y : L => V.source.pullbackSectionsLE N VW ⊤ hv (dL y)
  refine self_cotangent_square_of_generators (R := R) t E eL a b ?_ ?_ ?_
  · intro x
    have h := identity_chart_coordinate (R := R) (A.e ≫ f) U.source eU
      (affineChartCotangentFactors (i := IA.i) IA.p base UI.extension UI.ambient
        U.source UI.overBase UI.cartesian).1.exists.choose_spec x
    exact affinePullback_section_of_tilde (L := L) U.source M UW hu (dK x) Q eK
      (((1 : K) ⊗ₜ[K] (KaehlerDifferential.D R K x : Ω[K⁄R])) : K ⊗[K] Ω[K⁄R]) h
  · exact identity_chart_coordinate (R := R) (B.e ≫ f) V.source eV
      (affineChartCotangentFactors (i := IB.i) IB.p base VI.extension VI.ambient
        V.source VI.overBase VI.cartesian).1.exists.choose_spec
  · exact etaleComparison_affine_generator U V r hr hcomp hw δ hδ

end HodgeAtoms
