module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.lci_curve_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.affine_lci_chart_presentation
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_sections_etale

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped AlgebraicGeometry MonoidalCategory TensorProduct

universe u

namespace HodgeAtoms

/-- The affine generator formula for the étale differential comparison: pulling back
the differential of a generator along the composite chart map and transporting it
through the chart comparison agrees with pulling back the differential of its image
under the étale ring map. -/
theorem etaleComparison_affine_generator {S C : Scheme.{u}} {f : C ⟶ S}
    [TauCeti.AlgebraicGeometry.PrestableFamily f] {A B : LCICurveChart f}
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (V : AffineLCIChartPresentation B (B := L) base)
    [IsOpenImmersion U.source] [IsOpenImmersion V.source]
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e)
    (hcomp : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = V.source ≫ r)
    (hVW : V.source ''ᵁ (⊤ : (Spec (CommRingCat.of L)).Opens) ≤
      r ⁻¹ᵁ (U.source ''ᵁ (⊤ : (Spec (CommRingCat.of K)).Opens)))
    (δ : (Scheme.Modules.pullback r).obj (schemeDifferentialPair (A.e ≫ f)).1 ≅
      (schemeDifferentialPair (B.e ≫ f)).1)
    (hδ : ∀ (W : A.W.Opens) (a : A.W.sheaf.obj.obj (op W)),
      (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ δ.hom).app W)
          ((schemeDifferentialPair (A.e ≫ f)).2.d a) =
        (schemeDifferentialPair (B.e ≫ f)).2.d (r.c.app (op W) a))
    (x : K) :
    let UW := U.source ''ᵁ (⊤ : (Spec (CommRingCat.of K)).Opens)
    let VW := V.source ''ᵁ (⊤ : (Spec (CommRingCat.of L)).Opens)
    let eK := U.source.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of K)
    let eL := V.source.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of L)
    let ρ := Spec.map (CommRingCat.ofHom (algebraMap K L))
    let M := (schemeDifferentialPair (A.e ≫ f)).1
    let N := (schemeDifferentialPair (B.e ≫ f)).1
    ((Scheme.Modules.pullback V.source).map δ.hom).app ⊤
      (((Scheme.Modules.pullbackComp V.source r).inv.app M).app ⊤
        (((Scheme.Modules.pullbackCongr hcomp).hom.app M).app ⊤
          ((ρ ≫ U.source).pullbackSectionsLE M UW ⊤
            (by rw [Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq,
              Scheme.Hom.preimage_top])
            ((schemeDifferentialPair (A.e ≫ f)).2.d
              (eK.commRingCatIsoToRingEquiv.symm x))))) =
      V.source.pullbackSectionsLE N VW ⊤
        (by rw [Scheme.Hom.preimage_image_eq])
        ((schemeDifferentialPair (B.e ≫ f)).2.d
          (eL.commRingCatIsoToRingEquiv.symm (algebraMap K L x))) := by
  intro UW VW eK eL ρ M N
  have h1 : ⊤ ≤ (ρ ≫ U.source) ⁻¹ᵁ UW := by
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq, Scheme.Hom.preimage_top]
  have h2 : ⊤ ≤ V.source ⁻¹ᵁ VW := by
    rw [Scheme.Hom.preimage_image_eq]
  have hcongr := Scheme.Hom.pullbackSectionsLE_congr
    (g := ρ ≫ U.source) (M := M) (U := UW) (V := ⊤) (hV := h1)
    (g' := V.source ≫ r) (h := hcomp)
    (s := (schemeDifferentialPair (A.e ≫ f)).2.d
      (eK.commRingCatIsoToRingEquiv.symm x))
  rw [hcongr]
  have hrj : r ≫ (A.e ≫ f) = (B.e ≫ f) ≫ 𝟙 S := by
    rw [← Category.assoc, hr, Category.comp_id]
  have hdouble := HodgeAtoms.etaleComparison_double_pullbackSectionsLE_d
    (v := V.source) (r := r) (p := A.e ≫ f) (q := B.e ≫ f) (j := 𝟙 S)
    (h := hrj) (δ := δ) (hδ := hδ)
    (UP := UW) (UW := VW) (hUW := hVW) (V := ⊤) (hV := h2)
    (s := eK.commRingCatIsoToRingEquiv.symm x)
  have hs : r.appLE UW VW hVW (eK.commRingCatIsoToRingEquiv.symm x) =
      eL.commRingCatIsoToRingEquiv.symm (algebraMap K L x) := by
    have hRing := HodgeAtoms.pullbackSectionsLE_ring_eq U V r hr hcomp hVW
    change r.appLE UW VW hVW ≫ eL.hom =
      eK.hom ≫ CommRingCat.ofHom (algebraMap K L) at hRing
    have hRingInv : CommRingCat.ofHom (algebraMap K L) ≫ eL.inv =
        eK.inv ≫ r.appLE UW VW hVW := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← hRing, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hx := congrArg
      (fun m : CommRingCat.of K ⟶ Γ(B.W, VW) => m x) hRingInv
    change eL.commRingCatIsoToRingEquiv.symm (algebraMap K L x) =
      r.appLE UW VW hVW (eK.commRingCatIsoToRingEquiv.symm x) at hx
    exact hx.symm
  rw [hdouble, hs]

end HodgeAtoms
