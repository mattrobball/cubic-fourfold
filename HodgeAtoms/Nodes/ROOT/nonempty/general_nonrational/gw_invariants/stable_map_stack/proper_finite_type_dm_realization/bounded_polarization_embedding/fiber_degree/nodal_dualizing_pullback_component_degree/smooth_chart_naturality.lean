module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.identity_dualizing_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale
public import HodgeAtoms.Nodes.Concepts.scheme_differential_cotangent_map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- Identifications of the determinant lines of charts in the smooth locus with differentials, if
compatible with the comparisons of charts, give identifications of the pullbacks of the dualizing
line with differentials that are compatible with étale maps, on sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.smooth_chart_naturality"]
theorem chart_identification_natural {S C : Scheme.{u}} (f : C ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily f]
    (σ : ∀ A : LCICurveChart f, (∀ x : A.W, A.e x ∈ f.smoothLocus) →
      (Line[A] ≅ (schemeDifferentialPair (A.e ≫ f)).1))
    (hσ : ∀ (A B : LCICurveChart f) (hA : ∀ x : A.W, A.e x ∈ f.smoothLocus)
      (hB : ∀ x : B.W, B.e x ∈ f.smoothLocus) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e),
      (local_orientation_comparison_exists f A B r hr).exists.choose.hom ≫ (σ B hB).hom =
        (Scheme.Modules.pullback r).map (σ A hA).hom ≫
          (schemeDifferentialPair_etaleComparison (A.e ≫ f) (B.e ≫ f) r (𝟙 S)
            (by rw [← Category.assoc, hr, Category.comp_id])).exists.choose.hom)
    {W W' : Scheme.{u}} (e : W ⟶ C) [Etale e] (he : ∀ x : W, e x ∈ f.smoothLocus)
    (e' : W' ⟶ C) [Etale e'] (he' : ∀ x : W', e' x ∈ f.smoothLocus) (g : W' ⟶ W)
    (h : g ≫ e = e') (U : C.Opens) (V : W.Opens) (hV : V ≤ e ⁻¹ᵁ U) (V' : W'.Opens)
    (hV' : V' ≤ g ⁻¹ᵁ V) (hU : V' ≤ e' ⁻¹ᵁ U)
    (s : Γ((schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).1.obj, U)) :
    ((schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).2.1
        (identityDualizingChart f e' he') ≪≫ σ (identityDualizingChart f e' he') he').hom.app V'
      (e'.pullbackSectionsLE _ U V' hU s) =
      (schemeDifferentialCotangentMap g (e ≫ f)
        (show g ≫ e ≫ f = e' ≫ f by rw [← Category.assoc, h])).app V'
        (g.pullbackSectionsLE _ V V' hV'
          (((schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).2.1
            (identityDualizingChart f e he) ≪≫ σ (identityDualizingChart f e he) he).hom.app V
              (e.pullbackSectionsLE _ U V hV s))) := by
  let L := (schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).1.obj
  let A := identityDualizingChart f e he
  let B := identityDualizingChart f e' he'
  let φA : (Scheme.Modules.pullback e).obj L ≅ Line[A] :=
    (schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).2.1 A
  let φB : (Scheme.Modules.pullback e').obj L ≅ Line[B] :=
    (schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).2.1 B
  let σA : Line[A] ≅ (schemeDifferentialPair (e ≫ f)).1 := σ A he
  let σB : Line[B] ≅ (schemeDifferentialPair (e' ≫ f)).1 := σ B he'
  have hg : Etale g := by
    have : Etale (g ≫ e) := by rwa [h]
    exact Etale.of_comp g e
  have hgf : g ≫ e ≫ f = e' ≫ f := by rw [← Category.assoc, h]
  let cot := schemeDifferentialCotangentMap g (e ≫ f) hgf
  let θ : (Scheme.Modules.pullback g).obj Line[A] ≅ Line[B] :=
    (local_orientation_comparison_exists f A B g h).exists.choose
  have hc : (Scheme.Modules.pullback g).map φA.hom ≫ θ.hom =
      (Scheme.Modules.pullbackComp g e).hom.app L ≫
        (Scheme.Modules.pullbackCongr h).hom.app L ≫ φB.hom :=
    congrArg Iso.hom ((schemeNodalDualizingDescent (𝟙 S) f f (Category.comp_id f)).2.2 A B g h)
  have hs : θ.hom ≫ σB.hom = (Scheme.Modules.pullback g).map σA.hom ≫ cot := by
    have hδ := schemeDifferentialCotangentMap_eq_of_adj_d g (e ≫ f) hgf
      (schemeDifferentialPair_etaleComparison (e ≫ f) (e' ≫ f) g (𝟙 S)
        (hgf.trans (Category.comp_id _).symm)).exists.choose_spec
    exact (hσ A B he he' g h).trans
      (congrArg ((Scheme.Modules.pullback g).map σA.hom ≫ ·) hδ)
  have key : (Scheme.Modules.pullback g).map (φA.hom ≫ σA.hom) ≫ cot =
      (Scheme.Modules.pullbackComp g e).hom.app L ≫
        (Scheme.Modules.pullbackCongr h).hom.app L ≫ φB.hom ≫ σB.hom :=
    calc (Scheme.Modules.pullback g).map (φA.hom ≫ σA.hom) ≫ cot
        = ((Scheme.Modules.pullback g).map φA.hom ≫ (Scheme.Modules.pullback g).map σA.hom) ≫
            cot := congrArg (fun t => t ≫ cot) ((Scheme.Modules.pullback g).map_comp _ _)
      _ = (Scheme.Modules.pullback g).map φA.hom ≫
            (Scheme.Modules.pullback g).map σA.hom ≫ cot := Category.assoc _ _ _
      _ = (Scheme.Modules.pullback g).map φA.hom ≫ θ.hom ≫ σB.hom :=
          congrArg (fun t => (Scheme.Modules.pullback g).map φA.hom ≫ t) hs.symm
      _ = ((Scheme.Modules.pullback g).map φA.hom ≫ θ.hom) ≫ σB.hom :=
          (Category.assoc _ _ _).symm
      _ = ((Scheme.Modules.pullbackComp g e).hom.app L ≫
            (Scheme.Modules.pullbackCongr h).hom.app L ≫ φB.hom) ≫ σB.hom :=
          congrArg (fun t => t ≫ σB.hom) hc
      _ = _ := (Category.assoc _ _ _).trans (congrArg
          (fun t => (Scheme.Modules.pullbackComp g e).hom.app L ≫ t) (Category.assoc _ _ _))
  let y := e.pullbackSectionsLE L U V hV s
  have h₁ := congrArg (fun m => m.app V' (g.pullbackSectionsLE _ V V' hV' y)) key
  have h₂ : ((Scheme.Modules.pullback g).map (φA.hom ≫ σA.hom)).app V'
      (g.pullbackSectionsLE _ V V' hV' y) =
        g.pullbackSectionsLE _ V V' hV' ((φA.hom ≫ σA.hom).app V y) :=
    g.pullbackSectionsLE_naturality _ V V' hV' (φA.hom ≫ σA.hom) y
  have h₃ : ((Scheme.Modules.pullbackComp g e).hom.app L).app V'
      (g.pullbackSectionsLE _ V V' hV' y) = (g ≫ e).pullbackSectionsLE L U V'
        (hV'.trans fun _ hx => hV hx) s :=
    Scheme.Hom.pullbackSectionsLE_comp_hom e L U g V hV hV' s
  have h₄ : ((Scheme.Modules.pullbackCongr h).hom.app L).app V'
      ((g ≫ e).pullbackSectionsLE L U V' (hV'.trans fun _ hx => hV hx) s) =
        e'.pullbackSectionsLE L U V' hU s :=
    Scheme.Hom.pullbackSectionsLE_congr (g ≫ e) L U V' _ h s
  calc (φB.hom ≫ σB.hom).app V' (e'.pullbackSectionsLE L U V' hU s)
      = (φB.hom ≫ σB.hom).app V' (((Scheme.Modules.pullbackCongr h).hom.app L).app V'
          (((Scheme.Modules.pullbackComp g e).hom.app L).app V'
            (g.pullbackSectionsLE _ V V' hV' y))) := by rw [h₃, h₄]
    _ = cot.app V' (((Scheme.Modules.pullback g).map (φA.hom ≫ σA.hom)).app V'
          (g.pullbackSectionsLE _ V V' hV' y)) := h₁.symm
    _ = _ := congrArg (cot.app V') h₂

end HodgeAtoms
