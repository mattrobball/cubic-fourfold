module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.residue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalFrame.smooth.smoothLocusSigma
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalFrame.smooth.lineFactor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalFrame.smooth.chartCompare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalFrame.smooth.witnessEval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackCongr pullbackId pullbackObjUnitIso
  pullbackExteriorPowerComparison derivedStructureSheaf
  derivedPushforwardCompIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

/-- In an ordered conormal frame, the smooth differential corresponds to the ambient wedge. -/
theorem smoothChart_orderedWedge {C S P : Scheme.{u}} (c : ℕ)
    (f : C ⟶ S) [PrestableFamily f] (p : P ⟶ S)
    (i : C ⟶ P) [IsClosedImmersion i] (hi : i ≫ p = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) p)
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ P)
    [IsOpenImmersion a] (j : V[A, r] ⟶ f.smoothLocus.toScheme) [IsOpenImmersion j]
    (sq : IsPullback (j ≫ f.smoothLocus.ι) quot[A, r] i a)
    (eI : (pullback a).obj i.ker.sheaf
      ≅ tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (eE : (pullback (j ≫ f.smoothLocus.ι)).obj
      ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (hord : IsOrderedConormalDeterminant i r a (j ≫ f.smoothLocus.ι) sq eI eE) (t₀ : A)
    [hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj
      ((pullback i).obj (relativeDifferentialSheaf p))).IsQuasicoherent]
    (eD : (pullback (j ≫ f.smoothLocus.ι)).obj
      ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj
        ((pullback i).obj (relativeDifferentialSheaf p))) ≅ 𝟙_ _) :
    let n := c + 1
    let L := ω[f]
    let k := j ≫ f.smoothLocus.ι
    let q := quot[A, r]
    let B := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let Y := Spec (CommRingCat.of B)
    let chart : LCICurveChart f :=
      { W := C, e := 𝟙 C, etale := inferInstance, P := P, p := p, d := n
        positive := Nat.succ_pos c, smooth := hs, i := i, regular := hr
        comm := hi.trans (Category.id_comp f).symm, conormalRank := rank }
    let αC := ((pullbackId C).app L).symm ≪≫
      schemeNodalDualizingLine_chartIso (𝟙 S) f f (Category.comp_id f) chart
    let eLine := affineLocalDeterminantIdentification p i n hs (Nat.succ_pos c) hr rank
      k (𝟙_ Y.Modules) (𝟙_ Y.Modules) eD eE
    let ℓ : (pullback k).obj L ≅ tilde (ModuleCat.of B B) := (pullback k).mapIso αC ≪≫ eLine ≪≫
      MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm ≪≫
      MonoidalCategory.rightUnitor _ ≪≫ tildeSelf.symm
    let H := (SheafOfModules.exteriorPower P.sheaf (c + 1)).obj (relativeDifferentialSheaf p)
    let w := affineChartWedge p a (Fin.snoc r t₀ : Fin (c + 1) → A)
    let z := a.pullbackSectionsLE H (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge w
    let δ := ((pullbackComp q a).hom.app H ≫ (pullbackCongr sq.w).inv.app H ≫
      (pullbackComp k i).inv.app H ≫ (pullback k).map
        ((pullbackExteriorPowerComparison i (c + 1)).app (relativeDifferentialSheaf p))).app ⊤ (q.pullbackSections ((pullback a).obj H) ⊤ z)
    let v := (schemeNodalDualizingLine_smoothLocusIso (𝟙 _) f f (Category.comp_id f)).inv.val.app
      (op (j ''ᵁ ⊤)) (affineChartDifferential (f.smoothLocus.ι ≫ f) j (Ideal.Quotient.mk _ t₀))
    ((pullbackComp j f.smoothLocus.ι).app L ≪≫ ℓ).hom.app ⊤
        (j.pullbackSectionsLE _ (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge v) =
      (eD ≪≫ tildeSelf.symm).hom.app ⊤ δ := by
  intro n L k q B Y chart αC eLine ℓ H w z δ v
  have : IsOpenImmersion k := inferInstance
  have hregY : IsRegularClosedImmersion q := quotientSpec_isRegularClosedImmersion A r hreg
  have hsmY : SmoothOfRelativeDimension n (a ≫ p) :=
    Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.etale_comp n a p
  have hcommY : q ≫ (a ≫ p) = k ≫ f := by
    rw [← Category.assoc, ← sq.w, Category.assoc, hi]
  have hrankY : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      Nonempty (SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin (n - 1))) ≅
        (@Scheme.Hom.conormal _ _ q (@IsImmersion.instOfIsClosedImmersion _ _ _ hregY.1)).obj.over U) :=
    restrictedConormalRank sq rank
  let chartY : LCICurveChart f :=
    { W := Y, e := k, etale := inferInstance, P := Spec A, p := a ≫ p, d := n,
      positive := Nat.succ_pos c, smooth := hsmY, i := q, regular := hregY,
      comm := hcommY, conormalRank := hrankY }
  have hY_smooth : ∀ y : chartY.W, chartY.e y ∈ f.smoothLocus := fun y => (j y).2
  let hVdata := smoothLocus_identityChartData f
  let chartV : LCICurveChart f :=
    { W := f.smoothLocus.toScheme, e := f.smoothLocus.ι, etale := inferInstance,
      P := f.smoothLocus.toScheme, p := f.smoothLocus.ι ≫ f, d := 1, positive := le_rfl,
      smooth := hVdata.1, i := 𝟙 f.smoothLocus.toScheme, regular := hVdata.2.choose,
      comm := Category.id_comp _, conormalRank := hVdata.2.choose_spec }
  have hV_smooth : ∀ x : chartV.W, chartV.e x ∈ f.smoothLocus := fun x => x.2
  let σ := (smooth_chart_differential_identification f).choose
  have hsm_iso : schemeNodalDualizingLine_smoothLocusIso (𝟙 S) f f (Category.comp_id f) =
      schemeNodalDualizingLine_chartIso (𝟙 S) f f (Category.comp_id f) chartV ≪≫
        σ chartV hV_smooth :=
    smoothLocusIso_eq_chartIso_comp_sigma (𝟙 S) f f (Category.comp_id f)
  have hσ_lhs := smoothChart_sigma_eval c f p i hi hr hs rank A r a j sq t₀ hsmY hregY hrankY
    (σ chartV hV_smooth) (σ chartY hY_smooth) hsm_iso
    ((smooth_chart_differential_identification f).choose_spec.2
      chartV chartY hV_smooth hY_smooth j rfl).2
  have hℓ_factor :=
    smoothChart_line_factor c f p i hi hr hs rank A r a j sq eE eD hsmY hregY hrankY
  obtain ⟨hτ_x, hσ_x⟩ :=
    smoothChart_witness_eval f p i hi A r a j sq eI eE hord t₀ eD hsmY hregY hrankY
  have hiso_inj : ∀ {X₁ X₂ : Y.Modules} (e : X₁ ≅ X₂) {x y : Γ(X₁, ⊤)},
      e.hom.app ⊤ x = e.hom.app ⊤ y → x = y := by
    intro X₁ _ e x y h
    have h1 := congrArg (e.inv.app ⊤) h
    have hx : e.inv.app ⊤ (e.hom.app ⊤ x) = x := by
      simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using
        congrArg (fun φ : X₁ ⟶ X₁ => φ.app ⊤ x) e.hom_inv_id
    have hy : e.inv.app ⊤ (e.hom.app ⊤ y) = y := by
      simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using
        congrArg (fun φ : X₁ ⟶ X₁ => φ.app ⊤ y) e.hom_inv_id
    exact hx.symm.trans (h1.trans hy)
  have hψ_eq_x := hiso_inj (σ chartY hY_smooth) (hσ_lhs.trans hσ_x.symm)
  have hfinish : ∀ {X₁ X₂ X₃ X₄ : Y.Modules}
      (eL : X₁ ≅ X₄) (e₁ : X₁ ≅ X₂) (e₂ : X₂ ≅ X₃) (e₃ : X₃ ≅ X₄)
      (s : Γ(X₁, ⊤)) (x : Γ(X₂, ⊤)) (y : Γ(X₃, ⊤)),
      eL = e₁ ≪≫ e₂ ≪≫ e₃ → e₁.hom.app ⊤ s = x → e₂.hom.app ⊤ x = y →
      eL.hom.app ⊤ s = e₃.hom.app ⊤ y := by
    intro _ _ _ _ eL e₁ e₂ e₃ s x y he hx hy
    rw [he]
    simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hx, hy]
  have h1 := hfinish ((pullbackComp j f.smoothLocus.ι).app L ≪≫ ℓ) _ _ tildeSelf.symm _ _ _
    hℓ_factor hψ_eq_x hτ_x
  have h2 : ∀ {X₁ X₂ X₃ : Y.Modules} (e₁ : X₁ ≅ X₂) (e₂ : X₂ ≅ X₃) (s : Γ(X₁, ⊤)),
      (e₁ ≪≫ e₂).hom.app ⊤ s = e₂.hom.app ⊤ (e₁.hom.app ⊤ s) := by
    intro _ _ _ e₁ e₂ s
    simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact h1.trans (h2 eD tildeSelf.symm δ).symm

end HodgeAtoms
