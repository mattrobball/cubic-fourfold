module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_identity_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.identity_dualizing_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_factor_contraction
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.wedge_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_factors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_ranks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.chart_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line
public import HodgeAtoms.Nodes.Concepts.scheme_differential_cotangent_map
public import HodgeAtoms.Nodes.Concepts.scheme_differential_cotangent_map_id
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.smooth_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.self_etale_cotangent

public section

open CategoryTheory AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped MonoidalCategory TensorProduct
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- On an affine open `Spec L` of an étale chart `W` of the smooth locus, the value of the
canonical chart identification `σ_B` of the identity chart is computed by the rank-zero
factor contraction: it is the evaluation of the zero-degree dual after the affine
determinant identification. -/
theorem sigma_identityChart_affine_value
    {K : Type u} [Field K] {D : Scheme.{u}} {ρ : D ⟶ Spec (CommRingCat.of K)}
    [TauCeti.AlgebraicGeometry.PrestableFamily ρ]
    {W : Scheme.{u}} (e : W ⟶ D) [Etale e] (he : ∀ x : W, e x ∈ ρ.smoothLocus)
    {L : Type u} [CommRing L] [Algebra K L]
    (j : Spec (CommRingCat.of L) ⟶ W) [IsOpenImmersion j]
    (hj : j ≫ e ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap K L))) :
    let B := identityDualizingChart ρ e he
    let Q : B.W.Modules := (schemeDifferentialPair (B.e ≫ ρ)).1
    let Ns : B.W.Modules := B.i.conormal.obj
    let Es : B.W.Modules :=
      (Scheme.Modules.pullback B.i).obj (schemeDifferentialPair B.p).1
    let Ωexp : B.P.Modules :=
      (PresheafOfModules.sheafification (𝟙 B.P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
          (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat B.p.base).homEquiv
            (Spec (CommRingCat.of K)).sheaf B.P.sheaf).symm ⟨B.p.c⟩).hom)
    letI : IsClosedImmersion B.i := B.regular.1
    letI : SmoothOfRelativeDimension 1 B.p := B.smooth
    letI : Smooth B.p := SmoothOfRelativeDimension.smooth 1 B.p
    letI : MonoidalCategory B.W.Modules := Scheme.Modules.instMonoidalCategory B.W
    letI : SymmetricCategory B.W.Modules := Scheme.Modules.instSymmetricCategory B.W
    letI : MonoidalClosed B.W.Modules := Scheme.Modules.instMonoidalClosed B.W
    let N : B.W.Modules := (SheafOfModules.exteriorPower B.W.sheaf (B.d - 1)).obj Ns
    let E : B.W.Modules := (SheafOfModules.exteriorPower B.W.sheaf B.d).obj Es
    ∀ (a : Ns ⟶ Es) (bs : Es ⟶ Q)
      (w : N ⊗ Q ≅ E)
      (hw : (𝟙 ((SheafOfModules.exteriorPower B.W.sheaf (B.d - 1)).obj Ns) ⊗ₘ bs) ≫ w.hom =
        (((SheafOfModules.exteriorPower B.W.sheaf (B.d - 1)).map a) ⊗ₘ
          ((SheafOfModules.exteriorPowerOneIso B.W.sheaf).inv.app Es)) ≫
        SheafOfModules.exteriorPowerMul Es (B.d - 1) 1 ≫
        eqToHom (congrArg (fun k => (SheafOfModules.exteriorPower B.W.sheaf k).obj Es)
          (Nat.sub_add_cancel B.positive)))
      (σB : Line[B] ≅ Q)
      (hσB : σB.hom =
        eqToHom (localDeterminantLine_eq B.p B.i B.d B.smooth B.positive B.regular B.conormalRank) ≫
        (show E ⊗ (ihom N).obj (𝟙_ B.W.Modules) ⟶
            (N ⊗ Q) ⊗ (ihom N).obj (𝟙_ B.W.Modules) from w.inv ⊗ₘ 𝟙 _) ≫
        (show (N ⊗ Q) ⊗ (ihom N).obj (𝟙_ B.W.Modules) ⟶
            (Q ⊗ N) ⊗ (ihom N).obj (𝟙_ B.W.Modules) from (β_ N Q).hom ⊗ₘ 𝟙 _) ≫
        (α_ Q N ((ihom N).obj (𝟙_ B.W.Modules))).hom ≫
        (𝟙 Q ⊗ₘ (ihom.ev N).app (𝟙_ B.W.Modules)) ≫ (ρ_ Q).hom)
      (ha_prop : ∀ (V : B.P.Opens) (s : Γ(Limits.kernel
          ((Scheme.Modules.pullbackPushforwardAdjunction B.i).unit.app
            (SheafOfModules.unit B.P.ringCatSheaf)), V)),
        ((Scheme.Modules.pullbackPushforwardAdjunction B.i).homEquiv _ _
          ((conormalSheafKernelUnitIso B.i).inv ≫ a)).app V s =
        ((Scheme.Modules.pullbackPushforwardAdjunction B.i).unit.app
          (schemeDifferentialPair B.p).1).app V
          ((schemeDifferentialPair B.p).2.d (Scheme.Modules.Hom.app (Limits.kernel.ι
            ((Scheme.Modules.pullbackPushforwardAdjunction B.i).unit.app
              (SheafOfModules.unit B.P.ringCatSheaf))) V s)))
      (hb_prop : ∀ (V : B.P.Opens) (x : Γ(B.P, V)),
        ((Scheme.Modules.pullbackPushforwardAdjunction B.i).homEquiv _ _ bs).app V
          ((schemeDifferentialPair B.p).2.d x) =
        (schemeDifferentialPair (B.e ≫ ρ)).2.d (B.i.c.app (op V) x)),
    let U := identityDualizingChart_affinePresentationChoice e he j hj
    let Z : ModuleCat.{u} L := ModuleCat.of L U.extension.Cotangent
    let Vm : ModuleCat.{u} L := ModuleCat.of L U.extension.CotangentSpace
    let base : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) := 𝟙 _
    letI : IsOpenImmersion U.ambient := U.ambientOpen
    let terms := affineChartCotangentFactors B.p base U.extension U.ambient U.source U.overBase U.cartesian
    let G := Scheme.Modules.pullback U.source
    let eZ : G.obj Ns ≅ tilde Z :=
      terms.2.choose_spec.exists.choose
    let eV : G.obj Es ≅ tilde Vm :=
      terms.1.exists.choose
    let eQ : G.obj Q ≅ tilde Vm :=
      G.mapIso (asIso ((Scheme.Modules.pullbackId W).inv.app Q)) ≪≫ eV
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let q := ModuleCat.ofHom U.extension.cotangentComplex
    let T := HomologicalComplex.double q hRel
    let F := tilde.functor (CommRingCat.of L)
    let neg := (HomologicalComplex.doubleXIso₀ q hRel).symm
    let pos := (HomologicalComplex.doubleXIso₁ q hRel (by decide)).symm
    ∃ hT : HasTwoTermProjectiveRanks T 1 0,
      letI : Module.Finite L (T.X (-1)) := hT.finite₁
      letI : Module.Projective L (T.X (-1)) := hT.projective₁
      letI := exteriorPower.invertible_of_rankAtStalk_eq hT.rank₁
      letI : Module.Projective L ((T.X (-1)).exteriorPower 0) :=
        exteriorPower.instProjective 0
      letI : Module.Finite L ((T.X (-1)).exteriorPower 0) :=
        exteriorPower.instFinite
      letI : Module.FinitePresentation L ((T.X (-1)).exteriorPower 0) :=
        Module.finitePresentation_of_projective L ((T.X (-1)).exteriorPower 0)
      let hrank := hasConstantRank_of_free_cover B.i.conormal.obj 0 B.conormalRank
      let hcoh := affineOrientationComparisonChartCoherence B.p 1 0 B.i hrank
      letI : Ns.IsQuasicoherent := hcoh.2.1
      letI : ((Scheme.Modules.pullback B.i).obj Ωexp).IsQuasicoherent := by
        simpa only [Ωexp, HodgeAtoms.schemeDifferentialPair,
          HodgeAtoms.sheafDifferentialPair] using hcoh.1
      letI : ((SheafOfModules.exteriorPower B.W.sheaf 1).obj
          ((Scheme.Modules.pullback B.i).obj Ωexp)).IsQuasicoherent := by
        simpa only [Ωexp, HodgeAtoms.schemeDifferentialPair,
          HodgeAtoms.sheafDifferentialPair] using hcoh.2.2.1
      letI : N.IsFinitePresentation := hcoh.2.2.2
      let β := affineLocalDeterminantTildeIso B.p B.i 1 B.regular (by decide)
        B.conormalRank j (T.X 0) (T.X (-1)) (eV ≪≫ F.mapIso pos) (eZ ≪≫ F.mapIso neg)
      let aQ := eQ ≪≫ (F.mapIso (ModuleCat.exteriorPower.iso₁ Vm)).symm
      let ep := pos.toLinearEquiv.exteriorPower 1
      let zeroGen := ιMulti L 0 (fun _ => (0 : T.X (-1)))
      let out := (TensorProduct.rid L (⋀[L]^1 Vm)).toLinearMap.comp
        (TensorProduct.map ep.symm.toLinearMap
          (LinearMap.applyₗ (R := L) (M₂ := L) zeroGen));
      β.inv ≫ G.map σB.hom ≫ aQ.hom = F.map (ModuleCat.ofHom out) := by
  classical
  intro B Q Ns Es Ωexp N E a bs w hw σB hσB ha_prop hb_prop
    U Z Vm base terms G eZ eV eQ hRel q T F neg pos
  haveI : IsClosedImmersion B.i := B.regular.1
  haveI : SmoothOfRelativeDimension 1 B.p := B.smooth
  haveI : Smooth B.p := SmoothOfRelativeDimension.smooth 1 B.p
  haveI : IsOpenImmersion base := by
    show PresheafedSpace.IsOpenImmersion _
    infer_instance
  haveI : IsOpenImmersion U.ambient := U.ambientOpen
  have hsm_struct : SmoothOfRelativeDimension 1 (B.e ≫ ρ) :=
    smoothChart_structural_smooth ρ B he
  have hRanks := chart_cotangent_ranks (aS := base) B.p 1 0 B.i
    (hasConstantRank_of_free_cover B.i.conormal.obj 0 B.conormalRank)
    j U.extension U.ambient U.overBase U.cartesian
  obtain ⟨hVspace, hZcot⟩ := hRanks
  haveI : Module.Finite L Vm := hVspace.1
  haveI : Module.Projective L Vm := hVspace.2.1
  haveI : Module.Finite L Z := hZcot.1
  haveI : Module.Projective L Z := hZcot.2.1
  have hT : HasTwoTermProjectiveRanks T 1 0 := by
    letI : Module.Finite L (U.extension.CotangentSpace) := hVspace.1
    letI : Module.Projective L (U.extension.CotangentSpace) := hVspace.2.1
    letI : Module.Finite L (U.extension.Cotangent) := hZcot.1
    letI : Module.Projective L (U.extension.Cotangent) := hZcot.2.1
    let e₀ := (HomologicalComplex.doubleXIso₁ q hRel (by decide)).toLinearEquiv
    let e₁ := (HomologicalComplex.doubleXIso₀ q hRel).toLinearEquiv
    refine
      { support := fun m hm1 hm0 =>
          ModuleCat.isZero_iff_subsingleton.mp
            (HomologicalComplex.isZero_double_X q hRel m hm1 hm0)
        finite₀ := Module.Finite.equiv e₀.symm
        projective₀ := Module.Projective.of_equiv e₀.symm
        finite₁ := Module.Finite.equiv e₁.symm
        projective₁ := Module.Projective.of_equiv e₁.symm
        rank₀ := fun p => (congrFun (Module.rankAtStalk_eq_of_equiv e₀) p).trans (hVspace.2.2 p)
        rank₁ := fun p => (congrFun (Module.rankAtStalk_eq_of_equiv e₁) p).trans (hZcot.2.2 p) }
  refine ⟨hT, ?_⟩
  haveI hsubZ : Subsingleton U.extension.Cotangent := by
    have hUext := (identityDualizingChart_affinePresentationChoice_spec e he j hj).2.1
    change Subsingleton (U.extension.Cotangent)
    rw [hUext]
    exact self_cotangent_subsingleton
  have hd : Function.Injective
      (U.extension.cotangentComplex : Z →ₗ[L] Vm) := by
    intro x y _
    exact hsubZ.elim x y
  have hex : Function.Exact
      (U.extension.cotangentComplex : Z →ₗ[L] Vm)
      (LinearMap.id : Vm →ₗ[L] Vm) := by
    intro y
    constructor
    · intro hy
      have hy0 : y = 0 := hy
      subst hy0
      have h0 : (U.extension.cotangentComplex : Z →ₗ[L] Vm) 0 = 0 := map_zero _
      exact ⟨0, h0⟩
    · rintro ⟨x, rfl⟩
      have hx : x = 0 := hsubZ.elim x 0
      subst hx
      have h0 : (U.extension.cotangentComplex : Z →ₗ[L] Vm) 0 = 0 := map_zero _
      simpa using h0
  have hcompat := smoothChart_affine_maps_compatibility (f := ρ) (A := B)
    hsm_struct U
    (identityDualizingChart_affinePresentationChoice_spec e he j hj).2.2
    a bs ha_prop hb_prop
  have ha : G.map a ≫ eV.hom =
      eZ.hom ≫ F.map (ModuleCat.ofHom (U.extension.cotangentComplex : Z →ₗ[L] Vm)) := by
    simpa only [G, Ns, Es, Vm, terms, eV, eZ, F, B] using hcompat.1
  have hb : G.map bs ≫ eQ.hom =
      eV.hom ≫ F.map (ModuleCat.ofHom (LinearMap.id : Vm →ₗ[L] Vm)) := by
    have hbs_eq : bs = schemeDifferentialCotangentMap B.i B.p B.comm := by
      refine schemeDifferentialCotangentMap_eq_of_adj_d B.i B.p B.comm ?_
      intro V x
      exact hb_prop V x
    have hbs_id : bs = (Scheme.Modules.pullbackId W).hom.app Q := by
      rw [hbs_eq]
      simpa only [B, identityDualizingChart, Q] using
        schemeDifferentialCotangentMap_id (X := W) B.p
    rw [hbs_id]
    simp only [eQ, Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
    have hcancel : ((Scheme.Modules.pullbackId W).hom.app Q) ≫
        ((Scheme.Modules.pullbackId W).inv.app Q) =
          𝟙 ((Scheme.Modules.pullback (𝟙 W)).obj Q) := by
      simpa using congrArg (fun n => n.app Q)
        (Scheme.Modules.pullbackId W).hom_inv_id
    have hid : ModuleCat.ofHom (LinearMap.id : Vm →ₗ[L] Vm) = 𝟙 Vm := rfl
    rw [← Category.assoc, ← Functor.map_comp, hcancel]
    have hmapid : G.map (𝟙 ((Scheme.Modules.pullback (𝟙 W)).obj Q)) =
        𝟙 (G.obj ((Scheme.Modules.pullback (𝟙 W)).obj Q)) := G.map_id _
    rw [hmapid, Category.id_comp]
    rw [hid, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  have hrank := hasConstantRank_of_free_cover B.i.conormal.obj 0 B.conormalRank
  have hcoh := affineOrientationComparisonChartCoherence B.p 1 0 B.i hrank
  haveI : Ns.IsQuasicoherent := hcoh.2.1
  haveI : ((Scheme.Modules.pullback B.i).obj Ωexp).IsQuasicoherent := by
    simpa only [Ωexp, HodgeAtoms.schemeDifferentialPair,
      HodgeAtoms.sheafDifferentialPair] using hcoh.1
  haveI : ((SheafOfModules.exteriorPower B.W.sheaf 1).obj
      ((Scheme.Modules.pullback B.i).obj Ωexp)).IsQuasicoherent := by
    simpa only [Ωexp, HodgeAtoms.schemeDifferentialPair,
      HodgeAtoms.sheafDifferentialPair] using hcoh.2.2.1
  haveI : ((SheafOfModules.exteriorPower B.W.sheaf 0).obj
      (Scheme.Hom.conormal B.i).obj).IsFinitePresentation := by
    simpa only [B] using hcoh.2.2.2
  have hmain := affine_zero_factor_contraction
    (p := B.p) (i := B.i) (hi := B.regular) (hE := B.conormalRank)
    (f := j) (Z := Z) (V := Vm) (Q := Q)
    a bs w hw
    (fun p => hZcot.2.2 p) (fun p => hVspace.2.2 p)
    (d := (U.extension.cotangentComplex : Z →ₗ[L] Vm)) hd hex
    eZ eV eQ ha hb hT σB hσB
  exact hmain

end HodgeAtoms
