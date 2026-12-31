module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import StacksFrontier.AlgebraicGeometry.Topologies.AssociatedModuleOnSite
import StacksFrontier.AlgebraicGeometry.Spaces.ChartSchemeModuleSemilinear
import TauCeti.AlgebraicGeometry.Scheme.Opens

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Overlap law for the evaluated standard sections: the analytic image of the chart
generator `x_k` at a point of `U_i ∩ U_k` is the chart-coordinate scalar `x_k / x_i`
evaluated at the underlying scheme point, times the analytic image of `x_i`. -/
@[blueprint "evaluated_section_overlap"]
theorem evaluatedSection_overlap (m : ℕ)
    [GradedRing (ComplexProjectiveSpace.UniversalGrading m)]
    (Y : Over (Spec ↧ℂ))
    [SmoothOfRelativeDimension m Y.hom] [T2Space (ComplexPoint Y)]
    [SecondCountableTopology (ComplexPoint Y)]
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : ∀ z : ComplexPoint Y, a z = Point.underlying (Point.map (𝟙 Y) z))
    [hSite : (Opens.map a).IsContinuous (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
        ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))))
    (hφ : ∀ (V : Y.left.Opens) (sec : Γ(Y.left, V)) (z : ComplexPoint Y) (hz : a z ∈ V),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((Opens.map a).obj V))
        (φ.hom.app (op V) sec) ⟨z, hz⟩ = Point.evaluate V sec (Point.map (𝟙 Y) z))
    [(PresheafOfModules.pushforward φ.hom).IsRightAdjoint]
    [(SheafOfModules.pushforward φ).IsRightAdjoint]
    (projMap : Y.left ⟶ Proj (ComplexProjectiveSpace.UniversalGrading m))
    (ι : Type) (Z : VectorBundleCore ℂ (ComplexPoint Y) ℂ ι)
    [ContMDiffVectorBundle ω ℂ Z.Fiber 𝓘(ℂ, Fin m → ℂ)]
    (eIso : (SheafOfModules.pullback φ).obj
        ((Scheme.Modules.pullback projMap).obj
          (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1)) ≅
      holomorphicSectionSheaf m (ComplexPoint Y) ℂ ι Z)
    (i k : Fin (m + 1)) :
    let 𝒜 : ℕ → Submodule (ULift ℤ) (MvPolynomial (Fin (m + 1)) (ULift ℤ)) :=
      ComplexProjectiveSpace.UniversalGrading m
    let U_proj (t : Fin (m + 1)) : (Proj 𝒜).Opens :=
      Proj.basicOpen 𝒜 (MvPolynomial.X t)
    let U_alg (t : Fin (m + 1)) : Y.left.Opens :=
      projMap ⁻¹ᵁ U_proj t
    let U_an (t : Fin (m + 1)) : TopologicalSpace.Opens (ComplexPoint Y) :=
      (Opens.map a).obj (U_alg t)
    let hX_mem (t : Fin (m + 1)) : MvPolynomial.X t ∈ 𝒜 1 :=
      (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X (R := ULift ℤ) t)
    let O1_proj : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 1
    let O1_alg : Y.left.Modules := (Scheme.Modules.pullback projMap).obj O1_proj
    let x_proj (t : Fin (m + 1)) : Γ(O1_proj, U_proj t) :=
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X t) (hX_mem t) (U_proj t) le_rfl
    let x_alg (t : Fin (m + 1)) : Γ(O1_alg, U_alg t) :=
      (((Scheme.Modules.pullbackPushforwardAdjunction projMap).unit.app O1_proj).val.app
        (op (U_proj t))) (x_proj t)
    let ψ : O1_alg ⟶ (SheafOfModules.pushforward φ).obj
        (holomorphicSectionSheaf m (ComplexPoint Y) ℂ ι Z) :=
      (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app O1_alg ≫
        (SheafOfModules.pushforward φ).map eIso.hom
    ∀ z : (U_an i ⊓ U_an k : TopologicalSpace.Opens (ComplexPoint Y)),
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ Z.Fiber
          (ψ.val.app (op (U_alg k)) (x_alg k)) ⟨z.1, z.2.2⟩ =
        Point.evaluate (U_alg i)
          (projMap.app (U_proj i)
            (Proj.awayToSection 𝒜 (MvPolynomial.X i)
              (ComplexProjectiveSpace.chartCoordinate i k))) z.1 •
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ Z.Fiber
            (ψ.val.app (op (U_alg i)) (x_alg i)) ⟨z.1, z.2.1⟩ := by
  intro 𝒜 U_proj U_alg U_an hX_mem O1_proj O1_alg x_proj x_alg ψ z
  have hx_proj : ∀ t : Fin (m + 1), x_proj t =
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X t) (hX_mem t) (U_proj t) le_rfl :=
    fun t => rfl
  have hfrac : ∀ t : Fin (m + 1), U_proj t = Proj.basicOpen 𝒜 (MvPolynomial.X t) :=
    fun t => rfl
  have hcoord : ComplexProjectiveSpace.chartCoordinate i k =
      HomogeneousLocalization.Away.mk 𝒜 (hX_mem i) 1 (MvPolynomial.X k) (hX_mem k) := rfl
  have hProj : (Proj.twistingSheaf 𝒜 1).presheaf.map
        (homOfLE (inf_le_right : U_proj i ⊓ U_proj k ≤ U_proj k)).op (x_proj k) =
      ((Proj 𝒜).presheaf.map
          (homOfLE (inf_le_left : U_proj i ⊓ U_proj k ≤ U_proj i)).op
        (Proj.awayToSection 𝒜 (MvPolynomial.X i)
          (ComplexProjectiveSpace.chartCoordinate i k))) •
        (Proj.twistingSheaf 𝒜 1).presheaf.map
          (homOfLE (inf_le_left : U_proj i ⊓ U_proj k ≤ U_proj i)).op (x_proj i) := by
    rw [hx_proj k, hx_proj i]
    rw [Proj.twistingSheaf.res_chartGenerator, Proj.twistingSheaf.res_chartGenerator]
    have ht := Proj.twistingSheaf.chartGenerator_transition (𝒜 := 𝒜) 1 (hX_mem i) (hX_mem k)
      (U_proj i ⊓ U_proj k) inf_le_left inf_le_right
    simp only [pow_one] at ht
    rw [hcoord]
    exact ht
  have hAlg : O1_alg.presheaf.map
        (homOfLE (inf_le_right : U_alg i ⊓ U_alg k ≤ U_alg k)).op (x_alg k) =
      (Y.left.presheaf.map (homOfLE (inf_le_left : U_alg i ⊓ U_alg k ≤ U_alg i)).op
        (projMap.app (U_proj i)
          (Proj.awayToSection 𝒜 (MvPolynomial.X i)
            (ComplexProjectiveSpace.chartCoordinate i k)))) •
        O1_alg.presheaf.map
          (homOfLE (inf_le_left : U_alg i ⊓ U_alg k ≤ U_alg i)).op (x_alg i) := by
    have hx_alg : ∀ t : Fin (m + 1), x_alg t =
        (((Scheme.Modules.pullbackPushforwardAdjunction projMap).unit.app O1_proj).val.app
          (op (U_proj t))) (x_proj t) := fun t => rfl
    have hnat : ∀ (t : Fin (m + 1)) (h : U_proj i ⊓ U_proj k ≤ U_proj t)
        (h' : U_alg i ⊓ U_alg k ≤ U_alg t),
        O1_alg.presheaf.map (homOfLE h').op (x_alg t) =
          (((Scheme.Modules.pullbackPushforwardAdjunction projMap).unit.app O1_proj).val.app
            (op (U_proj i ⊓ U_proj k)))
            ((Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE h).op (x_proj t)) := by
      intro t h h'
      rw [hx_alg t]
      exact (PresheafOfModules.naturality_apply
        (((Scheme.Modules.pullbackPushforwardAdjunction projMap).unit.app O1_proj).val)
        (homOfLE h).op (x_proj t)).symm
    have hsmul : ∀ (r : Γ(Proj 𝒜, U_proj i ⊓ U_proj k))
        (s : Γ(O1_proj, U_proj i ⊓ U_proj k)),
        (((Scheme.Modules.pullbackPushforwardAdjunction projMap).unit.app O1_proj).val.app
          (op (U_proj i ⊓ U_proj k))) (r • s) =
          r • (((Scheme.Modules.pullbackPushforwardAdjunction projMap).unit.app O1_proj).val.app
            (op (U_proj i ⊓ U_proj k))) s :=
      fun r s => (ConcreteCategory.hom
        (((Scheme.Modules.pullbackPushforwardAdjunction projMap).unit.app O1_proj).val.app
          (op (U_proj i ⊓ U_proj k)))).map_smul r s
    rw [hnat k inf_le_right inf_le_right, hProj, hsmul]
    have hpush_apply : ∀ (r : Γ(Proj 𝒜, U_proj i ⊓ U_proj k))
        (x : Γ(O1_alg, U_alg i ⊓ U_alg k)),
        (((Scheme.Modules.pushforward projMap).obj O1_alg).smul r).asHom.hom x =
          (O1_alg.smul (projMap.app (U_proj i ⊓ U_proj k) r)).asHom.hom x :=
      fun r x => by
        rw [Stacks.AlgebraicGeometry.Scheme.Modules.pushforward_obj_smul]
        rfl
    have hscalar : projMap.app (U_proj i ⊓ U_proj k)
        ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U_proj i ⊓ U_proj k ≤ U_proj i)).op
          (Proj.awayToSection 𝒜 (MvPolynomial.X i)
            (ComplexProjectiveSpace.chartCoordinate i k))) =
        Y.left.presheaf.map (homOfLE (inf_le_left : U_alg i ⊓ U_alg k ≤ U_alg i)).op
          (projMap.app (U_proj i)
            (Proj.awayToSection 𝒜 (MvPolynomial.X i)
              (ComplexProjectiveSpace.chartCoordinate i k))) :=
      AlgebraicGeometry.Scheme.Hom.app_presheaf_map_apply projMap inf_le_left _
    have step1 : ((Proj 𝒜).presheaf.map
          (homOfLE (inf_le_left : U_proj i ⊓ U_proj k ≤ U_proj i)).op
          (Proj.awayToSection 𝒜 (MvPolynomial.X i)
            (ComplexProjectiveSpace.chartCoordinate i k))) •
        (((Scheme.Modules.pullbackPushforwardAdjunction projMap).unit.app O1_proj).val.app
          (op (U_proj i ⊓ U_proj k)))
          ((Proj.twistingSheaf 𝒜 1).presheaf.map
            (homOfLE (inf_le_left : U_proj i ⊓ U_proj k ≤ U_proj i)).op (x_proj i)) =
        (O1_alg.smul (projMap.app (U_proj i ⊓ U_proj k)
          ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U_proj i ⊓ U_proj k ≤ U_proj i)).op
            (Proj.awayToSection 𝒜 (MvPolynomial.X i)
              (ComplexProjectiveSpace.chartCoordinate i k))))).asHom.hom
          ((((Scheme.Modules.pullbackPushforwardAdjunction projMap).unit.app O1_proj).val.app
            (op (U_proj i ⊓ U_proj k)))
            ((Proj.twistingSheaf 𝒜 1).presheaf.map
              (homOfLE (inf_le_left : U_proj i ⊓ U_proj k ≤ U_proj i)).op (x_proj i))) :=
      (AlgebraicGeometry.Scheme.Modules.smul_apply _ _).symm.trans (hpush_apply _ _)
    refine Eq.trans step1 ?_
    rw [hscalar, ← hnat i inf_le_left inf_le_left]
    exact AlgebraicGeometry.Scheme.Modules.smul_apply _ _
  have hWalg : ψ.val.app (op (U_alg i ⊓ U_alg k))
        (O1_alg.presheaf.map (homOfLE (inf_le_right : U_alg i ⊓ U_alg k ≤ U_alg k)).op
          (x_alg k)) =
      (Y.left.presheaf.map (homOfLE (inf_le_left : U_alg i ⊓ U_alg k ≤ U_alg i)).op
        (projMap.app (U_proj i)
          (Proj.awayToSection 𝒜 (MvPolynomial.X i)
            (ComplexProjectiveSpace.chartCoordinate i k)))) •
        ψ.val.app (op (U_alg i ⊓ U_alg k))
          (O1_alg.presheaf.map (homOfLE (inf_le_left : U_alg i ⊓ U_alg k ≤ U_alg i)).op
            (x_alg i)) := by
    rw [hAlg]
    exact (ConcreteCategory.hom (ψ.val.app (op (U_alg i ⊓ U_alg k)))).map_smul _ _
  have hz_i : a z.1 ∈ U_alg i := z.2.1
  have hz_k : a z.1 ∈ U_alg k := z.2.2
  have hzW : a z.1 ∈ U_alg i ⊓ U_alg k := ⟨hz_i, hz_k⟩
  have hres_k : TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ Z.Fiber
        (ψ.val.app (op (U_alg i ⊓ U_alg k))
          (O1_alg.presheaf.map (homOfLE (inf_le_right : U_alg i ⊓ U_alg k ≤ U_alg k)).op
            (x_alg k))) ⟨z.1, hzW⟩ =
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ Z.Fiber
        (ψ.val.app (op (U_alg k)) (x_alg k)) ⟨z.1, z.2.2⟩ := by
    have hnatψ := PresheafOfModules.naturality_apply ψ.val
      (homOfLE (inf_le_right : U_alg i ⊓ U_alg k ≤ U_alg k)).op (x_alg k)
    refine Eq.trans (congrArg
      (fun s => TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ Z.Fiber s
        ⟨z.1, hzW⟩) hnatψ) ?_
    exact TauCeti.holomorphicSectionSheaf.map_apply _ _ _
  have hres_i : TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ Z.Fiber
        (ψ.val.app (op (U_alg i ⊓ U_alg k))
          (O1_alg.presheaf.map (homOfLE (inf_le_left : U_alg i ⊓ U_alg k ≤ U_alg i)).op
            (x_alg i))) ⟨z.1, hzW⟩ =
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ Z.Fiber
        (ψ.val.app (op (U_alg i)) (x_alg i)) ⟨z.1, z.2.1⟩ := by
    have hnatψ := PresheafOfModules.naturality_apply ψ.val
      (homOfLE (inf_le_left : U_alg i ⊓ U_alg k ≤ U_alg i)).op (x_alg i)
    refine Eq.trans (congrArg
      (fun s => TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ Z.Fiber s
        ⟨z.1, hzW⟩) hnatψ) ?_
    exact TauCeti.holomorphicSectionSheaf.map_apply _ _ _
  have hzpt : z.1 ∈ Point.overOpen (U_alg i ⊓ U_alg k) := by
    have h := ha z.1
    rw [Point.map_id] at h
    show z.1.underlying ∈ U_alg i ⊓ U_alg k
    rw [← h]
    exact hzW
  have hφz := hφ (U_alg i ⊓ U_alg k)
    (Y.left.presheaf.map (homOfLE (inf_le_left : U_alg i ⊓ U_alg k ≤ U_alg i)).op
      (projMap.app (U_proj i)
        (Proj.awayToSection 𝒜 (MvPolynomial.X i)
          (ComplexProjectiveSpace.chartCoordinate i k)))) z.1 hzW
  rw [Point.map_id] at hφz
  have hev : Point.evaluate (U_alg i)
        (projMap.app (U_proj i)
          (Proj.awayToSection 𝒜 (MvPolynomial.X i)
            (ComplexProjectiveSpace.chartCoordinate i k))) z.1 =
      Point.evaluate (U_alg i ⊓ U_alg k)
        (Y.left.presheaf.map (homOfLE (inf_le_left : U_alg i ⊓ U_alg k ≤ U_alg i)).op
          (projMap.app (U_proj i)
            (Proj.awayToSection 𝒜 (MvPolynomial.X i)
              (ComplexProjectiveSpace.chartCoordinate i k)))) z.1 :=
    Point.evaluate_res inf_le_left _ z.1 hzpt
  have hsmul_eval : TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ Z.Fiber
        ((Y.left.presheaf.map (homOfLE (inf_le_left : U_alg i ⊓ U_alg k ≤ U_alg i)).op
          (projMap.app (U_proj i)
            (Proj.awayToSection 𝒜 (MvPolynomial.X i)
              (ComplexProjectiveSpace.chartCoordinate i k)))) •
          ψ.val.app (op (U_alg i ⊓ U_alg k))
            (O1_alg.presheaf.map (homOfLE (inf_le_left : U_alg i ⊓ U_alg k ≤ U_alg i)).op
              (x_alg i))) ⟨z.1, hzW⟩ =
      Point.evaluate (U_alg i)
          (projMap.app (U_proj i)
            (Proj.awayToSection 𝒜 (MvPolynomial.X i)
              (ComplexProjectiveSpace.chartCoordinate i k))) z.1 •
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ Z.Fiber
          (ψ.val.app (op (U_alg i ⊓ U_alg k))
            (O1_alg.presheaf.map (homOfLE (inf_le_left : U_alg i ⊓ U_alg k ≤ U_alg i)).op
              (x_alg i))) ⟨z.1, hzW⟩ := by
    refine Eq.trans (congrArg
      (fun t => TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ Z.Fiber t
        ⟨z.1, hzW⟩)
      (Stacks.SheafOfModules.smul_pushforward_obj_val_obj φ
        (holomorphicSectionSheaf m (ComplexPoint Y) ℂ ι Z) (U_alg i ⊓ U_alg k) _ _)) ?_
    refine Eq.trans (b :=
      (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _
          (op ((Opens.map a).obj (U_alg i ⊓ U_alg k)))
          (φ.hom.app (op (U_alg i ⊓ U_alg k))
            (Y.left.presheaf.map (homOfLE (inf_le_left : U_alg i ⊓ U_alg k ≤ U_alg i)).op
              (projMap.app (U_proj i)
                (Proj.awayToSection 𝒜 (MvPolynomial.X i)
                  (ComplexProjectiveSpace.chartCoordinate i k))))) ⟨z.1, hzW⟩) •
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ Z.Fiber
          (ψ.val.app (op (U_alg i ⊓ U_alg k))
            (O1_alg.presheaf.map (homOfLE (inf_le_left : U_alg i ⊓ U_alg k ≤ U_alg i)).op
              (x_alg i))) ⟨z.1, hzW⟩) ?_ ?_
    · exact TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ _
    · rw [hφz, ← hev]
  rw [← hres_k, hWalg, hsmul_eval, hres_i]

end HodgeAtoms
