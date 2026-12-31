module

public import HodgeAtoms.Nodes.def.general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier_public.analytificationOfModule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Topology.Sheaves.Abelian
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Topology.VectorBundle.Pullback

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower

namespace HodgeAtoms

/-- If each section over an analytic open inside the preimage of a Zariski open is the
unique holomorphic 1-form giving the manifold differential of the regular function there,
there is a unique module-sheaf morphism taking each pulled-back universal differential
to the corresponding section. -/
theorem comparisonMapExist
    (Y : Over (Spec ↧ℂ)) (m : ℕ)
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [SmoothOfRelativeDimension m Y.hom] :
    let f : TopCat.of (AlgebraicGeometry.ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying,
        AlgebraicGeometry.ComplexPoint.continuous_underlying_to_zariski Y⟩
    letI : (Opens.map f).IsContinuous (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (TopCat.of (AlgebraicGeometry.ComplexPoint Y))) := by
      apply Functor.isContinuous_of_coverPreserving
      · exact compatiblePreserving_opens_map f
      · exact coverPreserving_opens_map f
    let φ_Y := pointwiseEvaluationRingSheafMorphism Y m f rfl
    letI : (PresheafOfModules.pushforward φ_Y.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward φ_Y).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward φ_Y
    let L := AlgebraicGeometry.Scheme.relativeDifferentials ℂ Y.left
    letI : T2Space (AlgebraicGeometry.ComplexPoint Y) := separated_analytic_points_t2 Y
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      generalAnalyticLineBundle_finite_type_second_countable Y
    let Z := (holomorphicExteriorCotangentBundle m 1
      (E := Fin m → ℂ) (by simp) (AlgebraicGeometry.ComplexPoint Y)).1
    letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin m → ℂ)) ω :=
      ⟨(holomorphicExteriorCotangentBundle m 1
        (E := Fin m → ℂ) (by simp) (AlgebraicGeometry.ComplexPoint Y)).2.1⟩
    letI : FiniteDimensional ℂ ((Fin m → ℂ) [⋀^Fin 1]→L[ℂ] ℂ) :=
      finiteDimensionalContinuousAlternatingMap ℂ (Fin m → ℂ) ℂ (Fin 1)
    let Ωhol := holomorphicFormSheaf m 1 (AlgebraicGeometry.ComplexPoint Y)
    let agreesWithDifferential (V : Y.left.Opens) (g : Γ(Y.left, V))
        (W : Opens (AlgebraicGeometry.ComplexPoint Y)) (t : Ωhol.val.obj (op W)) : Prop :=
      ∀ (z : W) (v : Fin 1 → (Fin m → ℂ)),
        (exteriorCotangentToAlternating (E := Fin m → ℂ) 1
          (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ)
            (⋀[ℂ]^1 ((Fin m → ℂ) →L[ℂ] ℂ)) Z.Fiber t z)) v =
        mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) (Point.evaluate V g) z.val (v 0)
    ∀ (s : ∀ (V : Y.left.Opens) (g : Γ(Y.left, V)) (W : Opens (AlgebraicGeometry.ComplexPoint Y)),
        ((W : Set (AlgebraicGeometry.ComplexPoint Y)) ⊆ Point.overOpen V) →
        Ωhol.val.obj (op W)),
      ((∀ (V : Y.left.Opens) (g : Γ(Y.left, V)) (W : Opens (AlgebraicGeometry.ComplexPoint Y))
        (hW : ((W : Set (AlgebraicGeometry.ComplexPoint Y)) ⊆ Point.overOpen V)),
        agreesWithDifferential V g W (s V g W hW)) ∧
      (∀ (V : Y.left.Opens) (g : Γ(Y.left, V)) (W : Opens (AlgebraicGeometry.ComplexPoint Y))
        (hW : ((W : Set (AlgebraicGeometry.ComplexPoint Y)) ⊆ Point.overOpen V))
        (s' : Ωhol.val.obj (op W)),
        agreesWithDifferential V g W s' → s' = s V g W hW)) →
    ∃! φ : HodgeAtoms.analytificationOfModule Y m L ⟶ Ωhol,
      ∀ (V : Y.left.Opens) (g : Γ(Y.left, V)) (W : Opens (AlgebraicGeometry.ComplexPoint Y))
        (hW : ((W : Set (AlgebraicGeometry.ComplexPoint Y)) ⊆ Point.overOpen V)),
        ∀ (a : ((sheafCompose (Opens.grothendieckTopology (AlgebraicGeometry.ComplexPoint Y))
              (forget₂ CommRingCat RingCat)).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ)
                (AlgebraicGeometry.ComplexPoint Y))).obj.obj (op W)),
        φ.val.app (op W)
          (a • (((SheafOfModules.pullback φ_Y).obj L).val.map
            (homOfLE (show (W : Opens (AlgebraicGeometry.ComplexPoint Y)) ≤ (Opens.map f).obj V from hW)).op
            (((SheafOfModules.pullbackPushforwardAdjunction φ_Y).unit.app L).val.app
              (op V) ((Scheme.universalDerivation ℂ Y.left).d g)))) =
        a • s V g W hW := by
  intro f φ_Y L Z Ωhol agreesWithDifferential s ⟨hs_agrees, hs_uniq⟩
  let φ_comm := pointwiseEvaluationSheafMorphism Y m
  let _ : (Opens.map f).IsContinuous (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (TopCat.of (AlgebraicGeometry.ComplexPoint Y))) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map f
    · exact coverPreserving_opens_map f
  let _ : (PresheafOfModules.pushforward φ_Y.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let _ : (SheafOfModules.pushforward φ_Y).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ_Y
  let _ : T2Space (AlgebraicGeometry.ComplexPoint Y) := separated_analytic_points_t2 Y
  let _ : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    generalAnalyticLineBundle_finite_type_second_countable Y
  let _ : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin m → ℂ)) ω :=
    ⟨(holomorphicExteriorCotangentBundle m 1
      (E := Fin m → ℂ) (by simp) (AlgebraicGeometry.ComplexPoint Y)).2.1⟩
  have hφ_comm := pointwiseEvaluationSheafMorphism_apply Y m
  have hmdiff : ∀ (V : Y.left.Opens) (g : Γ(Y.left, V))
      (z : (Opens.map f).obj V),
      MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) (Point.evaluate V g) z.val := by
    intro V g z
    let fg := φ_comm.hom.app (op V) g
    have hcont : ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) ω
        (fun x : (Opens.map f).obj V => Point.evaluate V g x.val) := by
      have hfg := TauCeti.holomorphicStructureSheaf.contMDiff fg
      have heq : TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ)
            (AlgebraicGeometry.ComplexPoint Y) (op ((Opens.map f).obj V)) fg =
          (fun x : (Opens.map f).obj V => Point.evaluate V g x.val) := by
        funext x
        exact hφ_comm V g x.val x.property
      rw [← heq]
      exact hfg
    exact ((contMDiffAt_subtype_iff (U := (Opens.map f).obj V) (x := z)).mp
      (hcont z)).mdifferentiableAt (by simp)
  have heval_zero : ∀ (V : Y.left.Opens),
      Point.evaluate V (0 : Γ(Y.left, V)) = fun _ => (0 : ℂ) := by
    intro V
    funext z
    by_cases hz : Point.underlying z ∈ V
    · rw [← Point.evaluationHom_apply V ⟨z, hz⟩, map_zero]
    · simp [Point.evaluate, hz]
  have heval_add : ∀ (V : Y.left.Opens) (g₁ g₂ : Γ(Y.left, V)),
      Point.evaluate V (g₁ + g₂) = fun z => Point.evaluate V g₁ z + Point.evaluate V g₂ z := by
    intro V g₁ g₂
    funext z
    by_cases hz : Point.underlying z ∈ V
    · simp only [← Point.evaluationHom_apply V ⟨z, hz⟩, map_add]
    · simp [Point.evaluate, hz]
  have heval_mul : ∀ (V : Y.left.Opens) (g₁ g₂ : Γ(Y.left, V)),
      Point.evaluate V (g₁ * g₂) = fun z => Point.evaluate V g₁ z * Point.evaluate V g₂ z := by
    intro V g₁ g₂
    funext z
    by_cases hz : Point.underlying z ∈ V
    · simp only [← Point.evaluationHom_apply V ⟨z, hz⟩, map_mul]
    · simp [Point.evaluate, hz]
  have heval_base : ∀ (V : Y.left.Opens) (c : ℂ) (z : (Opens.map f).obj V),
      Point.evaluate V ((Y.left.baseRingToStructurePresheaf ℂ).app (op V) c) z.val = c := by
    intro V c z
    have h1 : (Y.left.baseRingToStructurePresheaf ℂ).app (op V) c =
        Y.left.presheaf.map (homOfLE (le_top (a := V))).op
          (Scheme.Modules.baseRingToGlobalSections ℂ Y.left c) := by
      rw [Scheme.baseRingToStructurePresheaf_app]
      rfl
    rw [h1, ← Point.evaluate_res (le_top (a := V)) _ z.val z.property]
    rw [ComplexPoint.evaluate_top_eq_appTop, Scheme.Modules.baseRingToGlobalSections_apply]
    change (Scheme.ΓSpecIso ↧ℂ).hom
      ((z.val.left ≫ Y.hom).appTop ((Scheme.ΓSpecIso ↧ℂ).inv c)) = c
    rw [z.val.w]
    simp
  let e := exteriorCotangentToAlternating (𝕜 := ℂ) (E := Fin m → ℂ) 1
  have hsec_all : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (ι : Type) (Z' : VectorBundleCore ℂ (AlgebraicGeometry.ComplexPoint Y) F ι)
      [ContMDiffVectorBundle ω F Z'.Fiber 𝓘(ℂ, Fin m → ℂ)]
      (ev : F →ₗ[ℂ] ((Fin m → ℂ) [⋀^Fin 1]→L[ℂ] ℂ)),
      let Ω' := HodgeAtoms.holomorphicSectionSheaf m (AlgebraicGeometry.ComplexPoint Y) F ι Z'
      (∀ (W : Opens (AlgebraicGeometry.ComplexPoint Y)) (z : W) (v : Fin 1 → Fin m → ℂ),
        ev (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber
          (0 : Ω'.val.obj (op W)) z) v = 0) ∧
      (∀ (W : Opens (AlgebraicGeometry.ComplexPoint Y)) (t₁ t₂ : Ω'.val.obj (op W))
          (z : W) (v : Fin 1 → Fin m → ℂ),
        ev (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber (t₁ + t₂) z) v =
          ev (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber t₁ z) v +
          ev (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber t₂ z) v) ∧
      (∀ (W : Opens (AlgebraicGeometry.ComplexPoint Y))
          (a : ((sheafCompose (Opens.grothendieckTopology (AlgebraicGeometry.ComplexPoint Y))
                (forget₂ CommRingCat RingCat)).obj
                (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ)
                  (AlgebraicGeometry.ComplexPoint Y))).obj.obj (op W))
          (t : Ω'.val.obj (op W)) (z : W) (v : Fin 1 → Fin m → ℂ),
        ev (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber (a • t) z) v =
          (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ)
              (AlgebraicGeometry.ComplexPoint Y) (op W) a z) •
            ev (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber t z) v) ∧
      (∀ {W₁ W₂ : Opens (AlgebraicGeometry.ComplexPoint Y)} (h : W₁ ≤ W₂)
          (t : Ω'.val.obj (op W₂)) (z : W₁) (v : Fin 1 → Fin m → ℂ),
        ev (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber
          (Ω'.val.map (homOfLE h).op t) z) v =
        ev (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber
          t ⟨z.val, h z.property⟩) v) := by
    intro F _ _ _ ι Z' _ ev
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro W z v
      have h0 : TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber
          (0 : (HodgeAtoms.holomorphicSectionSheaf m (AlgebraicGeometry.ComplexPoint Y) F ι Z').val.obj (op W)) z =
          (0 : F) := TauCeti.holomorphicSectionSheaf.zero_apply z
      rw [h0, map_zero]
      rfl
    · intro W t₁ t₂ z v
      let x₁ : F := TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber t₁ z
      let x₂ : F := TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber t₂ z
      have hadd : TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber (t₁ + t₂) z =
          x₁ + x₂ :=
        TauCeti.holomorphicSectionSheaf.add_apply t₁ t₂ z
      exact (congrArg (fun u : F => ev u v) hadd).trans (by rw [ev.map_add]; rfl)
    · intro W a t z v
      let x : F := TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber t z
      have hsmul : TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber (a • t) z =
          (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ)
              (AlgebraicGeometry.ComplexPoint Y) (op W) a z) • x :=
        TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ z
      exact (congrArg (fun u : F => ev u v) hsmul).trans (by rw [ev.map_smul]; rfl)
    · intro W₁ W₂ h t z v
      have hmap : TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber
          ((HodgeAtoms.holomorphicSectionSheaf m (AlgebraicGeometry.ComplexPoint Y) F ι Z').val.map
            (homOfLE h).op t) z =
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) F Z'.Fiber
            t ⟨z.val, h z.property⟩ :=
        TauCeti.holomorphicSectionSheaf.map_apply (homOfLE h).op t z
      rw [hmap]
  obtain ⟨he_zero, he_add, he_smul, he_map⟩ :=
    hsec_all (⋀[ℂ]^1 ((Fin m → ℂ) →L[ℂ] ℂ)) (AlgebraicGeometry.ComplexPoint Y) Z
      { toFun := fun x => e x
        map_add' := fun x y => e.map_add x y
        map_smul' := fun c x => e.map_smul c x }
  let M : Y.left.Modules := (SheafOfModules.pushforward φ_Y).obj Ωhol
  let D : M.Derivation ℂ :=
    { d := fun {V} =>
        { toFun := fun g => s V.unop g ((Opens.map f).obj V.unop) Set.Subset.rfl
          map_zero' := by
            symm
            apply hs_uniq V.unop 0 ((Opens.map f).obj V.unop) Set.Subset.rfl 0
            intro z v
            refine (he_zero ((Opens.map f).obj V.unop) z v).trans ?_
            change (0 : TangentSpace 𝓘(ℂ, ℂ) (Point.evaluate V.unop 0 z.val)) = _
            rw [heval_zero, mfderiv_const]
            rfl
          map_add' := fun g₁ g₂ => by
            symm
            apply hs_uniq V.unop (g₁ + g₂) ((Opens.map f).obj V.unop) Set.Subset.rfl
              (s V.unop g₁ ((Opens.map f).obj V.unop) Set.Subset.rfl +
                s V.unop g₂ ((Opens.map f).obj V.unop) Set.Subset.rfl)
            intro z v
            refine (he_add ((Opens.map f).obj V.unop)
              (s V.unop g₁ ((Opens.map f).obj V.unop) Set.Subset.rfl)
              (s V.unop g₂ ((Opens.map f).obj V.unop) Set.Subset.rfl) z v).trans ?_
            let d₁ : ℂ :=
              (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) (Point.evaluate V.unop g₁) z.val) (v 0)
            let d₂ : ℂ :=
              (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) (Point.evaluate V.unop g₂) z.val) (v 0)
            have h1 : (e (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ)
                (⋀[ℂ]^1 ((Fin m → ℂ) →L[ℂ] ℂ)) Z.Fiber
                (s V.unop g₁ ((Opens.map f).obj V.unop) Set.Subset.rfl) z)) v = d₁ :=
              hs_agrees V.unop g₁ ((Opens.map f).obj V.unop) Set.Subset.rfl z v
            have h2 : (e (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ)
                (⋀[ℂ]^1 ((Fin m → ℂ) →L[ℂ] ℂ)) Z.Fiber
                (s V.unop g₂ ((Opens.map f).obj V.unop) Set.Subset.rfl) z)) v = d₂ :=
              hs_agrees V.unop g₂ ((Opens.map f).obj V.unop) Set.Subset.rfl z v
            refine (congrArg₂ (· + ·) h1 h2).trans ?_
            have hmd := congrArg (fun L => L (v 0))
              (mfderiv_add (hmdiff V.unop g₁ z) (hmdiff V.unop g₂ z))
            change d₁ + d₂ = (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ)
              (Point.evaluate V.unop (g₁ + g₂)) z.val) (v 0)
            rw [heval_add]
            exact hmd.symm }
      d_mul := fun {V} g₁ g₂ => by
        let s₁ : Ωhol.val.obj (op ((Opens.map f).obj V.unop)) :=
          s V.unop g₁ ((Opens.map f).obj V.unop) Set.Subset.rfl
        let s₂ : Ωhol.val.obj (op ((Opens.map f).obj V.unop)) :=
          s V.unop g₂ ((Opens.map f).obj V.unop) Set.Subset.rfl
        let a₁ : ((sheafCompose (Opens.grothendieckTopology (AlgebraicGeometry.ComplexPoint Y))
              (forget₂ CommRingCat RingCat)).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ)
                (AlgebraicGeometry.ComplexPoint Y))).obj.obj (op ((Opens.map f).obj V.unop)) :=
          φ_comm.hom.app V g₁
        let a₂ : ((sheafCompose (Opens.grothendieckTopology (AlgebraicGeometry.ComplexPoint Y))
              (forget₂ CommRingCat RingCat)).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ)
                (AlgebraicGeometry.ComplexPoint Y))).obj.obj (op ((Opens.map f).obj V.unop)) :=
          φ_comm.hom.app V g₂
        have hφY : φ_Y = (sheafCompose _ (forget₂ CommRingCat RingCat)).map φ_comm :=
          pointwiseEvaluationRingSheafMorphism_eq_map Y m
        let a₁' : ((sheafCompose (Opens.grothendieckTopology (AlgebraicGeometry.ComplexPoint Y))
              (forget₂ CommRingCat RingCat)).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ)
                (AlgebraicGeometry.ComplexPoint Y))).obj.obj (op ((Opens.map f).obj V.unop)) :=
          φ_Y.hom.app V g₁
        let a₂' : ((sheafCompose (Opens.grothendieckTopology (AlgebraicGeometry.ComplexPoint Y))
              (forget₂ CommRingCat RingCat)).obj
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ)
                (AlgebraicGeometry.ComplexPoint Y))).obj.obj (op ((Opens.map f).obj V.unop)) :=
          φ_Y.hom.app V g₂
        change s V.unop (g₁ * g₂) ((Opens.map f).obj V.unop) Set.Subset.rfl = a₁' • s₂ + a₂' • s₁
        have ha₁ : a₁' = a₁ := congrArg (fun ψ => ψ.hom.app V g₁) hφY
        have ha₂ : a₂' = a₂ := congrArg (fun ψ => ψ.hom.app V g₂) hφY
        rw [ha₁, ha₂]
        symm
        apply hs_uniq V.unop (g₁ * g₂) ((Opens.map f).obj V.unop) Set.Subset.rfl (a₁ • s₂ + a₂ • s₁)
        intro z v
        refine (he_add ((Opens.map f).obj V.unop) (a₁ • s₂) (a₂ • s₁) z v).trans ?_
        let d₁ : ℂ :=
          (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) (Point.evaluate V.unop g₁) z.val) (v 0)
        let d₂ : ℂ :=
          (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) (Point.evaluate V.unop g₂) z.val) (v 0)
        have ht1 : (e (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ)
            (⋀[ℂ]^1 ((Fin m → ℂ) →L[ℂ] ℂ)) Z.Fiber (a₁ • s₂) z)) v =
            Point.evaluate V.unop g₁ z.val • d₂ :=
          (he_smul ((Opens.map f).obj V.unop) a₁ s₂ z v).trans
            (congrArg₂ (· • ·) (hφ_comm V.unop g₁ z.val z.property)
              (hs_agrees V.unop g₂ ((Opens.map f).obj V.unop) Set.Subset.rfl z v))
        have ht2 : (e (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ)
            (⋀[ℂ]^1 ((Fin m → ℂ) →L[ℂ] ℂ)) Z.Fiber (a₂ • s₁) z)) v =
            Point.evaluate V.unop g₂ z.val • d₁ :=
          (he_smul ((Opens.map f).obj V.unop) a₂ s₁ z v).trans
            (congrArg₂ (· • ·) (hφ_comm V.unop g₂ z.val z.property)
              (hs_agrees V.unop g₁ ((Opens.map f).obj V.unop) Set.Subset.rfl z v))
        refine (congrArg₂ (· + ·) ht1 ht2).trans ?_
        have hmd := congrArg (fun L => L (v 0))
          ((hmdiff V.unop g₁ z).hasMFDerivAt.mul (hmdiff V.unop g₂ z).hasMFDerivAt).mfderiv
        change Point.evaluate V.unop g₁ z.val • d₂ + Point.evaluate V.unop g₂ z.val • d₁ =
          (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) (Point.evaluate V.unop (g₁ * g₂)) z.val) (v 0)
        rw [heval_mul]
        exact hmd.symm
      d_map := fun {V₁ V₂} h g => by
        symm
        apply hs_uniq V₂.unop (Y.left.presheaf.map h g) ((Opens.map f).obj V₂.unop) Set.Subset.rfl
          (M.val.map h (s V₁.unop g ((Opens.map f).obj V₁.unop) Set.Subset.rfl))
        intro z v
        have hle : (Opens.map f).obj V₂.unop ≤ (Opens.map f).obj V₁.unop :=
          fun _ hy => (CategoryTheory.leOfHom h.unop) hy
        refine (he_map hle (s V₁.unop g ((Opens.map f).obj V₁.unop) Set.Subset.rfl) z v).trans ?_
        refine (hs_agrees V₁.unop g ((Opens.map f).obj V₁.unop) Set.Subset.rfl
          ⟨z.val, (CategoryTheory.leOfHom h.unop) z.property⟩ v).trans ?_
        have hev : Point.evaluate V₁.unop g =ᶠ[nhds z.val]
            Point.evaluate V₂.unop (Y.left.presheaf.map h g) := by
          filter_upwards [((Opens.map f).obj V₂.unop).isOpen.mem_nhds z.property] with y hy
          exact Point.evaluate_res (CategoryTheory.leOfHom h.unop) g y hy
        exact (congrArg (fun L => L (v 0))
          (hev.mfderiv_eq (I := 𝓘(ℂ, Fin m → ℂ)) (I' := 𝓘(ℂ, ℂ)))).trans rfl
      d_app := fun {V} c => by
        let c' : ℂ := c
        symm
        apply hs_uniq V.unop ((Y.left.baseRingToStructurePresheaf ℂ).app V c')
          ((Opens.map f).obj V.unop) Set.Subset.rfl 0
        intro z v
        refine (he_zero ((Opens.map f).obj V.unop) z v).trans ?_
        have hev : Point.evaluate V.unop ((Y.left.baseRingToStructurePresheaf ℂ).app V c') =ᶠ[nhds z.val]
            fun _ : AlgebraicGeometry.ComplexPoint Y => c' := by
          filter_upwards [((Opens.map f).obj V.unop).isOpen.mem_nhds z.property] with y hy
          exact heval_base V.unop c' ⟨y, hy⟩
        have hmd : (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ)
            (Point.evaluate V.unop ((Y.left.baseRingToStructurePresheaf ℂ).app V c')) z.val) (v 0) =
            (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ)
              (fun _ : AlgebraicGeometry.ComplexPoint Y => c') z.val) (v 0) :=
          (congrArg (fun L => L (v 0))
            (hev.mfderiv_eq (I := 𝓘(ℂ, Fin m → ℂ)) (I' := 𝓘(ℂ, ℂ)))).trans rfl
        exact (hmd.trans (by rw [mfderiv_const]; rfl)).symm }
  let L' : SheafOfModules Y.left.ringCatSheaf := L
  let ψ : L ⟶ M := (Y.left.relativeDifferentialsHomEquiv ℂ M).symm D
  have hψ : ∀ (V : Y.left.Opens) (g : Γ(Y.left, V)),
      ψ.val.app (op V) ((Scheme.universalDerivation ℂ Y.left).d g) =
        s V g ((Opens.map f).obj V) Set.Subset.rfl := by
    intro V g
    have hfac := Scheme.relativeDifferentialsHomEquiv_symm_fac ℂ Y.left D
    exact PresheafOfModulesOfCommRing.Derivation.congr_d hfac g
  let adj := SheafOfModules.pullbackPushforwardAdjunction φ_Y
  let φ : (SheafOfModules.pullback φ_Y).obj L' ⟶ Ωhol := (adj.homEquiv L' Ωhol).symm ψ
  have hadj_app : ∀ (φ' : (SheafOfModules.pullback φ_Y).obj L' ⟶ Ωhol)
      (V : Y.left.Opens) (x : L'.val.obj (op V)),
      (adj.homEquiv L' Ωhol φ').val.app (op V) x =
        φ'.val.app (op ((Opens.map f).obj V))
          ((adj.unit.app L').val.app (op V) x) := by
    intro φ' V x
    rw [Adjunction.homEquiv_unit]
    rfl
  refine ⟨φ, ?_, ?_⟩
  · intro V g W hW a
    refine ((φ.val.app (op W)).hom.map_smul a _).trans ?_
    congr 1
    let hW' : (W : Opens (AlgebraicGeometry.ComplexPoint Y)) ≤ (Opens.map f).obj V := hW
    have hnat := PresheafOfModules.naturality_apply φ.val (homOfLE hW').op
      (((adj.unit.app L').val.app (op V)) ((Scheme.universalDerivation ℂ Y.left).d g))
    refine hnat.trans ?_
    have hφV : φ.val.app (op ((Opens.map f).obj V))
        (((adj.unit.app L').val.app (op V)) ((Scheme.universalDerivation ℂ Y.left).d g)) =
        s V g ((Opens.map f).obj V) Set.Subset.rfl := by
      refine (hadj_app φ V ((Scheme.universalDerivation ℂ Y.left).d g)).symm.trans ?_
      have hsymm : (adj.homEquiv L' Ωhol) φ = ψ := (adj.homEquiv L' Ωhol).apply_symm_apply ψ
      exact (congrArg (fun k => k.val.app (op V) ((Scheme.universalDerivation ℂ Y.left).d g))
        hsymm).trans (hψ V g)
    refine (congrArg (Ωhol.val.map (homOfLE hW').op) hφV).trans ?_
    apply hs_uniq V g W hW
    intro z v
    exact (he_map hW' (s V g ((Opens.map f).obj V) Set.Subset.rfl) z v).trans
      (hs_agrees V g ((Opens.map f).obj V) Set.Subset.rfl ⟨z.val, hW z.property⟩ v)
  · intro φ' hφ'
    let φ'' : (SheafOfModules.pullback φ_Y).obj L' ⟶ Ωhol := φ'
    change φ'' = φ
    apply (adj.homEquiv L' Ωhol).injective
    have hsymm : (adj.homEquiv L' Ωhol) φ = ψ := (adj.homEquiv L' Ωhol).apply_symm_apply ψ
    refine Eq.trans ?_ hsymm.symm
    apply Scheme.relativeDifferentials_hom_ext (R := ℂ) (X := Y.left) (M := M)
    intro V g
    let W := (Opens.map f).obj V.unop
    let hW' : W ≤ W := le_rfl
    let oneW : ((sheafCompose (Opens.grothendieckTopology (AlgebraicGeometry.ComplexPoint Y))
          (forget₂ CommRingCat RingCat)).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ)
            (AlgebraicGeometry.ComplexPoint Y))).obj.obj (op W) := 1
    have h1 := hφ' V.unop g W Set.Subset.rfl oneW
    have h1' : φ''.val.app (op W) (((SheafOfModules.pullback φ_Y).obj L').val.map (homOfLE hW').op
        (((adj.unit.app L').val.app (op V.unop)) ((Scheme.universalDerivation ℂ Y.left).d g))) =
        s V.unop g W Set.Subset.rfl := by
      refine Eq.trans ?_ (h1.trans (one_smul _ _))
      apply congrArg (φ'.val.app (op W))
      exact (@MulAction.one_smul _ _ _
        (@DistribMulAction.toMulAction _ _ _ _
          (@Module.toDistribMulAction _ _ _ _
            ModuleCat.instModuleCarrierObjRestrictScalars)) _).symm
    have hnat' := PresheafOfModules.naturality_apply φ''.val (homOfLE hW').op
      (((adj.unit.app L').val.app (op V.unop)) ((Scheme.universalDerivation ℂ Y.left).d g))
    let t := φ''.val.app (op W) (((adj.unit.app L').val.app (op V.unop))
      ((Scheme.universalDerivation ℂ Y.left).d g))
    have hres_id : Ωhol.val.map (homOfLE hW').op t = t :=
      congrArg (fun k => k t) (Ωhol.val.map_id (op W))
    have h2 : t = s V.unop g W Set.Subset.rfl :=
      hres_id.symm.trans (hnat'.symm.trans h1')
    exact (hadj_app φ'' V.unop ((Scheme.universalDerivation ℂ Y.left).d g)).trans
      (h2.trans (hψ V.unop g).symm)

end HodgeAtoms
