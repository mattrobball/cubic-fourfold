module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.module_sheaf_exact
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.globalize_model
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.restrict_model_primitive
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.local_solvability.chart_transport
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.holomorphic_augmentation
public import HodgeConjecture.Mathlib.Topology.Sheaves.StalkExact
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.CategoryTheory.FintypeCat

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower

set_option maxHeartbeats 1000000 in
/-- Alternating evaluation augments the smooth Dolbeault complex in complex-vector-space
sheaves, and exactness also holds after forgetting scalars. In positive degrees the assertion
on sections is local at each point. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness"]
theorem HodgeAtoms.localDolbeaultExactness
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] :
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let forgetScalars := forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}
    letI : (sheafCompose J forgetScalars).PreservesZeroMorphisms := ⟨fun _ _ => by ext; rfl⟩
    let I := sheafCompose J forgetScalars
    let F := (SheafOfModules.toSheaf _).obj (HodgeAtoms.holomorphicFormSheaf n p Y)
    let B := HodgeAtoms.holomorphicExteriorCotangentBundle n p
      (E := Fin n → ℂ) (by simp) Y
    let Z := B.1
    letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin n → ℂ)) ω := ⟨B.2.1⟩
    let G := TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ)
      (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber
    let D := HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) Y p
    let L := ((sheafCompose J forgetScalars).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      D
    ∃ e : F ⟶ L.X 0,
      (∀ (U : Opens Y) (s : F.obj.obj (op U)) (x : U) (v : Fin p → (Fin n → ℂ)),
        ((e.hom.app (op U) s).val.val x v) =
          (HodgeAtoms.exteriorCotangentToAlternating (E := Fin n → ℂ) p
            (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
              (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s x)) v) ∧
      Mono e ∧
      (∃ h : e ≫ L.d 0 1 = 0, (ShortComplex.mk e (L.d 0 1) h).Exact) ∧
      (∀ (U : Opens Y) (α : (L.X 0).obj.obj (op U)),
        (L.d 0 1).hom.app (op U) α = 0 ↔ ∃ s, e.hom.app (op U) s = α) ∧
      (∀ (r : ℕ) (U : Opens Y) (y : Y), y ∈ U →
        ∀ α : (L.X (r + 1)).obj.obj (op U),
          (L.d (r + 1) (r + 2)).hom.app (op U) α = 0 →
          ∃ (V : Opens Y) (hVU : V ≤ U), y ∈ V ∧
            ∃ β : (L.X r).obj.obj (op V),
              (L.d r (r + 1)).hom.app (op V) β =
                (L.X (r + 1)).obj.map (homOfLE hVU).op α) ∧
      (∀ r, L.ExactAt (r + 1)) ∧
      (∃ φ : F ≅ I.obj G, ∃ eᵥ : G ⟶ D.X 0,
        e = φ.hom ≫ I.map eᵥ ∧
        ((∀ (U : Opens Y) (s : G.obj.obj (op U)) (x : U) (v : Fin p → (Fin n → ℂ)),
          ((eᵥ.hom.app (op U) s).val.val x v) =
            (HodgeAtoms.exteriorCotangentToAlternating (E := Fin n → ℂ) p
              (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
                (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s x)) v) ∧
        Mono eᵥ ∧
        (∃ h : eᵥ ≫ D.d 0 1 = 0, (ShortComplex.mk eᵥ (D.d 0 1) h).Exact) ∧
        (∀ r, D.ExactAt (r + 1)))) := by
  intro J forgetScalars I F B Z G D L
  have : I.PreservesZeroMorphisms := ⟨fun _ _ => by ext; rfl⟩
  obtain ⟨eᵥ, heval, hinj, hker⟩ := HodgeAtoms.dolbeaultHolomorphicAugmentation n p Y
  have hsolve : ∀ (r : ℕ) (U : Opens Y) (y : Y), y ∈ U →
      ∀ α : (D.X (r + 1)).obj.obj (op U),
        (D.d (r + 1) (r + 2)).hom.app (op U) α = 0 →
        ∃ (V : Opens Y) (hVU : V ≤ U), y ∈ V ∧
          ∃ β : (D.X r).obj.obj (op V),
            (D.d r (r + 1)).hom.app (op V) β = (D.X (r + 1)).obj.map (homOfLE hVU).op α :=
    by
      intro r U y hy α hα
      refine HodgeAtoms.dolbeaultLocalSolvabilityFromModel (Fin n → ℂ) p r Y U y hy α hα ?_
      intro W z hz γ hγ
      obtain ⟨R, ρ, hRW, η, hρ, hη, hagree, hclosed⟩ :=
        HodgeAtoms.dolbeaultLocalExactness_globalizeModel n p r W z hz γ hγ
      obtain ⟨f, hf, hdf⟩ :=
        hη.exists_delBar_eq_of_polydisc_of_lt (fun i => (hρ i).2) hclosed
      let V : Opens (Fin n → ℂ) :=
        ⟨Set.univ.pi (fun i => Metric.ball (z i) (ρ i)),
          isOpen_set_pi Set.finite_univ (fun _ _ => Metric.isOpen_ball)⟩
      have hVR : (V : Set (Fin n → ℂ)) ⊆
          (Set.univ.pi fun i => Metric.ball (z i) (R i)) :=
        Set.pi_mono (fun i _ => Metric.ball_subset_ball (hρ i).2.le)
      have hVW : V ≤ W := fun _ hx => hRW (hVR hx)
      refine ⟨V, hVW, ?_, ?_⟩
      · exact Set.mem_pi.mpr (fun i _ => Metric.mem_ball_self (hρ i).1)
      · obtain ⟨β, _, hβ⟩ :=
          HodgeAtoms.dolbeaultLocalExactness_restrictModelPrimitive n p r W γ V hVW f hf
            (fun x => (hdf x x.property).trans (hagree x (hVR x.property)))
        exact ⟨β, hβ⟩
  have habExact : ∀ S : ShortComplex (Sheaf J AddCommGrpCat.{0}),
      (∀ (x : Y) (U : Opens Y) (_ : x ∈ U) (s : S.X₂.obj.obj (op U)),
        S.g.hom.app (op U) s = 0 →
          ∃ (V : Opens Y) (_ : x ∈ V) (i : V ⟶ U) (t : S.X₁.obj.obj (op V)),
            S.f.hom.app (op V) t = S.X₂.obj.map i.op s) → S.Exact := by
    intro S hl
    refine (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (X := TopCat.of Y) S).2 fun x => ?_
    exact TopCat.Presheaf.stalkExact_of_locallyPrimitive
      (ShortComplex.mk (C := TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of Y))
        S.f.hom S.g.hom (congrArg (fun ψ : S.X₁ ⟶ S.X₃ => ψ.hom) S.zero)) hl x
  let φ : F ≅ I.obj G :=
    (fullyFaithfulSheafToPresheaf J AddCommGrpCat.{0}).preimageIso
      (NatIso.ofComponents (fun U => Iso.refl _) (fun _ => rfl))
  have hv : eᵥ ≫ D.d 0 1 = 0 := by
    ext U s
    exact (hker U.unop _).2 ⟨s, rfl⟩
  have hLd : ∀ i j, L.d i j = I.map (D.d i j) := fun _ _ => rfl
  have hcomp : (φ.hom ≫ I.map eᵥ) ≫ L.d 0 1 = 0 := by
    rw [hLd, Category.assoc, ← I.map_comp, hv, I.map_zero, Limits.comp_zero]
  have hmonoV : Mono eᵥ := by
    have : ∀ U, Mono (eᵥ.hom.app U) := fun U =>
      (ModuleCat.mono_iff_injective _).2 (hinj U.unop)
    have : Mono eᵥ.hom := NatTrans.mono_of_mono_app _
    exact Sheaf.Hom.mono_of_presheaf_mono J _ eᵥ
  have hmonoE : Mono (φ.hom ≫ I.map eᵥ) := by
    have : ∀ U, Mono ((φ.hom ≫ I.map eᵥ).hom.app U) := fun U =>
      (AddCommGrpCat.mono_iff_injective _).2 (hinj U.unop)
    have : Mono (φ.hom ≫ I.map eᵥ).hom := NatTrans.mono_of_mono_app _
    exact Sheaf.Hom.mono_of_presheaf_mono J _ _
  refine ⟨φ.hom ≫ I.map eᵥ, fun U s x v => heval U s x v, hmonoE,
    ⟨hcomp, habExact _ fun x U hx s hs => ?_⟩, fun U α => hker U α,
    fun r U y hy α hα => hsolve r U y hy α hα, fun r => ?_, φ, eᵥ, rfl, heval, hmonoV,
    ⟨hv, HodgeAtoms.moduleSheafExactOfLocalLift _ fun x U hx s hs => ?_⟩, fun r => ?_⟩
  · obtain ⟨t, ht⟩ := (hker U s).1 hs
    refine ⟨U, hx, 𝟙 U, t, ?_⟩
    rw [show (𝟙 U : U ⟶ U).op = 𝟙 (op U) from rfl, CategoryTheory.Functor.map_id]
    exact ht
  · rw [HomologicalComplex.exactAt_iff' L r (r + 1) (r + 2) (by simp) (by simp)]
    refine habExact _ fun x U hx s hs => ?_
    obtain ⟨V, hVU, hxV, β, hβ⟩ := hsolve r U x hx s hs
    exact ⟨V, hxV, homOfLE hVU, β, hβ⟩
  · obtain ⟨t, ht⟩ := (hker U s).1 hs
    refine ⟨U, hx, 𝟙 U, t, ?_⟩
    rw [show (𝟙 U : U ⟶ U).op = 𝟙 (op U) from rfl, CategoryTheory.Functor.map_id]
    exact ht
  · rw [HomologicalComplex.exactAt_iff' D r (r + 1) (r + 2) (by simp) (by simp)]
    refine HodgeAtoms.moduleSheafExactOfLocalLift _ fun x U hx s hs => ?_
    obtain ⟨V, hVU, hxV, β, hβ⟩ := hsolve r U x hx s hs
    exact ⟨V, hxV, homOfLE hVU, β, hβ⟩
