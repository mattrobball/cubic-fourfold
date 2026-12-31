module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteAvoidance.Basic
public import StacksFrontier.AlgebraicGeometry.Constructions.GradedSectionRingMap
public import StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjUniversal
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import StacksFrontier.AlgebraicGeometry.SectionRingChartMap.Chart
import StacksFrontier.RingTheory.HomogeneousLocalization.AwayFlat
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import Mathlib.RingTheory.RingHom.FinitePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.nonvanishing_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.section_ring_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.genus_zero_section_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.away_presentation

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite DirectSum
open MonoidalCategory MvPolynomial HomogeneousLocalization
open TauCeti.AlgebraicGeometry
open Stacks.GradedSections Stacks.TensorPowers Stacks.AmpleFiniteAvoidance
open Stacks.AlgebraicGeometry.ProjChartFromRatios Stacks.AlgebraicGeometry.ProjChartRatioPullback
open Stacks.AlgebraicGeometry.GradedSectionRingMap

universe u

namespace HodgeAtoms

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

/-- A ring map with a finitely generated presentation is of finite presentation. -/
private theorem finitePresentation_of_eval₂Hom {R B : Type u} [CommRing R] [CommRing B]
    (ρ : R →+* B) {r : ℕ} (q : Fin r → B) (hs : Function.Surjective (eval₂Hom ρ q))
    (hk : (RingHom.ker (eval₂Hom ρ q)).FG) : ρ.FinitePresentation := by
  have h : (eval₂Hom ρ q).comp C = ρ := RingHom.ext fun c => eval₂Hom_C _ _ _
  have hC : (C : R →+* MvPolynomial (Fin r) R).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.2 inferInstance
  have := RingHom.FinitePresentation.comp_surjective hC hs hk
  rwa [h] at this

/-- The degree zero part of a localization of a graded algebra with flat graded pieces is flat,
read on any ring isomorphic to it. -/
private theorem flat_of_away_bijective {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] (G : ℕ → Submodule R A) [GradedAlgebra G] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜]
    (h : ∀ m, (G m).toAddSubgroup = 𝒜 m) (x : A) (hx : x ∈ 𝒜 1) (hflat : ∀ m, Module.Flat R (G m))
    (hφ : ∀ c : R, algebraMap R A c ∈ 𝒜 0)
    (χ : Away 𝒜 x →+* B) (hχ : Function.Bijective χ) (ρ : R →+* B)
    (hρ : ∀ c, χ (fromZeroRingHom 𝒜 _ ⟨algebraMap R A c, hφ c⟩) = ρ c) : ρ.Flat := by
  have hmem : ∀ m y, y ∈ G m ↔ y ∈ 𝒜 m := fun m y => by
    rw [← h m]
    rfl
  have hxG : x ∈ G 1 := (hmem 1 x).2 hx
  have hfl : Module.Flat R (Away G x) :=
    Stacks.HomogeneousLocalization.Away.flat_of_eventually_flat G hxG 0 fun n _ => hflat _
  let g : G →+*ᵍ 𝒜 := { RingHom.id A with map_mem := fun {i y} hy => (hmem i y).1 hy }
  let κ : Away G x →+* Away 𝒜 x :=
    HomogeneousLocalization.map g (P := Submonoid.powers x) (Q := Submonoid.powers x)
      (fun y hy => hy)
  have hval : ∀ z, (κ z).val = z.val := fun z => by
    refine (HomogeneousLocalization.val_map g _ z).trans ?_
    exact IsLocalization.map_id _ _
  have hκ : Function.Bijective κ := by
    refine ⟨fun z w hzw => val_injective _ ?_, fun w => ?_⟩
    · rw [← hval, ← hval, hzw]
    · obtain ⟨n, y, hy, rfl⟩ := Away.mk_surjective 𝒜 hx w
      refine ⟨Away.mk G hxG n y ((hmem _ _).2 hy), val_injective _ ?_⟩
      rw [hval, Away.val_mk, Away.val_mk]
  have hsmul : ∀ (c : R) (z : Away G x), χ (κ (c • z)) = ρ c * χ (κ z) := by
    intro c z
    rw [← hρ c, ← map_mul]
    congr 1
    apply val_injective
    rw [hval, val_mul, hval, val_smul]
    change _ = Localization.mk (algebraMap R A c) 1 * z.val
    rw [Localization.mk_one_eq_algebraMap, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
  letI := ρ.toAlgebra
  let e : Away G x →ₗ[R] B :=
    { toFun := fun z => χ (κ z)
      map_add' := fun z w => by rw [map_add, map_add]
      map_smul' := fun c z => hsmul c z }
  change Module.Flat R B
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective e (hχ.comp hκ)).symm

/-- The value at a degree one numerator of the first numerator map of the chart at `a`. -/
private theorem numMapR_one_of {X : Scheme.{u}} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (a u : powSections L 1) {V : X.Opens}
    (hV : V ≤ nvOpen L a) (y : Γ(X, V))
    (hy : y • Stacks.TensorPowerTrivialize.resTop (natTensorPow L 1)
        (Stacks.SectionProduct.globalSection X _ a) V =
      Stacks.TensorPowerTrivialize.resTop (natTensorPow L 1)
        (Stacks.SectionProduct.globalSection X _ u) V) :
    Stacks.SectionRingChartMap.numMapR L a hV 1 le_rfl
      (DirectSum.of (powSections L) 1 u) = y := by
  have hp : Stacks.SectionExtension.powSec L a 1 = a := by
    apply DirectSum.of_injective (β := powSections L) 1
    exact (show DirectSum.of (powSections L) 1 (Stacks.SectionExtension.powSec L a 1) =
        DirectSum.of (powSections L) 0 (Stacks.SectionExtension.powSec L a 0) *
          DirectSum.of (powSections L) 1 a from
        (DirectSum.of_mul_of (Stacks.SectionExtension.powSec L a 0) a).symm).trans
      (show (1 : sectionRing L) * DirectSum.of (powSections L) 1 a = _ from one_mul _)
  rw [Stacks.SectionRingChartMap.numMapR_def]
  refine (Stacks.SectionRingChartMap.ratioR_of L _ _ u).trans
    (Stacks.SectionRingChartMap.ratio_unique L _ _ u y ?_)
  exact hp.symm ▸ hy.symm

/-- The chart ring map at `a` sends `u / a` to the ratio of the two sections. -/
private theorem chartRingMap_ratio {X : Scheme.{u}} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (a u : powSections L 1) {V : X.Opens}
    (hV : V ≤ nvOpen L a) (y : Γ(X, V))
    (hy : y • Stacks.TensorPowerTrivialize.resTop (natTensorPow L 1)
        (Stacks.SectionProduct.globalSection X _ a) V =
      Stacks.TensorPowerTrivialize.resTop (natTensorPow L 1)
        (Stacks.SectionProduct.globalSection X _ u) V)
    (hu : DirectSum.of (powSections L) 1 u ∈ grading L (1 • 1)) :
    Stacks.SectionRingChartMap.chartRingMap L a hV
      (Away.mk (grading L) (Stacks.ExternalGrading.of_mem_summand 1 a) 1
        (DirectSum.of (powSections L) 1 u) hu) = y := by
  rw [Stacks.SectionRingChartMap.chartRingMap_mk, Stacks.SectionRingChartMap.chartFamily_apply,
    Stacks.SectionRingChartMap.numMapR_of_mul L a hV 1 le_rfl _
      (Stacks.ExternalGrading.of_mem_summand 1 u)]
  exact numMapR_one_of L a u hV y hy

/-- The chart ring map at `a` on a degree zero element `z` with `z a = u`. -/
private theorem chartRingMap_fromZero {X : Scheme.{u}} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (a u : powSections L 1) {V : X.Opens}
    (hV : V ≤ nvOpen L a) (y : Γ(X, V))
    (hy : y • Stacks.TensorPowerTrivialize.resTop (natTensorPow L 1)
        (Stacks.SectionProduct.globalSection X _ a) V =
      Stacks.TensorPowerTrivialize.resTop (natTensorPow L 1)
        (Stacks.SectionProduct.globalSection X _ u) V)
    (z : grading L 0)
    (hz : (z : sectionRing L) * DirectSum.of (powSections L) 1 a =
      DirectSum.of (powSections L) 1 u) :
    Stacks.SectionRingChartMap.chartRingMap L a hV (fromZeroRingHom (grading L) _ z) = y := by
  have h : fromZeroRingHom (grading L) (Submonoid.powers (DirectSum.of (powSections L) 1 a)) z =
      Away.mk (grading L) (Stacks.ExternalGrading.of_mem_summand 1 a) 0 z.1
        (by rw [zero_smul]; exact z.2) := by
    apply val_injective
    rw [Away.val_mk]
    change Localization.mk z.1 1 = _
    congr 1
  rw [h, Stacks.SectionRingChartMap.chartRingMap_mk, Stacks.SectionRingChartMap.chartFamily_apply,
    mul_comm, hz]
  exact numMapR_one_of L a u hV y hy

/-- On a genus zero prestable family over an affine base, with a line bundle of nonnegative degree
on every component and positive total degree, and a basis `b` of its global sections, the ring of
functions on the nonvanishing open of `b i` is generated over the base by the ratios of the basis
sections to `b i`. Their relations are those of the basis in the section ring together with
`X i = 1`, and the ring is flat and finitely presented over the base. The basis sections generate
the section ring over the base. -/
theorem genusZero_chart_ring {C : Scheme.{u}} {R : Type u} [CommRing R]
    (π : C ⟶ Spec (.of R)) [PrestableFamily π] (hgenus : Stack.GenusZero π)
    (L : InvertibleSheaf C) [Stacks.Ample.IsInvertibleModule C L.obj]
    (hnonneg : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (s : Spec (.of K) ⟶ Spec (.of R)),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)))
    (hpos : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of R)),
      letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (pullback.fst π s)).obj L))
    {r : ℕ} :
    letI : Module R Γ(L.obj, ⊤) :=
      Module.compHom _ ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom
    letI : Algebra R (sectionRing L.obj) :=
      ((degreeZeroHom L.obj).comp ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom).toAlgebra
    ∀ (b : Module.Basis (Fin r) R Γ(L.obj, ⊤)) (x : Fin r → sectionRing L.obj),
      (∀ j, x j = DirectSum.of (powSections L.obj) 1 (secOf L.obj
        ((Stacks.AlgebraicGeometry.MorphismToProjUniversal.unitorPow L.obj).inv.app ⊤ (b j)))) →
      ∀ (i : Fin r) (q : Fin r → Γ(C, L.obj.nonvanishingLocus (b i))),
        (∀ j, q j • (L.obj.presheaf.map (homOfLE le_top).op (b i) :
            Γ(L.obj, L.obj.nonvanishingLocus (b i))) =
          (L.obj.presheaf.map (homOfLE le_top).op (b j) :
            Γ(L.obj, L.obj.nonvanishingLocus (b i)))) →
        let ρ : R →+* Γ(C, L.obj.nonvanishingLocus (b i)) :=
          ((Scheme.ΓSpecIso (.of R)).inv ≫
            π.appLE ⊤ (L.obj.nonvanishingLocus (b i)) le_top).hom
        ρ.Flat ∧ ρ.FinitePresentation ∧ Function.Surjective (eval₂Hom ρ q) ∧
          RingHom.ker (eval₂Hom ρ q) =
            RingHom.ker (eval₂Hom (algebraMap R (sectionRing L.obj)) x) ⊔
              Ideal.span {X i - 1} ∧
          Function.Surjective (eval₂Hom (algebraMap R (sectionRing L.obj)) x) := by
  set ρ₀ : R →+* Γ(C, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom with hρ₀
  letI : Module R Γ(L.obj, ⊤) := Module.compHom _ ρ₀
  letI : Algebra R (sectionRing L.obj) := ((degreeZeroHom L.obj).comp ρ₀).toAlgebra
  intro b x hx i q hq ρ
  let θ := Stacks.AlgebraicGeometry.MorphismToProjUniversal.unitorPow L.obj
  let gs : powSections L.obj 1 → Γ(natTensorPow L.obj 1, ⊤) := fun u =>
    Stacks.SectionProduct.globalSection C (natTensorPow L.obj 1) u
  have hsg : ∀ u : powSections L.obj 1, secOf L.obj (gs u) = u := fun u =>
    AddEquiv.symm_apply_apply _ u
  have hgs : ∀ t : Γ(natTensorPow L.obj 1, ⊤), gs (secOf L.obj t) = t := fun t =>
    AddEquiv.apply_symm_apply _ t
  have hθ : ∀ w : Γ(L.obj, ⊤), θ.hom.app ⊤ (θ.inv.app ⊤ w) = w := fun w =>
    congrArg (fun k => (Scheme.Modules.Hom.app k ⊤) w) θ.inv_hom_id
  have hθ' : ∀ w : Γ(natTensorPow L.obj 1, ⊤), θ.inv.app ⊤ (θ.hom.app ⊤ w) = w := fun w =>
    congrArg (fun k => (Scheme.Modules.Hom.app k ⊤) w) θ.hom_inv_id
  let a : Fin r → powSections L.obj 1 := fun j => secOf L.obj (θ.inv.app ⊤ (b j))
  have hxa : ∀ j, x j = DirectSum.of (powSections L.obj) 1 (a j) := hx
  -- the degree one part of the section ring is the module of global sections
  let lin : Γ(L.obj, ⊤) →ₗ[R] sectionRing L.obj :=
    { toFun := fun w => DirectSum.of (powSections L.obj) 1 (secOf L.obj (θ.inv.app ⊤ w))
      map_add' := fun v w => by
        have h : secOf L.obj (θ.inv.app ⊤ (v + w)) =
            secOf L.obj (θ.inv.app ⊤ v) + secOf L.obj (θ.inv.app ⊤ w) := by
          rw [map_add]
          exact map_add (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv C
            (natTensorPow L.obj 1)).symm _ _
        rw [h, map_add]
      map_smul' := fun c w => by
        have h : θ.inv.app ⊤ (c • w) = ρ₀ c • θ.inv.app ⊤ w :=
          Scheme.Modules.Hom.app_smul θ.inv (ρ₀ c) w
        rw [h, ← degreeZeroHom_mul_of_secOf, RingHom.id_apply, Algebra.smul_def]
        rfl }
  have hlin : Function.Injective lin := by
    intro v w hvw
    have h := congrArg gs (DirectSum.of_injective (β := powSections L.obj) 1 hvw)
    rw [hgs, hgs] at h
    rw [← hθ v, ← hθ w, h]
  have hlinof : ∀ u : powSections L.obj 1,
      lin (θ.hom.app ⊤ (gs u)) = DirectSum.of (powSections L.obj) 1 u := fun u => by
    change DirectSum.of (powSections L.obj) 1 (secOf L.obj (θ.inv.app ⊤ (θ.hom.app ⊤ (gs u)))) = _
    rw [hθ', hsg]
  have hlinb : ∀ j, lin (b j) = x j := fun j => (hxa j).symm
  obtain ⟨G, hGA, hG, hfp, -, hpres⟩ :=
    genusZero_sectionRing_quadric_presentation π hgenus L hnonneg hpos
  have hrange : LinearMap.range lin = G 1 := by
    ext z
    have hz : z ∈ G 1 ↔ z ∈ grading L.obj 1 := by
      rw [← hG 1]
      rfl
    rw [hz]
    constructor
    · rintro ⟨w, rfl⟩
      exact Stacks.ExternalGrading.of_mem_summand _ _
    · intro h
      obtain ⟨u, rfl⟩ := Stacks.ExternalGrading.mem_summand_iff.1 h
      exact ⟨_, hlinof u⟩
  let b₁ : Module.Basis (Fin r) R (G 1) :=
    b.map ((LinearEquiv.ofInjective lin hlin).trans (LinearEquiv.ofEq _ _ hrange))
  have hb₁ : (fun j => ((b₁ j : G 1) : sectionRing L.obj)) = x := funext fun j => by
    rw [← hlinb]
    rfl
  obtain ⟨hsurj, -, hfg⟩ := hpres r b₁
  rw [hb₁] at hsurj hfg
  have hgen : ∀ u : powSections L.obj 1, DirectSum.of (powSections L.obj) 1 u ∈
      Submodule.span R (Set.range fun j => DirectSum.of (powSections L.obj) 1 (a j)) := by
    intro u
    have h : lin (θ.hom.app ⊤ (gs u)) ∈ Submodule.span R (Set.range (lin ∘ b)) := by
      rw [Set.range_comp, Submodule.span_image, b.span_eq]
      exact Submodule.mem_map_of_mem Submodule.mem_top
    rwa [hlinof] at h
  obtain ⟨-, hbij⟩ := genusZero_sectionRing_chart_bijective π hgenus L hnonneg a hgen
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C L.obj := L.property
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C (natTensorPow L.obj 1) :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C).prop_of_iso θ.symm L.property
  have hnv : nvOpen L.obj (a i) = L.obj.nonvanishingLocus (b i) := by
    unfold Stacks.AmpleFiniteAvoidance.nvOpen
    rw [nonvanishingOpen_eq_nonvanishingLocus]
    change (natTensorPow L.obj 1).nonvanishingLocus (gs (a i)) = _
    rw [hgs]
    exact Scheme.Modules.nonvanishingLocus_hom_app θ.symm (b i)
  have hV : L.obj.nonvanishingLocus (b i) ≤ nvOpen L.obj (a i) := hnv.ge
  have hχ : Function.Bijective (Stacks.SectionRingChartMap.chartRingMap L.obj (a i) hV) := by
    have key : ∀ (V : C.Opens) (h : V ≤ nvOpen L.obj (a i)), V = nvOpen L.obj (a i) →
        Function.Bijective (Stacks.SectionRingChartMap.chartRingMap L.obj (a i) h) := by
      intro V h e
      subst e
      exact hbij i
    exact key _ hV hnv.symm
  -- restriction of the sections of the first power
  have hres : ∀ (c : Γ(C, L.obj.nonvanishingLocus (b i))) (v w : Γ(L.obj, ⊤)),
      c • (L.obj.presheaf.map (homOfLE le_top).op v : Γ(L.obj, L.obj.nonvanishingLocus (b i))) =
        (L.obj.presheaf.map (homOfLE le_top).op w : Γ(L.obj, L.obj.nonvanishingLocus (b i))) →
      c • Stacks.TensorPowerTrivialize.resTop (natTensorPow L.obj 1) (θ.inv.app ⊤ v)
          (L.obj.nonvanishingLocus (b i)) =
        Stacks.TensorPowerTrivialize.resTop (natTensorPow L.obj 1) (θ.inv.app ⊤ w)
          (L.obj.nonvanishingLocus (b i)) := by
    intro c v w h
    have h1 := Stacks.SectionExtension.resTop_app_of_res_eq θ.inv
      (U := L.obj.nonvanishingLocus (b i)) c w v h.symm
    exact h1.symm
  have hfromZero : ∀ c : R, algebraMap R (sectionRing L.obj) c ∈ grading L.obj 0 := fun c =>
    Stacks.ExternalGrading.of_mem_summand 0 _
  have hχC : ∀ c : R, Stacks.SectionRingChartMap.chartRingMap L.obj (a i) hV
      (fromZeroRingHom (grading L.obj) _ ⟨algebraMap R (sectionRing L.obj) c, hfromZero c⟩) =
        ρ c := by
    intro c
    refine chartRingMap_fromZero L.obj (a i) (secOf L.obj (ρ₀ c • gs (a i))) hV (ρ c) ?_ _
      (degreeZeroHom_mul_of_secOf L.obj (ρ₀ c) 1 (gs (a i)) ▸ by rw [hsg]; rfl)
    have h1 : ρ c • Stacks.TensorPowerTrivialize.resTop (natTensorPow L.obj 1) (gs (a i))
          (L.obj.nonvanishingLocus (b i)) =
        Stacks.TensorPowerTrivialize.resTop (natTensorPow L.obj 1) (ρ₀ c • gs (a i))
          (L.obj.nonvanishingLocus (b i)) := by
      refine Eq.trans ?_ (Scheme.Modules.map_smul (natTensorPow L.obj 1) _ _ _).symm
      congr 1
    exact h1.trans (congrArg _ (hgs _).symm)
  have hχX : ∀ j, Stacks.SectionRingChartMap.chartRingMap L.obj (a i) hV
      (Away.mk (grading L.obj) (Stacks.ExternalGrading.of_mem_summand 1 (a i)) 1
        (DirectSum.of (powSections L.obj) 1 (a j))
        (by rw [one_smul]; exact Stacks.ExternalGrading.of_mem_summand 1 (a j))) = q j := by
    intro j
    refine chartRingMap_ratio L.obj (a i) (a j) hV (q j) ?_ _
    have h1 := hres (q j) (b i) (b j) (hq j)
    exact (congrArg _ (congrArg _ (hgs _))).trans (h1.trans (congrArg _ (hgs _).symm))
  have hxmem : ∀ j, x j ∈ grading L.obj 1 := fun j => by
    rw [hxa]
    exact Stacks.ExternalGrading.of_mem_summand _ _
  have hsurj' : Function.Surjective (eval₂Hom (algebraMap R (sectionRing L.obj)) x) := hsurj
  obtain ⟨ψ, hψC, hψX, hψs, hψk⟩ := exists_surjective_eval₂Hom_away_ker (grading L.obj)
    (algebraMap R (sectionRing L.obj)) hfromZero x hxmem hsurj' i
  have hxi : x i = DirectSum.of (powSections L.obj) 1 (a i) := hxa i
  have main : ∀ (χ : Away (grading L.obj) (x i) →+* Γ(C, L.obj.nonvanishingLocus (b i))),
      Function.Bijective χ →
      (∀ c, χ (fromZeroRingHom (grading L.obj) _ ⟨_, hfromZero c⟩) = ρ c) →
      (∀ j, χ (Away.mk (grading L.obj) (hxmem i) 1 (x j)
        (by rw [one_smul]; exact hxmem j)) = q j) →
      ρ.Flat ∧ ρ.FinitePresentation ∧ Function.Surjective (eval₂Hom ρ q) ∧
        RingHom.ker (eval₂Hom ρ q) =
          RingHom.ker (eval₂Hom (algebraMap R (sectionRing L.obj)) x) ⊔
            Ideal.span {X i - 1} ∧
        Function.Surjective (eval₂Hom (algebraMap R (sectionRing L.obj)) x) := by
    intro χ hχ h0 h1
    have hcomp : χ.comp ψ = eval₂Hom ρ q := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
      · rw [RingHom.comp_apply, hψC, eval₂Hom_C]
        exact h0 c
      · rw [RingHom.comp_apply, hψX, eval₂Hom_X']
        exact h1 j
    have hs : Function.Surjective (eval₂Hom ρ q) := by
      rw [← hcomp]
      exact hχ.2.comp hψs
    have hk : RingHom.ker (eval₂Hom ρ q) =
        RingHom.ker (eval₂Hom (algebraMap R (sectionRing L.obj)) x) ⊔ Ideal.span {X i - 1} := by
      rw [← hcomp, RingHom.ker_comp_of_injective ψ hχ.1, hψk]
    refine ⟨?_, ?_, hs, hk, hsurj'⟩
    · exact flat_of_away_bijective G (grading L.obj) hG (x i) (hxmem i)
        (fun m => by have := (hfp m).2; infer_instance) hfromZero χ hχ ρ h0
    · refine finitePresentation_of_eval₂Hom ρ q hs ?_
      rw [hk]
      exact Submodule.FG.sup hfg (Submodule.fg_span_singleton _)
  have key : ∀ (y : sectionRing L.obj), y = DirectSum.of (powSections L.obj) 1 (a i) →
      ∃ χ : Away (grading L.obj) y →+* Γ(C, L.obj.nonvanishingLocus (b i)),
        Function.Bijective χ ∧
        (∀ c, χ (fromZeroRingHom (grading L.obj) _ ⟨_, hfromZero c⟩) = ρ c) ∧
        ∀ (hy : y ∈ grading L.obj 1) j (hm), χ (Away.mk (grading L.obj) hy 1 (x j) hm) = q j := by
    intro y hy
    subst hy
    refine ⟨Stacks.SectionRingChartMap.chartRingMap L.obj (a i) hV, hχ, hχC, fun _ j hm => ?_⟩
    have h := hχX j
    simp only [← hxa j] at h
    exact h
  obtain ⟨χ, h1, h2, h3⟩ := key (x i) hxi
  exact main χ h1 h2 fun j => h3 _ j _

end HodgeAtoms
