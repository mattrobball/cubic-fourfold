module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteAvoidance.Basic
public import StacksFrontier.AlgebraicGeometry.Constructions.GradedSectionRingMap
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.AlgebraicGeometry.Normalization
import StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjRatios
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_acyclic_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_nonneg_globally_generated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.invertible_sheaf_invertible_module
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_base_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.quadric_generation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.section_powers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.section_pencil
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.section_pencil_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.section_ring_pullback

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite DirectSum
open MonoidalCategory
open TauCeti.AlgebraicGeometry
open Stacks.GradedSections Stacks.TensorPowers Stacks.AmpleFiniteAvoidance
open Stacks.AlgebraicGeometry.ProjChartFromRatios Stacks.AlgebraicGeometry.ProjChartRatioPullback
open Stacks.AlgebraicGeometry.GradedSectionRingMap
open scoped TensorProduct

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

/-- Over an affine base the section ring of a line bundle is a graded algebra over the base ring,
and its degree `m` part is the module of global sections of the `m`-th power. -/
theorem exists_gradedAlgebra_sectionRing {X : Scheme.{u}} {R : Type u} [CommRing R]
    (π : X ⟶ Spec (.of R)) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] :
    letI : Algebra R (sectionRing L) :=
      ((degreeZeroHom L).comp ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom).toAlgebra
    ∃ (G : ℕ → Submodule R (sectionRing L)) (_ : GradedAlgebra G),
      (∀ m, (G m).toAddSubgroup = grading L m) ∧
      ∀ m, letI : Module R Γ(natTensorPow L m, ⊤) :=
          Module.compHom _ ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom
        ∃ e : Γ(natTensorPow L m, ⊤) ≃ₗ[R] G m,
          ∀ x, (e x : sectionRing L) = DirectSum.of (powSections L) m (secOf L x) := by
  set ρ : R →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom with hρ
  letI : Algebra R (sectionRing L) := ((degreeZeroHom L).comp ρ).toAlgebra
  have halg : ∀ c : R, algebraMap R (sectionRing L) c = degreeZeroHom L (ρ c) := fun _ => rfl
  letI modR : ∀ m, Module R Γ(natTensorPow L m, ⊤) := fun m => Module.compHom _ ρ
  let lin : ∀ m, Γ(natTensorPow L m, ⊤) →ₗ[R] sectionRing L := fun m =>
    { toFun := fun x => DirectSum.of (powSections L) m (secOf L x)
      map_add' := fun x y => by
        have : secOf L (x + y) = secOf L x + secOf L y := map_add
          (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X (natTensorPow L m)).symm x y
        rw [this, map_add]
      map_smul' := fun c x => by
        show DirectSum.of (powSections L) m (secOf L (ρ c • x)) =
          c • DirectSum.of (powSections L) m (secOf L x)
        rw [Algebra.smul_def, halg, degreeZeroHom_mul_of_secOf] }
  have hsec : ∀ m (s : powSections L m),
      lin m (Stacks.SectionProduct.globalSection X (natTensorPow L m) s) =
        DirectSum.of (powSections L) m s := fun m s =>
    congrArg (DirectSum.of (powSections L) m) (AddEquiv.symm_apply_apply _ s)
  have hinj : ∀ m, Function.Injective (lin m) := fun m x y h => by
    have := DirectSum.of_injective (β := powSections L) m h
    exact (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X
      (natTensorPow L m)).symm.injective this
  let G : ℕ → Submodule R (sectionRing L) := fun m => LinearMap.range (lin m)
  have hG : ∀ m, (G m).toAddSubgroup = grading L m := by
    intro m
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨secOf L x, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, hsec m s⟩
  have hmem : ∀ m (a : sectionRing L), a ∈ G m ↔ a ∈ grading L m := fun m a => by
    rw [← hG]; rfl
  have hof : ∀ m (s : powSections L m), DirectSum.of (powSections L) m s ∈ G m := fun m s =>
    ⟨_, hsec m s⟩
  have hmon : SetLike.GradedMonoid G :=
    { one_mem := by
        rw [hmem]
        exact ⟨_, DirectSum.of_zero_one (powSections L)⟩
      mul_mem := fun i j a b ha hb => by
        obtain ⟨x, rfl⟩ := ha
        obtain ⟨y, rfl⟩ := hb
        change DirectSum.of (powSections L) i (secOf L x) *
          DirectSum.of (powSections L) j (secOf L y) ∈ G (i + j)
        rw [Stacks.SectionProduct.of_mul_of]
        exact hof _ _ }
  let dec : sectionRing L →+ ⨁ m, G m :=
    DirectSum.toAddMonoid fun m => (DirectSum.of (fun i => G i) m).comp
      (AddMonoidHom.mk' (fun s => (⟨DirectSum.of (powSections L) m s, hof m s⟩ : G m))
        fun s t => Subtype.ext (map_add (DirectSum.of (powSections L) m) s t))
  have hdec : ∀ m (s : powSections L m), dec (DirectSum.of (powSections L) m s) =
      DirectSum.of (fun i => G i) m ⟨DirectSum.of (powSections L) m s, hof m s⟩ := fun m s =>
    DirectSum.toAddMonoid_of _ m s
  have hleft : Function.LeftInverse (DirectSum.coeAddMonoidHom G) dec := by
    intro a
    induction a using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | of m s => rw [hdec, DirectSum.coeAddMonoidHom_of]
  have hright : Function.RightInverse (DirectSum.coeAddMonoidHom G) dec := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | of m y =>
      obtain ⟨y, x, rfl⟩ := y
      rw [DirectSum.coeAddMonoidHom_of]
      exact hdec m (secOf L x)
  let gr : GradedAlgebra G :=
    { hmon with
      decompose' := dec
      left_inv := hleft
      right_inv := hright }
  refine ⟨G, gr, hG, fun m => ⟨LinearEquiv.ofInjective (lin m) (hinj m), fun x => rfl⟩⟩

/-- On a genus zero prestable family over an affine base, the direct images of the powers of a line
bundle of nonnegative degree on every component are finite locally free and commute with every
base change. -/
theorem genusZero_natTensorPow_pushforward {C : Scheme.{u}} {R : Type u} [CommRing R]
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
    (m : ℕ) :
    ∃ N : InvertibleSheaf C, Nonempty (natTensorPow L.obj m ≅ N.obj) ∧
      LineBundleClass.mk N = LineBundleClass.mk L ^ m ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of R)),
        ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
          let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
          let ν := g.fromNormalization
          letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
          0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
            ((InvertibleSheaf.pullback (pullback.fst π s)).obj N))) ∧
      Scheme.Modules.isFiniteLocallyFree (Spec (.of R))
        ((Scheme.Modules.pushforward π).obj (natTensorPow L.obj m)) ∧
      (natTensorPow L.obj m).IsQuasicoherent ∧
      ∀ {T : Scheme.{u}} (g : T ⟶ Spec (.of R)),
        IsIso ((Scheme.Modules.pushforwardBaseChange (CommSq.mk
          (pullback.condition (f := π) (g := g)))).app (natTensorPow L.obj m)) := by
  obtain ⟨N, ⟨e⟩, hmk⟩ := exists_invertibleSheaf_natTensorPow L m
  have hN := componentDegree_nonneg_of_mk_eq_pow π L N m hmk hnonneg
  have hacy := Stack.genusZero_acyclic_pushforward π hgenus N hN
  have hqcN : N.obj.IsQuasicoherent := inferInstance
  have hqc : (natTensorPow L.obj m).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent C.ringCatSheaf).prop_of_iso e.symm hqcN
  have hfl : Scheme.Modules.isFiniteLocallyFree (Spec (.of R))
      ((Scheme.Modules.pushforward π).obj (natTensorPow L.obj m)) :=
    (Scheme.Modules.isFiniteLocallyFree (Spec (.of R))).prop_of_iso
      ((Scheme.Modules.pushforward π).mapIso e).symm hacy.1
  exact ⟨N, ⟨e⟩, hmk, hN, hfl, hqc, fun g => (NatTrans.isIso_app_iff_of_iso _ e).2 (hacy.2 g)⟩

/-- On a genus zero prestable curve over an algebraically closed field, the sections of the `m`-th
power of a line bundle of degree `d` have dimension `m d + 1`. -/
theorem genusZero_finrank_sections_natTensorPow {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [PrestableFamily p] (hgenus : Stack.GenusZero p)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (L₀ N : InvertibleSheaf X) (m : ℕ)
    (iso : natTensorPow L m ≅ N.obj)
    (hmk : LineBundleClass.mk N = LineBundleClass.mk L₀ ^ m)
    (hnonneg : ∀ (v : Set X) (hv : v ∈ irreducibleComponents X),
      let g := X.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ p⟩
      0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj N)) :
    letI : X.Over (Spec (.of K)) := ⟨p⟩
    letI : Module K Γ(natTensorPow L m, ⊤) :=
      Module.compHom _ ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom
    (Module.finrank K Γ(natTensorPow L m, ⊤) : ℤ) =
      (m : ℤ) * InvertibleSheaf.eulerDegree K L₀ + 1 := by
  letI : X.Over (Spec (.of K)) := ⟨p⟩
  letI : Module K Γ(natTensorPow L m, ⊤) :=
    Module.compHom _ ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom
  have : PrestableFamily (X ↘ Spec (.of K)) := inferInstanceAs (PrestableFamily p)
  have hdeg : InvertibleSheaf.eulerDegree K N = (m : ℤ) * InvertibleSheaf.eulerDegree K L₀ :=
    eulerDegree_of_mk_eq_pow_of_prestable K L₀ N m hmk
  have hcoh := (genusZeroCurve_cohomology_of_componentDegree_nonneg (K := K) (X := X)
    hgenus N hnonneg).2
  have hbr : ∀ a : K, Scheme.Modules.baseRingToGlobalSections K X a =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom a := by
    intro a
    have h := (Scheme.baseRingToStructurePresheaf_app_top K X).symm.trans
      (Scheme.baseRingToStructurePresheaf_app_eq_appLE K X ⊤)
    have h2 := congrArg (fun k => k.hom a) h
    refine h2.trans ?_
    change (p.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of K)).inv.hom a) =
      p.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom a)
    have h3 : p.appLE ⊤ ⊤ le_top = p.appTop := Scheme.Hom.appLE_eq_app p
    rw [h3]
  let ε : Γ(natTensorPow L m, ⊤) ≃ₗ[K] Γ(N.obj, ⊤) :=
    { toFun := fun w => iso.hom.app ⊤ w
      invFun := fun w => iso.inv.app ⊤ w
      left_inv := fun w => congrArg (fun k => (Scheme.Modules.Hom.app k ⊤) w) iso.hom_inv_id
      right_inv := fun w => congrArg (fun k => (Scheme.Modules.Hom.app k ⊤) w) iso.inv_hom_id
      map_add' := fun v w => map_add _ v w
      map_smul' := fun a w => by
        change iso.hom.app ⊤ (((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom a • w) =
          Scheme.Modules.baseRingToGlobalSections K X a • iso.hom.app ⊤ w
        rw [hbr]
        exact Scheme.Modules.Hom.app_smul _ _ _ }
  have h0 := (Scheme.Modules.cohomologyZeroBaseLinearEquiv K X N.obj).finrank_eq
  rw [ε.finrank_eq, ← h0, hcoh, hdeg]

/-- The quadric presentation of the section ring on one geometric fibre of a genus zero family: the
base change of a basis of the degree one part generates, with relations generated by quadrics. -/
theorem genusZero_sectionRing_quadric_fibre {C : Scheme.{u}} {R K : Type u} [CommRing R]
    [Field K] [IsAlgClosed K] [Algebra R K] (π : C ⟶ Spec (.of R)) [PrestableFamily π]
    (hgenus : Stack.GenusZero π) (L : InvertibleSheaf C)
    [Stacks.Ample.IsInvertibleModule C L.obj]
    (hnonneg : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (s : Spec (.of K) ⟶ Spec (.of R)),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)))
    (hpos : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (s : Spec (.of K) ⟶ Spec (.of R)),
      letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      1 ≤ InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (pullback.fst π s)).obj L))
    :
    letI : Algebra R (sectionRing L.obj) :=
      ((degreeZeroHom L.obj).comp ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom).toAlgebra
    ∀ (G : ℕ → Submodule R (sectionRing L.obj)) [GradedAlgebra G],
      (∀ m, (G m).toAddSubgroup = grading L.obj m) →
      ∀ (r : ℕ) (b : Module.Basis (Fin r) R (G 1)),
        let xK : Fin r → K ⊗[R] sectionRing L.obj :=
          fun i => (1 : K) ⊗ₜ[R] (b i : sectionRing L.obj)
        Function.Surjective (MvPolynomial.aeval (R := K) xK) ∧
        RingHom.ker (MvPolynomial.aeval (R := K) xK) = Ideal.span {q | q ∈
          MvPolynomial.homogeneousSubmodule (Fin r) K 2 ∧ MvPolynomial.aeval xK q = 0} := by
  set ρ : R →+* Γ(C, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom with hρ
  letI : Algebra R (sectionRing L.obj) := ((degreeZeroHom L.obj).comp ρ).toAlgebra
  intro G gr hG r b xK
  have : IsProper π := inferInstance
  set s : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K)) with hs
  set g := pullback.fst π s with hg
  set L' : InvertibleSheaf (pullback π s) := (InvertibleSheaf.pullback g).obj L with hL'
  have : PrestableFamily (pullback.snd π s) := inferInstance
  have hgK : Stack.GenusZero (pullback.snd π s) :=
    Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π s) hgenus
  letI : Stacks.Ample.IsInvertibleModule (pullback π s)
      ((Scheme.Modules.pullback g).obj L.obj) := invertibleSheaf_isInvertibleModule L'
  set M' : (pullback π s).Modules := (Scheme.Modules.pullback g).obj L.obj with hM'
  letI : Stacks.Ample.IsInvertibleModule (pullback π s) L'.obj :=
    invertibleSheaf_isInvertibleModule L'
  letI : Algebra K (sectionRing M') := ((degreeZeroHom M').comp
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (pullback.snd π s).appTop).hom).toAlgebra
  -- base change of the section ring
  have hpow := fun m => genusZero_natTensorPow_pushforward π hgenus L hnonneg m
  have : ∀ m, (natTensorPow L.obj m).IsQuasicoherent := fun m => by
    obtain ⟨_, -, -, -, -, h, -⟩ := hpow m
    exact h
  have hbc : ∀ m, IsIso ((Scheme.Modules.pushforwardBaseChange (CommSq.mk
      (pullback.condition (f := π) (g := s)))).app (natTensorPow L.obj m)) := fun m => by
    obtain ⟨_, -, -, -, -, -, h⟩ := hpow m
    exact h s
  obtain ⟨e, he⟩ : ∃ e : K ⊗[R] sectionRing L.obj ≃ₐ[K] sectionRing M',
      ∀ (m : ℕ) (w : Γ(natTensorPow L.obj m, ⊤)),
        e (1 ⊗ₜ DirectSum.of (powSections L.obj) m (secOf L.obj w)) =
          DirectSum.of (powSections M') m (secOf M' (pullSection g L.obj m w)) :=
    exists_algEquiv_sectionRing_baseChange π L.obj hbc
  obtain ⟨G', gr', hG', hGe'⟩ := exists_gradedAlgebra_sectionRing (pullback.snd π s) M'
  -- the degree of `L'` and the dimensions of the graded pieces
  letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
  set d : ℤ := InvertibleSheaf.eulerDegree K L' with hd
  have hd1 : 1 ≤ d := hpos K s
  have hdim : ∀ m, Module.finrank K (G' m) = m * d.toNat + 1 := by
    intro m
    letI : Module K Γ(natTensorPow M' m, ⊤) := Module.compHom _
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (pullback.snd π s).appTop).hom
    obtain ⟨eG, -⟩ := hGe' m
    obtain ⟨N, ⟨eN⟩, hmk, hN, -⟩ := hpow m
    have hmk' : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj N) =
        LineBundleClass.mk L' ^ m := by
      have h := congrArg (LineBundleClass.pullbackHom g) hmk
      rw [map_pow] at h
      simpa only [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk] using h
    have h1 := genusZero_finrank_sections_natTensorPow (pullback.snd π s) hgK M' L'
      ((InvertibleSheaf.pullback g).obj N) m
      (pullbackNatTensorPowIso g L.obj m ≪≫ (Scheme.Modules.pullback g).mapIso eN) hmk' (hN K s)
    have h2 : (Module.finrank K (G' m) : ℤ) = (m : ℤ) * d + 1 := by
      rw [← eG.finrank_eq]
      exact h1
    have h3 : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
    rw [← h3] at h2
    exact_mod_cast h2
  -- the pencil
  have hgen : L'.IsGloballyGenerated := by
    have : PrestableFamily (pullback π s ↘ Spec (.of K)) :=
      inferInstanceAs (PrestableFamily (pullback.snd π s))
    have : Epi ((Scheme.Modules.pullbackPushforwardAdjunction
        (pullback.snd π s)).counit.app L'.obj) :=
      genusZero_nonneg_globallyGenerated (K := K) (X := pullback π s) hgK L' (hnonneg K s)
    exact isGloballyGenerated_of_epi_counit (pullback.snd π s) L'
  obtain ⟨s0, s1, hcover⟩ := exists_powSections_nvOpen_sup_eq_top (pullback.snd π s) L' hgen
  obtain ⟨hreg, hsyz⟩ := sectionRing_pencil M' s0 s1 hcover
  have hmem : ∀ m (a : sectionRing M'), a ∈ G' m ↔ a ∈ grading M' m := fun m a => by
    rw [← hG']; rfl
  have hmemG : ∀ m (a : sectionRing L.obj), a ∈ G m ↔ a ∈ grading L.obj m := fun m a => by
    rw [← hG]; rfl
  -- the images of the basis
  set x' : Fin r → sectionRing M' := fun i => e (xK i) with hx'
  have hof : ∀ (m : ℕ) (t : powSections L.obj m),
      e (1 ⊗ₜ DirectSum.of (powSections L.obj) m t) ∈ G' m := by
    intro m t
    have ht : secOf L.obj (Stacks.SectionProduct.globalSection C (natTensorPow L.obj m) t) = t :=
      AddEquiv.symm_apply_apply _ _
    rw [← ht, he, hmem]
    exact ⟨_, rfl⟩
  have hx'mem : ∀ i, x' i ∈ G' 1 := by
    intro i
    obtain ⟨t, ht⟩ : (b i : sectionRing L.obj) ∈ grading L.obj 1 := (hmemG 1 _).1 (b i).2
    change e (1 ⊗ₜ (b i : sectionRing L.obj)) ∈ G' 1
    rw [← ht]
    exact hof 1 t
  have hli : LinearIndependent K x' := by
    let ret : sectionRing L.obj →ₗ[R] G 1 :=
      (DirectSum.component R ℕ (fun i => G i) 1).comp (DirectSum.decomposeLinearEquiv G).toLinearMap
    have hret : ret.comp (G 1).subtype = LinearMap.id := by
      refine LinearMap.ext fun y => ?_
      change (DirectSum.decompose G (y : sectionRing L.obj)) 1 = y
      exact Subtype.ext (DirectSum.decompose_of_mem_same G y.2)
    have hinj : Function.Injective ((G 1).subtype.baseChange K) := by
      refine Function.LeftInverse.injective (g := ret.baseChange K) fun z => ?_
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hret, LinearMap.baseChange_id,
        LinearMap.id_apply]
    have h := (b.baseChange K).linearIndependent.map'
      (e.toLinearEquiv.toLinearMap.comp ((G 1).subtype.baseChange K))
      (LinearMap.ker_eq_bot.2 (e.injective.comp hinj))
    have hfun : (fun i => (e.toLinearEquiv.toLinearMap.comp ((G 1).subtype.baseChange K))
        (b.baseChange K i)) = x' := by
      funext i
      rw [Module.Basis.baseChange_apply]
      rfl
    rw [← hfun]
    exact h
  have hspan : Submodule.span K (Set.range x') = G' 1 := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun w hw => ?_
    · rintro _ ⟨i, rfl⟩
      exact hx'mem i
    have hx1 : ∀ y ∈ G 1, e (1 ⊗ₜ y) ∈ Submodule.span K (Set.range x') := by
      intro y hy
      have hy' : (⟨y, hy⟩ : G 1) ∈ Submodule.span R (Set.range b) := by
        rw [b.span_eq]
        exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun R |>.1 hy'
      have hsum : y = ∑ i, c i • (b i : sectionRing L.obj) := by
        have := congrArg (G 1).subtype hc
        simpa [map_sum] using this.symm
      rw [hsum, TensorProduct.tmul_sum, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [TensorProduct.tmul_smul, ← algebraMap_smul K (c i), map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hproj : ∀ z : K ⊗[R] sectionRing L.obj,
        ((DirectSum.decompose G' (e z)) 1 : sectionRing M') ∈
          Submodule.span K (Set.range x') := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add u v hu hv =>
        rw [map_add, DirectSum.decompose_add]
        exact Submodule.add_mem _ hu hv
      | tmul a y =>
        induction y using DirectSum.induction_on with
        | zero =>
          rw [TensorProduct.tmul_zero, map_zero, DirectSum.decompose_zero]
          exact Submodule.zero_mem _
        | add u v hu hv =>
          rw [TensorProduct.tmul_add, map_add, DirectSum.decompose_add]
          exact Submodule.add_mem _ hu hv
        | of m t =>
          have ha : a ⊗ₜ[R] DirectSum.of (powSections L.obj) m t =
              a • ((1 : K) ⊗ₜ[R] DirectSum.of (powSections L.obj) m t) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [ha, map_smul]
          have hm := Submodule.smul_mem (G' m) a (hof m t)
          by_cases h1 : m = 1
          · subst h1
            rw [DirectSum.decompose_of_mem_same G' hm]
            exact Submodule.smul_mem _ _ (hx1 _ ((hmemG 1 _).2 ⟨t, rfl⟩))
          · rw [DirectSum.decompose_of_mem_ne G' hm h1]
            exact Submodule.zero_mem _
    have := hproj (e.symm w)
    rwa [e.apply_symm_apply, DirectSum.decompose_of_mem_same G' hw] at this
  have hquad := Stack.quadric_generation_of_pencil G' d.toNat (by omega) hdim
    (DirectSum.of (powSections M') 1 s0) (DirectSum.of (powSections M') 1 s1)
    ((hmem 1 _).2 ⟨s0, rfl⟩) ((hmem 1 _).2 ⟨s1, rfl⟩)
    (fun m c hc => hreg m c ((hmem m c).1 hc))
    (fun m a ha c hc h => by
      obtain ⟨z, hz, h1, h2⟩ := hsyz m a ((hmem _ a).1 ha) c ((hmem _ c).1 hc) h
      exact ⟨z, (hmem m z).2 hz, h1, h2⟩)
    x' hx'mem hli hspan
  have hcomp : ∀ q : MvPolynomial (Fin r) K,
      MvPolynomial.aeval (R := K) x' q = e (MvPolynomial.aeval (R := K) xK q) := by
    intro q
    have : (e : K ⊗[R] sectionRing L.obj →ₐ[K] sectionRing M').comp
        (MvPolynomial.aeval xK) = MvPolynomial.aeval x' := by
      rw [MvPolynomial.comp_aeval]
      rfl
    rw [← this]
    rfl
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hquad.1 (e z)
    exact ⟨q, e.injective (by rw [← hcomp]; exact hq)⟩
  · have h0 : ∀ q : MvPolynomial (Fin r) K,
        MvPolynomial.aeval (R := K) x' q = 0 ↔ MvPolynomial.aeval (R := K) xK q = 0 := by
      intro q
      rw [hcomp]
      exact map_eq_zero_iff e e.injective
    have hker : RingHom.ker (MvPolynomial.aeval (R := K) xK) =
        RingHom.ker (MvPolynomial.aeval (R := K) x') := by
      ext q
      simp only [RingHom.mem_ker, h0]
    rw [hker, hquad.2]
    simp only [h0]

/-- On a genus zero prestable family over an affine base, the section ring of a line bundle of
nonnegative degree on every component and positive total degree on every geometric fibre is
generated by any basis of its degree one part, with relations generated by quadrics. -/
theorem genusZero_sectionRing_quadric_presentation {C : Scheme.{u}} {R : Type u} [CommRing R]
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
    (hpos : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (s : Spec (.of K) ⟶ Spec (.of R)),
      letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      1 ≤ InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (pullback.fst π s)).obj L))
    :
    letI : Algebra R (sectionRing L.obj) :=
      ((degreeZeroHom L.obj).comp ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom).toAlgebra
    ∃ (G : ℕ → Submodule R (sectionRing L.obj)) (_ : GradedAlgebra G),
      (∀ m, (G m).toAddSubgroup = grading L.obj m) ∧
      (∀ m, Module.Finite R (G m) ∧ Module.Projective R (G m)) ∧
      (∀ a ∈ G 0, ∃ c : R, algebraMap R (sectionRing L.obj) c = a) ∧
      ∀ (r : ℕ) (b : Module.Basis (Fin r) R (G 1)),
        let x : Fin r → sectionRing L.obj := fun i => (b i : sectionRing L.obj)
        Function.Surjective (MvPolynomial.aeval (R := R) x) ∧
        RingHom.ker (MvPolynomial.aeval (R := R) x) = Ideal.span {q | q ∈
          MvPolynomial.homogeneousSubmodule (Fin r) R 2 ∧ MvPolynomial.aeval x q = 0} ∧
        (RingHom.ker (MvPolynomial.aeval (R := R) x)).FG := by
  set ρ : R →+* Γ(C, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom with hρ
  letI : Algebra R (sectionRing L.obj) := ((degreeZeroHom L.obj).comp ρ).toAlgebra
  obtain ⟨G, gr, hG, hGe⟩ := exists_gradedAlgebra_sectionRing π L.obj
  have hfp : ∀ m, Module.Finite R (G m) ∧ Module.Projective R (G m) := by
    intro m
    letI : Module R Γ(natTensorPow L.obj m, ⊤) := Module.compHom _ ρ
    obtain ⟨e, -⟩ := hGe m
    obtain ⟨_, -, -, -, hfl, hqc, -⟩ :=
      genusZero_natTensorPow_pushforward π hgenus L hnonneg m
    have : IsProper π := inferInstance
    have h := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ
      (R := .of R) ⟨_, hfl⟩
    let ε : moduleSpecΓFunctor.obj
          ((Scheme.Modules.pushforward π).obj (natTensorPow L.obj m)) ≃ₗ[R]
        Γ(natTensorPow L.obj m, ⊤) :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => by with_unfolding_all rfl }
    have h1 : Module.Finite R _ := h.1
    have h2 : Module.Projective R _ := h.2
    exact ⟨Module.Finite.equiv (ε.trans e), Module.Projective.of_equiv (ε.trans e)⟩
  have hzero : ∀ a ∈ G 0, ∃ c : R, algebraMap R (sectionRing L.obj) c = a := by
    intro a ha
    have ha' : a ∈ grading L.obj 0 := by rw [← hG]; exact ha
    obtain ⟨s, rfl⟩ := ha'
    have hiso := isIso_app_of_genusZero π hgenus ⊤
    have hsurj : Function.Surjective ρ := by
      have : IsIso π.appTop := hiso
      exact (ConcreteCategory.bijective_of_isIso
        ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop)).2
    obtain ⟨c, hc⟩ := hsurj (Stacks.SectionRingGeometric.unitScalarEquiv C s)
    refine ⟨c, ?_⟩
    change degreeZeroHom L.obj (ρ c) = DirectSum.of (powSections L.obj) 0 s
    rw [hc, degreeZeroHom_apply]
    exact congrArg (DirectSum.of (powSections L.obj) 0) (Equiv.symm_apply_apply _ s)
  refine ⟨G, gr, hG, hfp, hzero, fun r b => ?_⟩
  intro x
  exact Stack.quadric_generation_family G (fun m => (hfp m).1) (fun m => (hfp m).2) x
    (fun i => (b i).2) fun p => genusZero_sectionRing_quadric_fibre
      (K := AlgebraicClosure p.asIdeal.ResidueField) π hgenus L hnonneg hpos G hG r b

end HodgeAtoms
