module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_projective_resolution_cutoff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_stack_finite_locally_free_of_affine_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_affine_chart_local_generators
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.associated_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_sections_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_free_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.cokernel_is_quasicoherent_over_affine_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Over
import TauCeti.CategoryTheory.Sites.Over.Basic
import Oka.RingTheory.Finiteness.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFreeLocal
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CokernelFinitePresentation
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafifiedDirectSum
import StacksFrontier.AlgebraicGeometry.RestrictionExact.OverExact
import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafSections.KernelSections
import StacksFrontier.AlgebraicGeometry.Simplicial.QuasicoherentCartesian.CocontinuousUnit
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentFromCoherence
import StacksFrontier.Algebra.Module.FinitePresentation.PiDescent
import StacksFrontier.RingTheory.LocalProperties.Projective
import StacksFrontier.RingTheory.Flat.FaithfullyFlat.Descent
import StacksFrontier.RingTheory.Localization.PiOfSubmonoids
import StacksFrontier.RingTheory.Module.LocallyFree.FiniteProjective
import StacksFrontier.AlgebraicGeometry.TwistBaseChange.DegreewiseIso
import Mathlib.RingTheory.RingHom.FaithfullyFlat

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct IsMulCommutative BigOperators

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Over an affine étale object of a Deligne–Mumford stack, the sections of a finite locally
free module over the commutative-ring structure sheaf are finitely generated projective. -/
theorem etaleAffineSectionsFiniteProjectiveCommRing
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (H : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hH : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) H)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hV : IsAffineEtaleObject V) :
    Module.Finite ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V))
        (H.val.obj (op V)) ∧
      Module.Projective ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V))
        (H.val.obj (op V)) := by
  classical
  let O := (structureSheafCommRing X.toSchPseudofunctor).obj
  let A := O.obj (op V)
  let M := H.val.obj (op V)
  obtain ⟨n, W, f, hff, hW⟩ := etaleAffineFreeRefinement hX hH V hV
  let B : Fin n → Type (u + 1) := fun i => O.obj (op (W i))
  let N : Fin n → Type (u + 1) := fun i => H.val.obj (op (W i))
  letI : ∀ i, CommRing (B i) := fun i => inferInstance
  letI : ∀ i, AddCommGroup (N i) := fun i => inferInstance
  letI : ∀ i, Module (B i) (N i) := fun i => inferInstance
  letI : ∀ i, Algebra A (B i) := fun i => (O.map (f i).op).hom.toAlgebra
  letI : ∀ i, Module A (N i) := fun i => Module.compHom _ (O.map (f i).op).hom
  haveI : ∀ i, IsScalarTower A (B i) (N i) := fun i =>
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI hff' : Module.FaithfullyFlat A (∀ i, B i) :=
    RingHom.faithfullyFlat_algebraMap_iff.mp hff
  haveI hHq : H.IsQuasicoherent := by
    haveI : H.IsLocallyFree := hH.1
    infer_instance
  haveI hHfin : H.IsFinitePresentation := hH.2
  let g : ∀ i, H.val.obj (op V) →ₗ[A] N i := fun i => (H.val.map (f i).op).hom
  have hg : ∀ i, IsBaseChange (B i) (g i) := fun i =>
    etaleAffineSectionsBaseChange hX (H := H) hHq hV (hW i).1 (f i)
  have hbase := Stacks.isBaseChange_pi_of_forall_isBaseChange (B := B) g hg
  haveI : ∀ i, Module.Finite (B i) (N i) := fun i => (hW i).2.1
  haveI : ∀ i, Module.Free (B i) (N i) := fun i => (hW i).2.2
  haveI : ∀ i, Module.Projective (B i) (N i) := fun i =>
    Module.Projective.of_basis (Module.Free.chooseBasis (B i) (N i))
  haveI : ∀ i, Module.FinitePresentation (B i) (N i) := fun i =>
    Module.finitePresentation_of_projective (B i) (N i)
  haveI : Module.FinitePresentation (∀ i, B i) (∀ i, N i) :=
    Stacks.Module.FinitePresentation.pi_of_forall B N
  haveI : Module.Projective (∀ i, B i) (∀ i, N i) :=
    Stacks.Module.Projective.pi B N
  haveI : Module.FinitePresentation A M :=
    Stacks.Module.FinitePresentation.of_isBaseChange_of_faithfullyFlat (LinearMap.pi g) hbase
  haveI : Module.Projective A M :=
    Stacks.Module.Projective.of_finite_of_isBaseChange_of_faithfullyFlat (LinearMap.pi g) hbase
  exact ⟨inferInstanceAs (Module.Finite A M), inferInstanceAs (Module.Projective A M)⟩

/-- Over an affine étale object, the sections of a finite locally free module over the
ring-valued structure sheaf are finitely generated projective. -/
theorem sections_finiteProjective_of_isFiniteLocallyFree
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (hF : SheafOfModules.isFiniteLocallyFree (structureSheaf X.toSchPseudofunctor) F)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hV : IsAffineEtaleObject V) :
    Module.Finite ((structureSheaf X.toSchPseudofunctor).obj.obj (op V))
        (F.val.obj (op V)) ∧
      Module.Projective ((structureSheaf X.toSchPseudofunctor).obj.obj (op V))
        (F.val.obj (op V)) := by
  classical
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  let γ := structureSheafComparison X
  let H : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) :=
    (SheafOfModules.restrictScalars γ.hom).obj F
  have hH : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) H :=
    restrictScalarsIso_isFiniteLocallyFree γ F hF
  have hsec := etaleAffineSectionsFiniteProjectiveCommRing hX H hH V hV
  let i := (sheafToPresheaf _ _).mapIso γ
  let e : ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V)) ≃+*
      ((structureSheaf X.toSchPseudofunctor).obj.obj (op V)) :=
    (i.app (op V)).ringCatIsoToRingEquiv
  haveI hcommO : IsMulCommutative
      ((structureSheaf X.toSchPseudofunctor).obj.obj (op V)) :=
    assocSec_sectionsCommutative X.toSchPseudofunctor (Over.mk (𝟙 V))
  let N := F.val.obj (op V)
  letI : Module ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V)) N :=
    Module.compHom N e.toRingHom
  have hFinN : Module.Finite
      ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V)) N := hsec.1
  have hProjN : Module.Projective
      ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V)) N := hsec.2
  have hsmul : ∀ (a : ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V)))
      (n : N), a • n = e a • n := fun a n => by
    change (e.toRingHom a) • n = e a • n
    rfl
  have hFin : Module.Finite
      ((structureSheaf X.toSchPseudofunctor).obj.obj (op V)) N := by
    haveI : Module.Finite
        ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V)) N := hFinN
    exact Module.Finite.of_ringEquiv (e := e) hsmul
  have hProj : Module.Projective
      ((structureSheaf X.toSchPseudofunctor).obj.obj (op V)) N := by
    haveI : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
    haveI : RingHomInvPair e.symm.toRingHom e.toRingHom :=
      RingHomInvPair.of_ringEquiv_symm e
    haveI : Module.Projective
        ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V)) N := hProjN
    refine Module.Projective.of_equiv
      (R := ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V)))
      (S := ((structureSheaf X.toSchPseudofunctor).obj.obj (op V)))
      (M := N) (N := N) (σ := e.toRingHom) (σ' := e.symm.toRingHom) ?_ 
    exact
      { toFun := id
        invFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact ⟨hFin, hProj⟩

/-- On an affine slice, sections of a short exact complex of quasi-coherent modules are exact. -/
theorem affineSlice_sections_exact
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    {A B C : SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over U)}
    (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0)
    (hex : (ShortComplex.mk f g w).Exact)
    (hA : A.IsQuasicoherent) (hB : B.IsQuasicoherent) (hC : C.IsQuasicoherent) :
    Function.Exact ((f.val.app (op (Over.mk (𝟙 U)))).hom)
      ((g.val.app (op (Over.mk (𝟙 U)))).hom) := by
  classical
  let T : Over U := Over.mk (𝟙 U)
  intro y
  constructor
  · intro hy
    let eK := Stacks.SheafOfModules.kernelSectionsIso (R := (structureSheaf X.toSchPseudofunctor).over U) g (op T)
    let hy' : ((SheafOfModules.evaluation ((structureSheaf X.toSchPseudofunctor).over U) (op T)).map g).hom y = 0 := hy
    let z : (kernel g).val.obj (op T) := eK.inv ⟨y, hy'⟩
    have hz : (kernel.ι g).val.app (op T) z = y := by
      have h := Stacks.SheafOfModules.kernelSectionsIso_inv_ι
        (R := (structureSheaf X.toSchPseudofunctor).over U) (α := g) (V := op T) ⟨y, hy'⟩
      change ((SheafOfModules.evaluation ((structureSheaf X.toSchPseudofunctor).over U)
        (op T)).map (kernel.ι g)) z = y
      exact h
    let e : A ⟶ kernel g := kernel.lift g f w
    have hepi : Epi e :=
      (CategoryTheory.ShortComplex.exact_iff_epi_kernel_lift
        (S := ShortComplex.mk f g w)).1 hex
    have hpresA : Nonempty A.Presentation :=
      affineSlice_qcoh_presentation X hX U hU A hA
    have hpresB : Nonempty B.Presentation :=
      affineSlice_qcoh_presentation X hX U hU B hB
    have hpresC : Nonempty C.Presentation :=
      affineSlice_qcoh_presentation X hX U hU C hC
    have hKg : (kernel g).IsQuasicoherent :=
      affineSlice_kernel_qcoh X hX U hU g hpresB hpresC
    have hpresKg : Nonempty (kernel g).Presentation :=
      affineSlice_qcoh_presentation X hX U hU (kernel g) hKg
    have hKe : (kernel e).IsQuasicoherent :=
      affineSlice_kernel_qcoh X hX U hU e hpresA hpresKg
    have hbij := Stacks.SheafOfModules.bijective_sections_eval_of_isTerminal
      (R := ((structureSheaf X.toSchPseudofunctor).over U).obj)
      (x₀ := T) Over.mkIdTerminal (kernel g).val
    obtain ⟨s, hs⟩ := hbij.2 z
    obtain ⟨t, ht⟩ := affineSlice_sections_lift X hX U hU e hKe s
    refine ⟨t.eval (op T), ?_⟩
    have h1 := congrArg (fun u : (kernel g).sections => u.eval (op T)) ht
    have h2 : (e.val.app (op T)) (t.eval (op T)) = z := by
      rw [← hs]
      simpa [SheafOfModules.sectionsMap, PresheafOfModules.sectionsMap] using h1
    have hcomp : (e ≫ kernel.ι g) = f := kernel.lift_ι g f w
    have h3 := congrArg (fun φ : A ⟶ B =>
      (φ.val.app (op T)).hom (t.eval (op T))) hcomp
    have h4 : (f.val.app (op T)) (t.eval (op T)) =
        (kernel.ι g).val.app (op T) (e.val.app (op T) (t.eval (op T))) := by
      simpa using h3.symm
    rw [h4, h2, hz]
  · rintro ⟨x, rfl⟩
    let E := SheafOfModules.evaluation ((structureSheaf X.toSchPseudofunctor).over U) (op T)
    change (E.map g) ((E.map f) x) = 0
    have h := congrArg (fun φ : A ⟶ C => (E.map φ) x) w
    simpa using h

/-- On an affine slice, an epimorphism of quasi-coherent modules is surjective on sections at
the terminal object. -/
theorem affineSlice_sections_surjective
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    {P Q : SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over U)}
    (p : P ⟶ Q) [Epi p]
    (hP : P.IsQuasicoherent) (hQ : Q.IsQuasicoherent) :
    Function.Surjective ((p.val.app (op (Over.mk (𝟙 U)))).hom) := by
  classical
  let T : Over U := Over.mk (𝟙 U)
  intro y
  have hpresP : Nonempty P.Presentation :=
    affineSlice_qcoh_presentation X hX U hU P hP
  have hpresQ : Nonempty Q.Presentation :=
    affineSlice_qcoh_presentation X hX U hU Q hQ
  have hK : (kernel p).IsQuasicoherent :=
    affineSlice_kernel_qcoh X hX U hU p hpresP hpresQ
  have hbij := Stacks.SheafOfModules.bijective_sections_eval_of_isTerminal
    (R := ((structureSheaf X.toSchPseudofunctor).over U).obj)
    (x₀ := T) Over.mkIdTerminal Q.val
  obtain ⟨s, hs⟩ := hbij.2 y
  obtain ⟨t, ht⟩ := affineSlice_sections_lift X hX U hU p hK s
  refine ⟨t.eval (op T), ?_⟩
  have h1 := congrArg (fun u : Q.sections => u.eval (op T)) ht
  have h2 : (p.val.app (op T)) (t.eval (op T)) = s.eval (op T) := by
    simpa [SheafOfModules.sectionsMap, PresheafOfModules.sectionsMap] using h1
  rw [h2]
  exact hs

/-- Restriction of a short complex of sheaves of modules to a slice preserves exactness. -/
theorem exact_map_overFunctor
    {X : StackInGroupoids.{u}} (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {S : ShortComplex (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))}
    (hS : S.Exact) :
    (S.map (SheafOfModules.overFunctor.{u + 1} (structureSheaf X.toSchPseudofunctor) U)).Exact := by
  let F := SheafOfModules.overFunctor.{u + 1} (structureSheaf X.toSchPseudofunctor) U
  haveI hFVepi : F.PreservesEpimorphisms :=
    Stacks.SheafOfModules.LocalCokernel.overFunctor_preservesEpimorphisms
      (R := structureSheaf X.toSchPseudofunctor) U
  haveI : PreservesLimit (parallelPair S.g 0) F := inferInstance
  rw [Stacks.CategoryTheory.ShortComplex.exact_map_iff_epi_map_kernel_lift (S := S) (F := F)]
  rw [CategoryTheory.ShortComplex.exact_iff_epi_kernel_lift] at hS
  exact hFVepi.preserves (kernel.lift S.g S.f S.zero)

/-- An isomorphism in a module category gives a linear equivalence. -/
noncomputable def linearEquivOfModuleCatIso {R : Type*} [Ring R]
    {M N : ModuleCat R} (e : M ≅ N) : ↥M ≃ₗ[R] ↥N where
  toFun := e.hom.hom
  invFun := e.inv.hom
  map_add' := (e.hom.hom).map_add
  map_smul' := (e.hom.hom).map_smul
  left_inv := fun x => by
    have h := congrArg (fun f : M ⟶ M => f.hom x) e.hom_inv_id
    simpa [ModuleCat.hom_comp] using h
  right_inv := fun x => by
    have h := congrArg (fun f : N ⟶ N => f.hom x) e.inv_hom_id
    simpa [ModuleCat.hom_comp] using h

/-- Stack-level cut-off: if `M` has a finite resolution `P` by finite locally free modules of
length `d`, then in any other resolution `Q` by finite locally free modules the kernel
`ker (δQ i)` is finite locally free for every `i ≥ d`. -/
theorem grrStackResolution_cutoff_kernel {k : Type u} [Field k]
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (d : ℕ)
    (P Q : ℕ → SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (δP : ∀ i : ℕ, P (i + 1) ⟶ P i) (εP : P 0 ⟶ M)
    (δQ : ∀ i : ℕ, Q (i + 1) ⟶ Q i) (εQ : Q 0 ⟶ M)
    (hPflf : ∀ i : ℕ,
      SheafOfModules.isFiniteLocallyFree (structureSheaf X.toSchPseudofunctor) (P i))
    (hPzero : ∀ i : ℕ, d < i → IsZero (P i))
    (hPcomp0 : δP 0 ≫ εP = 0)
    (hPcomp : ∀ i : ℕ, δP (i + 1) ≫ δP i = 0)
    (hPexact0 : (ShortComplex.mk (δP 0) εP hPcomp0).Exact)
    (hPexact : ∀ i : ℕ,
      (ShortComplex.mk (δP (i + 1)) (δP i) (hPcomp i)).Exact)
    (hPsurj : Epi εP)
    (hQflf : ∀ i : ℕ,
      SheafOfModules.isFiniteLocallyFree (structureSheaf X.toSchPseudofunctor) (Q i))
    (hQcomp0 : δQ 0 ≫ εQ = 0)
    (hQcomp : ∀ i : ℕ, δQ (i + 1) ≫ δQ i = 0)
    (hQexact0 : (ShortComplex.mk (δQ 0) εQ hQcomp0).Exact)
    (hQexact : ∀ i : ℕ,
      (ShortComplex.mk (δQ (i + 1)) (δQ i) (hQcomp i)).Exact)
    (hQsurj : Epi εQ)
    (i : ℕ) (hi : d ≤ i) :
    SheafOfModules.isFiniteLocallyFree (structureSheaf X.toSchPseudofunctor)
      (kernel (δQ i)) := by
  classical
  let R := structureSheaf X.toSchPseudofunctor
  have hPqc : ∀ n : ℕ, (P n).IsQuasicoherent := by
    intro n
    haveI : (P n).IsLocallyFree := (hPflf n).1
    infer_instance
  have hQqc : ∀ n : ℕ, (Q n).IsQuasicoherent := by
    intro n
    haveI : (Q n).IsLocallyFree := (hQflf n).1
    infer_instance
  have hker_over : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor),
      (SheafOfModules.overFunctor.{u + 1} R V).obj (kernel (δQ i)) ≅
        kernel ((SheafOfModules.overFunctor.{u + 1} R V).map (δQ i)) := by
    intro V
    let FV := SheafOfModules.overFunctor.{u + 1} R V
    haveI : PreservesLimit (parallelPair (δQ i) 0) FV := inferInstance
    exact CategoryTheory.Limits.PreservesKernel.iso FV (δQ i)
  obtain ⟨I, U, hcov, hU⟩ := dmAffineEtale_coversTop X hX
  have hKq : (kernel (δQ i)).IsQuasicoherent := by
    have hloc : ∀ idx : I, ((kernel (δQ i)).over (U idx)).IsQuasicoherent := by
      intro idx
      let V := U idx
      let FV := SheafOfModules.overFunctor.{u + 1} R V
      have hpres1 : Nonempty (FV.obj (Q (i + 1))).Presentation :=
        affineSlice_qcoh_presentation X hX V (hU idx) (FV.obj (Q (i + 1)))
          (sliceRestriction_isQuasicoherent (Q (i + 1)) (hQqc (i + 1)) V)
      have hpres2 : Nonempty (FV.obj (Q i)).Presentation :=
        affineSlice_qcoh_presentation X hX V (hU idx) (FV.obj (Q i))
          (sliceRestriction_isQuasicoherent (Q i) (hQqc i) V)
      have hker_qc : (kernel (FV.map (δQ i))).IsQuasicoherent :=
        affineSlice_kernel_qcoh X hX V (hU idx) (FV.map (δQ i)) hpres1 hpres2
      let e := hker_over V
      let q := hker_qc.nonempty_quasicoherentData.some
      exact (SheafOfModules.QuasicoherentData.ofIsIso e.inv q).isQuasicoherent
    haveI := hloc
    exact SheafOfModules.IsQuasicoherent.of_coversTop (kernel (δQ i)) U hcov
  have hsec : ∀ idx : I,
      Module.Finite (R.obj.obj (op (U idx)))
          ((kernel (δQ i)).val.obj (op (U idx))) ∧
        Module.Projective (R.obj.obj (op (U idx)))
          ((kernel (δQ i)).val.obj (op (U idx))) := by
    intro idx
    let V := U idx
    have hV := hU idx
    let R0 : Type (u + 1) := R.obj.obj (op V)
    haveI hcommR0 : IsMulCommutative R0 :=
      assocSec_sectionsCommutative X.toSchPseudofunctor (Over.mk (𝟙 V))
    let FV := SheafOfModules.overFunctor.{u + 1} R V
    let T : Over V := Over.mk (𝟙 V)
    let Pcat : ℕ → ModuleCat.{u + 1} R0 := fun n => (P n).val.obj (op V)
    let Qcat : ℕ → ModuleCat.{u + 1} R0 := fun n => (Q n).val.obj (op V)
    let Mcat : ModuleCat.{u + 1} R0 := M.val.obj (op V)
    let δP' : ∀ n : ℕ, ↥(Pcat (n + 1)) →ₗ[R0] ↥(Pcat n) :=
      fun n => ((δP n).val.app (op V)).hom
    let εP' : ↥(Pcat 0) →ₗ[R0] ↥Mcat := ((εP).val.app (op V)).hom
    let δQ' : ∀ n : ℕ, ↥(Qcat (n + 1)) →ₗ[R0] ↥(Qcat n) :=
      fun n => ((δQ n).val.app (op V)).hom
    let εQ' : ↥(Qcat 0) →ₗ[R0] ↥Mcat := ((εQ).val.app (op V)).hom
    have hPover : ∀ n : ℕ, (FV.obj (P n)).IsQuasicoherent := fun n =>
      sliceRestriction_isQuasicoherent (P n) (hPqc n) V
    have hQover : ∀ n : ℕ, (FV.obj (Q n)).IsQuasicoherent := fun n =>
      sliceRestriction_isQuasicoherent (Q n) (hQqc n) V
    haveI hFVepi : FV.PreservesEpimorphisms :=
      Stacks.SheafOfModules.LocalCokernel.overFunctor_preservesEpimorphisms
        (R := R) V
    have hMover : (FV.obj M).IsQuasicoherent := by
      let SP := ShortComplex.mk (δP 0) εP hPcomp0
      let SPm := SP.map FV
      have hSPm : SPm.Exact := exact_map_overFunctor V hPexact0
      haveI hEpi : Epi SPm.g := by
        change Epi (FV.map εP)
        exact hFVepi.preserves εP
      haveI hIso : IsIso (cokernel.desc SPm.f SPm.g SPm.zero) :=
        CategoryTheory.ShortComplex.Exact.isIso_cokernelDesc hSPm
      let eM : cokernel SPm.f ≅ SPm.X₃ :=
        asIso (cokernel.desc SPm.f SPm.g SPm.zero)
      have hcoker : (cokernel SPm.f).IsQuasicoherent :=
        cokernelIsQuasicoherent_of_quasicoherent_over_affineSlice X hX V hV
          SPm.f (hPover 1) (hPover 0)
      let q := hcoker.nonempty_quasicoherentData.some
      exact (SheafOfModules.QuasicoherentData.ofIsIso eM.hom q).isQuasicoherent
    have hPexact0' : Function.Exact (δP' 0) εP' := by
      let SP := ShortComplex.mk (δP 0) εP hPcomp0
      let SPm := SP.map FV
      have hSPm : SPm.Exact := exact_map_overFunctor V hPexact0
      have h := affineSlice_sections_exact hX V hV SPm.f SPm.g SPm.zero hSPm
        (hPover 1) (hPover 0) hMover
      exact h
    have hPexact' : ∀ n : ℕ, Function.Exact (δP' (n + 1)) (δP' n) := by
      intro n
      let Sn := ShortComplex.mk (δP (n + 1)) (δP n) (hPcomp n)
      let Snm := Sn.map FV
      have hSnm : Snm.Exact := exact_map_overFunctor V (hPexact n)
      have h := affineSlice_sections_exact hX V hV Snm.f Snm.g Snm.zero hSnm
        (hPover (n + 2)) (hPover (n + 1)) (hPover n)
      exact h
    have hPsurj' : Function.Surjective εP' := by
      haveI hEpi : Epi (FV.map εP) := hFVepi.preserves εP
      have h := affineSlice_sections_surjective hX V hV (FV.map εP)
        (hPover 0) hMover
      exact h
    have hQexact0' : Function.Exact (δQ' 0) εQ' := by
      let SQ := ShortComplex.mk (δQ 0) εQ hQcomp0
      let SQm := SQ.map FV
      have hSQm : SQm.Exact := exact_map_overFunctor V hQexact0
      have h := affineSlice_sections_exact hX V hV SQm.f SQm.g SQm.zero hSQm
        (hQover 1) (hQover 0) hMover
      exact h
    have hQexact' : ∀ n : ℕ, Function.Exact (δQ' (n + 1)) (δQ' n) := by
      intro n
      let Sn := ShortComplex.mk (δQ (n + 1)) (δQ n) (hQcomp n)
      let Snm := Sn.map FV
      have hSnm : Snm.Exact := exact_map_overFunctor V (hQexact n)
      have h := affineSlice_sections_exact hX V hV Snm.f Snm.g Snm.zero hSnm
        (hQover (n + 2)) (hQover (n + 1)) (hQover n)
      exact h
    have hQsurj' : Function.Surjective εQ' := by
      haveI hEpi : Epi (FV.map εQ) := hFVepi.preserves εQ
      have h := affineSlice_sections_surjective hX V hV (FV.map εQ)
        (hQover 0) hMover
      exact h
    have hPfp : ∀ n : ℕ,
        Module.Finite R0 ↥(Pcat n) ∧ Module.Projective R0 ↥(Pcat n) := fun n =>
      sections_finiteProjective_of_isFiniteLocallyFree hX (P n) (hPflf n) V hV
    have hQfp : ∀ n : ℕ,
        Module.Finite R0 ↥(Qcat n) ∧ Module.Projective R0 ↥(Qcat n) := fun n =>
      sections_finiteProjective_of_isFiniteLocallyFree hX (Q n) (hQflf n) V hV
    have hPfin' : ∀ n : ℕ, Module.Finite R0 ↥(Pcat n) := fun n => (hPfp n).1
    have hPproj' : ∀ n : ℕ, Module.Projective R0 ↥(Pcat n) := fun n => (hPfp n).2
    have hQfin' : ∀ n : ℕ, Module.Finite R0 ↥(Qcat n) := fun n => (hQfp n).1
    have hQproj' : ∀ n : ℕ, Module.Projective R0 ↥(Qcat n) := fun n => (hQfp n).2
    have hPzero' : ∀ n : ℕ, d < n → Subsingleton ↥(Pcat n) := fun n hn =>
      Stacks.subsingleton_of_isZero (hPzero n hn) (op V)
    have hker := grrProjectiveResolution_cutoff_kernel (R := R0) (M := ↥Mcat)
      d Pcat δP' εP' Qcat δQ' εQ'
      hPfin' hPproj' hPzero' hPexact0' hPexact' hPsurj'
      hQfin' hQproj' hQexact0' hQexact' hQsurj' i hi
    let eK := Stacks.SheafOfModules.kernelSectionsIso (R := R) (δQ i) (op V)
    let eLin : ↥((kernel (δQ i)).val.obj (op V)) ≃ₗ[R0]
        ↥(ModuleCat.of R0 (LinearMap.ker (δQ' i))) :=
      linearEquivOfModuleCatIso eK
    have hFinK : Module.Finite R0 ((kernel (δQ i)).val.obj (op V)) := by
      haveI : Module.Finite R0 ↥(ModuleCat.of R0 (LinearMap.ker (δQ' i))) := hker.1
      exact Module.Finite.equiv eLin.symm
    have hProjK : Module.Projective R0 ((kernel (δQ i)).val.obj (op V)) := by
      haveI : Module.Projective R0 ↥(ModuleCat.of R0 (LinearMap.ker (δQ' i))) := hker.2
      exact Module.Projective.of_equiv' eLin.symm
    exact ⟨hFinK, hProjK⟩
  have hfin : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u + 1, u + 1, u + 1}
      (kernel (δQ i)) :=
    stack_isFiniteLocallyFree_of_affine_chart_sections_finiteProjective hX
      (kernel (δQ i)) hKq U hU hcov hsec
  obtain ⟨q, hq1, hq2⟩ := hfin.exists_isFiniteLocallyFreeData
  exact ⟨q.isLocallyFree, q.isFinitePresentation⟩

end HodgeAtoms.Stack

