module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ThickeningAffineFirstOrder
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.comparisonIdeal
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_locally_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
public import StacksFrontier.Homology.DerivedCategory.LocallySmall
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.nilpotent_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.chart_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.flat_base_change

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "EtIdeal" j:max =>
  (letI := Stacks.SheafOfModules.hasDerivedCategory (ringCatSheaf (Struct _))
   cotangentKernelInQuotientRing (Morph j).structureMap)

/-- The étale ideal of a square-zero thickening of an affine scheme is quasi-coherent. -/
theorem comparisonIdeal_isQuasicoherent_of_affine {U V : Scheme.{u}} [IsAffine U] (j : U ⟶ V)
    (hj : IsSquareZeroThickening j) : (EtIdeal j).IsQuasicoherent := by
  have : IsClosedImmersion j := hj.1
  have hsur : Function.Surjective j.base :=
    (HodgeAtoms.surjective_of_isNilpotent_ker j ⟨2, hj.2⟩).surj
  have : IsAffine V :=
    Stacks.Thickenings.isAffine_of_isFirstOrderThickening (i := j) ⟨hj.1, hj.2⟩
  let morph := inducedEtaleRingedToposMorphism (schemeStackMap j)
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
  let φ := morph.structureMap
  have hsurj : Sheaf.IsLocallySurjective φ := squareZeroEtaleLocallySurjective.{u} j hj
  have hsq : cotangentStructureKernelSquareZero.{u + 1} φ := squareZeroEtaleKernel.{u} j hj
  let := Stacks.SheafOfModules.hasDerivedCategory
    (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))
  obtain ⟨m, -, hminj, hmrange, -⟩ :=
    (cotangentSquareZeroKernel_existsUnique φ hsurj hsq).exists
  obtain ⟨r, hr, hnat⟩ := thickening_chartRingEquiv_of_surjective j hsur
  let G := cotangentKernelInQuotientRing.{u + 1} φ
  let A := (ringedInverseImage morph.geometric).obj
    (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
  let O := (structureSheafCommRing (schemeStack U).toSchPseudofunctor).obj
  -- the kernel inclusion on sections
  let mm : ∀ W, G.val.obj (op W) →+ A.obj.obj (op W) := fun W =>
    { toFun := fun n => m.val.app (op W) n
      map_zero' := map_zero (m.val.app (op W)).hom
      map_add' := fun a b => map_add (m.val.app (op W)).hom a b }
  have hmm_smul : ∀ W (a : A.obj.obj (op W)) (n : G.val.obj (op W)),
      mm W ((show O.obj (op W) from (φ.hom.app (op W)).hom a) • n) = a * mm W n :=
    fun W a n => (m.val.app (op W)).hom.map_smul a n
  have hmm_nat : ∀ {W W'} (f : W' ⟶ W) (x : G.val.obj (op W)),
      mm W' (G.val.map f.op x) = A.obj.map f.op (mm W x) := by
    intro W W' f x
    exact congrFun (congrArg DFunLike.coe
      (congrArg ModuleCat.Hom.hom (m.val.naturality f.op))) x
  -- the identity chart
  let T := schemeEtaleObj U (𝟙 U)
  have h0 : IsPullback j (𝟙 U) (𝟙 V) j :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  let r0 : Γ(V, ⊤) ≃+* A.obj.obj (op T) := r V U (𝟙 V) (𝟙 U) j h0
  let wT : Γ(U, ⊤) ≃+* O.obj (op T) := schemeEtaleRingEquiv U (𝟙 U)
  have hφ0 : ∀ a : Γ(V, ⊤), (φ.hom.app (op T)).hom (r0 a) = wT (j.appTop.hom a) :=
    fun a => hr V U (𝟙 V) (𝟙 U) j h0 a
  refine isQuasicoherent_of_affineSectionsBaseChange ‹IsAffine U› G (fun S hS e _ => ?_)
  intro _ _
  have := hS
  obtain ⟨P, q, c, hP, hq, hc, hcsurj, hqflat, hker⟩ := squareZero_chart_square j hj S e
  have := hq
  let X := schemeEtaleObj U e
  let a : X ⟶ T := (schemeEtaleObjIdentityIsTerminal U).from X
  let rS : Γ(P, ⊤) ≃+* A.obj.obj (op X) := r P S q e c hc
  let wS : Γ(S, ⊤) ≃+* O.obj (op X) := schemeEtaleRingEquiv U e
  have hφS : ∀ b : Γ(P, ⊤), (φ.hom.app (op X)).hom (rS b) = wS (c.appTop.hom b) :=
    fun b => hr P S q e c hc b
  let k : Scheme.Etale.mk e ⟶ Scheme.Etale.mk (𝟙 U) :=
    MorphismProperty.Over.homMk e (Category.comp_id e)
  let k' : Scheme.Etale.mk q ⟶ Scheme.Etale.mk (𝟙 V) :=
    MorphismProperty.Over.homMk q (Category.comp_id q)
  let : Algebra (O.obj (op T)) (O.obj (op X)) := (O.map a.op).hom.toAlgebra
  let : Module (O.obj (op T)) (G.val.obj (op X)) := Module.compHom _ (O.map a.op).hom
  let Fk : X ⟶ T := (inducedFunctor (fun Q : SchemeChartEtaleObjectData
      (schemeStack U).toSchPseudofunctor => Q.object)).map
    ((schemeEtaleComparisonFunctor U).map k)
  have ha : a = Fk := (schemeEtaleObjIdentityIsTerminal U).hom_ext _ _
  have haφ : a.φ = AlgSpace.ofScheme.map e := by
    rw [ha]
    exact schemeEtaleComparisonFunctor_map_φ U k
  have hres : ∀ s : Γ(U, ⊤), O.map a.op (wT s) = wS (e.appTop.hom s) := fun s =>
    schemeEtaleRingEquiv_restrict a e haφ _
  have hA : ∀ y : Γ(V, ⊤), A.obj.map a.op (r0 y) = rS (q.appTop.hom y) := by
    intro y
    rw [ha]
    exact hnat P S q e c hc V U (𝟙 V) (𝟙 U) j h0 k' k hc.w y
  -- the two kernels, as ideals of the rings of functions
  let μ : G.val.obj (op T) →+ Γ(V, ⊤) :=
    r0.symm.toRingHom.toAddMonoidHom.comp (mm T)
  let ν : G.val.obj (op X) →+ Γ(P, ⊤) :=
    rS.symm.toRingHom.toAddMonoidHom.comp (mm X)
  have hμ : ∀ x, r0 (μ x) = mm T x := fun x => r0.apply_symm_apply _
  have hν : ∀ x, rS (ν x) = mm X x := fun x => rS.apply_symm_apply _
  let h : G.val.obj (op T) →ₗ[O.obj (op T)] G.val.obj (op X) :=
    (G.val.map a.op).hom
  refine squareZeroKernel_isBaseChange_of_flat
    (A := Γ(V, ⊤)) (R' := O.obj (op T)) (B := Γ(P, ⊤)) (C := O.obj (op X))
    (M := G.val.obj (op T)) (N := G.val.obj (op X))
    (wT.toRingHom.comp j.appTop.hom) q.appTop.hom hqflat (wS.toRingHom.comp c.appTop.hom)
    (wS.surjective.comp hcsurj) ?_ ?_ μ ?_ ?_ ?_ ν ?_ ?_ ?_ h ?_
  · refine RingHom.ext fun y => ?_
    change wS (c.appTop.hom (q.appTop.hom y)) = O.map a.op (wT (j.appTop.hom y))
    rw [hres]
    have h1 := congrArg (fun f : S ⟶ V => f.appTop.hom y) hc.w
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h1
    rw [h1]
  · intro b hb
    have h1 : c.appTop.hom b = 0 := wS.injective (by rw [map_zero]; exact hb)
    have h2 : RingHom.ker (wT.toRingHom.comp j.appTop.hom) = RingHom.ker j.appTop.hom :=
      RingHom.ker_equiv_comp _ wT
    rw [h2]
    exact hker h1
  · intro x y hxy
    exact hminj T (r0.symm.injective hxy)
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (hmrange T (r0 y)).1 ((hφ0 y).trans hy)
      exact ⟨x, r0.injective ((hμ x).trans hx)⟩
    · rintro ⟨x, rfl⟩
      exact (hφ0 (μ x)).symm.trans ((hmrange T (r0 (μ x))).2 ⟨x, (hμ x).symm⟩)
  · intro y x
    refine r0.injective ?_
    rw [map_mul r0, hμ, hμ]
    change mm T (wT (j.appTop.hom y) • x) = r0 y * mm T x
    rw [← hφ0]
    exact hmm_smul T (r0 y) x
  · intro x y hxy
    exact hminj X (rS.symm.injective hxy)
  · intro b
    constructor
    · intro hb
      obtain ⟨x, hx⟩ := (hmrange X (rS b)).1 ((hφS b).trans hb)
      exact ⟨x, rS.injective ((hν x).trans hx)⟩
    · rintro ⟨x, rfl⟩
      exact (hφS (ν x)).symm.trans ((hmrange X (rS (ν x))).2 ⟨x, (hν x).symm⟩)
  · intro b x
    refine rS.injective ?_
    rw [map_mul rS, hν, hν]
    change mm X (wS (c.appTop.hom b) • x) = rS b * mm X x
    rw [← hφS]
    exact hmm_smul X (rS b) x
  · intro x
    refine rS.injective ?_
    rw [hν, ← hA, hμ]
    exact hmm_nat a x

end HodgeAtoms.Stack
