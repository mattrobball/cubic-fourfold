module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.comparisonIdeal
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.chart_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.module_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.split_etale_chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.thickening_chart_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_locally_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import StacksFrontier.Homology.DerivedCategory.LocallySmall
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TrivSqZeroExt (inl inr)
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- The étale ideal `G` of the split square-zero thickening of `U ≅ Spec R` by `J` is
quasi-coherent, and its sections over the identity chart are `J`, with `R` acting through the
global functions of `U`. Step of `split_square_zero_etale_ideal`. -/
theorem splitEtale_comparisonIdeal_sections
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) (J : ModuleCat.{u} R)
    [Module (MulOpposite R) J] [IsCentralScalar R J] :
    (comparisonIdeal
        (eU.hom ≫ Spec.map (CommRingCat.ofHom
          (TrivSqZeroExt.fstHom R R J).toRingHom))).IsQuasicoherent ∧
      ∃ z : J ≃+ (comparisonIdeal
          (eU.hom ≫ Spec.map (CommRingCat.ofHom
            (TrivSqZeroExt.fstHom R R J).toRingHom))).val.obj (op (schemeEtaleObj U (𝟙 U))),
        ∀ (r : R) (j : J), z (r • j) =
          (show (structureSheafCommRing (schemeStack U).toSchPseudofunctor).obj.obj
              (op (schemeEtaleObj U (𝟙 U))) from
            schemeEtaleRingEquiv U (𝟙 U)
              (eU.hom.appTop.hom ((Scheme.ΓSpecIso R).inv.hom r))) • z j := by
  let D : Scheme.{u} := Spec (CommRingCat.of (TrivSqZeroExt R J))
  let i : U ⟶ D :=
    eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)
  let ρ : D ⟶ U :=
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R J)) ≫ eU.inv
  have hρ : i ≫ ρ = 𝟙 U := splitEtale_comp_projection R U eU J
  have hi := splitEtale_isSquareZero R U eU J
  have : IsClosedImmersion i := hi.1
  have : IsAffine U := IsAffine.of_isIso eU.hom
  have hsur : Function.Surjective i.base :=
    (HodgeAtoms.surjective_of_isNilpotent_ker i ⟨2, hi.2⟩).surj
  change (comparisonIdeal i).IsQuasicoherent ∧
    ∃ z : J ≃+ (comparisonIdeal i).val.obj (op (schemeEtaleObj U (𝟙 U))), _
  let morph := inducedEtaleRingedToposMorphism (schemeStackMap i)
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj D))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
  let φ := morph.structureMap
  have hsurj : Sheaf.IsLocallySurjective φ := squareZeroEtaleLocallySurjective.{u} i hi
  have hsq : cotangentStructureKernelSquareZero.{u + 1} φ := squareZeroEtaleKernel.{u} i hi
  letI := Stacks.SheafOfModules.hasDerivedCategory
    (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))
  obtain ⟨m, -, hminj, hmrange, -⟩ :=
    (cotangentSquareZeroKernel_existsUnique φ hsurj hsq).exists
  obtain ⟨r, hr, hnat⟩ := thickening_chartRingEquiv i hsur ρ hρ
  let G := comparisonIdeal i
  let A := (ringedInverseImage morph.geometric).obj
    (structureSheafCommRing (schemeStack D).toSchPseudofunctor)
  let O := (structureSheafCommRing (schemeStack U).toSchPseudofunctor).obj
  -- the kernel inclusion on sections
  let mm : ∀ V, G.val.obj (op V) →+ A.obj.obj (op V) := fun V =>
    { toFun := fun n => m.val.app (op V) n
      map_zero' := map_zero (m.val.app (op V)).hom
      map_add' := fun a b => map_add (m.val.app (op V)).hom a b }
  have hmm_smul : ∀ V (a : A.obj.obj (op V)) (n : G.val.obj (op V)),
      mm V ((show O.obj (op V) from (φ.hom.app (op V)).hom a) • n) = a * mm V n :=
    fun V a n => (m.val.app (op V)).hom.map_smul a n
  have hmm_nat : ∀ {V W} (f : W ⟶ V) (x : G.val.obj (op V)),
      mm W (G.val.map f.op x) = A.obj.map f.op (mm V x) := by
    intro V W f x
    exact congrFun (congrArg DFunLike.coe
      (congrArg ModuleCat.Hom.hom (m.val.naturality f.op))) x
  -- the identity chart
  let T := schemeEtaleObj U (𝟙 U)
  have h0 : IsPullback i (𝟙 U) (𝟙 D) i :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  let r0 : Γ(D, ⊤) ≃+* A.obj.obj (op T) := r D U (𝟙 D) (𝟙 U) i h0
  let δ : TrivSqZeroExt R J ≃+* Γ(D, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt R J))).symm.commRingCatIsoToRingEquiv
  let w : R ≃+* O.obj (op T) :=
    (((Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso eU.op).commRingCatIsoToRingEquiv).trans
      (schemeEtaleRingEquiv U (𝟙 U))
  have hφ0 : ∀ x : TrivSqZeroExt R J, (φ.hom.app (op T)).hom ((δ.trans r0) x) = w x.fst := by
    intro x
    exact (hr D U (𝟙 D) (𝟙 U) i h0 (δ x)).trans
      (congrArg (schemeEtaleRingEquiv U (𝟙 U)) (splitEtale_appTop_inclusion R U eU J x))
  obtain ⟨z, hz, zs⟩ := splitEtale_terminal_equiv (R := R) (J := J) (S' := O.obj (op T))
    (A := A.obj.obj (op T)) (M := G.val.obj (op T)) (δ.trans r0) (φ.hom.app (op T)).hom w hφ0
    (mm T) (hminj T) (fun a => hmrange T a) (hmm_smul T)
  refine ⟨?_, z, zs⟩
  refine isQuasicoherent_of_affineSectionsBaseChange ‹IsAffine U› G (fun S hS e _ => ?_)
  intro _ _
  haveI := hS
  letI : Algebra R Γ(S, ⊤) :=
    (e.appTop.hom.comp (eU.hom.appTop.hom.comp (Scheme.ΓSpecIso R).inv.hom)).toAlgebra
  obtain ⟨P, q, c, hq, hc, γ, hγ1, hγc⟩ :=
    splitEtale_chart_square R U eU J S e (fun _ => rfl)
  let V := schemeEtaleObj U e
  let a : V ⟶ T := (schemeEtaleObjIdentityIsTerminal U).from V
  let rv : Γ(P, ⊤) ≃+* A.obj.obj (op V) := r P S q e c hc
  let wv : Γ(S, ⊤) ≃+* O.obj (op V) := schemeEtaleRingEquiv U e
  let k : Scheme.Etale.mk e ⟶ Scheme.Etale.mk (𝟙 U) :=
    MorphismProperty.Over.homMk e (Category.comp_id e)
  let k' : Scheme.Etale.mk q ⟶ Scheme.Etale.mk (𝟙 D) :=
    MorphismProperty.Over.homMk q (Category.comp_id q)
  letI : Algebra (O.obj (op T)) (O.obj (op V)) := (O.map a.op).hom.toAlgebra
  letI : Module (O.obj (op T)) (G.val.obj (op V)) := Module.compHom _ (O.map a.op).hom
  let Fk : V ⟶ T := (inducedFunctor (fun Q : SchemeChartEtaleObjectData
      (schemeStack U).toSchPseudofunctor => Q.object)).map
    ((schemeEtaleComparisonFunctor U).map k)
  have ha : a = Fk := (schemeEtaleObjIdentityIsTerminal U).hom_ext _ _
  have haφ : a.φ = AlgSpace.ofScheme.map e := by
    rw [ha]
    exact schemeEtaleComparisonFunctor_map_φ U k
  have hw : ∀ s : R, O.map a.op (w s) = wv (algebraMap R Γ(S, ⊤) s) := fun s =>
    schemeEtaleRingEquiv_restrict a e haφ _
  have hA : ∀ y : Γ(D, ⊤), A.obj.map a.op (r0 y) = rv (q.appTop.hom y) := by
    intro y
    rw [ha]
    exact hnat P S q e c hc D U (𝟙 D) (𝟙 U) i h0 k' k hc.w y
  refine splitEtale_isBaseChange (R := R) (J := J) (B := Γ(S, ⊤)) (S' := O.obj (op T))
    (B' := O.obj (op V)) (M := G.val.obj (op T)) (N := G.val.obj (op V))
    (A := A.obj.obj (op V)) _ w wv hw z zs (γ.trans rv) (φ.hom.app (op V)).hom (mm V)
    (hminj V) (fun x => hmrange V x) (hmm_smul V) (fun b x => ?_) (fun j => ?_)
  · exact (hr P S q e c hc (γ (b ⊗ₜ x))).trans (congrArg wv (hγc b x))
  · change mm V (G.val.map a.op (z j)) = rv (γ (1 ⊗ₜ inr j))
    rw [hmm_nat, hz, hγ1]
    exact hA _

end HodgeAtoms.Stack
