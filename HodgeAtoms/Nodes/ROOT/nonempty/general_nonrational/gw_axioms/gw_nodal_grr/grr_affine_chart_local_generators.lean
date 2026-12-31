module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.qcoh_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.unit_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_counit_app_isIso_of_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFreeOfIntRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_finite_locally_free_of_affine_chart_sections_finite_projective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.associated_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.def.stack_layer.points.map
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_chart_scheme_stack_transport
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_total_qc_weak_serre_aux
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import Oka.RingTheory.Finiteness.Basic
import TauCeti.LinearAlgebra.Dimension.BaseChange
import StacksFrontier.CategoryTheory.Sites.Modules.SliceRestrictionColimits
import TauCeti.CategoryTheory.Sites.Over.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFreeLocal
import StacksFrontier.RingTheory.Module.LocallyFree.SheafBridge
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.PerfectComplexCharts
import StacksFrontier.AlgebraicGeometry.TwistBaseChange.DegreewiseIso
import StacksFrontier.AlgebraicGeometry.Smooth.CotangentFinitePresentation
import StacksFrontier.RingTheory.Localization.FreeAwayReduced
import TauCeti.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct IsMulCommutative

namespace HodgeAtoms.Stack

universe u v

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- A finite projective module over the sections of an affine open becomes free after base change
to a basic open neighbourhood of any point, with no restriction on the universe of the module. -/
theorem exists_basicOpen_free_baseChange_gen
    {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) {x : X} (hx : x ∈ V)
    (M : Type v) [AddCommGroup M] [Module Γ(X, V) M]
    [Module.Finite Γ(X, V) M] [Module.Projective Γ(X, V) M] :
    ∃ g : Γ(X, V), x ∈ X.basicOpen g ∧
      Module.Free Γ(X, X.basicOpen g) (Γ(X, X.basicOpen g) ⊗[Γ(X, V)] M) := by
  classical
  let R := Γ(X, V)
  let p : Ideal R := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  haveI hp : p.IsPrime := (hV.primeIdealOf ⟨x, hx⟩).isPrime
  let Rₚ := Localization.AtPrime p
  let Mₚ := LocalizedModule p.primeCompl M
  have hfp : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  haveI : Module.Projective Rₚ Mₚ :=
    Module.projective_of_isLocalizedModule p.primeCompl
      (LocalizedModule.mkLinearMap p.primeCompl M)
  haveI : Module.Finite Rₚ Mₚ :=
    Module.Finite.of_isLocalizedModule p.primeCompl
      (Rₚ := Rₚ) (LocalizedModule.mkLinearMap p.primeCompl M)
  haveI : Module.Free Rₚ Mₚ := Module.free_of_flat_of_isLocalRing
  obtain ⟨r, hr, hfreeAway, -⟩ := hfp.exists_free_localizedModule_powers
    p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M) Rₚ
  have hxr : x ∈ X.basicOpen r :=
    (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ r).2 hr
  refine ⟨r, hxr, ?_⟩
  let S : Submonoid R := Submonoid.powers r
  let Rr := Γ(X, X.basicOpen r)
  haveI hlocR : IsLocalization S Rr := hV.isLocalization_basicOpen r
  haveI : IsLocalizedModule S (TensorProduct.mk R Rr M 1) :=
    IsLocalization.tensorProduct_isLocalizedModule S Rr
  haveI : Module.Free (Localization S) (LocalizedModule S M) := hfreeAway
  exact Stacks.Module.Free.of_isLocalizedModule_of_free_localizedModule
    (R := R) S Rr (TensorProduct.mk R Rr M 1)

/-- On the slice of the small étale site of a Deligne–Mumford stack over one affine étale
chart, a quasi-coherent sheaf of modules whose terminal sections are finite projective is finite
locally free. -/
theorem affineSlice_isFiniteLocallyFree_of_sections_finiteProjective
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hU : IsAffineEtaleObject U)
    (F : SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over U))
    (hF : F.IsQuasicoherent)
    (hsec : Module.Finite
        (((structureSheaf X.toSchPseudofunctor).over U).obj.obj
          (op (Over.mk (𝟙 U))))
        (F.val.obj (op (Over.mk (𝟙 U)))) ∧
      Module.Projective
        (((structureSheaf X.toSchPseudofunctor).over U).obj.obj
          (op (Over.mk (𝟙 U))))
        (F.val.obj (op (Over.mk (𝟙 U))))) :
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u + 1, u + 1, u + 1} F := by
  classical
  have hUaff : IsAffineEtaleObject U := hU
  obtain ⟨A, hA, ⟨eU⟩⟩ := hU
  letI : IsAffine A := hA
  let O := (structureSheaf X.toSchPseudofunctor).over U
  let T : Over U := Over.mk (𝟙 U)
  let R0 := O.obj.obj (op T)
  let M0 := F.val.obj (op T)
  let eA : R0 ≃+* Γ(A, ⊤) :=
    assocSecS_structureSheafEquivOfIso X.toSchPseudofunctor U eU
  letI : Module Γ(A, ⊤) M0 := Module.compHom M0 eA.symm.toRingHom
  haveI : IsMulCommutative R0 := assocSec_sectionsCommutative X.toSchPseudofunctor T
  haveI hsecFin : Module.Finite R0 M0 := hsec.1
  haveI hsecProj : Module.Projective R0 M0 := hsec.2
  have hsmulA : ∀ (a : R0) (m : M0), a • m = eA a • m := by
    intro a m
    change a • m = eA.symm (eA a) • m
    rw [eA.symm_apply_apply]
  haveI hFinA : Module.Finite Γ(A, ⊤) M0 :=
    Module.Finite.of_ringEquiv eA hsmulA
  haveI hProjA : Module.Projective Γ(A, ⊤) M0 := by
    haveI : RingHomInvPair eA.toRingHom eA.symm.toRingHom :=
      RingHomInvPair.of_ringEquiv eA
    haveI : RingHomInvPair eA.symm.toRingHom eA.toRingHom :=
      RingHomInvPair.of_ringEquiv_symm eA
    exact Module.Projective.of_equiv (σ := eA.toRingHom) (σ' := eA.symm.toRingHom)
      { toFun := id
        invFun := id
        map_add' := fun x y => rfl
        map_smul' := fun a m => hsmulA a m
        left_inv := fun x => rfl
        right_inv := fun x => rfl }

  have hpt : ∀ x : A, ∃ g : Γ(A, ⊤), x ∈ A.basicOpen g ∧
      Module.Free Γ(A, A.basicOpen g) (Γ(A, A.basicOpen g) ⊗[Γ(A, ⊤)] M0) :=
    fun x => exists_basicOpen_free_baseChange_gen (V := ⊤) (isAffineOpen_top A) (x := x)
      trivial M0
  choose g hg using hpt
  have hcov : TopologicalSpace.IsOpenCover (fun x : A => A.basicOpen (g x)) := by
    refine TopologicalSpace.IsOpenCover.mk ?_
    rw [eq_top_iff]
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, (hg y).1⟩
  obtain ⟨s, hs⟩ := hcov.exists_finite_of_compactSpace
  have hspan_s : Ideal.span (Set.range fun i : s => g i.val) = ⊤ :=
    (Stacks.Smooth.iSup_basicOpen_eq_top_iff_span_range_eq_top
      (fun i : s => g i.val)).mp hs.iSup_eq_top
  let I : Type (u + 1) := ULift.{u + 1, u} s
  let r : I → Γ(A, ⊤) := fun i => g i.down.val
  have hspan : Ideal.span (Set.range r) = ⊤ := by
    have hrange : Set.range r = Set.range (fun i : s => g i.val) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.down, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨ULift.up i, rfl⟩
    rw [hrange]
    exact hspan_s

  let vA : StackInGroupoids.Hom (schemeStack A) X :=
    (Pseudofunctor.ofPresheafMap eU.inv.hom).vcomp U.v
  have hvA : IsRepresentableWith (HoldsViaSome @Etale) vA :=
    compositionRepresentableEtale _ _ (isRepresentableWithEtale_ofPresheafMap_iso eU.symm)
      U.isEtale
  let Zobj : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor := fun i =>
    { V := AlgSpace.ofScheme.obj (A.basicOpen (r i)).toScheme
      v := (ofPresheafHom (yoneda.map (A.basicOpen (r i)).ι)).vcomp vA
      isEtale := isRepresentableWith_etale_ofPresheafHom_vcomp
        (A.basicOpen (r i)).ι vA hvA }
  let φ : ∀ i : I, (Zobj i).V ⟶ U.V := fun i =>
    AlgSpace.ofScheme.map (A.basicOpen (r i)).ι ≫ eU.inv
  have hv_eq : ∀ i : I, (Zobj i).v =
      (Pseudofunctor.ofPresheafMap (φ i).hom).vcomp U.v := by
    intro i
    change (Pseudofunctor.ofPresheafMap (yoneda.map (A.basicOpen (r i)).ι)).vcomp
        ((Pseudofunctor.ofPresheafMap eU.inv.hom).vcomp U.v) = _
    have hassoc := (strongTrans_vcomp_assoc
      (Pseudofunctor.ofPresheafMap (yoneda.map (A.basicOpen (r i)).ι))
      (Pseudofunctor.ofPresheafMap eU.inv.hom) U.v).symm
    rw [hassoc]
    congr 1
    exact (ofPresheafHom_comp_algSpace
      (A := AlgSpace.ofScheme.obj (A.basicOpen (r i)).toScheme)
      (B := AlgSpace.ofScheme.obj A) (C := U.V)
      (AlgSpace.ofScheme.map (A.basicOpen (r i)).ι).hom eU.inv.hom).symm
  let toU : ∀ i : I, Zobj i ⟶ U := fun i =>
    { φ := φ i
      iso := by
        change @Iso ((ofAlgSpace (Zobj i).V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
          (Zobj i).v ((Pseudofunctor.ofPresheafMap (φ i).hom).vcomp U.v)
        rw [hv_eq i] }
  let Zover : I → Over U := fun i => Over.mk (toU i)
  have hZaff : ∀ i : I, IsAffineEtaleObject (Zover i).left := by
    intro i
    refine ⟨(A.basicOpen (r i)).toScheme, ?_, ⟨Iso.refl _⟩⟩
    infer_instance
  let a : ∀ i : I, Zover i ⟶ T := fun i => Over.mkIdTerminal.from (Zover i)

  let P : F.Presentation := Classical.choice (affineSlice_qcoh_presentation X hX U hUaff F hF)
  haveI hPresOver : PreservesColimitsOfSize.{u + 1, u + 1}
      (SheafOfModules.overFunctor.{u + 1} O T) :=
    Stacks.SheafOfModules.preservesColimits_overFunctor_of_small (R := O) T
  let ηT : SheafOfModules.unit (O.over T) ≅
      (SheafOfModules.overFunctor O T).obj (SheafOfModules.unit O) :=
    (Stacks.Root.SheafOfModules.overFunctorUnitIso O T).symm
  let P_T : (F.over T).Presentation := P.map (SheafOfModules.overFunctor O T) ηT
  let P_i : ∀ i : I, (F.over (Zover i)).Presentation := fun i =>
    Classical.choice (nonempty_presentation_over_of_hom_total F (a i) P_T)

  have hsec_i : ∀ i : I,
      Module.Free (O.obj.obj (op (Zover i))) (F.val.obj (op (Zover i))) ∧
      Module.Finite (O.obj.obj (op (Zover i))) (F.val.obj (op (Zover i))) := by
    intro i
    let Wop : A.Opens := A.basicOpen (r i)
    let Wsch : Scheme.{u} := Wop.toScheme
    let ι : Wsch ⟶ A := Wop.ι
    let RW := O.obj.obj (op (Zover i))
    let RA := Γ(A, ⊤)
    let RB := Γ(A, Wop)
    let eWi : (Zobj i).V ≅ AlgSpace.ofScheme.obj Wsch := Iso.refl _
    let eW : RW ≃+* Γ(Wsch, ⊤) :=
      assocSecS_structureSheafEquivOfIso X.toSchPseudofunctor (Zobj i) eWi
    let eBA_iso : Γ(Wsch, ⊤) ≅ RB :=
      A.presheaf.mapIso
        (CategoryTheory.eqToIso (Scheme.Opens.ι_image_top Wop).symm).op
    let eBA : Γ(Wsch, ⊤) ≃+* RB := eBA_iso.commRingCatIsoToRingEquiv
    let eS : RW ≃+* RB := eW.trans eBA
    haveI : IsMulCommutative RW :=
      assocSec_sectionsCommutative X.toSchPseudofunctor (Zover i)
    letI : Algebra R0 RW := (O.obj.map (a i).op).hom.toAlgebra
    letI : Module R0 (F.val.obj (op (Zover i))) :=
      Module.compHom _ (O.obj.map (a i).op).hom
    haveI : IsScalarTower R0 RW (F.val.obj (op (Zover i))) :=
      ⟨fun x y z => mul_smul _ _ _⟩
    have hstep : ∀ x : R0,
        algebraMap R0 RW x =
          ((structureSheaf X.toSchPseudofunctor).obj.map (toU i).op).hom x := by
      intro x
      change (O.obj.map (a i).op).hom x =
        ((structureSheaf X.toSchPseudofunctor).obj.map (toU i).op).hom x
      change ((structureSheaf X.toSchPseudofunctor).obj.map
          ((a i).left.op)).hom x = _
      rw [Over.mkIdTerminal_from_left]
      rfl
    have hBC : IsBaseChange RW
        (M := F.val.obj (op T))
        (N := F.val.obj (op (Zover i)))
        (show F.val.obj (op T) →ₗ[R0] F.val.obj (op (Zover i)) from
          (F.val.map (a i).op).hom) :=
      affineSlice_presentedSections_isBaseChange X.toSchPseudofunctor (a i) hUaff (hZaff i) F ⟨P_T⟩
    have hfiniteRW : Module.Finite RW (F.val.obj (op (Zover i))) := by
      haveI : Module.Finite R0 (F.val.obj (op T)) := hsec.1
      exact IsBaseChange.finite hBC
    letI : Algebra RA RB :=
      Scheme.algebra_section_section_basicOpen (X := A) (U := ⊤) (r i)
    have hBA : ∀ y : Γ(A, ⊤), eBA (Wop.ι.appTop.hom y) = algebraMap RA RB y := by
      intro y
      let eI : Wop ≅ Wop.ι ''ᵁ ⊤ :=
        CategoryTheory.eqToIso (Scheme.Opens.ι_image_top Wop).symm
      have hBAfun : ∀ z : Γ(Wsch, ⊤),
          eBA z = (A.presheaf.map (eI.op).hom).hom z := by
        intro z
        rfl
      rw [Scheme.Opens.ι_appTop]
      rw [hBAfun]
      have hcomp :
          (homOfLE (x := Wop.ι ''ᵁ ⊤) le_top).op ≫ (eI.op).hom =
            (homOfLE (x := Wop) le_top).op :=
        Subsingleton.elim _ _
      have happly :
          (A.presheaf.map (eI.op).hom).hom
              ((A.presheaf.map (homOfLE (x := Wop.ι ''ᵁ ⊤) le_top).op).hom y) =
            (A.presheaf.map (homOfLE (x := Wop) le_top).op).hom y := by
        have hmap :
            (A.presheaf.map (homOfLE (x := Wop.ι ''ᵁ ⊤) le_top).op) ≫
                (A.presheaf.map (eI.op).hom) =
              A.presheaf.map (homOfLE (x := Wop) le_top).op := by
          rw [← A.presheaf.map_comp, hcomp]
        exact congrArg (fun φ : Γ(A, ⊤) ⟶ Γ(A, Wop) => φ.hom y) hmap
      refine happly.trans ?_
      change (A.presheaf.map (homOfLE (x := Wop) le_top).op).hom y =
        algebraMap RA RB y
      have hAlg : algebraMap RA RB =
          (A.presheaf.map (homOfLE (x := Wop)
            (A.basicOpen_le (r i))).op).hom := rfl
      rw [hAlg]
    have hRS : ∀ x : R0, algebraMap RA RB (eA x) = eS (algebraMap R0 RW x) := by
      intro x
      have hyon : yoneda.preimage
          (eWi.inv.hom ≫ (EtaleSiteHom.φ (toU i)).hom ≫ eU.hom.hom) = Wop.ι := by
        apply CategoryTheory.Functor.map_injective yoneda
        rw [yoneda.map_preimage]
        have hφ : (EtaleSiteHom.φ (toU i)).hom =
            yoneda.map Wop.ι ≫ eU.inv.hom := rfl
        have heU : eU.inv.hom ≫ eU.hom.hom =
            𝟙 ((AlgSpace.ofScheme.obj A).obj) :=
          congrArg InducedCategory.Hom.hom eU.inv_hom_id
        have heWi : eWi.inv.hom = 𝟙 (yoneda.obj Wop.toScheme) := rfl
        rw [hφ, heWi]
        simp only [Category.id_comp, Category.assoc]
        rw [heU]
        exact Category.comp_id (yoneda.map Wop.ι)
      have hmap := assocSecS_structureSheafEquiv_natural X.toSchPseudofunctor
        (e' := eWi) (e := eU) (f := toU i) x
      rw [hyon] at hmap
      have hmap' : eW (((structureSheaf X.toSchPseudofunctor).obj.map (toU i).op).hom x) =
          Wop.ι.appTop.hom (eA x) := hmap
      rw [hstep x]
      change algebraMap RA RB (eA x) =
        eBA (eW (((structureSheaf X.toSchPseudofunctor).obj.map (toU i).op).hom x))
      rw [hmap', hBA]
    letI : Module RB (F.val.obj (op (Zover i))) :=
      Module.compHom _ eS.symm.toRingHom
    letI : Module RA (F.val.obj (op (Zover i))) :=
      Module.compHom _ (algebraMap RA RB)
    haveI : IsScalarTower RA RB (F.val.obj (op (Zover i))) := by
      refine ⟨fun x y z => ?_⟩
      change eS.symm (x • y) • z =
        eS.symm (algebraMap RA RB x) • (eS.symm y • z)
      rw [Algebra.smul_def, map_mul, smul_smul]
    let f' : F.val.obj (op T) →ₗ[RA] F.val.obj (op (Zover i)) :=
      { toFun := fun m => (F.val.map (a i).op).hom m
        map_add' := fun m n => ((F.val.map (a i).op).hom).map_add m n
        map_smul' := fun y m => by
          change (F.val.map (a i).op).hom (eA.symm y • m) =
            eS.symm (algebraMap RA RB y) • (F.val.map (a i).op).hom m
          have hy' : eS.symm (algebraMap RA RB y) =
              (O.obj.map (a i).op).hom (eA.symm y) := by
            have h := congrArg eS.symm (hRS (eA.symm y))
            rw [show algebraMap R0 RW =
                (RingCat.Hom.hom (O.obj.map (a i).op)) from
              RingHom.algebraMap_toAlgebra _] at h
            simpa using h
          rw [hy']
          exact (F.val.map (a i).op).hom.map_smul (eA.symm y) m }
    have hBC' : IsBaseChange RB f' := by
      refine Stacks.AlgebraicGeometry.TwistBaseChange.isBaseChange_of_ringEquiv
        (R := R0) (R' := RA) (S := RW) (S' := RB)
        (M := F.val.obj (op T)) (M' := F.val.obj (op T))
        (N := F.val.obj (op (Zover i))) (N' := F.val.obj (op (Zover i)))
        eA eS hRS (AddEquiv.refl _) ?_ (AddEquiv.refl _) ?_ ?_ hBC
      · intro x m
        exact hsmulA x m
      · intro s n
        change s • n = eS.symm (eS s) • n
        rw [eS.symm_apply_apply]
      · intro m
        rfl
    have hfree_base : Module.Free RB (RB ⊗[RA] M0) := by
      simpa [RB, RA, Wop, r] using (hg i.down.val).2
    have hfreeRB : Module.Free RB (F.val.obj (op (Zover i))) :=
      Module.Free.of_equiv' hfree_base hBC'.equiv
    have hfreeRW : Module.Free RW (F.val.obj (op (Zover i))) := by
      haveI : RingHomInvPair eS.symm.toRingHom eS.toRingHom :=
        RingHomInvPair.of_ringEquiv eS.symm
      haveI : RingHomInvPair eS.toRingHom eS.symm.toRingHom :=
        RingHomInvPair.of_ringEquiv_symm eS.symm
      haveI : Module.Free RB (F.val.obj (op (Zover i))) := hfreeRB
      refine Module.Free.of_equiv (R := RB) (R' := RW)
        (M := F.val.obj (op (Zover i))) (M' := F.val.obj (op (Zover i)))
        (σ := eS.symm.toRingHom) (σ' := eS.toRingHom) ?_
      exact
        { toFun := id
          invFun := id
          map_add' := fun x y => rfl
          map_smul' := fun b x => by
            change eS.symm b • x = eS.symm b • x
            rfl
          left_inv := fun x => rfl
          right_inv := fun x => rfl }
    exact ⟨hfreeRW, hfiniteRW⟩

  have hCov : ((etaleTopology X.toSchPseudofunctor).over U).CoversTop Zover := by
    change ((etaleTopology X.toSchPseudofunctor).over U).CoversTop
      (fun i => Over.mk (toU i))
    rw [CategoryTheory.GrothendieckTopology.coversTop_over_mk_iff (J := etaleTopology X.toSchPseudofunctor)]
    apply etaleTopology_sieve_mem_of_pointSurj
    · intro W f hf
      exact etaleSiteHom_isEtale X hX f
    · intro x
      let xA : Points (yoneda.obj A) := Points.map eU.hom.hom x
      obtain ⟨pt, hpt⟩ := exists_schemePoint_eq A xA
      obtain ⟨i, hip⟩ := exists_mem_basicOpen_of_span_eq_top r hspan pt
      let Wop : A.Opens := A.basicOpen (r i)
      let w : Wop.toScheme := ⟨pt, hip⟩
      refine ⟨Zobj i, toU i, ?_, schemePoint Wop.toScheme w, ?_⟩
      · rw [CategoryTheory.Sieve.mem_ofArrows_iff]
        exact ⟨i, 𝟙 _, by simp⟩
      · have ha_left : (a i).left = toU i := Over.mkIdTerminal_from_left (Zover i)
        have hφ : (EtaleSiteHom.φ (toU i)).hom =
            yoneda.map Wop.ι ≫ eU.inv.hom := rfl
        have hinv : Points.map eU.inv.hom (schemePoint A pt) = x := by
          have hxA : Points.map eU.hom.hom x = schemePoint A pt := hpt.symm
          calc
            Points.map eU.inv.hom (schemePoint A pt)
                = Points.map eU.inv.hom (Points.map eU.hom.hom x) := by rw [hxA]
            _ = Points.map (eU.hom.hom ≫ eU.inv.hom) x :=
                (pointsMap_comp eU.hom.hom eU.inv.hom x).symm
            _ = x := by
                have he : eU.hom.hom ≫ eU.inv.hom = 𝟙 U.V.obj := by
                  have h := congrArg InducedCategory.Hom.hom eU.hom_inv_id
                  simpa using h
                rw [he, pointsMap_id]
        show Points.map (EtaleSiteHom.φ (toU i)).hom (schemePoint Wop.toScheme w) = x
        rw [hφ, pointsMap_comp, schemePoint_map]
        have hW : Wop.ι w = pt := rfl
        rw [hW, hinv]

  have hgenData : ∀ i : I, ∃ σ : (F.over (Zover i)).GeneratingSections,
      IsIso σ.π ∧ Finite σ.I := by
    intro i
    let RW : Type (u + 1) := O.obj.obj (op (Zover i))
    let Mi := F.val.obj (op (Zover i))
    letI : Module.Free RW Mi := (hsec_i i).1
    letI : Module.Finite RW Mi := (hsec_i i).2
    let J : Type (u + 1) := Module.Free.ChooseBasisIndex RW Mi
    letI : Fintype J := Module.Free.ChooseBasisIndex.fintype RW Mi
    let b := Module.Free.chooseBasis RW Mi
    let RZsl := ((structureSheaf X.toSchPseudofunctor).over U).over (Zover i)
    let TZ : Over (Zover i) := Over.mk (𝟙 (Zover i))
    let hTZ : IsTerminal TZ := Over.mkIdTerminal
    let Mterm := (SheafOfModules.evaluation RZsl (op TZ)).obj (F.over (Zover i))
    let eRepr : Mterm ≅ (ModuleCat.free RW).obj J := b.repr.toModuleIso
    let eCoprod : (ModuleCat.free RW).obj J ≅
        (∐ fun _ : J => ModuleCat.of RW RW) :=
      (ModuleCat.coprodLinearEquivFinsupp.{u + 1, u + 1, u + 1}
        (ModuleCat.of RW RW) J).toModuleIso.symm
    let eM : Mterm ≅ (∐ fun _ : J => ModuleCat.of RW RW) := eRepr.trans eCoprod
    let L := associatedSheafFunctor RZsl hTZ
    let eAssoc : L.obj Mterm ≅ L.obj (∐ fun _ : J => ModuleCat.of RW RW) :=
      L.mapIso eM
    let eFreeA : L.obj (∐ fun _ : J => ModuleCat.of RW RW) ≅
        SheafOfModules.free (R := RZsl) J :=
      associatedSheafFreeIso RZsl hTZ J
    haveI hUnit : IsIso (associatedSheafAdjunction RZsl hTZ).unit :=
      affineSlice_overAffine_associatedSheaf_unit_isIso X.toSchPseudofunctor (hZaff i)
    haveI hCounit : IsIso ((associatedSheafAdjunction RZsl hTZ).counit.app (F.over (Zover i))) :=
      associatedSheafAdjunction_counit_app_isIso_of_presentation RZsl hTZ ⟨P_i i⟩
    let eCounit : L.obj Mterm ≅ F.over (Zover i) :=
      asIso ((associatedSheafAdjunction RZsl hTZ).counit.app (F.over (Zover i)))
    let eLToFree : L.obj Mterm ≅ SheafOfModules.free (R := RZsl) J :=
      (L.mapIso eM).trans eFreeA
    let eFreeIso : SheafOfModules.free (R := RZsl) J ≅ F.over (Zover i) :=
      eLToFree.symm.trans eCounit
    refine ⟨Stacks.SheafOfModules.GeneratingSections.ofIsoFree eFreeIso, ?_, ?_⟩
    · rw [Stacks.SheafOfModules.GeneratingSections.ofIsoFree_π]
      exact Iso.isIso_hom _
    · change Finite J
      infer_instance

  choose gen hGenIso hGenFin using hgenData
  let q : F.LocalGeneratorsData.{u + 1} :=
    { I := I
      X := Zover
      coversTop := hCov
      generators := gen }
  have hqLoc : q.IsLocallyFreeData := by
    refine ⟨fun i => ?_⟩
    change IsIso (gen i).π
    exact hGenIso i
  have hqFin : q.IsFiniteType := by
    refine ⟨fun i => ?_⟩
    change (gen i).IsFiniteType
    exact ⟨hGenFin i⟩
  exact ⟨q, hqLoc, hqFin⟩

end HodgeAtoms.Stack
