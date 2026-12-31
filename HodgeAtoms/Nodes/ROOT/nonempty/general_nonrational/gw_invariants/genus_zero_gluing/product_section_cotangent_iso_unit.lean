module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.spec_algClosed_invertible_iso_unit

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `K` be an algebraically closed field in universe `0`, `M` a Deligne–Mumford stack over
`Spec K`, `p : P ⟶ Spec K` a smooth scheme morphism of relative dimension one, and `z : Spec K ⟶ P`
a section of `p`. Then the 2-fibre product `U = M ×_{Spec K} P` is a Deligne–Mumford stack, the
constant section `σ : M ⟶ U` induced by `z` satisfies `σ ≫ fst = id_M` and `σ ≫ snd = toBase ≫ z`,
and the pulled-back relative differential sheaf `stackSectionCotangentModule` along `(fst, σ)` is
isomorphic to the unit sheaf of modules (and in particular invertible). -/
theorem productStackSectionCotangent_iso_unit_of_smooth_spec_algClosed
    (K : Type 0) [Field K] [IsAlgClosed K]
    (M : StackOver (Spec (CommRingCat.of K))) (hM : IsDeligneMumford M.X)
    (P : Scheme.{0}) (p : P ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 p]
    (z : Spec (CommRingCat.of K) ⟶ P) (hz : z ≫ p = 𝟙 (Spec (CommRingCat.of K))) :
    let pS := HodgeAtoms.schemeStackMap p
    let zS := HodgeAtoms.schemeStackMap z
    let U := twoFibreProductStack M.toBase pS
    ∃ (hU : IsDeligneMumford U) (σ : StackInGroupoids.Hom M.X U),
      σ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.toBase pS) =
        Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor ∧
      σ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} M.toBase pS) = M.toBase.vcomp zS ∧
      Nonempty (stackSectionCotangentModule hM hU
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.toBase pS) σ ≅
        SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing M.X.toSchPseudofunctor))) ∧
      TauCeti.SheafOfModules.IsInvertible.{1, 1, 1}
        (stackSectionCotangentModule hM hU
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.toBase pS) σ) := by
  intro pS zS U
  let S : Scheme.{0} := Spec (CommRingCat.of K)
  let hS : IsDeligneMumford (schemeStack S) := schemeStack_isDeligneMumford S
  let hP : IsDeligneMumford (schemeStack P) := schemeStack_isDeligneMumford P
  have : Smooth p :=
    ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      (n := 1) p).1 inferInstance).1
  have hpSmooth : IsRepresentableWith (HoldsViaSome @Smooth) pS :=
    schemeStackMap_isRepresentableWith_smooth p
  have hpRep : IsRepresentableWith (fun _ _ _ => True) pS :=
    ⟨hpSmooth.1, hpSmooth.2.1, fun T t => ⟨(hpSmooth.2.2 T t).choose, trivial⟩⟩
  have hU : IsDeligneMumford U :=
    twoFibreProductStack_isDeligneMumford M.toBase pS hM hS.isAlgebraicStack hP.isAlgebraicStack
      hpRep
  have hcomp :
      Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor) M.toBase =
      Pseudofunctor.StrongTrans.vcomp (M.toBase.vcomp zS) pS := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    have hL : pt (yoneda.obj S)
        ((((Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor).vcomp M.toBase).app
          (.mk (op V))).toFunctor.obj x) =
        pt (yoneda.obj S) ((M.toBase.app (.mk (op V))).toFunctor.obj x) := rfl
    have hR : pt (yoneda.obj S)
        ((((M.toBase.vcomp zS).vcomp pS).app (.mk (op V))).toFunctor.obj x) =
        pt (yoneda.obj S) ((M.toBase.app (.mk (op V))).toFunctor.obj x) ≫ z ≫ p := by
      change pt (yoneda.obj S)
          (((HodgeAtoms.schemeStackMap p).app (.mk (op V))).toFunctor.obj
            (((HodgeAtoms.schemeStackMap z).app (.mk (op V))).toFunctor.obj
              ((M.toBase.app (.mk (op V))).toFunctor.obj x))) = _
      rw [HodgeAtoms.schemeStackMap_def p, HodgeAtoms.schemeStackMap_def z]
      change (pt (yoneda.obj S) ((M.toBase.app (.mk (op V))).toFunctor.obj x) ≫ z) ≫ p =
        pt (yoneda.obj S) ((M.toBase.app (.mk (op V))).toFunctor.obj x) ≫ z ≫ p
      exact Category.assoc _ _ _
    rw [hL, hR, hz, Category.comp_id]
  let σ : StackInGroupoids.Hom M.X U :=
    HodgeAtoms.schemeStackPullbackPair (f := M.toBase) (g := pS)
      (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor) (M.toBase.vcomp zS) hcomp
  have hσ_fst : σ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.toBase pS) =
      Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor :=
    HodgeAtoms.schemeStackPullbackPair_fst _ _ hcomp
  have hσ_snd : σ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} M.toBase pS) =
      M.toBase.vcomp zS :=
    HodgeAtoms.schemeStackPullbackPair_snd _ _ hcomp
  let qπ : StackInGroupoids.Hom U M.X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.toBase pS
  let qP : StackInGroupoids.Hom U (schemeStack P) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} M.toBase pS
  have hCart : IsTwoCartesian (A := U) (B := schemeStack P) (C := M.X) (D := schemeStack S)
      qP qπ pS M.toBase :=
    HodgeAtoms.isTwoCartesian_snd_fst M.toBase pS
  let ΩP : DifferentialStackModules (schemeStack P) :=
    (HodgeAtoms.sheafDifferentialPair
      (inducedEtaleRingedToposMorphism pS hS hP).structureMap).1
  let ΩU : DifferentialStackModules U :=
    (HodgeAtoms.sheafDifferentialPair
      (inducedEtaleRingedToposMorphism qπ hM hU).structureMap).1
  obtain ⟨eΩ, -⟩ :=
    (HodgeAtoms.dmRelativeDifferentialBaseChange hS hP hM hU pS qπ M.toBase qP hCart).exists
  rw [HodgeAtoms.dmModulePullback_def] at eΩ
  have step1 : dmModulePullbackObj hU hM σ ΩU ≅
      dmModulePullbackObj hU hM σ (dmModulePullbackObj hP hU qP ΩP) := by
    have h := (HodgeAtoms.dmModulePullback σ hU hM).mapIso eΩ.symm
    rwa [HodgeAtoms.dmModulePullback_def] at h
  have step2 : dmModulePullbackObj hU hM σ (dmModulePullbackObj hP hU qP ΩP) ≅
      dmModulePullbackObj hP hM (σ.vcomp qP) ΩP :=
    (dmModulePullbackCompIso hP hU hM qP σ ΩP).symm
  have step3 : dmModulePullbackObj hP hM (σ.vcomp qP) ΩP ≅
      dmModulePullbackObj hP hM (M.toBase.vcomp zS) ΩP :=
    dmModulePullbackTwoIso hP hM (eqToIso hσ_snd) ΩP
  have step4 : dmModulePullbackObj hP hM (M.toBase.vcomp zS) ΩP ≅
      dmModulePullbackObj hS hM M.toBase (dmModulePullbackObj hP hS zS ΩP) :=
    dmModulePullbackCompIso hP hS hM zS M.toBase ΩP
  obtain ⟨eBase⟩ := schemeStackSectionCotangent_iso_unit_of_smooth_spec_algClosed K P p z
  have eBase' : dmModulePullbackObj hP hS zS ΩP ≅
      SheafOfModules.unit
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack S).toSchPseudofunctor)) := by
    rw [stackSectionCotangentModule_eq hS hP pS zS, HodgeAtoms.dmModulePullback_def] at eBase
    exact eBase
  have step5 : dmModulePullbackObj hS hM M.toBase (dmModulePullbackObj hP hS zS ΩP) ≅
      dmModulePullbackObj hS hM M.toBase
        (SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing (schemeStack S).toSchPseudofunctor))) := by
    have h := (HodgeAtoms.dmModulePullback M.toBase hS hM).mapIso eBase'
    rwa [HodgeAtoms.dmModulePullback_def] at h
  obtain ⟨eUnit⟩ := modulePullback_unitIso
    (structureSheafCommRing (schemeStack S).toSchPseudofunctor)
    (structureSheafCommRing M.X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism M.toBase hS hM)
  have eTot : stackSectionCotangentModule hM hU qπ σ ≅
      SheafOfModules.unit
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing M.X.toSchPseudofunctor)) := by
    rw [stackSectionCotangentModule_eq hM hU qπ σ, HodgeAtoms.dmModulePullback_def]
    exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans eUnit.symm))))
  have hUnitInv : TauCeti.SheafOfModules.IsInvertible.{1, 1, 1}
      (SheafOfModules.unit
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing M.X.toSchPseudofunctor))) := by
    refine TauCeti.SheafOfModules.IsInvertible.of_bijective_smul.{1, 1, 1}
      (fun W : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor => W)
      (fun W => (etaleTopology M.X.toSchPseudofunctor).superset_covering
        (fun _ f _ => (Sieve.mem_ofObjects_iff _ f).2 ⟨_, ⟨f⟩⟩)
        ((etaleTopology M.X.toSchPseudofunctor).top_mem W))
      (fun W => (1 : (structureSheafCommRing M.X.toSchPseudofunctor).obj.obj (op W)))
      (fun W Y f => ?_)
    have hfun : (fun r : (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing M.X.toSchPseudofunctor)).obj.obj (op Y) =>
        r • (SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing M.X.toSchPseudofunctor))).val.map f.op
          (1 : (structureSheafCommRing M.X.toSchPseudofunctor).obj.obj (op W))) = id := by
      funext r
      change r * ((TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing M.X.toSchPseudofunctor)).obj.map f.op).hom 1 = r
      rw [map_one, mul_one]
    rw [hfun]
    exact Function.bijective_id
  have hSecInv : TauCeti.SheafOfModules.IsInvertible.{1, 1, 1}
      (stackSectionCotangentModule hM hU qπ σ) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso.{1, 1, 1} (h := hUnitInv) eTot.symm
  exact ⟨hU, σ, hσ_fst, hσ_snd, ⟨eTot⟩, hSecInv⟩

end HodgeAtoms.Stack
