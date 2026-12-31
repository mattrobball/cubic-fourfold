module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.derived_pullback_top_homology
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Oka.AlgebraicGeometry.Modules.Coherent
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.pullback_iso.exists.exterior_unit_is_iso.pullback_stalk
import StacksFrontier.AlgebraicGeometry.Perfect.SingleDegreeOpen
import StacksFrontier.Homology.DerivedCategory.IsZero
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
import StacksFrontier.RingTheory.LocalRing.TensorNontrivial
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.FiniteType
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import Mathlib.LinearAlgebra.TensorProduct.Tower
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.FiniteTypeDegreeZero

public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- An object of the derived category of modules on a proper flat family `C to S`, over a
locally Noetherian base, whose homology sheaves are coherent and which is bounded above
on every affine open, is zero if its derived pullback to every geometric fibre of `S`
is zero: a nonzero top homology sheaf on an affine open has a point whose fibre is
nonzero by Nakayama, and that point lifts to a point of a geometric fibre, where the
top homology of the derived pullback is the ordinary pullback of the top homology. -/
theorem isZero_of_forall_isZero_derivedPullback_geometric_fibre
    {S C : Scheme.{u}} (p : C ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] [Flat p]
    (Q : DerivedCategory C.Modules)
    (hcoh : ∀ n : ℤ, SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor C.Modules n).obj Q))
    (hbdd : ∀ U : C.Opens, IsAffineOpen U → ∃ m : ℤ, ∀ n : ℤ, m < n → ∀ x : C, x ∈ U →
      IsZero (((DerivedCategory.homologyFunctor C.Modules n).obj Q).presheaf.stalk x))
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (s : Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ S),
      let hh := pullback.fst p s
      IsZero (L[hh].obj Q)) :
    IsZero Q := by
  by_contra hQ0
  have hA : ∃ n : ℤ, ¬ IsZero ((DerivedCategory.homologyFunctor C.Modules n).obj Q) := by
    by_contra hall
    push_neg at hall
    exact hQ0 ((Stacks.DerivedCategory.isZero_iff_forall_isZero_homology Q).mpr hall)
  obtain ⟨n0, hn0⟩ := hA
  have hex : ∃ x : C, ¬ IsZero
      (((DerivedCategory.homologyFunctor C.Modules n0).obj Q).presheaf.stalk x) := by
    by_contra hc
    push_neg at hc
    exact hn0 ((AlgebraicGeometry.Scheme.Modules.isZero_iff_forall_subsingleton_stalk
      ((DerivedCategory.homologyFunctor C.Modules n0).obj Q)).mpr
      fun x => AddCommGrpCat.isZero_iff_subsingleton.mp (hc x))
  obtain ⟨x0, hx0⟩ := hex
  obtain ⟨U, hUaff, hx0U, -⟩ := exists_isAffineOpen_mem_and_subset (x := x0) (U := ⊤) trivial
  obtain ⟨m0, hm0⟩ := hbdd U hUaff
  have htop : ∃ m : ℤ, (∃ x : C, x ∈ U ∧ ¬ IsZero
        (((DerivedCategory.homologyFunctor C.Modules m).obj Q).presheaf.stalk x)) ∧
      ∀ n : ℤ, m < n → ∀ x : C, x ∈ U → IsZero
        (((DerivedCategory.homologyFunctor C.Modules n).obj Q).presheaf.stalk x) := by
    obtain ⟨m, hmA, hmmax⟩ := Int.exists_greatest_of_bdd
      (P := fun n : ℤ => ∃ x : C, x ∈ U ∧ ¬ IsZero
        (((DerivedCategory.homologyFunctor C.Modules n).obj Q).presheaf.stalk x))
      ⟨m0, fun n hn => by
        by_contra hgt
        push_neg at hgt
        obtain ⟨x, hxU, hx⟩ := hn
        exact hx (hm0 n hgt x hxU)⟩ ⟨n0, x0, hx0U, hx0⟩
    refine ⟨m, hmA, fun n hn x hxU => ?_⟩
    by_contra hne
    exact absurd (hmmax n ⟨x, hxU, hne⟩) (not_le.mpr hn)
  obtain ⟨m, ⟨x, hxU, hxm⟩, hmmax⟩ := htop
  let ιU : U.toScheme ⟶ C := U.ι
  let QV := (Scheme.Modules.restrictFunctor ιU).mapDerivedCategory.obj Q
  have hstalkrestr : ∀ (F : C.Modules) (w : U.toScheme),
      ((Scheme.Modules.restrictFunctor ιU).obj F).presheaf.stalk w ≅
        F.presheaf.stalk (ιU w) :=
    fun F w => AlgebraicGeometry.PresheafedSpace.restrictStalkIso ⟨C, F.presheaf⟩
      U.isOpenEmbedding w
  have hQV : QV.IsLE m := by
    rw [@DerivedCategory.isLE_iff _ _ _ (HasDerivedCategory.standard _) QV m]
    intro n hn
    have e := (Stacks.AlgebraicGeometry.Scheme.Modules.homologyFunctor_mapDerivedCategory_restrictFunctor_iso
      ιU n).app Q
    refine e.isZero_iff.mpr ?_
    rw [AlgebraicGeometry.Scheme.Modules.isZero_iff_forall_subsingleton_stalk]
    intro w
    have h0 : IsZero ((((DerivedCategory.homologyFunctor C.Modules n).obj Q).presheaf.stalk
        (ιU w))) := hmmax n hn (ιU w) (by
      obtain ⟨y, hy⟩ := w
      exact hy)
    exact AddCommGrpCat.isZero_iff_subsingleton.mp
      ((hstalkrestr _ w).isZero_iff.mpr h0)
  have hFV : ¬ IsZero
      (((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk ⟨x, hxU⟩) := by
    have e := (Stacks.AlgebraicGeometry.Scheme.Modules.homologyFunctor_mapDerivedCategory_restrictFunctor_iso
      ιU m).app Q
    have erestr := hstalkrestr ((DerivedCategory.homologyFunctor C.Modules m).obj Q) ⟨x, hxU⟩
    have estalk := ((SheafOfModules.toSheaf U.toScheme.ringCatSheaf ⋙
      TopCat.Sheaf.forget AddCommGrpCat.{u} _ ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (⟨x, hxU⟩ : U.toScheme)).mapIso e)
    intro h0
    exact hxm (erestr.isZero_iff.mp (estalk.isZero_iff.mp h0))
  let K := AlgebraicClosure (C.residueField x)
  let tC : Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ C :=
    Spec.map (CommRingCat.ofHom (algebraMap (C.residueField x) K)) ≫
      C.fromSpecResidueField x
  let s : Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ S := tC ≫ p
  let hh := pullback.fst p s
  let u : Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ pullback p s :=
    pullback.lift tC (𝟙 _) (by simp [s])
  let ptK : Scheme.Spec.obj (op (CommRingCat.of K)) := IsLocalRing.closedPoint K
  let y : ↥(pullback p s) := u ptK
  have hy : hh y = x := by
    have h1 : hh y = tC ptK :=
      congrArg (fun φ : Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ C =>
        φ ptK) (pullback.lift_fst tC (𝟙 (Scheme.Spec.obj (op (CommRingCat.of K))))
          (by simp [s] : tC ≫ p = 𝟙 _ ≫ s))
    rw [h1]
    exact AlgebraicGeometry.Scheme.fromSpecResidueField_apply x _
  have hyU : y ∈ hh ⁻¹ᵁ U := by
    show hh y ∈ U
    rw [hy]
    exact hxU
  let hhV : (hh ⁻¹ᵁ U).toScheme ⟶ U.toScheme := hh ∣_ U
  let y' : (hh ⁻¹ᵁ U).toScheme := ⟨y, hyU⟩
  have hLhh : IsZero (L[hh].obj Q) := h K s
  have hLι : ∀ {W X : Scheme.{u}} (ι : W ⟶ X) [IsOpenImmersion ι] (R : DerivedCategory X.Modules),
      L[ι].obj R ≅ (Scheme.Modules.restrictFunctor ι).mapDerivedCategory.obj R := by
    intro W X ι _ R
    haveI : PreservesFiniteLimits (Scheme.Modules.pullback ι) := inferInstance
    haveI : PreservesFiniteColimits (Scheme.Modules.pullback ι) := inferInstance
    haveI : (Scheme.Modules.pullback ι).Additive := inferInstance
    letI := (Scheme.Modules.hasAbsoluteLeftDerivedPullback ι).choose
    haveI : (Scheme.Modules.pullback ι).mapDerivedCategory.IsLeftDerivedFunctor
        (Scheme.Modules.pullback ι).mapDerivedCategoryFactors.hom
        (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) :=
      Functor.isLeftDerivedFunctor_of_inverts _ _
        (Scheme.Modules.pullback ι).mapDerivedCategoryFactors
    let Fι := (Scheme.Modules.pullback ι).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := W.Modules)
    let αL := Fι.totalLeftDerivedCounit (DerivedCategory.Q (C := X.Modules))
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
    let e1 : L[ι] ≅ (Scheme.Modules.pullback ι).mapDerivedCategory :=
      Functor.leftDerivedUnique _ _ αL
        (Scheme.Modules.pullback ι).mapDerivedCategoryFactors.hom
        (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
    exact e1.app R ≪≫
      (CategoryTheory.NatIso.mapDerivedCategory
        (Scheme.Modules.restrictFunctorIsoPullback ι).symm).app R
  have hLhhV : IsZero (L[hhV].obj QV) := by
    let ιW : (hh ⁻¹ᵁ U).toScheme ⟶ pullback p s := (hh ⁻¹ᵁ U).ι
    have hsq : CommSq ιW hhV hh ιU :=
      ⟨(AlgebraicGeometry.morphismRestrict_ι hh U).symm⟩
    have e := (AlgebraicGeometry.Scheme.Modules.derivedPullbackSquareIso hh hhV ιU ιW hsq).app Q
    exact (((L[hhV].mapIso (hLι ιU Q).symm) ≪≫ e ≪≫ (hLι ιW (L[hh].obj Q))).isZero_iff.mpr
      ((Scheme.Modules.restrictFunctor ιW).mapDerivedCategory.map_isZero hLhh))
  obtain ⟨isoTop⟩ := schemeDerivedPullbackTopHomology hhV QV m hQV
  have hstalk0 : Subsingleton
      (((Scheme.Modules.pullback hhV).obj
        ((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV)).presheaf.stalk y') := by
    have h0 : IsZero ((Scheme.Modules.pullback hhV).obj
        ((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV)) :=
      isoTop.isZero_iff.mp ((DerivedCategory.homologyFunctor _ m).map_isZero hLhhV)
    exact (AlgebraicGeometry.Scheme.Modules.isZero_iff_forall_subsingleton_stalk _).mp h0 y'
  letI : Algebra (U.toScheme.presheaf.stalk (hhV y'))
      ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y') :=
    (hhV.stalkMap y').hom.toAlgebra
  letI : Module (U.toScheme.presheaf.stalk (hhV y'))
      ((((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk
        (hhV y'))) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := U.toScheme.presheaf)
      (((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).val) (hhV y')
  obtain ⟨e, -⟩ := HodgeAtoms.modulePullbackStalk hhV
    ((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV) y'
  have htensor : ¬ Subsingleton (TensorProduct
      (U.toScheme.presheaf.stalk (hhV y')) ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')
      ((((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk
        (hhV y')))) := by
    have hhVy' : hhV y' = ⟨x, hxU⟩ := Subtype.ext (by
      rw [AlgebraicGeometry.morphismRestrict_base_coe]; exact hy)
    have hM0 : ¬ IsZero ((((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk
        (hhV y'))) := by
      rw [hhVy']; exact hFV
    haveI : Nontrivial ((((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk
        (hhV y'))) :=
      not_subsingleton_iff_nontrivial.mp (AddCommGrpCat.isZero_iff_subsingleton.not.mp hM0)
    haveI : SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor C.Modules m).obj Q) :=
      hcoh m
    haveI : ((DerivedCategory.homologyFunctor C.Modules m).obj Q).IsFiniteType :=
      (hcoh m).isFiniteType
    have e_m := (Stacks.AlgebraicGeometry.Scheme.Modules.homologyFunctor_mapDerivedCategory_restrictFunctor_iso
      ιU m).app Q
    have hfinpull : (((Scheme.Modules.pullback ιU).obj
        ((DerivedCategory.homologyFunctor C.Modules m).obj Q))).IsFiniteType := inferInstance
    haveI : (((Scheme.Modules.restrictFunctor ιU).obj
        ((DerivedCategory.homologyFunctor C.Modules m).obj Q))).IsFiniteType :=
      Stacks.SheafOfModules.IsFiniteType.of_iso
        (M := ((Scheme.Modules.pullback ιU).obj
          ((DerivedCategory.homologyFunctor C.Modules m).obj Q)))
        (N := ((Scheme.Modules.restrictFunctor ιU).obj
          ((DerivedCategory.homologyFunctor C.Modules m).obj Q)))
        hfinpull
        ((Scheme.Modules.restrictFunctorIsoPullback ιU).symm.app _)
    haveI : (((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV)).IsFiniteType :=
      Stacks.SheafOfModules.IsFiniteType.of_iso
        (M := ((Scheme.Modules.restrictFunctor ιU).obj
          ((DerivedCategory.homologyFunctor C.Modules m).obj Q)))
        (N := ((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV))
        inferInstance e_m.symm
    have hMfin : Module.Finite (U.toScheme.presheaf.stalk (hhV y'))
        ((((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk
          (hhV y'))) :=
      Stacks.SheafOfModules.finite_stalk U.toScheme.sheaf _ (hhV y')
    haveI : Module.Finite (U.toScheme.presheaf.stalk (hhV y'))
        (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y'))) := inferInstance
    haveI : Nontrivial (TensorProduct (U.toScheme.presheaf.stalk (hhV y'))
        ((((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk
          (hhV y')))
        (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))) :=
      Stacks.LocalRing.nontrivial_tensorProduct _ _
    haveI : Nontrivial (TensorProduct (U.toScheme.presheaf.stalk (hhV y'))
        (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
        ((((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk
          (hhV y')))) :=
      (TensorProduct.comm _ _ _).toEquiv.nontrivial
    letI : Algebra (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) :=
      (IsLocalRing.ResidueField.map (hhV.stalkMap y').hom).toAlgebra
    letI : Algebra (U.toScheme.presheaf.stalk (hhV y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) :=
      (RingHom.comp (algebraMap ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')))
        (hhV.stalkMap y').hom).toAlgebra
    have halgκ : algebraMap (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) =
        IsLocalRing.ResidueField.map (hhV.stalkMap y').hom := rfl
    have halgRVκ : algebraMap (U.toScheme.presheaf.stalk (hhV y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) =
        RingHom.comp (algebraMap ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')
          (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')))
          (hhV.stalkMap y').hom := rfl
    have halgRV : algebraMap (U.toScheme.presheaf.stalk (hhV y'))
        ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y') = (hhV.stalkMap y').hom := rfl
    have hTκV : IsScalarTower (U.toScheme.presheaf.stalk (hhV y'))
        (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) :=
      ⟨fun r c w => by
        simp [Algebra.smul_def, halgκ, halgRVκ, IsLocalRing.ResidueField.map_residue, mul_assoc]⟩
    haveI := hTκV
    have hTRW : IsScalarTower (U.toScheme.presheaf.stalk (hhV y'))
        ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) :=
      ⟨fun r s w => by simp [Algebra.smul_def, halgRVκ, halgRV, map_mul, mul_assoc]⟩
    haveI := hTRW
    have hSelfRVκW : IsScalarTower (U.toScheme.presheaf.stalk (hhV y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) :=
      ⟨fun r c w => by simp [Algebra.smul_def, mul_assoc]⟩
    haveI := hSelfRVκW
    have hSelfκVκW : IsScalarTower (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) :=
      ⟨fun r c w => by simp [Algebra.smul_def, mul_assoc]⟩
    haveI := hSelfκVκW
    have hSelfRWκW : IsScalarTower ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) :=
      ⟨fun r c w => by simp [Algebra.smul_def, mul_assoc]⟩
    haveI := hSelfRWκW
    obtain ⟨a, b, hab⟩ := exists_pair_ne
      (TensorProduct (U.toScheme.presheaf.stalk (hhV y'))
        (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
        ((((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk
          (hhV y'))))
    let v := a - b
    have hv : v ≠ 0 := sub_ne_zero.mpr hab
    haveI : Nontrivial (TensorProduct
        (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        (TensorProduct (U.toScheme.presheaf.stalk (hhV y'))
          (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
          ((((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk
            (hhV y'))))) :=
      TensorProduct.nontrivial_of_linearMap_injective_of_flat_left
        (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        (TensorProduct (U.toScheme.presheaf.stalk (hhV y'))
          (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
          ((((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk
            (hhV y'))))
        (LinearMap.toSpanSingleton _ _ v) (by
          intro a b hab
          simp only [LinearMap.toSpanSingleton_apply] at hab
          have h0 : (a - b) • v = 0 := by
            have h := sub_smul a b v
            rw [hab, sub_self] at h
            exact h
          rcases smul_eq_zero.mp h0 with h | h
          · exact sub_eq_zero.mp h
          · exact absurd h hv)
    haveI : IsScalarTower (U.toScheme.presheaf.stalk (hhV y'))
        (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
        (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y'))) :=
      ⟨fun r c w => by simp [Algebra.smul_def, mul_assoc]⟩
    haveI : IsScalarTower (U.toScheme.presheaf.stalk (hhV y'))
        ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')
        ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y') :=
      ⟨fun r c w => by simp [Algebra.smul_def, mul_assoc]⟩
    haveI : IsScalarTower (U.toScheme.presheaf.stalk (hhV y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) :=
      ⟨fun r c w => by simp [Algebra.smul_def, mul_assoc]⟩
    haveI : IsScalarTower (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) :=
      ⟨fun r c w => by simp [Algebra.smul_def, mul_assoc]⟩
    haveI : IsScalarTower ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) :=
      ⟨fun r c w => by simp [Algebra.smul_def, mul_assoc]⟩
    haveI : SMulCommClass (U.toScheme.presheaf.stalk (hhV y'))
        (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
        (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y'))) :=
      ⟨fun r b m => by simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]; ring⟩
    haveI : SMulCommClass (U.toScheme.presheaf.stalk (hhV y'))
        ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')
        ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y') :=
      ⟨fun r b m => by simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]; ring⟩
    haveI : SMulCommClass (U.toScheme.presheaf.stalk (hhV y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) :=
      ⟨fun r b m => by simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]; ring⟩
    haveI : SMulCommClass (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) :=
      ⟨fun r b m => by simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]; ring⟩
    haveI : SMulCommClass ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')) :=
      ⟨fun r b m => by simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]; ring⟩
    haveI : Nontrivial (TensorProduct (U.toScheme.presheaf.stalk (hhV y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        ((((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk
          (hhV y')))) :=
      (@TensorProduct.AlgebraTensorModule.cancelBaseChange
        (U.toScheme.presheaf.stalk (hhV y'))
        (IsLocalRing.ResidueField (U.toScheme.presheaf.stalk (hhV y')))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        ((((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk
          (hhV y'))) _ _ _ _ _ _ _ _ _ hTκV hSelfRVκW _ _ _ hSelfκVκW).symm.toEquiv.nontrivial
    have h1 : Nontrivial (TensorProduct ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        (TensorProduct (U.toScheme.presheaf.stalk (hhV y'))
          ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')
          ((((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk
            (hhV y'))))) :=
      (@TensorProduct.AlgebraTensorModule.cancelBaseChange
        (U.toScheme.presheaf.stalk (hhV y'))
        ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y')
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        (IsLocalRing.ResidueField ((hh ⁻¹ᵁ U).toScheme.presheaf.stalk y'))
        ((((DerivedCategory.homologyFunctor U.toScheme.Modules m).obj QV).presheaf.stalk
          (hhV y'))) _ _ _ _ _ _ _ _ _ hTRW hSelfRVκW _ _ _ hSelfRWκW).toEquiv.nontrivial
    intro hsub
    haveI := hsub
    exact not_subsingleton_iff_nontrivial.mpr h1 inferInstance
  haveI := hstalk0
  exact htensor ⟨fun a b => by
    rw [← e.apply_symm_apply a, ← e.apply_symm_apply b]
    congr 1
    exact Subsingleton.elim _ _⟩

end HodgeAtoms
