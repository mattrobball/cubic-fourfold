module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalCycleValue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalCycleValue.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.sheaf_differentials_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor





namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)




end RelativeDmCotangentPresentationMap

/-- An isomorphism from the degree `n` homology of an object concentrated in
degree `n` to `J` comes from a unique isomorphism to `J` placed in degree `n`. -/
private theorem existsUnique_iso_singleFunctor_obj_of_iso_homologyFunctor_obj
    {D : Type*} [CategoryTheory.Category D] [CategoryTheory.Abelian D]
    [HasDerivedCategory D] {X : DerivedCategory D} {n : ℤ}
    [X.IsGE n] [X.IsLE n] {J : D}
    (e : (DerivedCategory.homologyFunctor D n).obj X ≅ J) :
    ∃! d : X ≅ (DerivedCategory.singleFunctor D n).obj J,
      (DerivedCategory.homologyFunctor D n).map d.hom ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app J = e.hom := by
  obtain ⟨Y, ⟨i⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X n
  set φ : (DerivedCategory.homologyFunctor D n).obj X ≅ Y :=
    (DerivedCategory.homologyFunctor D n).mapIso i ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).app Y with hφdef
  set b : Y ≅ J := φ.symm ≪≫ e with hbdef
  refine ⟨i ≪≫ (DerivedCategory.singleFunctor D n).mapIso b, ?_, ?_⟩
  · have hnat : (DerivedCategory.homologyFunctor D n).map
        ((DerivedCategory.singleFunctor D n).map b.hom) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app J =
        (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app Y ≫ b.hom := by
      have h := (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.naturality b.hom
      exact h
    calc (DerivedCategory.homologyFunctor D n).map
          ((i ≪≫ (DerivedCategory.singleFunctor D n).mapIso b).hom) ≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app J
        = (DerivedCategory.homologyFunctor D n).map i.hom ≫
            ((DerivedCategory.homologyFunctor D n).map
              ((DerivedCategory.singleFunctor D n).map b.hom) ≫
              (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app J) := by
          simp [Category.assoc]
      _ = (DerivedCategory.homologyFunctor D n).map i.hom ≫
            ((DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app Y ≫ b.hom) := by
          rw [hnat]
      _ = φ.hom ≫ b.hom := by
          rw [hφdef]
          simp [Category.assoc]
      _ = e.hom := by
          simp [hbdef, Category.assoc]
  · intro d' hd'
    obtain ⟨b', hb'⟩ :=
      (DerivedCategory.singleFunctor D n).map_surjective (i.inv ≫ d'.hom)
    have hnat' : (DerivedCategory.homologyFunctor D n).map
        ((DerivedCategory.singleFunctor D n).map b') ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app J =
        (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app Y ≫ b' := by
      have h :=
        (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.naturality b'
      exact h
    have hbS : (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app Y ≫ b.hom =
        (DerivedCategory.homologyFunctor D n).map i.inv ≫ e.hom := by
      simp [hbdef, hφdef, Category.assoc]
    have hkey :
        (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app Y ≫ b' =
          (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app Y ≫ b.hom := by
      rw [hbS, ← hnat', hb']
      simp only [Functor.map_comp, Category.assoc, hd']
    have hb'eq : b' = b.hom :=
      (cancel_epi
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app Y)).mp hkey
    apply Iso.ext
    calc d'.hom = i.hom ≫ (i.inv ≫ d'.hom) := by simp
      _ = i.hom ≫ (DerivedCategory.singleFunctor D n).map b.hom := by rw [← hb', hb'eq]
      _ = (i ≪≫ (DerivedCategory.singleFunctor D n).mapIso b).hom := by simp










section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)


variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

set_option maxHeartbeats 2000000 in
/-- For a locally surjective square-zero quotient, the lower cotangent truncation is
the kernel module in degree minus one. Its identification is fixed by the
classes of kernel sections in the standard polynomial resolution. -/
theorem cotangentConormalTruncation_existsUnique
    (J : SheafOfModules.{w} (ringCatSheaf B))
    (m : (SheafOfModules.restrictScalars
      ((sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ)).obj J ⟶
        SheafOfModules.unit (ringCatSheaf A))
    (_surj : Sheaf.IsLocallySurjective φ)
    (_inj : ∀ V : C, Function.Injective (m.val.app (op V)))
    (_ker : ∀ (V : C) (a : A.obj.obj (op V)),
      φ.hom.app (op V) a = 0 ↔ a ∈ Set.range (m.val.app (op V)))
    (_sq : ∀ (V : C) (s t : J.val.obj (op V)),
      @Mul.mul (A.obj.obj (op V)) inferInstance
        (m.val.app (op V) s) (m.val.app (op V) t) = 0) :
    let K := cotangentCochainComplexOfSheafMap φ
    let L := DerivedCategory.Q.obj K
    let tr := (DerivedCategory.TStructure.t.truncGEπ (-1)).app L
    let S := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf B)) (-1)
    ∃! e : (DerivedCategory.TStructure.t.truncGE (-1)).obj L ≅ S.obj J,
      let H := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf B)) (-1)
      let f : K.cycles (-1) ⟶ J := K.homologyπ (-1) ≫
        (DerivedCategory.homologyFunctorFactors _ (-1)).inv.app K ≫ H.map (tr ≫ e.hom) ≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).hom.app J
      ∀ (V : C) (s : J.val.obj (op V)),
        ∃ z : (K.cycles (-1)).val.obj (op V),
          (K.iCycles (-1)).val.app (op V) z =
            cotangentConormalCycleValue φ V (m.val.app (op V) s) ∧
          f.val.app (op V) z = s := by
  intro K L tr S
  obtain ⟨eh, heh, huniq⟩ := cotangentConormalHomology_existsUnique φ J m _surj _inj _ker _sq
  have hLpos : ∀ i : ℤ, 0 < i →
      Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj L) := by
    intro i hi
    have hXi : Limits.IsZero (K.X i) := by
      apply HomologicalComplex.isZero_extend_X
      intro n hn
      rw [ComplexShape.embeddingDownNat_f] at hn
      have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      omega
    have hKh : Limits.IsZero (K.homology i) :=
      (K.exactAt_iff_isZero_homology i).mp (ShortComplex.exact_of_isZero_X₂ (K.sc i) hXi)
    exact hKh.of_iso ((DerivedCategory.homologyFunctorFactors _ i).app K)
  have hH0 : Limits.IsZero ((DerivedCategory.homologyFunctor _ 0).obj L) := by
    obtain ⟨eaug, heaugspec⟩ := cotangentDegreeZeroAugmentation_map_exists φ
    haveI hiso := cotangentDegreeZeroAugmentation_homology_iso φ eaug heaugspec
    have hΩ : Limits.IsZero (sheafDifferentialPair φ).1 :=
      HodgeAtoms.sheafDifferentialPair_isZero_of_isLocallySurjective φ _surj
    have eiso : (DerivedCategory.homologyFunctor _ 0).obj L ≅ (sheafDifferentialPair φ).1 :=
      asIso ((DerivedCategory.homologyFunctor _ 0).map (DerivedCategory.Q.map eaug)) ≪≫
        (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
        HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _
    exact hΩ.of_iso eiso
  have htrIso : ∀ i : ℤ, (-1 : ℤ) ≤ i →
      IsIso ((DerivedCategory.homologyFunctor _ i).map tr) := fun i hi =>
    DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app L hi
  haveI hTGE : ((DerivedCategory.TStructure.t.truncGE (-1)).obj L).IsGE (-1) :=
    DerivedCategory.TStructure.t.isGE_truncGE_obj L (-1) (-1)
  haveI hTLE : ((DerivedCategory.TStructure.t.truncGE (-1)).obj L).IsLE (-1) := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    haveI : IsIso ((DerivedCategory.homologyFunctor _ i).map tr) := htrIso i (by omega)
    have hLi : Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj L) := by
      rcases eq_or_lt_of_le (show (0 : ℤ) ≤ i by omega) with h0 | hpos
      · rw [← h0]
        exact hH0
      · exact hLpos i hpos
    exact hLi.of_iso (asIso ((DerivedCategory.homologyFunctor _ i).map tr)).symm
  haveI : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map tr) := htrIso (-1) le_rfl
  obtain ⟨d, hdEq, hdUniq⟩ :=
    existsUnique_iso_singleFunctor_obj_of_iso_homologyFunctor_obj
      ((asIso ((DerivedCategory.homologyFunctor _ (-1)).map tr)).symm ≪≫
        ((DerivedCategory.homologyFunctorFactors _ (-1)).app K ≪≫ eh))
  refine ⟨d, ?_, ?_⟩
  · intro V s
    obtain ⟨z, hz1, hz2⟩ := heh V s
    refine ⟨z, ?_, ?_⟩
    · exact hz1.trans
        (cotangentConormalCycleValue_eq φ V (m.val.app (op V) s)).symm
    · have hfd : (K.homologyπ (-1) ≫
          (DerivedCategory.homologyFunctorFactors _ (-1)).inv.app K ≫
          (DerivedCategory.homologyFunctor _ (-1)).map (tr ≫ d.hom) ≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).hom.app J)
          = K.homologyπ (-1) ≫ eh.hom := by
        simp [Category.assoc, hdEq]
      have happly := congrArg (fun g : K.cycles (-1) ⟶ J => g.val.app (op V) z) hfd
      exact happly.trans hz2
  · intro e' he'
    apply hdUniq e'
    set isoFrom' : K.homology (-1) ≅ J :=
      (DerivedCategory.homologyFunctorFactors _ (-1)).symm.app K ≪≫
        asIso ((DerivedCategory.homologyFunctor _ (-1)).map tr) ≪≫
        (((DerivedCategory.homologyFunctor _ (-1)).mapIso e') ≪≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).app J) with hisoFrom'
    have hprop : ∀ (V : C) (s : J.val.obj (op V)),
        ∃ z : (K.cycles (-1)).val.obj (op V),
          (K.iCycles (-1)).val.app (op V) z =
            (((AlgebraicTopology.alternatingFaceMapComplex _).obj
              (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
                (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv.val.app (op V)
              (cotangentSheafGenerator φ 1 V
                  (MvPolynomial.X (MvPolynomial.C (m.val.app (op V) s))) -
                cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C 0))) ∧
          (K.homologyπ (-1) ≫ isoFrom'.hom).val.app (op V) z = s := by
      intro V s
      obtain ⟨z, hz1, hz2⟩ := he' V s
      refine ⟨z, hz1.trans (cotangentConormalCycleValue_eq φ V (m.val.app (op V) s)), ?_⟩
      have hmeq : (K.homologyπ (-1) ≫ isoFrom'.hom) =
          (K.homologyπ (-1) ≫ (DerivedCategory.homologyFunctorFactors _ (-1)).inv.app K ≫
            (DerivedCategory.homologyFunctor _ (-1)).map (tr ≫ e'.hom) ≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).hom.app J) := by
        simp [hisoFrom', Category.assoc]
      have happly := congrArg (fun g : K.cycles (-1) ⟶ J => g.val.app (op V) z) hmeq
      exact happly.trans hz2
    have hIsoEq : isoFrom' = eh := huniq isoFrom' hprop
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
    rw [← congrArg Iso.hom hIsoEq]
    simp [hisoFrom', Category.assoc]








end





section RingedIsoHelpers

universe w




end RingedIsoHelpers









section

universe w




end

section




end




section DerivedDifference




end DerivedDifference

section TopDegreePullback

universe w






end TopDegreePullback





section DmDiagonal







end DmDiagonal

section BaseChangedLiftingProblem
















end BaseChangedLiftingProblem

end HodgeAtoms.Stack
