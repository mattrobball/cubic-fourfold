module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.term_inclusion
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_fibre
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory HomologicalComplex MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))
attribute [local instance] etaleSite_hasPullbacks
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem bigJFixed_frame_dual_sum {X S : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsAlgebraicStack S} {P : RelativeDmCotangentPresentation f}
    {A B C D E F : DifferentialStackModules X}
    {d : A ⟶ B} {d' : C ⟶ D} {d₀ : E ⟶ F}
    {ψ : Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶ P.cotangentObject hX hS}
    {χ : Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d' (by decide)) ⟶ P.cotangentObject hX hS}
    {φ : Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d₀ (by decide)) ⟶ P.cotangentObject hX hS}
    {M N : StackFiniteLocallyFreeModule X}
    {e : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale M) ≅ A.dual}
    {g : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ C.dual}
    {u : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_biprod M N)) ≅ E.dual}
    (p : BigJFixedTermInclusion d d₀ ψ φ (stackFiniteLocallyFree_biprod_fst M N) e u)
    (q : BigJFixedTermInclusion d' d₀ χ φ (stackFiniteLocallyFree_biprod_snd M N) g u)
    (hn : IsIso (biprod.desc p.neg q.neg)) (hz : IsIso (biprod.desc p.zero q.zero))
    (W : RelativeConeEmbeddingChart f) {l r : ℕ}
    (y : Fin l → A.val.obj (op (normalSheafChartEtaleObject W).object))
    (z : Fin r → C.val.obj (op (normalSheafChartEtaleObject W).object))
    {s : Fin l → M.carrier.val.obj (op W.point)} {t : Fin r → N.carrier.val.obj (op W.point)}
    (ha : (
        let R := structureSheafCommRing X.toSchPseudofunctor
        let Z := (normalSheafChartEtaleObject W).object
        ∃ (ι : Fin l → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
            (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj A))
          (π : Fin l → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj A ⟶
            𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z)))))
          (ts : Fin l → ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier Z)),
          ∑ k, π k ≫ ι k = 𝟙 _ ∧
          (∀ k, (ι k).val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))) = y k) ∧
          (∀ i k, evaluateSheafDualSection R A Z (y k)
              (e.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection M (op Z) (ts i))) =
            (π i).val.app (op (Over.mk (𝟙 Z))) ((ι k).val.app (op (Over.mk (𝟙 Z)))
              (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))))) ∧
          ∀ k, (ts k).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = s k))
    (hb : (
        let R := structureSheafCommRing X.toSchPseudofunctor
        let Z := (normalSheafChartEtaleObject W).object
        ∃ (ι : Fin r → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
            (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj C))
          (π : Fin r → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj C ⟶
            𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z)))))
          (ts : Fin r → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z)),
          ∑ k, π k ≫ ι k = 𝟙 _ ∧
          (∀ k, (ι k).val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))) = z k) ∧
          (∀ i k, evaluateSheafDualSection R C Z (z k)
              (g.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (ts i))) =
            (π i).val.app (op (Over.mk (𝟙 Z))) ((ι k).val.app (op (Over.mk (𝟙 Z)))
              (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))))) ∧
          ∀ k, (ts k).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = t k)) :
    ∃ s' : Fin (l+r) → (stackFiniteLocallyFree_biprod M N).carrier.val.obj (op W.point),
(
        let R := structureSheafCommRing X.toSchPseudofunctor
        let Z := (normalSheafChartEtaleObject W).object
        ∃ (ι : Fin (l+r) → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
            (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj E))
          (π : Fin (l+r) → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj E ⟶
            𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z)))))
          (ts : Fin (l+r) → ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_biprod M N).carrier Z)),
          ∑ k, π k ≫ ι k = 𝟙 _ ∧
          (∀ k, (ι k).val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))) = (Fin.append (fun i => p.neg.val.app (op (normalSheafChartEtaleObject W).object) (y i))
              (fun i => q.neg.val.app (op (normalSheafChartEtaleObject W).object) (z i))) k) ∧
          (∀ i k, evaluateSheafDualSection R E Z ((Fin.append (fun i => p.neg.val.app (op (normalSheafChartEtaleObject W).object) (y i))
              (fun i => q.neg.val.app (op (normalSheafChartEtaleObject W).object) (z i))) k)
              (u.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_biprod M N) (op Z) (ts i))) =
            (π i).val.app (op (Over.mk (𝟙 Z))) ((ι k).val.app (op (Over.mk (𝟙 Z)))
              (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))))) ∧
          ∀ k, (ts k).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = s' k) ∧
      (∀ k, (stackFiniteLocallyFree_biprod_fst M N).val.app (op W.point) (s' k) =
        Fin.append s (fun _ : Fin r => 0) k) ∧
      (∀ k, (stackFiniteLocallyFree_biprod_snd M N).val.app (op W.point) (s' k) =
        Fin.append (fun _ : Fin l => 0) t k) := by
  obtain ⟨ιA, πA, tsA, hsA, hyA, heA, htA⟩ := ha
  obtain ⟨ιB, πB, tsB, hsB, hyB, heB, htB⟩ := hb
  obtain ⟨eMN, heFst, heSnd, heNat, heNatSymm⟩ := stackFiniteLocallyFree_biprod_sections_equiv M N
  haveI : IsIso (biprod.desc p.neg q.neg) := hn
  let pairSec : ∀ (a : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier (normalSheafChartEtaleObject W).object))
      (b : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier (normalSheafChartEtaleObject W).object)),
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_biprod M N).carrier (normalSheafChartEtaleObject W).object) :=
    fun a b => ⟨fun j => (eMN (op (etaleElemToCoGroth _ j))).symm (a.1 j, b.1 j), by
      intro j j' g
      show (stackFiniteLocallyFree_biprod M N).carrier.val.map (etaleElemHomToCoGroth _ g).op
          ((eMN (op (etaleElemToCoGroth _ j))).symm (a.1 j, b.1 j)) =
        (eMN (op (etaleElemToCoGroth _ j'))).symm (a.1 j', b.1 j')
      rw [heNatSymm]
      congr 1
      apply Prod.ext
      · exact a.2 g
      · exact b.2 g⟩
  have pair_apply : ∀ (a : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier (normalSheafChartEtaleObject W).object))
      (b : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier (normalSheafChartEtaleObject W).object)) (j),
      (pairSec a b).1 j = (eMN (op (etaleElemToCoGroth _ j))).symm (a.1 j, b.1 j) :=
    fun a b j => rfl
  have pairFst : ∀ (a : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier (normalSheafChartEtaleObject W).object))
      (b : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier (normalSheafChartEtaleObject W).object)) (j),
      (stackFiniteLocallyFree_biprod_fst M N).val.app (op (etaleElemToCoGroth _ j)) ((pairSec a b).1 j) = a.1 j := by
    intro a b j
    rw [pair_apply, ← heFst, Equiv.apply_symm_apply]
  have pairSnd : ∀ (a : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier (normalSheafChartEtaleObject W).object))
      (b : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier (normalSheafChartEtaleObject W).object)) (j),
      (stackFiniteLocallyFree_biprod_snd M N).val.app (op (etaleElemToCoGroth _ j)) ((pairSec a b).1 j) = b.1 j := by
    intro a b j
    rw [pair_apply, ← heSnd, Equiv.apply_symm_apply]
  have hzpt : (0 : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier (normalSheafChartEtaleObject W).object)).1 (Functor.elementsMk (normalSheafChartEtaleObject W).object.V.obj (op W.U) (𝟙 W.U)) = (0 : M.carrier.val.obj (op W.point)) :=
    rfl
  have hz'pt : (0 : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier (normalSheafChartEtaleObject W).object)).1 (Functor.elementsMk (normalSheafChartEtaleObject W).object.V.obj (op W.U) (𝟙 W.U)) = (0 : N.carrier.val.obj (op W.point)) :=
    rfl
  have h0sec : ∀ (F : StackFiniteLocallyFreeModule X)
      (W' : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ),
      stackFiniteLocallyFree_toEtaleSection F W'
        (0 : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier W'.unop)) = 0 := by
    intro F W'
    have h := stackFiniteLocallyFree_toEtaleSection_add F W' 0 0
    rw [add_zero] at h
    have h2 : stackFiniteLocallyFree_toEtaleSection F W' 0 +
        stackFiniteLocallyFree_toEtaleSection F W' 0 =
        stackFiniteLocallyFree_toEtaleSection F W' 0 + 0 := by rw [← h, add_zero]
    exact add_left_cancel h2
  have evalZero : ∀ {M' : DifferentialStackModules X}
      (s : M'.val.obj (op (normalSheafChartEtaleObject W).object)),
      evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor) M'
        (normalSheafChartEtaleObject W).object s 0 = 0 := by
    intro M' s
    have h := evaluateSheafDualSection_add
      (R := structureSheafCommRing X.toSchPseudofunctor) (M := M')
      (W := (normalSheafChartEtaleObject W).object) s 0 0
    simpa using h
  have evalFst : ∀ (a : ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_biprod M N).carrier (normalSheafChartEtaleObject W).object))
      (b : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier (normalSheafChartEtaleObject W).object)),
      (∀ j, (stackFiniteLocallyFree_biprod_fst M N).val.app (op (etaleElemToCoGroth _ j)) (a.1 j) = b.1 j) →
      ∀ k, evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor) E (normalSheafChartEtaleObject W).object
          (p.neg.val.app (op (normalSheafChartEtaleObject W).object) (y k))
          (u.hom.val.app (op (normalSheafChartEtaleObject W).object)
            (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_biprod M N) (op (normalSheafChartEtaleObject W).object) a))
        = evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor) A (normalSheafChartEtaleObject W).object
          (y k) (e.hom.val.app (op (normalSheafChartEtaleObject W).object)
            (stackFiniteLocallyFree_toEtaleSection M (op (normalSheafChartEtaleObject W).object) b)) := by
    intro a b hab k
    have hsec := stackFiniteLocallyFree_toEtaleMap_section (stackFiniteLocallyFree_biprod_fst M N)
      (op (normalSheafChartEtaleObject W).object) a b hab
    have hdual := congrArg (fun φ => φ.val.app (op (normalSheafChartEtaleObject W).object)
      (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_biprod M N) (op (normalSheafChartEtaleObject W).object) a)) p.dual
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] at hdual
    have h2 : ((MonoidalClosed.pre p.neg).app
          (𝟙_ (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))).val.app
          (op (normalSheafChartEtaleObject W).object)
        (u.hom.val.app (op (normalSheafChartEtaleObject W).object)
          (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_biprod M N) (op (normalSheafChartEtaleObject W).object) a))
        = e.hom.val.app (op (normalSheafChartEtaleObject W).object)
          (stackFiniteLocallyFree_toEtaleSection M (op (normalSheafChartEtaleObject W).object) b) := by
      rw [← hsec]
      exact hdual.symm
    rw [← evaluateSheafDualSection_pre p.neg (y k) _, h2]
  have evalSnd : ∀ (a : ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_biprod M N).carrier (normalSheafChartEtaleObject W).object))
      (b : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier (normalSheafChartEtaleObject W).object)),
      (∀ j, (stackFiniteLocallyFree_biprod_snd M N).val.app (op (etaleElemToCoGroth _ j)) (a.1 j) = b.1 j) →
      ∀ k, evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor) E (normalSheafChartEtaleObject W).object
          (q.neg.val.app (op (normalSheafChartEtaleObject W).object) (z k))
          (u.hom.val.app (op (normalSheafChartEtaleObject W).object)
            (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_biprod M N) (op (normalSheafChartEtaleObject W).object) a))
        = evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor) C (normalSheafChartEtaleObject W).object
          (z k) (g.hom.val.app (op (normalSheafChartEtaleObject W).object)
            (stackFiniteLocallyFree_toEtaleSection N (op (normalSheafChartEtaleObject W).object) b)) := by
    intro a b hab k
    have hsec := stackFiniteLocallyFree_toEtaleMap_section (stackFiniteLocallyFree_biprod_snd M N)
      (op (normalSheafChartEtaleObject W).object) a b hab
    have hdual := congrArg (fun φ => φ.val.app (op (normalSheafChartEtaleObject W).object)
      (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_biprod M N) (op (normalSheafChartEtaleObject W).object) a)) q.dual
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] at hdual
    have h2 : ((MonoidalClosed.pre q.neg).app
          (𝟙_ (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))).val.app
          (op (normalSheafChartEtaleObject W).object)
        (u.hom.val.app (op (normalSheafChartEtaleObject W).object)
          (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_biprod M N) (op (normalSheafChartEtaleObject W).object) a))
        = g.hom.val.app (op (normalSheafChartEtaleObject W).object)
          (stackFiniteLocallyFree_toEtaleSection N (op (normalSheafChartEtaleObject W).object) b) := by
      rw [← hsec]
      exact hdual.symm
    rw [← evaluateSheafDualSection_pre q.neg (z k) _, h2]
  have overApp : ∀ {A' E' : DifferentialStackModules X} (φ : A' ⟶ E')
      (x : A'.val.obj (op (normalSheafChartEtaleObject W).object)),
      ((SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
        (normalSheafChartEtaleObject W).object).map φ).val.app
          (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object))) x =
        φ.val.app (op (normalSheafChartEtaleObject W).object) x :=
    fun φ x => rfl
  have hnegFst : p.neg ≫ CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst = 𝟙 A := by
    calc p.neg ≫ CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst
        = (biprod.inl ≫ biprod.desc p.neg q.neg) ≫ CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst := by
          rw [biprod.inl_desc]
      _ = biprod.inl ≫ (biprod.desc p.neg q.neg ≫ CategoryTheory.inv (biprod.desc p.neg q.neg)) ≫ biprod.fst := by
          simp only [Category.assoc]
      _ = biprod.inl ≫ biprod.fst := by rw [IsIso.hom_inv_id, Category.id_comp]
      _ = 𝟙 A := biprod.inl_fst
  have hnegSnd : q.neg ≫ CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd = 𝟙 C := by
    calc q.neg ≫ CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd
        = (biprod.inr ≫ biprod.desc p.neg q.neg) ≫ CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd := by
          rw [biprod.inr_desc]
      _ = biprod.inr ≫ (biprod.desc p.neg q.neg ≫ CategoryTheory.inv (biprod.desc p.neg q.neg)) ≫ biprod.snd := by
          simp only [Category.assoc]
      _ = biprod.inr ≫ biprod.snd := by rw [IsIso.hom_inv_id, Category.id_comp]
      _ = 𝟙 C := biprod.inr_snd
  have hcrossFst : q.neg ≫ CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst = 0 := by
    calc q.neg ≫ CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst
        = (biprod.inr ≫ biprod.desc p.neg q.neg) ≫ CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst := by
          rw [biprod.inr_desc]
      _ = biprod.inr ≫ (biprod.desc p.neg q.neg ≫ CategoryTheory.inv (biprod.desc p.neg q.neg)) ≫ biprod.fst := by
          simp only [Category.assoc]
      _ = biprod.inr ≫ biprod.fst := by rw [IsIso.hom_inv_id, Category.id_comp]
      _ = 0 := biprod.inr_fst
  have hcrossSnd : p.neg ≫ CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd = 0 := by
    calc p.neg ≫ CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd
        = (biprod.inl ≫ biprod.desc p.neg q.neg) ≫ CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd := by
          rw [biprod.inl_desc]
      _ = biprod.inl ≫ (biprod.desc p.neg q.neg ≫ CategoryTheory.inv (biprod.desc p.neg q.neg)) ≫ biprod.snd := by
          simp only [Category.assoc]
      _ = biprod.inl ≫ biprod.snd := by rw [IsIso.hom_inv_id, Category.id_comp]
      _ = 0 := biprod.inl_snd
  have hnegFstApp : ∀ x : A.val.obj (op (normalSheafChartEtaleObject W).object),
      (biprod.fst : A ⊞ C ⟶ A).val.app (op (normalSheafChartEtaleObject W).object)
        ((CategoryTheory.inv (biprod.desc p.neg q.neg)).val.app (op (normalSheafChartEtaleObject W).object)
          (p.neg.val.app (op (normalSheafChartEtaleObject W).object) x)) = x := by
    intro x
    have h := congrArg (fun φ : A ⟶ A => φ.val.app (op (normalSheafChartEtaleObject W).object) x) hnegFst
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, SheafOfModules.id_val,
      PresheafOfModules.id_app, ModuleCat.comp_apply, ModuleCat.id_apply, LinearMap.comp_apply,
      LinearMap.id_apply] using h
  have hnegSndApp : ∀ x : C.val.obj (op (normalSheafChartEtaleObject W).object),
      (biprod.snd : A ⊞ C ⟶ C).val.app (op (normalSheafChartEtaleObject W).object)
        ((CategoryTheory.inv (biprod.desc p.neg q.neg)).val.app (op (normalSheafChartEtaleObject W).object)
          (q.neg.val.app (op (normalSheafChartEtaleObject W).object) x)) = x := by
    intro x
    have h := congrArg (fun φ : C ⟶ C => φ.val.app (op (normalSheafChartEtaleObject W).object) x) hnegSnd
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, SheafOfModules.id_val,
      PresheafOfModules.id_app, ModuleCat.comp_apply, ModuleCat.id_apply, LinearMap.comp_apply,
      LinearMap.id_apply] using h
  have hz_appl : ∀ {G H : DifferentialStackModules X}
      (x : G.val.obj (op (normalSheafChartEtaleObject W).object)),
      (0 : G ⟶ H).val.app (op (normalSheafChartEtaleObject W).object) x = 0 :=
    fun x => rfl
  have hcrossFstApp : ∀ x : C.val.obj (op (normalSheafChartEtaleObject W).object),
      (biprod.fst : A ⊞ C ⟶ A).val.app (op (normalSheafChartEtaleObject W).object)
        ((CategoryTheory.inv (biprod.desc p.neg q.neg)).val.app (op (normalSheafChartEtaleObject W).object)
          (q.neg.val.app (op (normalSheafChartEtaleObject W).object) x)) = 0 := by
    intro x
    have h := congrArg (fun φ : C ⟶ A => φ.val.app (op (normalSheafChartEtaleObject W).object) x) hcrossFst
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, hz_appl,
      PresheafOfModules.zero_app, ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.comp_apply,
      LinearMap.zero_apply] using h
  have hcrossSndApp : ∀ x : A.val.obj (op (normalSheafChartEtaleObject W).object),
      (biprod.snd : A ⊞ C ⟶ C).val.app (op (normalSheafChartEtaleObject W).object)
        ((CategoryTheory.inv (biprod.desc p.neg q.neg)).val.app (op (normalSheafChartEtaleObject W).object)
          (p.neg.val.app (op (normalSheafChartEtaleObject W).object) x)) = 0 := by
    intro x
    have h := congrArg (fun φ : A ⟶ C => φ.val.app (op (normalSheafChartEtaleObject W).object) x) hcrossSnd
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, hz_appl,
      PresheafOfModules.zero_app, ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.comp_apply,
      LinearMap.zero_apply] using h
  have hdesc_add : biprod.fst ≫ p.neg + biprod.snd ≫ q.neg = biprod.desc p.neg q.neg := by
    apply biprod.hom_ext' <;> simp [Category.assoc]
  have hinner : (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst) ≫ p.neg +
        (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd) ≫ q.neg = 𝟙 E := by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, hdesc_add, IsIso.inv_hom_id]
  refine ⟨fun k => ((Fin.append (fun i => pairSec (tsA i) 0) (fun i => pairSec 0 (tsB i))) k).1 (Functor.elementsMk (normalSheafChartEtaleObject W).object.V.obj (op W.U) (𝟙 W.U)), ?_, ?_, ?_⟩
  · refine ⟨Fin.append (fun i => ιA i ≫ (SheafOfModules.overFunctor _ _).map p.neg)
        (fun i => ιB i ≫ (SheafOfModules.overFunctor _ _).map q.neg),
      Fin.append (fun i => (SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst) ≫ πA i)
        (fun i => (SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd) ≫ πB i),
      Fin.append (fun i => pairSec (tsA i) 0) (fun i => pairSec 0 (tsB i)), ?_, ?_, ?_, ?_⟩
    · have e1 : (∑ i : Fin l, ((SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst) ≫ πA i) ≫ (ιA i ≫ (SheafOfModules.overFunctor _ _).map p.neg))
          = (SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst) ≫ (SheafOfModules.overFunctor _ _).map p.neg := by
        calc (∑ i : Fin l, ((SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst) ≫ πA i) ≫ (ιA i ≫ (SheafOfModules.overFunctor _ _).map p.neg))
            = ∑ i : Fin l, (SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst) ≫ (πA i ≫ ιA i) ≫ (SheafOfModules.overFunctor _ _).map p.neg :=
              Finset.sum_congr rfl fun i _ => by simp [Category.assoc]
          _ = (SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst) ≫ (∑ i : Fin l, πA i ≫ ιA i) ≫ (SheafOfModules.overFunctor _ _).map p.neg := by
              rw [Preadditive.sum_comp, Preadditive.comp_sum]
          _ = (SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst) ≫ (SheafOfModules.overFunctor _ _).map p.neg := by
              rw [hsA]; simp
      have e2 : (∑ i : Fin r, ((SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd) ≫ πB i) ≫ (ιB i ≫ (SheafOfModules.overFunctor _ _).map q.neg))
          = (SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd) ≫ (SheafOfModules.overFunctor _ _).map q.neg := by
        calc (∑ i : Fin r, ((SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd) ≫ πB i) ≫ (ιB i ≫ (SheafOfModules.overFunctor _ _).map q.neg))
            = ∑ i : Fin r, (SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd) ≫ (πB i ≫ ιB i) ≫ (SheafOfModules.overFunctor _ _).map q.neg :=
              Finset.sum_congr rfl fun i _ => by simp [Category.assoc]
          _ = (SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd) ≫ (∑ i : Fin r, πB i ≫ ιB i) ≫ (SheafOfModules.overFunctor _ _).map q.neg := by
              rw [Preadditive.sum_comp, Preadditive.comp_sum]
          _ = (SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd) ≫ (SheafOfModules.overFunctor _ _).map q.neg := by
              rw [hsB]; simp
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [e1, e2, ← Functor.map_comp, ← Functor.map_comp, ← CategoryTheory.Functor.map_add, hinner]
      exact CategoryTheory.Functor.map_id _ _
    · intro k
      refine Fin.addCases ?_ ?_ k
      · intro i
        simp only [Fin.append_left, SheafOfModules.comp_val, PresheafOfModules.comp_app,
          ModuleCat.comp_apply, LinearMap.comp_apply]
        exact (overApp p.neg _).trans (congrArg _ (hyA i))
      · intro i
        simp only [Fin.append_right, SheafOfModules.comp_val, PresheafOfModules.comp_app,
          ModuleCat.comp_apply, LinearMap.comp_apply]
        exact (overApp q.neg _).trans (congrArg _ (hyB i))
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro i
        intro k
        refine Fin.addCases ?_ ?_ k
        · intro k
          simp only [Fin.append_left]
          refine ((evalFst _ _ (fun j => pairFst _ _ j) k).trans (heA i k)).trans ?_
          have e1 : (πA i).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object))) ((ιA k).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object))) (1 : (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over (normalSheafChartEtaleObject W).object)).obj.obj (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object)))))
              = (((SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst) ≫ πA i).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object)))) (((ιA k ≫ (SheafOfModules.overFunctor _ _).map p.neg).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object)))) (1 : (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over (normalSheafChartEtaleObject W).object)).obj.obj (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object))))) := by
            simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply, LinearMap.comp_apply]
            rw [overApp]
            exact congrArg _ ((congrArg _ (overApp _ _)).trans (hnegFstApp _)).symm
          simp only [Fin.append_left, SheafOfModules.comp_val, PresheafOfModules.comp_app,
            ModuleCat.comp_apply, LinearMap.comp_apply]
          exact e1
        · intro k
          simp only [Fin.append_right, Fin.append_left]
          refine (evalSnd _ _ (fun j => pairSnd _ _ j) k).trans ?_
          rw [h0sec]
          have e1 : (((SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst) ≫ πA i).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object)))) (((ιB k ≫ (SheafOfModules.overFunctor _ _).map q.neg).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object)))) (1 : (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over (normalSheafChartEtaleObject W).object)).obj.obj (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object))))) = 0 := by
            simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply, LinearMap.comp_apply]
            rw [overApp]
            have step : ((CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.fst).val.app (op (normalSheafChartEtaleObject W).object)) (((SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (normalSheafChartEtaleObject W).object).map q.neg).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object))) ((ιB k).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object))) (1 : (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over (normalSheafChartEtaleObject W).object)).obj.obj (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object)))))) = 0 := by
              simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply, LinearMap.comp_apply]
              rw [overApp, hyB k, hcrossFstApp]
            exact (congrArg ((πA i).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object)))) step).trans (map_zero _)
          simp only [Fin.append_right, SheafOfModules.comp_val, PresheafOfModules.comp_app,
            ModuleCat.comp_apply, LinearMap.comp_apply, map_zero, evalZero]
          exact e1.symm
      · intro i
        intro k
        refine Fin.addCases ?_ ?_ k
        · intro k
          simp only [Fin.append_left, Fin.append_right]
          refine (evalFst _ _ (fun j => pairFst _ _ j) k).trans ?_
          rw [h0sec]
          have e1 : (((SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd) ≫ πB i).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object)))) (((ιA k ≫ (SheafOfModules.overFunctor _ _).map p.neg).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object)))) (1 : (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over (normalSheafChartEtaleObject W).object)).obj.obj (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object))))) = 0 := by
            simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply, LinearMap.comp_apply]
            rw [overApp]
            have step : ((CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd).val.app (op (normalSheafChartEtaleObject W).object)) (((SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (normalSheafChartEtaleObject W).object).map p.neg).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object))) ((ιA k).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object))) (1 : (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over (normalSheafChartEtaleObject W).object)).obj.obj (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object)))))) = 0 := by
              simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply, LinearMap.comp_apply]
              rw [overApp, hyA k, hcrossSndApp]
            exact (congrArg ((πB i).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object)))) step).trans (map_zero _)
          simp only [Fin.append_left, SheafOfModules.comp_val, PresheafOfModules.comp_app,
            ModuleCat.comp_apply, LinearMap.comp_apply, map_zero, evalZero]
          exact e1.symm
        · intro k
          simp only [Fin.append_right]
          refine ((evalSnd _ _ (fun j => pairSnd _ _ j) k).trans (heB i k)).trans ?_
          have e1 : (πB i).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object))) ((ιB k).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object))) (1 : (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over (normalSheafChartEtaleObject W).object)).obj.obj (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object)))))
              = (((SheafOfModules.overFunctor _ _).map (CategoryTheory.inv (biprod.desc p.neg q.neg) ≫ biprod.snd) ≫ πB i).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object)))) (((ιB k ≫ (SheafOfModules.overFunctor _ _).map q.neg).val.app (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object)))) (1 : (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over (normalSheafChartEtaleObject W).object)).obj.obj (op (Over.mk (𝟙 (normalSheafChartEtaleObject W).object))))) := by
            simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply, LinearMap.comp_apply]
            rw [overApp]
            exact congrArg _ ((congrArg _ (overApp _ _)).trans (hnegSndApp _)).symm
          simp only [Fin.append_right, SheafOfModules.comp_val, PresheafOfModules.comp_app,
            ModuleCat.comp_apply, LinearMap.comp_apply]
          exact e1
    · intro k
      refine Fin.addCases ?_ ?_ k <;> simp
  · intro k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simp only [Fin.append_left]
      exact (pairFst (tsA i) 0 _).trans (htA i)
    · intro i
      simp only [Fin.append_right]
      exact (pairFst 0 (tsB i) _).trans hzpt
  · intro k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simp only [Fin.append_left]
      exact (pairSnd (tsA i) 0 _).trans hz'pt
    · intro i
      simp only [Fin.append_right]
      exact (pairSnd 0 (tsB i) _).trans (htB i)

end HodgeAtoms
