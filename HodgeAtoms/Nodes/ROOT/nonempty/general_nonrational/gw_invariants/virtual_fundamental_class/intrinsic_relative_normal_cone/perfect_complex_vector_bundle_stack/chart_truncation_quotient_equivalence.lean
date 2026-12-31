module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Double
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.truncated_picard_pushforward_kernel_cokernel_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.good_truncation_two_term
import StacksFrontier.Deformation.ToposThickening.IdealKernelExistence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_coherence

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- A chain map of arrows of abelian sheaves whose kernel and cokernel maps are
isomorphisms induces a strong transformation of abelian quotient stacks whose every
component is an equivalence: the coherent push-forward transformation, with each
component an equivalence by quasi-isomorphism invariance on the slice. -/
theorem abelianQuotientStack_equiv_of_chainMap
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasSheafify J AddCommGrpCat.{w}]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    (hcoker : IsIso (Limits.cokernel.map d d' φ₀ φ₁ comm.symm)) :
    ∃ η : abelianQuotientStack J A B d ⟶ abelianQuotientStack J A' B' d',
      ∀ U : C, (η.app ⟨op U⟩).toFunctor.IsEquivalence := by
  obtain ⟨ηpf, hηcomp, -⟩ := QuotientObject.pushforward_stack_coherence (J := J)
  refine ⟨ηpf d d' φ₀ φ₁ comm, fun U => ?_⟩
  rw [hηcomp d d' φ₀ φ₁ comm U]
  exact (twoTermQuasiIsomorphism_invariance_slice_equivalence
    φ₀ φ₁ comm hker hcoker U).1

/-- Isomorphic arrows of abelian sheaves have equivalent abelian quotient fibres:
the quasi-isomorphism invariance applied to the components of an arrow isomorphism,
whose kernel and cokernel maps are isomorphisms. -/
theorem abelianQuotientStackObj_equiv_of_arrowIso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasSheafify J AddCommGrpCat.{w}]
    {arr arr' : Arrow (Sheaf J AddCommGrpCat.{w})} (e : arr ≅ arr') (U : C) :
    Nonempty ((abelianQuotientStack J arr.left arr.right arr.hom).obj ⟨op U⟩ ≌
      (abelianQuotientStack J arr'.left arr'.right arr'.hom).obj ⟨op U⟩) := by
  have hker : IsIso (Limits.kernel.map arr.hom arr'.hom e.hom.left e.hom.right
      e.hom.w.symm) := inferInstance
  have hcoker : IsIso (Limits.cokernel.map arr.hom arr'.hom e.hom.left e.hom.right
      e.hom.w) := by
    have hrr : e.hom.right ≫ e.inv.right = 𝟙 _ :=
      congrArg Arrow.Hom.right (Iso.hom_inv_id e)
    refine ⟨Limits.cokernel.map arr'.hom arr.hom e.inv.left e.inv.right e.inv.w, ?_, ?_⟩
    · apply (cancel_epi (cokernel.π arr.hom)).1
      simp [Limits.cokernel.map, ← Category.assoc]
      rw [Category.assoc, cokernel.π_desc, ← Category.assoc, hrr, Category.id_comp]
    · apply (cancel_epi (cokernel.π arr'.hom)).1
      have hrr2 : e.inv.right ≫ e.hom.right = 𝟙 _ :=
        congrArg Arrow.Hom.right (Iso.inv_hom_id e)
      simp [Limits.cokernel.map, ← Category.assoc]
      rw [Category.assoc, cokernel.π_desc, ← Category.assoc, hrr2, Category.id_comp]
  let F := (let restrict := J.overPullback AddCommGrpCat U;
    HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map e.hom.left)
      (restrict.map e.hom.right) (restrict.map_commSq (CommSq.mk e.hom.w.symm)).w)
  have hF : F.IsEquivalence :=
    (twoTermQuasiIsomorphism_invariance_slice_equivalence
      e.hom.left e.hom.right e.hom.w.symm hker hcoker U).1
  exact ⟨F.asEquivalence⟩

/-- A quasi-isomorphism of complexes in an abelian category induces isomorphisms on
the kernel and cokernel of its good-truncation arrow. (The transported form is proved
in `truncatedPicardPushforward_kernel_cokernel_iso`; over an abstract abelian category
the transported truncation is definitionally the plain one.) -/
theorem goodTruncationArrow_kernel_cokernel_isIso_of_quasiIso
    {A : Type u} [Category.{v} A] [Abelian A] {K L : CochainComplex A ℤ} (f : K ⟶ L)
    [QuasiIso f] :
    IsIso (Limits.kernel.map ((goodTruncationArrow A).obj K).hom
        ((goodTruncationArrow A).obj L).hom (((goodTruncationArrow A).map f).left)
        (((goodTruncationArrow A).map f).right) (((goodTruncationArrow A).map f).w).symm) ∧
    IsIso (Limits.cokernel.map ((goodTruncationArrow A).obj K).hom
        ((goodTruncationArrow A).obj L).hom (((goodTruncationArrow A).map f).left)
        (((goodTruncationArrow A).map f).right) (((goodTruncationArrow A).map f).w)) := by
  have hT_eq : transportedGoodTruncationArrow (A := A)
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian A).toPreadditive) =
      goodTruncationArrow A := rfl
  have h := truncatedPicardPushforward_kernel_cokernel_iso
    (transportedGoodTruncationArrow (A := A)
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian A).toPreadditive))
    (HomologicalComplex.quasiIso A (.up ℤ)) rfl rfl f (show QuasiIso f from inferInstance)
  rw [hT_eq] at h
  exact h

/-- A derived isomorphism between a complex `K` of abelian sheaves and the two-term
complex of an arrow `d'` identifies the abelian quotient fibre of the good-truncation
arrow of `K` with that of `d'`: take a roof for the derived morphism, apply good
truncation, and use quasi-isomorphism invariance for both legs. -/
theorem chartTruncationQuotientObj_equiv_of_derivedIso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasSheafify J AddCommGrpCat.{w}]
    {A' B' : Sheaf J AddCommGrpCat.{w}} (d' : A' ⟶ B')
    {K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ}
    (α : (@DerivedCategory.Q (Sheaf J AddCommGrpCat.{w}) _ _
        (HasDerivedCategory.standard (Sheaf J AddCommGrpCat.{w}))).obj K ≅
      (@DerivedCategory.Q (Sheaf J AddCommGrpCat.{w}) _ _
        (HasDerivedCategory.standard (Sheaf J AddCommGrpCat.{w}))).obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d' (by decide)))
    (U : C) :
    Nonempty ((abelianQuotientStack J ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).left
        ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).right
        ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom).obj ⟨op U⟩ ≌
      (abelianQuotientStack J A' B' d').obj ⟨op U⟩) := by
  letI := HasDerivedCategory.standard (Sheaf J AddCommGrpCat.{w})
  obtain ⟨M, g, t, htiso, hfac⟩ :=
    Stacks.Deformation.ComplexLift.exists_roof_of_derived_hom α.hom
  haveI := htiso
  have hgiso : IsIso (DerivedCategory.Q.map g) := by
    rw [← hfac]
    infer_instance
  have hg : QuasiIso g :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (Sheaf J AddCommGrpCat.{w}) g).mp hgiso
  have ht : QuasiIso t :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (Sheaf J AddCommGrpCat.{w}) t).mp htiso
  haveI := hg
  have hkc_g := goodTruncationArrow_kernel_cokernel_isIso_of_quasiIso g
  haveI := ht
  have hkc_t := goodTruncationArrow_kernel_cokernel_isIso_of_quasiIso t
  let Fg := (let restrict := J.overPullback AddCommGrpCat U;
    HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U)
      (restrict.map (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map g).left))
      (restrict.map (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map g).right))
      (restrict.map_commSq (CommSq.mk
        (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map g).w).symm)).w)
  have hFg : Fg.IsEquivalence :=
    (twoTermQuasiIsomorphism_invariance_slice_equivalence
      (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map g).left)
      (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map g).right)
      (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map g).w).symm
      hkc_g.1 hkc_g.2 U).1
  let Ft := (let restrict := J.overPullback AddCommGrpCat U;
    HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U)
      (restrict.map (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map t).left))
      (restrict.map (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map t).right))
      (restrict.map_commSq (CommSq.mk
        (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map t).w).symm)).w)
  have hFt : Ft.IsEquivalence :=
    (twoTermQuasiIsomorphism_invariance_slice_equivalence
      (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map t).left)
      (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map t).right)
      (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map t).w).symm
      hkc_t.1 hkc_t.2 U).1
  obtain ⟨eiso⟩ := goodTruncationArrow_double d'
  obtain ⟨eqiso⟩ := abelianQuotientStackObj_equiv_of_arrowIso eiso U
  exact ⟨Fg.asEquivalence.trans (Ft.asEquivalence.symm.trans eqiso)⟩

/-- A derived isomorphism between a complex `K` of abelian sheaves and the two-term
complex of an arrow `d'` induces a strong transformation from the abelian quotient
stack of the good-truncation arrow of `K` to that of `d'`, with every component an
equivalence: take a roof for the derived morphism, apply the coherent
quasi-isomorphism invariance to both legs (the second reversed), and finish with
the double-truncation arrow isomorphism. -/
theorem chartTruncationEquiv_of_derivedIso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasSheafify J AddCommGrpCat.{w}]
    {A' B' : Sheaf J AddCommGrpCat.{w}} (d' : A' ⟶ B')
    {K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ}
    (α : (@DerivedCategory.Q (Sheaf J AddCommGrpCat.{w}) _ _
        (HasDerivedCategory.standard (Sheaf J AddCommGrpCat.{w}))).obj K ≅
      (@DerivedCategory.Q (Sheaf J AddCommGrpCat.{w}) _ _
        (HasDerivedCategory.standard (Sheaf J AddCommGrpCat.{w}))).obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d' (by decide))) :
    ∃ η : abelianQuotientStack J ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).left
        ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).right
        ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom ⟶
      abelianQuotientStack J A' B' d',
      ∀ U : C, (η.app ⟨op U⟩).toFunctor.IsEquivalence := by
  letI := HasDerivedCategory.standard (Sheaf J AddCommGrpCat.{w})
  obtain ⟨M, g, t, htiso, hfac⟩ :=
    Stacks.Deformation.ComplexLift.exists_roof_of_derived_hom α.hom
  haveI := htiso
  have hgiso : IsIso (DerivedCategory.Q.map g) := by
    rw [← hfac]
    infer_instance
  have hg : QuasiIso g :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (Sheaf J AddCommGrpCat.{w}) g).mp hgiso
  have ht : QuasiIso t :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (Sheaf J AddCommGrpCat.{w}) t).mp htiso
  haveI := hg
  have hkc_g := goodTruncationArrow_kernel_cokernel_isIso_of_quasiIso g
  haveI := ht
  have hkc_t := goodTruncationArrow_kernel_cokernel_isIso_of_quasiIso t
  obtain ⟨ηg, hηg⟩ := abelianQuotientStack_equiv_of_chainMap
    ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj K).hom
    ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj M).hom
    (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map g).left)
    (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map g).right)
    (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map g).w).symm hkc_g.1 hkc_g.2
  obtain ⟨ηt, hηt⟩ := abelianQuotientStack_equiv_of_chainMap
    ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj
      (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d'
        (by decide))).hom
    ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj M).hom
    (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map t).left)
    (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map t).right)
    (((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).map t).w).symm hkc_t.1 hkc_t.2
  haveI : ∀ a, (ηt.app a).toFunctor.IsEquivalence := fun a => hηt a.as.unop
  obtain ⟨eiso⟩ := goodTruncationArrow_double d'
  have hkerE : IsIso (Limits.kernel.map
      ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d'
          (by decide))).hom d'
      eiso.hom.left eiso.hom.right eiso.hom.w.symm) := inferInstance
  have hcokerE : IsIso (Limits.cokernel.map
      ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d'
          (by decide))).hom d'
      eiso.hom.left eiso.hom.right eiso.hom.w) := by
    have hrr : eiso.hom.right ≫ eiso.inv.right = 𝟙 _ :=
      congrArg Arrow.Hom.right (Iso.hom_inv_id eiso)
    refine ⟨Limits.cokernel.map d'
      ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d'
          (by decide))).hom
      eiso.inv.left eiso.inv.right eiso.inv.w, ?_, ?_⟩
    · apply (cancel_epi (cokernel.π
        ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj
          (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d'
            (by decide))).hom)).1
      simp [Limits.cokernel.map, ← Category.assoc]
      rw [Category.assoc, cokernel.π_desc, ← Category.assoc, hrr, Category.id_comp]
    · apply (cancel_epi (cokernel.π d')).1
      have hrr2 : eiso.inv.right ≫ eiso.hom.right = 𝟙 _ :=
        congrArg Arrow.Hom.right (Iso.inv_hom_id eiso)
      simp [Limits.cokernel.map, ← Category.assoc]
      rw [Category.assoc, cokernel.π_desc, ← Category.assoc, hrr2]
      exact Category.id_comp _
  obtain ⟨ηe, hηe⟩ := abelianQuotientStack_equiv_of_chainMap
    ((goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj
      (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d'
        (by decide))).hom d'
    eiso.hom.left eiso.hom.right eiso.hom.w.symm hkerE hcokerE
  refine ⟨ηg ≫ ηt.equivalenceOfIsEquivalence.inv ≫ ηe, fun U => ?_⟩
  haveI : (ηg.app ⟨op U⟩).toFunctor.IsEquivalence := hηg U
  haveI : (ηe.app ⟨op U⟩).toFunctor.IsEquivalence := hηe U
  haveI : (ηt.equivalenceOfIsEquivalence.inv.app ⟨op U⟩).toFunctor.IsEquivalence := by
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
    haveI : (ηt.app ⟨op U⟩).toFunctor.IsEquivalence := hηt U
    exact (ηt.app ⟨op U⟩).toFunctor.asEquivalence.symm.isEquivalence_functor
  exact inferInstanceAs (((ηg.app ⟨op U⟩).toFunctor ⋙
    (ηt.equivalenceOfIsEquivalence.inv.app ⟨op U⟩).toFunctor ⋙
    (ηe.app ⟨op U⟩).toFunctor).IsEquivalence)

/-- The slice extension of a chart quotient stack whose fibre is coherently
equivalent, by one strong transformation, to the pullback of the abelian quotient
of the restricted truncation arrow is algebraic, when the restricted derived dual
is isomorphic to the two-term complex realized from finite locally free sheaves
over the chart: the derived isomorphism gives a coherent equivalence of quotient
stacks, and the realized arrow has the algebraic slice model. -/
theorem chartTruncationQuotient_isAlgebraicStack
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
        (StackBigFlatSite.siteTopology site)) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
        (StackBigFlatSite.siteTopology site)) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
        (StackBigFlatSite.siteTopology site)) AddCommGrpCat.{1}]
    {W : Scheme.{0}} (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (θ : Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
    (hθbase : ((θ ⋙ Over.forget (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))) ⋙
        AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F) = Over.map cW)
    (hθfiber : ∀ t : Over W, ∃ e : (AsSmall.down.obj (θ.obj t).left).base =
        Over.mk (t.hom ≫ cW),
      Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
        (F.map (Quiver.Hom.op (Over.homMk t.hom rfl :
          Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW))
    (hθmu : ∀ (t : Over W)
        (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (θ.obj t).hom =
        eqToHom e ≫ (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW))
    (G₀ G₁ : QuasicoherentSheaf W)
    (hG₀ : Scheme.Modules.isFiniteLocallyFree W G₀.obj)
    (hG₁ : Scheme.Modules.isFiniteLocallyFree W G₁.obj)
    (d : G₀ ⟶ G₁)
    (QW : Pseudofunctor (LocallyDiscrete (Over W)ᵒᵖ) Cat.{0, 1})
    (hQWgrp : ∀ U : (Over W)ᵒᵖ, IsGroupoid (QW.obj ⟨U⟩))
    (hQWstk : QW.IsStack (Scheme.fppfTopology.over W))
    (Krep : CochainComplex (Sheaf
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
        (StackBigFlatSite.siteTopology site)) AddCommGrpCat.{1}) ℤ)
    (αB : (@DerivedCategory.Q (Sheaf
        (((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
          (StackBigFlatSite.siteTopology site)).over
          (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))) AddCommGrpCat.{1}) _ _
        (HasDerivedCategory.standard _)).obj
        (((((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
          (StackBigFlatSite.siteTopology site)).overPullback
          AddCommGrpCat.{1} (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj Krep) ≅
      (@DerivedCategory.Q (Sheaf
        (((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
          (StackBigFlatSite.siteTopology site)).over
          (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))) AddCommGrpCat.{1}) _ _
        (HasDerivedCategory.standard _)).obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((SheafOfModules.toSheaf
              (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}.over
                (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))))).map
            ((flatSlice_vectorModuleRealizationBundle F site
              (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).functor.map d))
          (by decide)))
    (eT : (((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
          (StackBigFlatSite.siteTopology site)).overPullback
          AddCommGrpCat.{1} (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).mapArrow.obj
        ((goodTruncationArrow _).obj Krep) ≅
      (goodTruncationArrow _).obj
        (((((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
          (StackBigFlatSite.siteTopology site)).overPullback
          AddCommGrpCat.{1} (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj Krep))
    (hcohC : ∃ η : (QW.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2} ⟶
        θ.op.toPseudofunctor.comp (abelianQuotientStack
          (((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
            (StackBigFlatSite.siteTopology site)).over
            (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
          ((((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
            (StackBigFlatSite.siteTopology site)).overPullback
            AddCommGrpCat.{1} (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).mapArrow.obj
            ((goodTruncationArrow _).obj Krep)).left
          ((((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
            (StackBigFlatSite.siteTopology site)).overPullback
            AddCommGrpCat.{1} (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).mapArrow.obj
            ((goodTruncationArrow _).obj Krep)).right
          ((((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
            (StackBigFlatSite.siteTopology site)).overPullback
            AddCommGrpCat.{1} (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).mapArrow.obj
            ((goodTruncationArrow _).obj Krep)).hom),
      ∀ t : Over W, (η.app ⟨op t⟩).toFunctor.IsEquivalence) :
    IsAlgebraicStack (StackOver.ofSlice QW hQWgrp hQWstk).X := by
  let YW : AsSmall.{1} F.CoGrothendieck :=
    AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)
  let Jsl := ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)).over YW
  haveI : ∀ U : Over YW, HasWeakSheafify (Jsl.over U) (Type 1) := fun U => inferInstance
  haveI : ∀ U : Over YW, (Jsl.over U).WEqualsLocallyBijective (Type 1) :=
    fun U => GrothendieckTopology.instWEqualsLocallyBijectiveOfHasWeakSheafifyOfHasSheafComposeOfPreservesSheafificationOfReflectsIsomorphismsForget
      (J := Jsl.over U) (D := Type 1)
  haveI : HasSheafify Jsl AddCommGrpCat.{1} := inferInstance
  let arrR : Arrow (Sheaf Jsl AddCommGrpCat.{1}) :=
    Arrow.mk ((SheafOfModules.toSheaf
        (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}.over YW))).map
      ((flatSlice_vectorModuleRealizationBundle F site YW).functor.map d))
  -- The transported truncation arrow and the restricted representative, as
  -- abbreviations for the objects in `eT` and `αB`.
  set arrT : Arrow (Sheaf Jsl AddCommGrpCat.{1}) :=
    (((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
        (StackBigFlatSite.siteTopology site)).overPullback
        AddCommGrpCat.{1} YW).mapArrow.obj ((goodTruncationArrow _).obj Krep) with harrT
  set KrR : CochainComplex (Sheaf Jsl AddCommGrpCat.{1}) ℤ :=
    ((((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
        (StackBigFlatSite.siteTopology site)).overPullback
        AddCommGrpCat.{1} YW).mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep with hKrR
  -- Step 1: transport along `eT` from the transported arrow to the good
  -- truncation arrow of the restricted representative.
  have hkerT : IsIso (Limits.kernel.map arrT.hom
      ((goodTruncationArrow _).obj KrR).hom eT.hom.left eT.hom.right
      eT.hom.w.symm) := inferInstance
  have hcokerT : IsIso (Limits.cokernel.map arrT.hom
      ((goodTruncationArrow _).obj KrR).hom eT.hom.left eT.hom.right
      eT.hom.w) := by
    have hrr : eT.hom.right ≫ eT.inv.right = 𝟙 _ :=
      congrArg Arrow.Hom.right (Iso.hom_inv_id eT)
    refine ⟨Limits.cokernel.map ((goodTruncationArrow _).obj KrR).hom arrT.hom
      eT.inv.left eT.inv.right eT.inv.w, ?_, ?_⟩
    · apply (cancel_epi (cokernel.π arrT.hom)).1
      simp [Limits.cokernel.map, ← Category.assoc]
      rw [Category.assoc, cokernel.π_desc, ← Category.assoc, hrr, Category.id_comp]
    · apply (cancel_epi (cokernel.π ((goodTruncationArrow _).obj KrR).hom)).1
      have hrr2 : eT.inv.right ≫ eT.hom.right = 𝟙 _ :=
        congrArg Arrow.Hom.right (Iso.inv_hom_id eT)
      simp [Limits.cokernel.map, ← Category.assoc]
      rw [Category.assoc, cokernel.π_desc, ← Category.assoc, hrr2, Category.id_comp]
  obtain ⟨ηT0, hηT0⟩ := abelianQuotientStack_equiv_of_chainMap arrT.hom
    ((goodTruncationArrow _).obj KrR).hom eT.hom.left eT.hom.right eT.hom.w.symm
    hkerT hcokerT
  -- Step 2: the derived isomorphism `αB`, by a roof: leg `g` forward, leg `t`
  -- reversed through the equivalence of its coherent transformation, then the
  -- double-truncation arrow isomorphism.
  -- Step 2: the derived isomorphism `αB`, by the general coherent lemma.
  obtain ⟨ηB0, hηB0⟩ := chartTruncationEquiv_of_derivedIso arrR.hom αB
  obtain ⟨ηQw, hηQw⟩ := hcohC
  -- Step 3: whisker both legs along `θ` and compose after the given
  -- transformation from the universe-lifted `QW`.
  have hηT : ∀ t : Over W, ((θ.op.toPseudofunctor.whiskerLeft ηT0).app
      ⟨op t⟩).toFunctor.IsEquivalence := fun t => hηT0 (θ.obj t)
  have hηB : ∀ t : Over W, ((θ.op.toPseudofunctor.whiskerLeft ηB0).app
      ⟨op t⟩).toFunctor.IsEquivalence := fun t => hηB0 (θ.obj t)
  have hη : ∀ t : Over W, ((ηQw ≫ θ.op.toPseudofunctor.whiskerLeft ηT0 ≫
      θ.op.toPseudofunctor.whiskerLeft ηB0).app
      ⟨op t⟩).toFunctor.IsEquivalence := by
    intro t
    haveI : (ηQw.app ⟨op t⟩).toFunctor.IsEquivalence := hηQw t
    haveI : ((θ.op.toPseudofunctor.whiskerLeft ηT0).app ⟨op t⟩).toFunctor.IsEquivalence :=
      hηT t
    haveI : ((θ.op.toPseudofunctor.whiskerLeft ηB0).app
        ⟨op t⟩).toFunctor.IsEquivalence := hηB t
    exact inferInstanceAs (((ηQw.app ⟨op t⟩).toFunctor ⋙
      ((θ.op.toPseudofunctor.whiskerLeft ηT0).app ⟨op t⟩).toFunctor ⋙
      ((θ.op.toPseudofunctor.whiskerLeft ηB0).app
        ⟨op t⟩).toFunctor).IsEquivalence)
  exact chartSliceAbelianQuotient_isAlgebraicStack F hF hStk site cW yW θ hθbase hθfiber
    arrR G₀ G₁ hG₀ hG₁ d (Iso.refl _) QW hQWgrp hQWstk hθmu
    ⟨ηQw ≫ θ.op.toPseudofunctor.whiskerLeft ηT0 ≫
      θ.op.toPseudofunctor.whiskerLeft ηB0, hη⟩

end HodgeAtoms.Stack
