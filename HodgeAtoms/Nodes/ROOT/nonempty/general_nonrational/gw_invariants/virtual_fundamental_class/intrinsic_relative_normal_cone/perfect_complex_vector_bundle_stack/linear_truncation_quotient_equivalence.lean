module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.linear_quotient_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_truncation_quotient_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.good_truncation_two_term
import StacksFrontier.Deformation.ToposThickening.IdealKernelExistence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Abelian

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w v' u'

/-- The forgetful functor to abelian sheaves carries kernel maps along to kernel maps. -/
theorem toSheaf_kernel_map_isIso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    {M₀ M₁ M₀' M₁' : SheafOfModules.{w} (ringCatSheaf O)}
    (d : M₀ ⟶ M₁) (d' : M₀' ⟶ M₁') (t₀ : M₀ ⟶ M₀') (t₁ : M₁ ⟶ M₁')
    (hlin : d ≫ t₁ = t₀ ≫ d')
    (hker : IsIso (Limits.kernel.map d d' t₀ t₁ hlin)) :
    IsIso (Limits.kernel.map
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d')
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map t₀)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map t₁)
      (by simp only [← Functor.map_comp, hlin])) := by
  let G := SheafOfModules.toSheaf (ringCatSheaf O)
  have hEq := CategoryTheory.Limits.kernelMap_comp_preservesKernelIso_inv
    (G := G) (f := d) (g := d') (p := t₀) (q := t₁) hlin
  have hEq' : Limits.kernel.map (G.map d) (G.map d') (G.map t₀) (G.map t₁)
        (by simp only [← Functor.map_comp, hlin]) ≫
      (CategoryTheory.Limits.PreservesKernel.iso G d').inv =
      (CategoryTheory.Limits.PreservesKernel.iso G d).inv ≫
        G.map (Limits.kernel.map d d' t₀ t₁ hlin) := by
    convert hEq using 2
  haveI : IsIso (G.map (Limits.kernel.map d d' t₀ t₁ hlin)) := Functor.map_isIso G _
  have hLhs : IsIso (Limits.kernel.map (G.map d) (G.map d') (G.map t₀) (G.map t₁)
      (by simp only [← Functor.map_comp, hlin]) ≫
      (CategoryTheory.Limits.PreservesKernel.iso G d').inv) := by
    rw [hEq']
    infer_instance
  haveI : IsIso (Limits.kernel.map (G.map d) (G.map d') (G.map t₀) (G.map t₁)
      (by simp only [← Functor.map_comp, hlin]) ≫
      (CategoryTheory.Limits.PreservesKernel.iso G d').inv) := hLhs
  let k : Limits.kernel (G.map d) ⟶ Limits.kernel (G.map d') :=
    Limits.kernel.map (G.map d) (G.map d') (G.map t₀) (G.map t₁)
      (by simp only [← Functor.map_comp, hlin])
  exact IsIso.of_isIso_comp_right k
    (CategoryTheory.Limits.PreservesKernel.iso G d').inv

/-- The forgetful functor to abelian sheaves carries cokernel maps along to cokernel maps. -/
theorem toSheaf_cokernel_map_isIso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    {M₀ M₁ M₀' M₁' : SheafOfModules.{w} (ringCatSheaf O)}
    (d : M₀ ⟶ M₁) (d' : M₀' ⟶ M₁') (t₀ : M₀ ⟶ M₀') (t₁ : M₁ ⟶ M₁')
    (hlin : d ≫ t₁ = t₀ ≫ d')
    (hcoker : IsIso (Limits.cokernel.map d d' t₀ t₁ hlin.symm)) :
    IsIso (Limits.cokernel.map
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d')
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map t₀)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map t₁)
      (Eq.symm (by simp only [← Functor.map_comp, hlin]))) := by
  let G := SheafOfModules.toSheaf (ringCatSheaf O)
  have hEq := CategoryTheory.Limits.preservesCokernelIso_comp_cokernelMap
    (G := G) (f := d') (g := d) (p := t₁) (q := t₀) hlin.symm
  have hEq' : (CategoryTheory.Limits.PreservesCokernel.iso G d).hom ≫
      Limits.cokernel.map (G.map d) (G.map d') (G.map t₀) (G.map t₁)
        (Eq.symm (by simp only [← Functor.map_comp, hlin])) =
      G.map (Limits.cokernel.map d d' t₀ t₁ hlin.symm) ≫
        (CategoryTheory.Limits.PreservesCokernel.iso G d').hom := by
    convert hEq using 2
  haveI : IsIso (G.map (Limits.cokernel.map d d' t₀ t₁ hlin.symm)) := Functor.map_isIso G _
  have hLhs : IsIso ((CategoryTheory.Limits.PreservesCokernel.iso G d).hom ≫
      Limits.cokernel.map (G.map d) (G.map d') (G.map t₀) (G.map t₁)
        (Eq.symm (by simp only [← Functor.map_comp, hlin]))) := by
    rw [hEq']
    infer_instance
  haveI : IsIso ((CategoryTheory.Limits.PreservesCokernel.iso G d).hom ≫
      Limits.cokernel.map (G.map d) (G.map d') (G.map t₀) (G.map t₁)
        (Eq.symm (by simp only [← Functor.map_comp, hlin]))) := hLhs
  exact IsIso.of_isIso_comp_left
    (CategoryTheory.Limits.PreservesCokernel.iso G d).hom
    (Limits.cokernel.map (G.map d) (G.map d') (G.map t₀) (G.map t₁)
      (Eq.symm (by simp only [← Functor.map_comp, hlin])))

/-- Composition of two strong transformations which each intertwine the scalar actions
of structure-sheaf-linear Picard structures. -/
theorem linearPicardScalarComp
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{w}}
    {P Q R : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
    (L : StructureSheafLinearPicardStack J O P)
    (M : StructureSheafLinearPicardStack J O Q)
    (N : StructureSheafLinearPicardStack J O R)
    (η : P ⟶ Q) (θ : Q ⟶ R)
    (hη : ∀ (U : C) (s : O.obj.obj (op U)),
      Nonempty ((L.scalar U s ⋙ (η.app ⟨op U⟩).toFunctor) ≅
        ((η.app ⟨op U⟩).toFunctor ⋙ M.scalar U s)))
    (hθ : ∀ (U : C) (s : O.obj.obj (op U)),
      Nonempty ((M.scalar U s ⋙ (θ.app ⟨op U⟩).toFunctor) ≅
        ((θ.app ⟨op U⟩).toFunctor ⋙ N.scalar U s))) :
    ∀ (U : C) (s : O.obj.obj (op U)),
      Nonempty ((L.scalar U s ⋙ ((η ≫ θ).app ⟨op U⟩).toFunctor) ≅
        (((η ≫ θ).app ⟨op U⟩).toFunctor ⋙ N.scalar U s)) := by
  intro U s
  obtain ⟨e₁⟩ := hη U s
  obtain ⟨e₂⟩ := hθ U s
  let A := L.scalar U s
  let B := M.scalar U s
  let Cc := N.scalar U s
  let F := (η.app ⟨op U⟩).toFunctor
  let G := (θ.app ⟨op U⟩).toFunctor
  have e₁' : A ⋙ F ≅ F ⋙ B := e₁
  have e₂' : B ⋙ G ≅ G ⋙ Cc := e₂
  rw [Pseudofunctor.StrongTrans.comp_app]
  change Nonempty ((A ⋙ (F ⋙ G)) ≅ ((F ⋙ G) ⋙ Cc))
  refine ⟨(Functor.associator A F G).symm ≪≫
    Functor.isoWhiskerRight e₁' G ≪≫
    Functor.associator F B G ≪≫
    Functor.isoWhiskerLeft F e₂' ≪≫
    (Functor.associator F G Cc).symm⟩

/-- The inverse of a strong transformation with equivalence components intertwines the
scalar actions, with the reverse compatibility isomorphisms. -/
theorem linearPicardScalarInv
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{w}}
    {P Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
    (L : StructureSheafLinearPicardStack J O P)
    (M : StructureSheafLinearPicardStack J O Q)
    (η : P ⟶ Q)
    (hηeq : ∀ U : C, (η.app ⟨op U⟩).toFunctor.IsEquivalence)
    (hη : ∀ (U : C) (s : O.obj.obj (op U)),
      Nonempty ((L.scalar U s ⋙ (η.app ⟨op U⟩).toFunctor) ≅
        ((η.app ⟨op U⟩).toFunctor ⋙ M.scalar U s))) :
    ∀ (U : C) (s : O.obj.obj (op U)),
      letI : ∀ a : LocallyDiscrete Cᵒᵖ, (η.app a).toFunctor.IsEquivalence :=
        fun a => hηeq a.as.unop
      Nonempty ((M.scalar U s ⋙
          (η.equivalenceOfIsEquivalence.inv.app ⟨op U⟩).toFunctor) ≅
        ((η.equivalenceOfIsEquivalence.inv.app ⟨op U⟩).toFunctor ⋙ L.scalar U s)) := by
  intro U s
  letI : ∀ a : LocallyDiscrete Cᵒᵖ, (η.app a).toFunctor.IsEquivalence :=
    fun a => hηeq a.as.unop
  let F := (η.app ⟨op U⟩).toFunctor
  let G := F.inv
  haveI : F.IsEquivalence := hηeq U
  obtain ⟨e⟩ := hη U s
  have e' : L.scalar U s ⋙ F ≅ F ⋙ M.scalar U s := e
  have hG : ((η.equivalenceOfIsEquivalence.inv.app ⟨op U⟩).toFunctor) = G := by
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
    rfl
  change Nonempty ((M.scalar U s ⋙
      ((η.equivalenceOfIsEquivalence.inv.app ⟨op U⟩).toFunctor)) ≅
    (((η.equivalenceOfIsEquivalence.inv.app ⟨op U⟩).toFunctor) ⋙ L.scalar U s))
  rw [hG]
  let Uiso : 𝟭 _ ≅ F ⋙ G := F.asEquivalence.unitIso
  let Ciso : G ⋙ F ≅ 𝟭 _ := F.asEquivalence.counitIso
  have l1 : G ⋙ L.scalar U s ≅
      (G ⋙ (L.scalar U s ⋙ F)) ⋙ G :=
    (Functor.rightUnitor (G ⋙ L.scalar U s)).symm ≪≫
      Functor.isoWhiskerLeft (G ⋙ L.scalar U s) Uiso ≪≫
      (Functor.associator (G ⋙ L.scalar U s) F G).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator G (L.scalar U s) F) G
  have H : (G ⋙ (L.scalar U s ⋙ F)) ⋙ G ≅
      (G ⋙ (F ⋙ M.scalar U s)) ⋙ G :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft G e') G
  have l2 : (G ⋙ (F ⋙ M.scalar U s)) ⋙ G ≅ M.scalar U s ⋙ G :=
    Functor.isoWhiskerRight (Functor.associator G F (M.scalar U s)).symm G ≪≫
      Functor.isoWhiskerRight
        (Functor.isoWhiskerRight Ciso (M.scalar U s)) G ≪≫
      Functor.isoWhiskerRight (Functor.leftUnitor (M.scalar U s)) G
  exact ⟨(l1 ≪≫ H ≪≫ l2).symm⟩

/-- A derived isomorphism from a complex of sheaves of modules to the two-term complex of
an arrow of modules gives a fibrewise equivalence of the abelian quotient stacks of the
good-truncation arrow and the arrow itself, commuting with the structure-sheaf scalar
actions of the quotient Picard structures. -/
theorem chartTruncationLinearEquivalence
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [hDer : HasDerivedCategory (SheafOfModules.{w} (ringCatSheaf O))]
    {M₀ M₁ : SheafOfModules.{w} (ringCatSheaf O)} (d : M₀ ⟶ M₁)
    (K : CochainComplex (SheafOfModules.{w} (ringCatSheaf O)) ℤ)
    (α : (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf O))).obj K ≅
      (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf O))).obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d
          (by decide))) :
    let dK := (HodgeAtoms.goodTruncationArrow (SheafOfModules.{w} (ringCatSheaf O))).obj K
    ∃ η : abelianQuotientStack J ((SheafOfModules.toSheaf (ringCatSheaf O)).obj dK.left)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj dK.right)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map dK.hom) ⟶
      abelianQuotientStack J ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₀)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₁)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d),
      (∀ U : C, (η.app ⟨op U⟩).toFunctor.IsEquivalence) ∧
      ∀ (U : C) (s : O.obj.obj (op U)),
        Nonempty (((quotientPicardLinear O dK.hom).scalar U s ⋙
            (η.app ⟨op U⟩).toFunctor) ≅
          ((η.app ⟨op U⟩).toFunctor ⋙ (quotientPicardLinear O d).scalar U s)) := by
  let Mod := SheafOfModules.{w} (ringCatSheaf O)
  letI : HasDerivedCategory Mod := hDer
  let Q := DerivedCategory.Q (C := Mod)
  obtain ⟨N, g, t, htiso, hαt⟩ := Stacks.Deformation.ComplexLift.exists_roof_of_derived_hom α.hom
  have htq : QuasiIso t := (DerivedCategory.isIso_Q_map_iff_quasiIso Mod t).mp htiso
  obtain ⟨L, hL⟩ : ∃ L : CochainComplex Mod ℤ,
      L = HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d (by decide) :=
    ⟨_, rfl⟩
  let tL : L ⟶ N := hL.symm ▸ t
  have htqL : QuasiIso tL := by
    cases hL
    exact htq
  have hgiso : IsIso (Q.map g) := by
    rw [← hαt]
    infer_instance
  have hgq : QuasiIso g := (DerivedCategory.isIso_Q_map_iff_quasiIso Mod g).mp hgiso
  let φg : (HodgeAtoms.goodTruncationArrow Mod).obj K ⟶
      (HodgeAtoms.goodTruncationArrow Mod).obj N :=
    (HodgeAtoms.goodTruncationArrow Mod).map g
  let φt : (HodgeAtoms.goodTruncationArrow Mod).obj L ⟶
      (HodgeAtoms.goodTruncationArrow Mod).obj N :=
    (HodgeAtoms.goodTruncationArrow Mod).map tL
  haveI : QuasiIso g := hgq
  have hkcg := goodTruncationArrow_kernel_cokernel_isIso_of_quasiIso g
  have hkct := @goodTruncationArrow_kernel_cokernel_isIso_of_quasiIso
    Mod _ _ L N tL htqL
  obtain ⟨ηg, hηgeq, hηgscalar⟩ := linearQuotientEquivalence O
    ((HodgeAtoms.goodTruncationArrow Mod).obj K).hom
    ((HodgeAtoms.goodTruncationArrow Mod).obj N).hom φg.left φg.right φg.w.symm
    (toSheaf_kernel_map_isIso O _ _ _ _ φg.w.symm hkcg.1)
    (toSheaf_cokernel_map_isIso O _ _ _ _ φg.w.symm hkcg.2)
  obtain ⟨ηt, hηteq, hηtscalar⟩ := linearQuotientEquivalence O
    ((HodgeAtoms.goodTruncationArrow Mod).obj L).hom
    ((HodgeAtoms.goodTruncationArrow Mod).obj N).hom φt.left φt.right φt.w.symm
    (toSheaf_kernel_map_isIso O _ _ _ _ φt.w.symm hkct.1)
    (toSheaf_cokernel_map_isIso O _ _ _ _ φt.w.symm hkct.2)
  letI : ∀ a : LocallyDiscrete Cᵒᵖ, (ηt.app a).toFunctor.IsEquivalence :=
    fun a => hηteq a.as.unop
  let ηtinv := ηt.equivalenceOfIsEquivalence.inv
  have hηtinveq : ∀ U : C, (ηtinv.app ⟨op U⟩).toFunctor.IsEquivalence := by
    intro U
    change ((ηt.equivalenceOfIsEquivalence.inv.app ⟨op U⟩).toFunctor).IsEquivalence
    exact CategoryTheory.Bicategory.Equivalence.isEquivalence_inv_app
      ηt.equivalenceOfIsEquivalence ⟨op U⟩
  have hηtinvscalar := linearPicardScalarInv
    (quotientPicardLinear O ((HodgeAtoms.goodTruncationArrow Mod).obj L).hom)
    (quotientPicardLinear O ((HodgeAtoms.goodTruncationArrow Mod).obj N).hom)
    ηt hηteq hηtscalar
  obtain ⟨eiso0⟩ := HodgeAtoms.goodTruncationArrow_double d
  let eiso : (HodgeAtoms.goodTruncationArrow Mod).obj L ≅ Arrow.mk d := hL.symm ▸ eiso0
  let eLeftIso : ((HodgeAtoms.goodTruncationArrow Mod).obj L).left ≅ M₀ :=
    { hom := eiso.hom.left
      inv := eiso.inv.left
      hom_inv_id := CategoryTheory.Arrow.hom_inv_id_left eiso
      inv_hom_id := CategoryTheory.Arrow.inv_hom_id_left eiso }
  let eRightIso : ((HodgeAtoms.goodTruncationArrow Mod).obj L).right ≅ M₁ :=
    { hom := eiso.hom.right
      inv := eiso.inv.right
      hom_inv_id := CategoryTheory.Arrow.hom_inv_id_right eiso
      inv_hom_id := CategoryTheory.Arrow.inv_hom_id_right eiso }
  have hkerE : IsIso (Limits.kernel.map
      ((HodgeAtoms.goodTruncationArrow Mod).obj L).hom d
      eiso.hom.left eiso.hom.right eiso.hom.w.symm) :=
    CategoryTheory.Iso.isIso_hom
      (Limits.kernel.mapIso ((HodgeAtoms.goodTruncationArrow Mod).obj L).hom d
        eLeftIso eRightIso eiso.hom.w.symm)
  have hcokerE : IsIso (Limits.cokernel.map
      ((HodgeAtoms.goodTruncationArrow Mod).obj L).hom d
      eiso.hom.left eiso.hom.right (eiso.hom.w.symm).symm) :=
    CategoryTheory.Iso.isIso_hom
      (Limits.cokernel.mapIso ((HodgeAtoms.goodTruncationArrow Mod).obj L).hom d
        eLeftIso eRightIso eiso.hom.w.symm)
  obtain ⟨ηe, hηeeq, hηescalar⟩ := linearQuotientEquivalence O
    ((HodgeAtoms.goodTruncationArrow Mod).obj L).hom d
    eiso.hom.left eiso.hom.right eiso.hom.w.symm
    (toSheaf_kernel_map_isIso O _ _ _ _ eiso.hom.w.symm hkerE)
    (toSheaf_cokernel_map_isIso O _ _ _ _ eiso.hom.w.symm hcokerE)
  let ηgt := ηg ≫ ηtinv
  let ηall := ηgt ≫ ηe
  have hgt_scalar := linearPicardScalarComp
    (quotientPicardLinear O ((HodgeAtoms.goodTruncationArrow Mod).obj K).hom)
    (quotientPicardLinear O ((HodgeAtoms.goodTruncationArrow Mod).obj N).hom)
    (quotientPicardLinear O ((HodgeAtoms.goodTruncationArrow Mod).obj L).hom)
    ηg ηtinv hηgscalar hηtinvscalar
  have hall_scalar := linearPicardScalarComp
    (quotientPicardLinear O ((HodgeAtoms.goodTruncationArrow Mod).obj K).hom)
    (quotientPicardLinear O ((HodgeAtoms.goodTruncationArrow Mod).obj L).hom)
    (quotientPicardLinear O d)
    ηgt ηe hgt_scalar hηescalar
  refine ⟨ηall, ?_, ?_⟩
  · intro U
    change ((ηg.app ⟨op U⟩).toFunctor ⋙ (ηtinv.app ⟨op U⟩).toFunctor ⋙
      (ηe.app ⟨op U⟩).toFunctor).IsEquivalence
    haveI := hηgeq U
    haveI := hηtinveq U
    haveI := hηeeq U
    infer_instance
  · exact hall_scalar


end HodgeAtoms.Stack
