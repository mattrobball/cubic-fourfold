module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))

set_option quotPrecheck false

/-- Naturality on each test fibre of the zero-section comparison. Write
`z_P = scalarZeroSection LP`, `F_e = totalStackMorphism F.toStrongTrans`,
`z_Q = scalarZeroSection LQ`, and `alpha_v` for the forward arrow
`(totalStackZeroComparisonApp LP LQ F T v).hom` from
`((z_P ≫ F_e).app T).toFunctor.obj v` to `((z_Q).app T).toFunctor.obj v`.
For `k : x ⟶ y` in `X(T)`, the image of `k` under the functor `z_P` followed
by `F_e`, followed by `alpha_y`, equals `alpha_x`, followed by the image of
`k` under `z_Q`. -/
@[blueprint "total_stack_zero_section_comparison_naturality"]
theorem totalStackZeroComparison_naturality :
    ∀ (T : LocallyDiscrete Cᵒᵖ) {x y : X.obj T} (k : x ⟶ y),
      (((scalarZeroSection LP ≫ totalStackMorphism F.toStrongTrans).app T).toFunctor.map k ≫
        (totalStackZeroComparisonApp LP LQ F T y).hom =
        (totalStackZeroComparisonApp LP LQ F T x).hom ≫
          ((scalarZeroSection LQ).app T).toFunctor.map k) := by
  intro T x y k
  letI := LP.monoidal
  letI := LQ.monoidal
  letI := (LP.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ}
    (f : c ⟶ d), (P.map f).toFunctor.Monoidal)
  letI := (LQ.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ}
    (f : c ⟶ d), (Q.map f).toFunctor.Monoidal)
  letI := LP.symmetric ((ι X T.as.unop).obj x)
  letI := LQ.symmetric ((ι X T.as.unop).obj x)
  letI := LP.symmetric ((ι X T.as.unop).obj y)
  letI := LQ.symmetric ((ι X T.as.unop).obj y)
  letI := F.braided ⟨op ((ι X T.as.unop).obj x)⟩
  letI := F.braided ⟨op ((ι X T.as.unop).obj y)⟩
  -- The fibre equation, from monoidality of the naturality of `F` at `f`.
  have hfiber :
      (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor.map
          (Functor.LaxMonoidal.ε
            (P.map ((ι X T.as.unop).map k).op.toLoc).toFunctor) ≫
        (F.toStrongTrans.naturality ((ι X T.as.unop).map k).op.toLoc).hom.toNatTrans.app
          (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T.as.unop).obj y)⟩)) ≫
        (Q.map ((ι X T.as.unop).map k).op.toLoc).toFunctor.map
          (Functor.OplaxMonoidal.η
            (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj y)⟩).toFunctor) =
      Functor.OplaxMonoidal.η
          (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor ≫
        Functor.LaxMonoidal.ε
          (Q.map ((ι X T.as.unop).map k).op.toLoc).toFunctor := by
    have hθ : NatTrans.IsMonoidal
        (show (P.map ((ι X T.as.unop).map k).op.toLoc).toFunctor ⋙
            (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor ⟶
          (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj y)⟩).toFunctor ⋙
            (Q.map ((ι X T.as.unop).map k).op.toLoc).toFunctor
          from (F.toStrongTrans.naturality ((ι X T.as.unop).map k).op.toLoc).hom.toNatTrans) :=
      F.naturalityMonoidal ((ι X T.as.unop).map k).op.toLoc
    haveI := hθ
    have hunit := NatTrans.IsMonoidal.unit
      (τ := (show (P.map ((ι X T.as.unop).map k).op.toLoc).toFunctor ⋙
            (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor ⟶
          (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj y)⟩).toFunctor ⋙
            (Q.map ((ι X T.as.unop).map k).op.toLoc).toFunctor
          from (F.toStrongTrans.naturality ((ι X T.as.unop).map k).op.toLoc).hom.toNatTrans))
    simp only [Functor.LaxMonoidal.comp_ε] at hunit
    have key := congrArg
      (fun u => Functor.OplaxMonoidal.η
        (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor ≫ u) hunit
    simp only [← Category.assoc, Functor.Monoidal.η_ε, Category.id_comp] at key
    have key2 := congrArg
      (· ≫ (Q.map ((ι X T.as.unop).map k).op.toLoc).toFunctor.map
        (Functor.OplaxMonoidal.η
          (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj y)⟩).toFunctor)) key
    simp only [Category.assoc, Functor.Monoidal.ε_η_map, Category.comp_id] at key2
    exact key2
  -- Component descriptions of the three functors involved.
  have hαy : (totalStackZeroComparisonApp LP LQ F T y).hom =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) y).map
        (Functor.OplaxMonoidal.η
          (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj y)⟩).toFunctor) := rfl
  have hαx : (totalStackZeroComparisonApp LP LQ F T x).hom =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
        (Functor.OplaxMonoidal.η
          (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor) := rfl
  have hzQ : ((scalarZeroSection LQ).app T).toFunctor.map k =
      scalarZeroMap LQ T.as.unop k := rfl
  have hzPFe : ((scalarZeroSection LP ≫ totalStackMorphism F.toStrongTrans).app T).toFunctor.map k =
      (Pseudofunctor.CoGrothendieck.map
        (Pseudofunctor.whiskerLeft
          (Functor.toPseudofunctor (Functor.op (ι X T.as.unop))) F.toStrongTrans)).map
        (scalarZeroMap LP T.as.unop k) := rfl
  rw [hzPFe, hzQ, hαy, hαx]
  refine Eq.trans (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq _ _) ?_
  refine Eq.trans ?_ (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq _ _).symm
  refine (Pseudofunctor.CoGrothendieck.Hom.mk.injEq _ _ _ _).mpr ⟨rfl, ?_⟩
  apply heq_of_eq
  simp only [scalarZeroMap, scalarZeroObj,
    Pseudofunctor.CoGrothendieck.map_map_fiber,
    Pseudofunctor.whiskerLeft_naturality]
  erw [Category.assoc]
  change
    (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor.map
        (Functor.LaxMonoidal.ε (P.map ((ι X T.as.unop).map k).op.toLoc).toFunctor) ≫
      (F.toStrongTrans.naturality ((ι X T.as.unop).map k).op.toLoc).hom.toNatTrans.app
        (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T.as.unop).obj y)⟩)) ≫
      (Q.map ((ι X T.as.unop).map k).op.toLoc).toFunctor.map
        (Functor.OplaxMonoidal.η
          (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj y)⟩).toFunctor) =
    Functor.OplaxMonoidal.η
        (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor ≫
      Functor.LaxMonoidal.ε (Q.map ((ι X T.as.unop).map k).op.toLoc).toFunctor
  exact hfiber

end HodgeAtoms.Stack
