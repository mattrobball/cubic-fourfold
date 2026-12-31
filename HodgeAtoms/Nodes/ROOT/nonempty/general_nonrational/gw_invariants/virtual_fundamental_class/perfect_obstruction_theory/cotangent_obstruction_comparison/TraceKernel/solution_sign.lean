module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Deformation.ToposThickening.SquareZeroExtensionClassCanonical
public import StacksFrontier.Deformation.AlgebraExtension.ExtClass

public section
open CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry (RingedSite RingedToposHom)
open Stacks.Sheaves.ToposPushforward (inverseImageCommRingFunctor)
open Stacks.Deformation Stacks.Deformation.AlgebraExtension
open Stacks.Deformation.ToposThickening.RingedToposExtensionProblem

namespace HodgeAtoms.Stack
universe u v' u' w' t

/-- The 0GQ5 equivalence and the two-term extension convention have
opposite signs on the very same extension with its given kernel map. -/
theorem squareZeroExtensionClassesEquiv_neg_extClass
    {X : RingedSite.{u,u,u}} {B : RingedSite.{u',v',w'}}
    [X.J.HasSheafCompose (forget RingCat.{u})] [B.J.HasSheafCompose (forget RingCat.{w'})]
    [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [B.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
    [HasWeakSheafify X.J CommRingCat.{u}] [X.J.WEqualsLocallyBijective CommRingCat.{u}]
    [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [X.J.HasSheafCompose (forget CommRingCat.{u})] [(forget CommRingCat.{u}).ReflectsIsomorphisms]
    [HasDerivedCategory.{t} (Stacks.CategoryTheory.Sheaf.targetModules.{u,u,u} X.J X.O)]
    {f : RingedToposHom X B}
    {G : SheafOfModules.{u} ((sheafCompose X.J (forget₂ CommRingCat.{u} RingCat.{u})).obj X.O)}
    (Q : (ofTrivialBase f G).CompatibleFirstOrderThickening) :
    let P : AlgebraExtension f.fSharpInverseImage G :=
      { extension := Q.extension
        reduction := Q.reduction
        locallySurjective := Q.locallySurjective
        squareZero := Q.squareZero
        algebraMap := Q.baseMap
        algebraMap_reduction := baseMap_comp_reduction_ofTrivialBase Q
        kernelInclusion := Q.kernelInclusion
        kernelZero := Q.kernelZero
        kernelUniversal := Q.kernelUniversal }
    squareZeroExtensionClassesEquiv f G
      (Quotient.mk (CompatibleFirstOrderThickening.isomorphicSetoid _) Q) = -P.extClass := by
  intro P
  let A := (inverseImageCommRingFunctor f.toToposHom).obj B.O
  let α := Q.generatorsMap
  have : Presheaf.IsLocallySurjective X.J
      (Stacks.SheafOfModules.presentation X.J A X.O f.fSharpInverseImage Q.generators α).hom :=
    Q.presentation_isLocallySurjective
  let β : GeneratorLift α P := ⟨𝟙 _, Category.id_comp _⟩
  have eq : Q.generatorsConormalToIdeal (A := A) (a := f.fSharpInverseImage)
      (base := Q.baseMap) (E := Q.generators) (α := α) (α' := 𝟙 _) (Category.id_comp _)
      (baseMap_comp_reduction_ofTrivialBase Q) = β.conormalHom := by
    refine GeneratorLift.conormal_ext fun U x => ?_
    refine (Stacks.Sites.Conormal.conormalDesc_toAssociatedModule _ _ _ U x).trans ?_
    refine Eq.trans ?_ (β.conormalHom_relClass U x).symm
    apply P.incl_injective
    refine Eq.trans ?_ (β.incl_restriction U x).symm
    exact Q.incl_kernelPreimage
      ⟨_, Q.generatorsLift_mem_kernelIdeal (α := α) (α' := 𝟙 _) (Category.id_comp _)
        (baseMap_comp_reduction_ofTrivialBase Q) U x⟩
  rw [← squareZeroExtensionClassesEquiv_mk_eq_generators Q Q.generators α (𝟙 _)
    (Category.id_comp _), eq, extClass_eq_of_lift β, liftClass]
  exact (congrArg (_ ≫ ·) (presentationConormalExtClass_eq_neg
    (δ := β.conormalHom))).trans (Preadditive.comp_neg _ _)

end HodgeAtoms.Stack
