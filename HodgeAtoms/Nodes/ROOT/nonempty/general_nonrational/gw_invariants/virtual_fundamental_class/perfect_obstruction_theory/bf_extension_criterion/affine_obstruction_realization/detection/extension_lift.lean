module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Deformation.AlgebraExtension.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.GaloisCoveringDescentExact

public section
open CategoryTheory Opposite
open Stacks.Deformation (AlgebraExtension)
namespace HodgeAtoms.Stack
universe u

theorem affineObstruction_extension_lift
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat.{u})]
    [J.HasSheafCompose (forget AddCommGrpCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    {A O : Sheaf J CommRingCat.{u}} {φ : A ⟶ O}
    {M : SheafOfModules.{u} ((sheafCompose J (forget₂ CommRingCat RingCat.{u})).obj O)}
    (E : AlgebraExtension φ M) (V : C)
    (h : Subsingleton (((SheafOfModules.toSheaf _).obj M).H' 1 V)) :
    Function.Surjective (E.reduction.hom.app (op V)).hom := by
  let F := sheafCompose J (forget₂ CommRingCat.{u} RingCat.{u}) ⋙
    sheafCompose J (forget₂ RingCat.{u} AddCommGrpCat.{u})
  let f : (SheafOfModules.toSheaf _).obj M ⟶ F.obj E.extension :=
    (SheafOfModules.toSheaf _).map E.kernelInclusion
  let g := F.map E.reduction
  have hz : f ≫ g = 0 := by
    ext U m
    exact E.kernelZero U m
  let S := ShortComplex.mk f g hz
  have hs : S.ShortExact := by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · apply Stacks.Sheaf.exact_of_sections_exact J S
      intro U
      rw [ShortComplex.ab_exact_iff]
      exact fun x hx => E.exists_incl (U := U) x hx
    · change Mono f
      constructor
      intro Z a b hab
      ext U x
      apply E.incl_injective (U := U)
      exact DFunLike.congr_fun (congrArg (fun k => (k : Z ⟶ F.obj E.extension).hom.app U |>.hom) hab) x
    · change Epi g
      have : Sheaf.IsLocallySurjective g := by
        constructor
        intro U s
        exact E.locallySurjective.imageSieve_mem (U := U) s
      exact Sheaf.epi_of_isLocallySurjective g
  exact Sheaf.H'.g_hom_app_surjective hs V h

end HodgeAtoms.Stack
