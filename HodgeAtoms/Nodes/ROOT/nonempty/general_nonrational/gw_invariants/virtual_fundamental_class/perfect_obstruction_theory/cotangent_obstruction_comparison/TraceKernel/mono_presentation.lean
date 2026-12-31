module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Modules.NaiveCotangentPresentationComparison
public import StacksFrontier.CategoryTheory.Sites.Modules.NaiveCotangentInverseImageComplex.CommutingSquare
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposInverseImageExact
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

public section

open CategoryTheory Limits HomologicalComplex
open Stacks.SheafOfModules (presentation presentationConormalSequence naiveCotangentComplex)
open Stacks.Sites.FreeAlgebra (underlyingPresheaf)

namespace HodgeAtoms.Stack

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasWeakSheafify J CommRingCat.{u}] [J.WEqualsLocallyBijective CommRingCat.{u}]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Vanishing of negative first homology makes the differential monic on every presentation. -/
theorem mono_presentationConormal_of_naive_vanish
    {A B : Sheaf J CommRingCat.{u}} (a : A ⟶ B)
    (hz : IsZero ((naiveCotangentComplex.{u,u,u,u} J A B a).homology (-1)))
    (E : Cᵒᵖ ⥤ Type u) (α : E ⟶ underlyingPresheaf J B)
    [Presheaf.IsLocallySurjective J (presentation J A B a E α).hom] :
    Mono (presentationConormalSequence.{u,u,u,u} J A B a E α).f := by
  have := Stacks.SheafOfModules.quasiIso_naiveCotangentComplexComparison_site.{u,u,u,u}
    J A B a E α
  let e := asIso (homologyMap
    (Stacks.SheafOfModules.naiveCotangentComplexComparison.{u,u,u,u} J A B a E α) (-1))
  apply (Preadditive.mono_iff_isZero_kernel _).mpr
  exact hz.of_iso ((Stacks.SheafOfModules.presentationNaiveCotangentComplexHomologyNegOneIso.{u,u,u,u}
    J A B a E α).symm ≪≫ e)

/-- The monicity criterion survives inverse image of both sheaves of rings. -/
theorem mono_inverseImagePresentation_of_vanish
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify K CommRingCat.{u}]
    [HasSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [J.HasSheafCompose (forget AddCommGrpCat.{u})] [K.HasSheafCompose (forget AddCommGrpCat.{u})]
    [J.HasSheafCompose (forget RingCat.{u})] [K.HasSheafCompose (forget RingCat.{u})]
    (f : Stacks.MorphismOfTopoi (Sheaf J (Type u)) (Sheaf K (Type u)))
    {A B : Sheaf K CommRingCat.{u}} (a : A ⟶ B)
    (hz : IsZero ((naiveCotangentComplex.{u,u,u,u} K A B a).homology (-1)))
    (E : Cᵒᵖ ⥤ Type u) (α : E ⟶ underlyingPresheaf J (f.inverseImageRing.obj B))
    [Presheaf.IsLocallySurjective J (presentation J _ _ (f.inverseImageRing.map a) E α).hom] :
    Mono (presentationConormalSequence.{u,u,u,u} J _ _ (f.inverseImageRing.map a) E α).f := by
  apply mono_presentationConormal_of_naive_vanish
  let e := Stacks.SheafOfModules.inverseImageNaiveCotangentComplexIso.{u,u,u,u,u,u} J K f a
  have he := (exactAt_iff_isZero_homology _ _).mpr hz
  have hm := he.map (Stacks.CategoryTheory.Sheaf.inverseImageTargetModules.{u,u,u,u,u,u}
    J K f (B := B))
  exact ((exactAt_iff_isZero_homology _ _).mp hm).of_iso (homologyMapIso e (-1)).symm

end HodgeAtoms.Stack
