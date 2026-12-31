module

public import HodgeAtoms.Nodes.Concepts.is_presented_dm_pullback_iso
import all HodgeAtoms.Nodes.Concepts.is_presented_dm_pullback_iso
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.lifting_atlas
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D E : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D] [SmallCategory.{w} E]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
local notation "cochain" => ComplexShape.up ℤ

/-- A presented comparison identifies the ordinary pullbacks in each degree. -/
theorem IsPresentedPullbackIso.componentIso (f : RingedToposMorphism R T)
    (g : RingedToposMorphism S T)
    (A : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (B : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (j : (ringedToposTotalLeftPullback R T f).obj (DerivedCategory.Q.obj A) ≅
      (ringedToposTotalLeftPullback S T g).obj (DerivedCategory.Q.obj B))
    (hj : IsPresentedPullbackIso f g A B j) (n : ℤ) :
    Nonempty ((modulePullback R T f).obj (A.X n) ≅ (modulePullback S T g).obj (B.X n)) := by
  obtain ⟨_, _, e, _⟩ := hj
  exact ⟨(HomologicalComplex.eval _ cochain n).mapIso e⟩

end CategoryTheory.Sheaf
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

variable {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
local notation "S" => Spec (CommRingCat.of k)
variable {Q : StackOver (Spec (CommRingCat.of k))} (a : EdidinGrahamStablePair (K := k) r v d)
variable (q : StackOver.Hom Q (quotientStackOver
  (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))

set_option backward.isDefEq.respectTransparency false
/-- The principal cover of a mixed stage admits a scheme chart whose
composite with the projection is a surjective étale atlas of the stage. -/
theorem goodPairLiftAtlas (hZ : IsDeligneMumford (a.mixed q).X) :
    ∃ (W : Scheme.{u}) (l : StackInGroupoids.Hom (schemeStack W) (a.principalCover q).X),
      IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp (a.principalProjection q).left) ∧
      IsRepresentableWith (HoldsViaSome @Surjective) (l.vcomp (a.principalProjection q).left) := by
  let G := Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))
  let U := a.pair.torsorObject
  have : SmoothOfRelativeDimension r G.hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := k) (r := r)
  have : IsFppfGTorsor (G := G) U.π := U.isTorsor
  have : SmoothOfRelativeDimension r U.π.left :=
    fppfTorsor_smoothOfRelativeDimension (G := G) U.π
  have : Smooth U.π.left := SmoothOfRelativeDimension.smooth r _
  have : Surjective U.π.left := U.isTorsor.isSurjective
  exact etaleAtlasOfSmoothPullback U.π.left hZ (StackOver.twoFibreProductSnd q a.classifying).left

end HodgeAtoms.Stack
