module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.val

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

set_option backward.isDefEq.respectTransparency false in
/-- For a smooth target the differential factors through the descended
cotangent map by an isomorphism of its source. -/
theorem smoothTargetRelativeDifferential_factor
    {Y B : Scheme.{u}} (p : Y ⟶ B) [hSmooth : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (b : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (f : St X ⟶ St S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (h : St S ⟶ St (schemeStack B)) (F : St X ⟶ St (schemeStack Y))
    (e : F ≫ StMap p ≅ f ≫ h)
    [locY : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]
    [locX : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))] :
    let pStack : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
    let φ := inducedEtaleRingedToposMorphism pStack hB hY
    let Ω := (sheafDifferentialPair φ.structureMap).1
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pStack) hY hB.isAlgebraicStack b
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a
    let c := @RelativeDmCotangentDescent (schemeStack Y) (schemeStack B) X S
      hY hX hB.isAlgebraicStack hS pStack f F h e A A' locY locX
    ∃ i : (DerivedCategory.singleFunctor _ 0).obj
        ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F hY hX)).obj Ω) ≅
        (dmStackDerivedPullback F hY hX).obj (A.cotangentObject hY hB.isAlgebraicStack),
      i.hom ≫ c.val =
        (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X S hX hS f hf a h F e locY locX).val := by
  intro pStack φ Ω A A' c
  let β := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F hY hX) 0 Ω
  let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose
  have hα : IsIso α := (smoothEtaleCotangentComparison p hY hB).1
  have hβ : IsIso β := ((smoothEtaleCotangentComparison p hY hB).2.2 hX F).1
  let i := @dmCotangentPresentationIso (schemeStack Y) (schemeStack B) hY hB pStack A locY
  let J := dmStackDerivedPullback F hY hX
  refine ⟨(asIso β).symm ≪≫ J.mapIso ((asIso α).symm ≪≫ i), ?_⟩
  apply (cancel_epi β).mp
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Functor.mapIso_hom,
    Category.assoc, IsIso.hom_inv_id_assoc]
  exact (smoothTargetRelativeDifferential_value p hY hB b hX hS f hf a h F e).symm

end HodgeAtoms.Stack
