module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UniverseLiftFunctor
public import StacksFrontier.AlgebraicGeometry.Spaces.RingedSite
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpaceYoneda
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableEquivalence
public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleEssentiallySmall

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.SheafOfModules.CoherentLift

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The additive extension of modules from the represented small étale site to
the stack site of the same scheme. Restricting along the actual chart functor
must recover the sectionwise universe lift, naturally in every module. -/
@[blueprint "relative_dm_cotangent_scheme_site_comparison"]
structure RelativeDmCotangentSchemeSiteComparison {W V : Scheme.{u}} (t : W ⟶ V)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hV : B.Contains V) (hW : B.Contains W) where
  G : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B V hV
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property ⥤
      SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor))
  additive : G.Additive
  /-- The ring comparison identifies a function with its image under sheafification.
  Restriction of the extension along this ringed comparison is the lift on modules. -/
  geometric :
    let T := Stacks.AlgebraicGeometry.siteObject B V hV hW t
    let Y := Stacks.AlgebraicGeometry.schemeSpace T
    let H := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV Y.obj Y.property
    let R := Stacks.SheafOfModules.Tensor.ringSheaf (liftRingedSite H).O
    let J := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B V hV Y.obj
    let Z := (schemeStack W).toSchPseudofunctor
    let D := (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B V hV T).functor ⋙
      Stacks.AlgebraicGeometry.SmallEtale.toEtaleSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) W hW
    let F := D ⋙ schemeEtaleComparisonFunctor W ⋙
      inducedFunctor (fun Q : SchemeChartEtaleObjectData Z => Q.object)
    ∃ (hF : Functor.IsContinuous F J (etaleTopology Z))
      (ψ : R ⟶ (F.sheafPushforwardContinuous RingCat.{u + 1} J (etaleTopology Z)).obj
        (ringCatSheaf (structureSheafCommRing Z))),
      IsIso ψ ∧
      (∀ (C : Stacks.AlgebraicGeometry.Space.SmallEtale B V hV Y.obj)
          (s : globalFunctions (yoneda.obj (D.obj C).left)),
        (ψ.hom.app (op C)).hom
          (ULift.up (s.val { obj := op (D.obj C).left, val := 𝟙 (D.obj C).left })) =
        ((toSheafify (etaleTopology Z) (structurePresheaf Z)).app (op (F.obj C))).hom s) ∧
      Nonempty (G ⋙ SheafOfModules.pushforward.{u + 1}
        (F := F) (J := J) (K := etaleTopology Z) ψ ≅ liftModuleFunctor H)
  preservesQuasicoherent : ∀ M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B V hV
      (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).obj
      (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).property,
    (Stacks.SheafOfModules.IsQuasicoherentOnSite M) →
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)) (G.obj M)

end HodgeAtoms.Stack
