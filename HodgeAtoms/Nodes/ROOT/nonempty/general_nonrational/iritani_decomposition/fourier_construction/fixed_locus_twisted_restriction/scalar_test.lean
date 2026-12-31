module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.principal_scalar
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.ChartMap
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "IdAt" Y:arg =>
  let F := (schemeStack Y).toSchPseudofunctor
  (⟨AlgSpace.ofScheme.obj Y, 𝟙 F,
    isRepresentableWith_strongTrans_id (U := Y) (P := @Etale) (fun _ => inferInstance)⟩ :
    AlgebraicSpaceEtaleObject F)

seal inducedEtaleRingedToposMorphism in
/-- Under the monoidal unit comparison, pullback to an affine test
scheme sends a scalar to its image under the test ring map. -/
theorem bigJFixed_scalar_test {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (u : R) :
    let P := Spec (.of R)
    let U := Spec (.of S)
    let i := Spec.map (CommRingCat.ofHom φ)
    let V := IdAt P
    let V' := IdAt U
    let X := (schemeStack P).toSchPseudofunctor
    let Y := (schemeStack U).toSchPseudofunctor
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    let F := Sheaf.modulePullback.{1} _ _ g
    letI := Sheaf.modulePullbackMonoidal _ _ g
    let e := Functor.Monoidal.εIso F
    ∀ d : 𝟙_ (DifferentialStackModules (schemeStack P)) ⟶ 𝟙_ _,
    d.val.app (op V) (1 : (structureSheafCommRing X).obj.obj (op V)) =
      (toSheafify (etaleTopology X) (structurePresheaf X)).app (op V)
        ((representedGlobalSectionsEvaluation P).symm ((Scheme.ΓSpecIso (.of R)).inv u)) →
    (e.hom ≫ F.map d ≫ e.inv).val.app (op V') (1 : (structureSheafCommRing Y).obj.obj (op V')) =
      (toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op V')
        ((representedGlobalSectionsEvaluation U).symm ((Scheme.ΓSpecIso (.of S)).inv (φ u))) := by
  intro P U i V V' X Y g F e d hd
  let x := (Scheme.ΓSpecIso (.of R)).inv u
  obtain ⟨⟨p⟩, hp⟩ := bigJFixed_scalar_base i x
  let A := OpenAt P ⊤
  let l := (bigJFixed_unit_terminal P).some.from A
  let O := structureSheafCommRing X
  have hl : (𝟙_ (DifferentialStackModules (schemeStack P))).val.map l.op
      (1 : O.obj.obj (op V)) = (1 : O.obj.obj (op A)) := map_one (O.obj.map l.op).hom
  have hnat := congrArg (fun f => f.hom (1 : O.obj.obj (op V))) (d.val.naturality l.op)
  have hval : d.val.app (op A) (1 : O.obj.obj (op A)) =
      ((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
        (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))).hom (ULift.up x) := by
    refine (congrArg (d.val.app (op A)) hl.symm).trans (hnat.trans ?_)
    exact (congrArg (O.obj.map l.op) hd).trans (bigJFixed_open_scalar P x l)
  refine (bigJFixed_unit_value g p d).trans ?_
  refine (congrArg (cotangentPulledBackRingSections g.geometric g.structureMap p) hval).trans ?_
  refine (hp p).trans ?_
  exact congrArg (fun y => (toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op V')
    ((representedGlobalSectionsEvaluation U).symm y))
    (Stacks.Hilbert.Chart.SpecMap_appTop_apply (CommRingCat.ofHom φ) u)
end HodgeAtoms
