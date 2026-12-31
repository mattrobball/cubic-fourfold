module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_chart_quotient_endpoints
public import Mathlib.CategoryTheory.CommSq

@[expose] public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

section

variable {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    {D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)}
    {X Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X Y}
    {c c' : RelativeConeEmbeddingChart p}
    {P : RelativeConeChartQuotientPresentation c} {P' : RelativeConeChartQuotientPresentation c'}
    {h : T ⟶ c.U} {h' : T ⟶ c'.U}

/-- A sections map on translation torsors of the source and the image under
the endpoint data's smooth-ambient pushforward between the chart quotients. -/
def RelativeConeAmbientLegEndpoints.SectionMap
    (E : RelativeConeAmbientLegEndpoints D P P' h h') : Type 1 :=
  ∀ (U : Over T) (x : ((OverMap h').comp P'.quotient).obj ⟨op U⟩) (V : Over U),
    let y := (E.pushforward.app ⟨op U⟩).toFunctor.obj x
    let x₀ := (P'.inclusion.app ⟨op ((Over.map h').obj U)⟩).toFunctor.obj x
    let y₀ := (P.inclusion.app ⟨op ((Over.map h).obj U)⟩).toFunctor.obj y
    x₀.torsor.sheaf.obj.obj (op ((Over.post (Over.map h')).obj V)) →
      y₀.torsor.sheaf.obj.obj (op ((Over.post (Over.map h)).obj V))

/-- The predicate on section maps that records the comparison factorization and
the prescribed generator images, using the actual endpoint transports and the
target counit. -/
@[no_expose] def RelativeConeAmbientLegEndpoints.IsGeneratorMap
    (E : RelativeConeAmbientLegEndpoints D P P' h h') (s : E.SectionMap) : Prop :=
  ∀ (U : Over T),
    let M := E.presentation
    let u := LocallyDiscrete.mk (op U)
    let J := Scheme.fppfTopology.over T
    letI := M.sheafify U
    letI := M.locallyBijective U
    let res := J.overPullback AddCommGrpCat U
    let tangent := res.map M.tangent
    let conormal := res.map M.conormal
    let sq : CommSq M.δ' M.tangent M.conormal M.δ := ⟨M.commutes⟩
    let push := QuotientObject.pushforward (J := J.over U) tangent conormal (res.map_commSq sq).w
    ∃ factor : (D.quotientMapOn ≫ M.targetInclusion).app u = M.sourceInclusion.app u ≫ push.toCatHom,
    ∀ (x : ((OverMap h').comp P'.quotient).obj u) (V : Over U),
      let xRaw := (E.source.hom.app u).toFunctor.obj x
      let yRaw := (D.quotientMapOn.app u).toFunctor.obj xRaw
      let y := (E.pushforward.app u).toFunctor.obj x
      let i := (M.targetInclusion.app u).toFunctor
      let xTorsor := (M.sourceInclusion.app u).toFunctor.obj xRaw
      let eq : i.obj yRaw = push.obj xTorsor :=
        congrArg (fun f : D.sourceOn.obj u ⟶ (abelianQuotientStack J M.A M.B M.δ).obj u =>
          f.toFunctor.obj xRaw) factor
      let counit : i.obj ((E.target.hom.app u).toFunctor.obj y) ⟶ i.obj yRaw :=
        i.map ((E.target.counit.hom.as.app u).toNatTrans.app yRaw)
      ∀ z : ((P'.inclusion.app ⟨op ((Over.map h').obj U)⟩).toFunctor.obj x).torsor.sheaf.obj.obj
          (op ((Over.post (Over.map h')).obj V)),
        let rawSection : (push.obj xTorsor).torsor.sheaf.obj.obj (op V) :=
          (xTorsor.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map tangent)).hom.app (op V)
            ((E.sourceTransport U x).hom.app (op V) z)
        let rawImage : (i.obj yRaw).torsor.sheaf.obj.obj (op V) := eq.symm ▸ rawSection
        s U x V z = (E.targetTransport U y).inv.app (op V)
          (counit.toIso.inv.hom.hom.app (op V) rawImage)

end

end HodgeAtoms.Stack
