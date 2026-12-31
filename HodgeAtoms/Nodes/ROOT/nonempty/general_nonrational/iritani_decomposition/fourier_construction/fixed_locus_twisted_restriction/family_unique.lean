module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_loops.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_faithful
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (St A).obj ⟨op S⟩
local notation "pt(" e "," S "," x ")" => ((e).hom.as.app ⟨op S⟩).toNatTrans.app x
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "U(" T ")" => twoFibreProductStack (PrestableTheory.p T) (PrestableTheory.q T)

open CategoryTheory.Bicategory MonoidalCategory
local notation "pr[" G "," Z "]" => groupSchemeActionProjectionPseudofunctor G Z
local notation "GP(" G "," Z ")" => (groupSchemeActionProduct G Z).X
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "YS(" Y ")" => (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y), schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver (Spec (.of ℂ)))

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "gen(" g "," Q "," r ")" => (fun (V : Scheme.{0}) t =>
  (ap(g,V)).obj (((St Q).map (Quiver.Hom.op t).toLoc).toFunctor.obj r))
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
section Assembly
seal stableMapDMRealization in
/-- The universal normalized loop of a fixed family is unique because the stable map stack is separated and Deligne-Mumford. -/
theorem bigJFixed_family_unique  {Y : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(Y)}
    {Q : StackOver (Spec (.of ℂ))}
    {L : Over (Spec (.of ℂ))} [GrpObj L]
    {aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    {g : StackOver.Hom Q M(Y,k,β)} {T : PrestableTheory Y k β} (μ : T.CurveModel) :
    let R := splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))
    let W := (groupSchemeActionProduct R.X Q).X
    ∀ (l : St W ⟶ St Q.X) (w : St Q.X ⟶ St W),
      w.vcomp (actFst (G := R.X) Q.toBase) = Q.toBase.vcomp (schemeStackMap (MonObj.one (X := R.X)).left) →
      w.vcomp pr[R.X,Q] = Pseudofunctor.StrongTrans.id (St Q.X) →
    ∀ {t : St W ⟶ St (schemeStack L.left)}
      {P : ((l ≫ g.left) ≫ T.p ≅ (l ≫ g.left) ≫ T.p) → Prop},
    bigJFixed_family_loops l w aY t g T P → ∀ v v', P v → P v' → v = v' := by
  intro R W l w hw hw' t P h v v' hv hv'
  obtain ⟨Z,hz,bY,δ,ha,p',ψ,act,hi,K,mF,j,ep,hg,hh⟩ := (bigJFixed_family_loops_iff ..).mp h
  obtain ⟨ea,he⟩ := (hh v).mp hv
  obtain ⟨ea',he'⟩ := (hh v').mp hv'
  have hsep := (stableMapDMRealization_properties.{0} Y k β).2.2.2.2.1
  have hp (V) : F(T.p,V).Faithful := PrestableTheory.p_faithful μ V.as.unop
  exact bigJFixed_normalized_unique (Q := Q) (r := 1) T.theory.hM hsep w hw hw'
    T.p hp _ _ _ j _ ep ea ea' v v' he he'
end Assembly
end HodgeAtoms.Stack
