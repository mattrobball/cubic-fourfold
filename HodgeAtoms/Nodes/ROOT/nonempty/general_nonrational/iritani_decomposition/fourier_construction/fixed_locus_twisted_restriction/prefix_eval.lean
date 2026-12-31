module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_act
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_pair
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

seal stableMapDMRealization in
set_option cleanup.letToHave false in
/-- The two values on each section are related by the action on the
target at the specified, possibly nonconstant, group point. -/
theorem bigJFixed_prefix_eval {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
    {T : PrestableTheory Y n β} (m : T.CurveModel)
    {G : Over (Spec (.of ℂ))} [GrpObj G]
    {p' : St M(Y,n,β).X ⟶ St T.B} {ψ : (show St M(Y,n,β).X ⟶ St T.B from T.p) ≅ p'}
    {a : DmStackGroupAction (G := G) M(Y,n,β).X M(Y,n,β).toBase}
    {aY : DmStackGroupAction (G := G) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    {hi : a.smul.vcomp p' = (pr[G,M(Y,n,β)]).vcomp p'}
    (K : TwoFiberProductActionPackage (M := M(Y,n,β)) (B := T.B) (C := T.C) T.p p' T.q ψ a hi)
    (mF : EquivariantDmStackMorphism U(T) (schemeStack Y.scheme)
      (fst(T.p,T.q).vcomp M(Y,n,β).toBase) (schemeStackMap Y.structureMap) T.theory.F K.action aY)
    (S : Scheme.{0}) (z : ob(GP(G,M(Y,n,β)),S)) {d : ob(T.B,S)}
    (b : (ap(T.p,S)).obj z.snd ⟶ d) (r : SplitEpi (m.family d).space.hom) :
    let u := whiskerLeftIso pr[G,M(Y,n,β)] ψ ≪≫ @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := St GP(G,M(Y,n,β))) (G := St T.B)) _ _ hi.symm ≪≫ whiskerLeftIso a.smul ψ.symm
    ∃ y : ob(GP(G,YS(Y)),S), y.fst = z.fst ∧
      r.section_.hom ≫ m.domainValue z.snd b = yoneda.map y.snd.down.as ∧
      r.section_.hom ≫ m.domainValue ((ap(a.smul,S)).obj z) (cellAt u.inv ⟨op S⟩ z ≫ b) =
        yoneda.map ((ap(aY.smul,S)).obj y).down.as := by
  intro u
  refine bigJFixed_prefix_pair m S z.snd ((ap(a.smul,S)).obj z) (cellAt u.inv ⟨op S⟩ z)
    (fun r₁ r₂ => ∃ y : ob(GP(G,YS(Y)),S), y.fst = z.fst ∧
      r₁ = yoneda.map y.snd.down.as ∧ r₂ = yoneda.map ((ap(aY.smul,S)).obj y).down.as) b r ?_
  intro v i
  refine Exists.elim (bigJFixed_prefix_act (M := M(Y,n,β)) (Y := YS(Y))
    (B := T.B) (C := T.C) K mF ⟨op S⟩ z v i) fun y h => ?_
  refine Exists.elim h fun j he => ?_
  refine ⟨j,he.2.2.2,y,he.1,?_,?_⟩
  · exact congrArg (fun a => yoneda.map a.down.as) he.2.1.symm
  · exact congrArg (fun a => yoneda.map a.down.as) he.2.2.1.symm
end HodgeAtoms.Stack
