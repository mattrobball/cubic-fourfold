module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_link
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_loop.api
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

seal stableMapDMRealization in
set_option cleanup.letToHave false in
/-- The translation criterion pulled back to any parameter stack.
The expressions for the original curve data are evaluated at the image
point, so comparison at a glued parameter needs no new gluing data. -/
theorem bigJFixed_prefix_specialize {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
    {T : PrestableTheory Y n β} (m : T.CurveModel)
    {G : Over (Spec (.of ℂ))} [GrpObj G]
    {p' : St M(Y,n,β).X ⟶ St T.B} {ψ : (show St M(Y,n,β).X ⟶ St T.B from T.p) ≅ p'}
    {a : DmStackGroupAction (G := G) M(Y,n,β).X M(Y,n,β).toBase}
    {aY : DmStackGroupAction (G := G) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    {hi : a.smul.vcomp p' = (pr[G,M(Y,n,β)]).vcomp p'}
    (K : TwoFiberProductActionPackage (M := M(Y,n,β)) (B := T.B) (C := T.C) T.p p' T.q ψ a hi)
    (mF : EquivariantDmStackMorphism U(T) (schemeStack Y.scheme)
      (fst(T.p,T.q).vcomp M(Y,n,β).toBase) (schemeStackMap Y.structureMap) T.theory.F K.action aY)
    {Q D W : StackInGroupoids.{0}} {τ : St Q ⟶ St M(Y,n,β).X} (l : St W ⟶ St Q)
    (j : St W ⟶ St GP(G,M(Y,n,β))) (ep : j ≫ pr[G,M(Y,n,β)] ≅ l ≫ τ)
    {d : St Q ⟶ St D} (γ : St D ⟶ St T.B) (c : τ ≫ T.p ≅ d ≫ γ)
    (g : St W ⟶ St (schemeStack G.left)) (hg : j.vcomp (actFst (G := G) M(Y,n,β).toBase) = g) :
    let u := whiskerLeftIso pr[G,M(Y,n,β)] ψ ≪≫ @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := St GP(G,M(Y,n,β))) (G := St T.B)) _ _ hi.symm ≪≫ whiskerLeftIso a.smul ψ.symm
    let e := (α_ l τ T.p) ≪≫ whiskerLeftIso l c ≪≫ (α_ l d γ).symm
    ∃ B : ∀ (S : Scheme.{0}) (x : ob(W,S)),
      (m.family ((ap(γ,S)).obj ((ap(d,S)).obj ((ap(l,S)).obj x)))).space.left.obj ⟶ yoneda.obj Y.scheme,
      (∀ S x, bigJFixed_prefix_translates aY gen(g,W,x)
        (m.family ((ap(γ,S)).obj ((ap(d,S)).obj ((ap(l,S)).obj x)))).space.hom.hom
        (m.domainValue ((ap(τ,S)).obj ((ap(l,S)).obj x)) (pt(c,S,((ap(l,S)).obj x)))) (B S x)) ∧
      ∀ η : l ≫ d ≅ l ≫ d,
      ((∃ ea : j ≫ a.smul ≅ l ≫ τ, bigJFixed_domain_loop T.p pr[G,M(Y,n,β)] a.smul u
        j (l ≫ τ) ep ea (l ≫ d) γ e η) ↔
      ∀ (S : Scheme.{0}) (x : ob(W,S)), m.domainValue ((ap(τ,S)).obj ((ap(l,S)).obj x))
        (pt(c,S,((ap(l,S)).obj x)) ≫ (ap(γ,S)).map (cellAt η.inv ⟨op S⟩ x)) = B S x) := by
  intro u e
  have he (S : Scheme.{0}) (x : ob(W,S)) : pt(e,S,x) = pt(c,S,((ap(l,S)).obj x)) := by
    change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
    rw [Category.id_comp]
    exact Category.comp_id (pt(c,S,((ap(l,S)).obj x)))
  refine Exists.elim (bigJFixed_prefix_link (d := l ≫ d) m K mF j ep γ e g hg) fun B h => ?_
  refine ⟨B,?_,?_⟩
  · intro S x
    have h' := h.1 S x
    erw [he S x] at h'
    exact h'
  · intro η
    refine Iff.trans (exists_congr fun ea => bigJFixed_domain_loop_iff T.p pr[G,M(Y,n,β)]
      a.smul u j (l ≫ τ) ep ea (l ≫ d) γ e η) ((h.2 η).trans ?_)
    refine forall_congr' fun S => forall_congr' fun x => ?_
    erw [he S x]
    rfl
end HodgeAtoms.Stack
