module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroFibre.points.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack.CotangentLocal
set_option backward.isDefEq.respectTransparency false

theorem chartZeroFibreAction {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {b : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (A : PointedContractingA1Action X N π b)
    {U : Scheme.{0}} {H E : Over U} [GrpObj H] [ModObj H E] {δ : H ⟶ E}
    {D : Type 1} [Category.{1} D] {J : GrothendieckTopology D}
    [∀ V : D, HasWeakSheafify (J.over V) (Type 1)]
    [∀ V : D, (J.over V).WEqualsLocallyBijective (Type 1)]
    {tests : D ⥤ Over U}
    {geom : N.toSchPseudofunctor.CoGrothendieck ⥤ (quotientSlice H E).CoGrothendieck}
    (O : Sheaf J CommRingCat.{1}) (dual : Arrow (SheafOfModules.{1} (ringCatSheaf O))) :
    let ad := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj dual
    let K := abelianQuotientStack J ad.left ad.right ad.hom
    let W := N.toSchPseudofunctor.CoGrothendieck
    ∀ (G : W ⥤ K.CoGrothendieck)
      (g : NormalQuotientPointModel δ ad.hom tests geom G)
      (M : StructureSheafLinearPicardStack J O K)
      (l : QuotientScalarWitness O dual.hom M),
    QuotientScalarLaws O dual.hom M l →
    ∀ (r : ∀ x : W, Γ(x.base, ⊤) → O.obj.obj (op (G.obj x).base))
      (a : ∀ (z : W) (s : Γ(z.base, ⊤)),
        let y := G.obj z
        G.obj ⟨z.base, (A.m z.base s).obj z.fiber⟩ ≅
          ⟨y.base, (M.scalar y.base (r z s)).obj y.fiber⟩)
      (d₀ : ∀ z : W, let y := G.obj z
        G.obj ((map A.zeroSection).obj ((map π).obj z)) ≅ ⟨y.base, (M.monoidal y.base).tensorUnit⟩),
      normalScalarZeroEquation A M G r a d₀ →
    let p := map π
    let S := map A.zeroSection
    ∀ (v : ∀ x : W, (geom.obj x).fiber.E ⟶
        (geom.obj ⟨x.base, (A.m x.base 0).obj x.fiber⟩).fiber.E)
      (L : X.toSchPseudofunctor.CoGrothendieck ⥤ D) (R : D ⥤ K.CoGrothendieck)
      (β : ∀ x : W, (G.obj x).base ≅ L.obj (p.obj x))
      (c : ∀ x, G.obj (S.obj (p.obj x)) ≅ R.obj (L.obj (p.obj x))),
    IsPicardUnitSection M R →
    (∀ x, HEq (d₀ x).hom ((c x).hom ≫ R.map (β x).inv)) →
    (∀ z : W, let y := G.obj z
      normalQuotientUnitOnSections g z ⟨z.base, (A.m z.base 0).obj z.fiber⟩ (v z)
        (a z 0).inv (fun W t' =>
          ((l.chi y.base (r z 0)).inv.app y.fiber).toIso.hom.hom.hom.app (op W)
            ((y.fiber.torsor.toMap ((abelianSheafToGrpSheaf _).map
              (_root_.SheafOfModules.sliceSMul dual.left y.base (r z 0)))).hom.app (op W) t'))) →
    ∀ (k : ∀ x, (geom.obj x).base ⟶ (geom.obj (S.obj (p.obj x))).base)
      (t : ∀ w, (geom.obj (S.obj w)).base ⟶ (geom.obj (S.obj w)).fiber.E),
    (∀ x, v x ≫ normalQuotientCarrierMap (geom.map
      ((Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor x.base).map
        ((A.zeroIso x.base).hom.app x.fiber))) = (geom.obj x).fiber.π ≫ k x ≫ t (p.obj x)) →
    (∀ x y, p.obj x = p.obj y → HEq ((d₀ x).hom.base ≫ (β x).hom) ((d₀ y).hom.base ≫ (β y).hom)) →
    (∀ x y, p.obj x = p.obj y → HEq (tests.map (β x).inv ≫ g.base.inv.app x ≫ k x)
        (tests.map (β y).inv ≫ g.base.inv.app y ≫ k y)) →
    ∀ x y, p.obj x = p.obj y → HEq (c x) (c y) := by
  intro ad K W G g M l hl r a d₀ hz p S v L R β c hR hc ha k t hu hb hk
  letI := M.monoidal
  letI := (M.restrictionMonoidal : ∀ {b b' : LocallyDiscrete Dᵒᵖ} (f : b ⟶ b'),
      (K.map f).toFunctor.Monoidal)
  refine chartZeroFibreCriterion g (fun i => (M.monoidal i).tensorUnit)
    (fun i W => transportedQuotientUnitSection ad.hom i (M.monoidal i) (l.mon i) W)
    p.obj S.obj L.obj R
    (fun f => Functor.LaxMonoidal.ε (K.map f.op.toLoc).toFunctor)
    (fun f => chartZeroUnitMark O dual M l hl f) hR.obj (fun f => hR.map f)
    β d₀ c hc k t ?_ hb hk
  intro x
  rw [← hu x]
  exact chartZeroFibrePoints A O dual G g M l hl r a d₀ hz x (v x) (ha x)

end HodgeAtoms.Stack.CotangentLocal
