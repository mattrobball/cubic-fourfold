module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardMulBase.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

open HodgeAtoms.Cones
namespace HodgeAtoms.Stack.CotangentLocal

universe u v
open TauCeti.SheafOfModules (ringCatSheaf)
set_option quotPrecheck false
local notation "Arr(" O ", " d ")" => (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
local notation "Quot(" J ", " O ", " d ")" =>
  abelianQuotientStack J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom

theorem normalScalarMulEquation_of_assoc
    {Base : Scheme.{u}} {X N : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {XtoBase : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π XtoBase)
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {Pflat : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (linearFlat : StructureSheafLinearPicardStack J O Pflat)
    (normalModel : N.toSchPseudofunctor.CoGrothendieck ⥤ Pflat.CoGrothendieck)
    (normalScalar : ∀ (z : N.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤) →
      O.obj.obj (op (normalModel.obj z).base))
    (normalScalarCmp : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := normalModel.obj z
      normalModel.obj ⟨z.base, (action.m z.base s).obj z.fiber⟩ ≅
        ⟨y.base, (linearFlat.scalar y.base (normalScalar z s)).obj y.fiber⟩) :
  (∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
    let y := normalModel.obj z
    let zt : N.toSchPseudofunctor.CoGrothendieck :=
      ⟨z.base, (action.m z.base t).obj z.fiber⟩
    let IN := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base
    let IP := Pseudofunctor.CoGrothendieck.ι Pflat y.base
    let scaled (a : O.obj.obj (op y.base)) : Pflat.CoGrothendieck :=
      ⟨y.base, (linearFlat.scalar y.base a).obj y.fiber⟩
    let w : N.toSchPseudofunctor.CoGrothendieck := ⟨zt.base, (action.m zt.base s).obj zt.fiber⟩
    let u : N.toSchPseudofunctor.CoGrothendieck := ⟨z.base, (action.m z.base (s * t)).obj z.fiber⟩
    ∀ k : u ⟶ w, k = IN.map ((action.assocIso z.base s t).hom.app z.fiber) → k.base = 𝟙 z.base →
    ∃ (hm : normalScalar z (s * t) = normalScalar z s * normalScalar z t)
      (hRes : normalScalar zt s =
        O.obj.map (normalScalarCmp z t).hom.base.op (normalScalar z s)),
      (normalScalarCmp z (s * t)).hom ≫ eqToHom (congrArg scaled hm) ≫
          IP.map ((linearFlat.scalarMul y.base (normalScalar z s)
            (normalScalar z t)).hom.app y.fiber) =
        normalModel.map k ≫
          (normalScalarCmp zt s).hom ≫
          normalPicardScaledArrowFrom linearFlat (normalScalarCmp z t).hom
            (normalScalar z s) (normalScalar zt s) hRes) →
    normalScalarMulEquation action linearFlat normalModel normalScalar normalScalarCmp := by
  intro h
  refine (normalScalarMulEquation_iff action linearFlat normalModel normalScalar normalScalarCmp).mpr ?_
  intro z s t
  exact h z s t _ rfl rfl

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{1}) [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
  [∀ V : C, HasWeakSheafify (J.over V) (Type 1)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type 1)]
  (d : Arrow (SheafOfModules.{1} (ringCatSheaf O)))
  (L : StructureSheafLinearPicardStack J O Quot(J, O, d))
  (l : QuotientScalarWitness O d.hom L)

local notation "Sec(" f ", " W ")" => (f).toIso.hom.hom.hom.app (op W)
local notation "Gen(" V ", " s ", " x ", " W ", " p ")" =>
  Sec((l.chi V s).inv.app x, W) (((x).torsor.toMap ((abelianSheafToGrpSheaf _).map
    (_root_.SheafOfModules.sliceSMul d.left V s))).hom.app (op W) p)



set_option backward.isDefEq.respectTransparency false in
/-- The associativity square follows by testing both inverse
comparisons on the geometric torsor units. -/
theorem chartScalarMul_paths (hl : QuotientScalarLaws O d.hom L l)
    {U : Scheme.{0}} {A C₀ : Over U} [GrpObj A] [ModObj A C₀] {δ : A ⟶ C₀}
    {K : Type 1} [Category.{0} K] {tests : C ⥤ Over U} [tests.Faithful]
    {geom : K ⥤ (quotientSlice A C₀).CoGrothendieck}
    {pic : K ⥤ (Quot(J, O, d)).CoGrothendieck}
    (P : NormalQuotientPointModel.{0,1} δ (Arr(O, d)).hom tests geom pic)
    (z w w' v : K) (k : v ⟶ w')
    (u₁ : (geom.obj z).fiber.E ⟶ (geom.obj w).fiber.E)
    (u₂ : (geom.obj w).fiber.E ⟶ (geom.obj w').fiber.E)
    (u₃ : (geom.obj z).fiber.E ⟶ (geom.obj v).fiber.E)
    (R : K ⥤ Over U) (e : R = quotientSliceCarrierFunctor geom)
    (i : R.obj z ⟶ R.obj w) (j : R.obj w ⟶ R.obj w') (m : R.obj z ⟶ R.obj v)
    (hi : HEq i u₁) (hj : HEq j u₂) (hm' : HEq m u₃) (hu : m ≫ R.map k = i ≫ j)
    (p : (geom.obj w).base = (geom.obj z).base)
    (q : (geom.obj w').base = (geom.obj w).base)
    (r₀ : (geom.obj v).base = (geom.obj z).base)
    (hk : (geom.map k).base = eqToHom (r₀.trans (q.trans p).symm)) :
    let x := pic.obj z
    let y := pic.obj w
    ∀ (s t r : O.obj.obj (op x.base)) (s' : O.obj.obj (op y.base))
      (a : pic.obj w ≅ ⟨x.base, (L.scalar x.base t).obj x.fiber⟩)
      (b : pic.obj w' ≅ ⟨y.base, (L.scalar y.base s').obj y.fiber⟩)
      (c : pic.obj v ≅ ⟨x.base, (L.scalar x.base r).obj x.fiber⟩)
      (hm : r = s * t) (hr : s' = O.obj.map a.hom.base.op s),
      normalQuotientUnitOnSections P z w u₁ a.inv (fun W p => Gen(x.base, t, x.fiber, W, p)) →
      normalQuotientUnitOnSections P w w' u₂ b.inv (fun W p => Gen(y.base, s', y.fiber, W, p)) →
      normalQuotientUnitOnSections P z v u₃ c.inv (fun W p => Gen(x.base, r, x.fiber, W, p)) →
      tests.map a.hom.base ≫ P.base.inv.app z = P.base.inv.app w ≫ eqToHom p →
      tests.map b.hom.base ≫ P.base.inv.app w = P.base.inv.app w' ≫ eqToHom q →
      tests.map c.hom.base ≫ P.base.inv.app z = P.base.inv.app v ≫ eqToHom r₀ →
    let scaled (j : O.obj.obj (op x.base)) : (Quot(J, O, d)).CoGrothendieck :=
      ⟨x.base, (L.scalar x.base j).obj x.fiber⟩
    let IP := Pseudofunctor.CoGrothendieck.ι (Quot(J, O, d)) x.base
    c.hom ≫ eqToHom (congrArg scaled hm) ≫ IP.map ((L.scalarMul x.base s t).hom.app x.fiber) =
      pic.map k ≫ b.hom ≫ normalPicardScaledArrowFrom L a.hom s s' hr := by
  intro x y s t r s' a b c hm hr ha hb hc ea eb ec
  refine chartScalarMul_compare O d L l hl P z w w' v k u₁ u₂ u₃
    (quotientSliceCarrier_comp geom z w w' v k u₁ u₂ u₃ R e i j m hi hj hm' hu)
    s t r s' a b c hm hr ha hb hc ?_
  let forget := Pseudofunctor.CoGrothendieck.forget (Quot(J, O, d))
  let ia := forget.mapIso a
  let ib := forget.mapIso b
  let ic := forget.mapIso c
  refine chartScalarMul_base tests ia ib ic (pic.map k).base
    (P.base.inv.app z) (P.base.inv.app w) (P.base.inv.app w') (P.base.inv.app v)
    p q r₀ ea eb ec ?_
  exact (P.base.inv.naturality k).trans (congrArg (fun f => P.base.inv.app v ≫ f) hk)

local notation "Shifted(" Z ", " A ", " z ", " t ")" =>
  (⟨(z).base, ((A).m (z).base t).obj (z).fiber⟩ : (Z).toSchPseudofunctor.CoGrothendieck)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
theorem normalScalarMulEquation_of_units (hl : QuotientScalarLaws O d.hom L l)
    {U Base : Scheme.{0}} (ground : U ⟶ Base)
    {R C₀ : Over U} [GrpObj R] [ModObj R C₀] {δ : R ⟶ C₀}
    {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    (A : PointedContractingA1Action (schemeStack U) Z π (schemeStackMap ground))
    (Q : Z.toSchPseudofunctor.CoGrothendieck ⥤ (quotientSlice R C₀).CoGrothendieck)
    (tests : C ⥤ Over U) [tests.Faithful]
    (G : Z.toSchPseudofunctor.CoGrothendieck ⥤ (Quot(J, O, d)).CoGrothendieck)
    (g : NormalQuotientPointModel.{0,1} δ (Arr(O, d)).hom tests Q G)
    (vertical : ∀ (T : Scheme.{0}) {x y : Z.toSchPseudofunctor.obj ⟨op T⟩}
      (k : (⟨T,x⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T,y⟩) (_hk : k.base = 𝟙 T)
      (h : (Q.obj ⟨T,x⟩).base = (Q.obj ⟨T,y⟩).base),
      (Q.map k).base = eqToHom h)
    (unit : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      (Q.obj x).fiber.E ⟶ (Q.obj ⟨x.base, (A.m x.base s).obj x.fiber⟩).fiber.E)
    (overTest : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      (Q.obj ⟨x.base, (A.m x.base s).obj x.fiber⟩).base = (Q.obj x).base)
    (hunits :
    ∃ (P : Z.toSchPseudofunctor.CoGrothendieck ⥤ Over U)
      (w : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
        P.obj z ⟶ P.obj ⟨z.base,(A.m z.base s).obj z.fiber⟩),
      quotientScalarCarrierLaws (P := P) ground A w ∧ P = quotientSliceCarrierFunctor Q ∧
        HEq w unit ∧
        ∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Γ(y.base, ⊤)),
          normalQuotientUnitsNatural Q k (normalActionScaledArrow A k s)
            (unit x (k.base.appTop s)) (unit y s)) :
    let W := Z.toSchPseudofunctor.CoGrothendieck
    ∀ (r : ∀ x : W, Γ(x.base, ⊤) → O.obj.obj (op (G.obj x).base)),
    (∀ (x y : W) (b : (G.obj y).base ⟶ (G.obj x).base)
      (p : (Q.obj y).base = (Q.obj x).base) (e : y.base = x.base),
      tests.map b ≫ g.base.inv.app x = g.base.inv.app y ≫ eqToHom p →
      ∀ s t, r x (s * t) = r x s * r x t ∧ r y (e.symm ▸ s) = O.obj.map b.op (r x s)) →
    ∀ (a : ∀ (z : W) (t : Γ(z.base, ⊤)),
      let y := G.obj z
      G.obj ⟨z.base, (A.m z.base t).obj z.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (r z t)).obj y.fiber⟩),
      (∀ (z : W) (t : Γ(z.base, ⊤)),
      let w : W := ⟨z.base, (A.m z.base t).obj z.fiber⟩
      let y := G.obj z
      tests.map (a z t).hom.base ≫ g.base.inv.app z = g.base.inv.app w ≫ eqToHom (overTest z t) ∧
        normalQuotientUnitOnSections g z w (unit z t) (a z t).inv (fun W t' =>
          ((l.chi y.base (r z t)).inv.app y.fiber).toIso.hom.hom.hom.app (op W)
            ((y.fiber.torsor.toMap ((abelianSheafToGrpSheaf _).map
              (_root_.SheafOfModules.sliceSMul d.left y.base (r z t)))).hom.app (op W) t'))) →
      normalScalarMulEquation A L G r a := by
  refine fun r hval a ha => ?_
  refine hunits.elim fun P hp => hp.elim fun b hb => ?_
  have eu := quotientSliceCarrier_unit ground A Q unit P b hb.2.1 hb.2.2.1
  apply normalScalarMulEquation_of_assoc A L G r a
  refine fun z s t k ek hk => ?_
  refine (hval z Shifted(Z, A, z, t) (a z t).hom.base (overTest z t) rfl (ha z t).1 s t).elim fun hm hRes => ?_
  refine ⟨hm, hRes, ?_⟩
  with_reducible_and_instances
    exact chartScalarMul_paths O d L l hl (geom := Q) (pic := G)
      (tests := tests) g z Shifted(Z, A, z, t)
      ⟨Shifted(Z, A, z, t).base, (A.m Shifted(Z, A, z, t).base s).obj Shifted(Z, A, z, t).fiber⟩
      ⟨z.base, (A.m z.base (s * t)).obj z.fiber⟩ k (unit z t) (unit Shifted(Z, A, z, t) s) (unit z (s * t))
      P hb.2.1 (b z t) (b Shifted(Z, A, z, t) s) (b z (s * t)) (eu z t) (eu Shifted(Z, A, z, t) s) (eu z (s * t))
      (quotientScalarCarrierLaws_mul (P := P) ground A b hb.1 z s t k ek)
      (overTest z t) (overTest Shifted(Z, A, z, t) s) (overTest z (s * t))
      (vertical z.base (x := (A.m z.base (s * t)).obj z.fiber) (y := (A.m Shifted(Z, A, z, t).base s).obj Shifted(Z, A, z, t).fiber) k hk
      ((overTest z (s * t)).trans ((overTest Shifted(Z, A, z, t) s).trans (overTest z t)).symm))
      (r z s) (r z t) (r z (s * t)) (r Shifted(Z, A, z, t) s) (a z t) (a Shifted(Z, A, z, t) s) (a z (s * t))
      hm hRes (ha z t).2 (ha Shifted(Z, A, z, t) s).2 (ha z (s * t)).2
      (ha z t).1 (ha Shifted(Z, A, z, t) s).1 (ha z (s * t)).1

end HodgeAtoms.Stack.CotangentLocal
