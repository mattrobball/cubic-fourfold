module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardMulSections.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack.CotangentLocal

universe u v
open TauCeti.SheafOfModules (ringCatSheaf)
set_option quotPrecheck false
local notation "Arr(" O ", " d ")" => (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
local notation "Quot(" J ", " O ", " d ")" =>
  abelianQuotientStack J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom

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
theorem chartScalarMul_compare (hl : QuotientScalarLaws O d.hom L l)
    {U : Scheme.{0}} {A C₀ : Over U} [GrpObj A] [ModObj A C₀] {δ : A ⟶ C₀}
    {K : Type*} [Category* K] {tests : C ⥤ Over U}
    {geom : K ⥤ (quotientSlice A C₀).CoGrothendieck}
    {pic : K ⥤ (Quot(J, O, d)).CoGrothendieck}
    (P : NormalQuotientPointModel.{0,1} δ (Arr(O, d)).hom tests geom pic)
    (z w w' v : K) (k : v ⟶ w')
    (u₁ : (geom.obj z).fiber.E ⟶ (geom.obj w).fiber.E)
    (u₂ : (geom.obj w).fiber.E ⟶ (geom.obj w').fiber.E)
    (u₃ : (geom.obj z).fiber.E ⟶ (geom.obj v).fiber.E)
    (hu : u₃ ≫ normalQuotientCarrierMap (geom.map k) = u₁ ≫ u₂) :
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
      c.inv.base ≫ (pic.map k).base = a.inv.base ≫ b.inv.base →
    let scaled (j : O.obj.obj (op x.base)) : (Quot(J, O, d)).CoGrothendieck :=
      ⟨x.base, (L.scalar x.base j).obj x.fiber⟩
    let IP := Pseudofunctor.CoGrothendieck.ι (Quot(J, O, d)) x.base
    c.hom ≫ eqToHom (congrArg scaled hm) ≫ IP.map ((L.scalarMul x.base s t).hom.app x.fiber) =
      pic.map k ≫ b.hom ≫ normalPicardScaledArrowFrom L a.hom s s' hr := by
  intro x y s t r s' a b c hm hr ha hb hc he scaled IP
  obtain ⟨back,hback⟩ := chartScalarMul_back L a s s' hr
  let j := eqToHom (congrArg scaled hm) ≫ IP.map ((L.scalarMul x.base s t).hom.app x.fiber)
  let i := normalPicardScaledArrowFrom L a.inv s' s back
  refine chartScalarMul_inverse c b (pic.map k) j _ i hback ?_
  obtain ⟨hi,hi'⟩ := chartScalarMul_gen O d L l hl x y s t r hm a.inv s' back
  have h₁ := normalQuotientUnitOnSections_post P z v u₃ c.inv _ hc k
  have h₂ := normalQuotientUnitOnSections_iterate P z w u₁ a.inv _ ha w' u₂ b.inv _ hb
    (j ≫ i) (fun W p => Gen(x.base, r, x.fiber, W, p)) hi hi'
  rw [hu] at h₁
  refine normalPointSection_ext P z w' (u₁ ≫ u₂) _ _ _ ?_ h₁ h₂
  change c.inv.base ≫ (pic.map k).base = (j ≫ i).base ≫ b.inv.base
  exact he.trans (congrArg (fun q => q ≫ b.inv.base) hi.symm)

end HodgeAtoms.Stack.CotangentLocal
