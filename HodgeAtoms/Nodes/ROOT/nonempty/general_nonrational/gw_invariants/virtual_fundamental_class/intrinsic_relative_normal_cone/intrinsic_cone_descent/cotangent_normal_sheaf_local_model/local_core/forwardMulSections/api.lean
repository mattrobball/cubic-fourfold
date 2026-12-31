module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.marked_res_gen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_id_iso_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSectionExt.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTotalSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitOnSections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitOnSections

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack.CotangentLocal

universe schemeLevel sheafLevel u







universe v









/-- In a multiplication square it suffices to compare the two inverse
scalar identifications, followed by the associator on the geometric side. -/
theorem chartScalarMul_inverse {C : Type*} [Category* C]
    {X Y Z V T : C} (a : X ≅ Y) (b : Z ≅ V) (c : X ⟶ Z) (m : Y ⟶ T)
    (f : V ⟶ T) (g : T ⟶ V) (hg : g ≫ f = 𝟙 T)
    (h : a.inv ≫ c = (m ≫ g) ≫ b.inv) :
    a.hom ≫ m = c ≫ b.hom ≫ f := by
  apply (cancel_epi a.inv).mp
  rw [a.inv_hom_id_assoc, ← Category.assoc, h, Category.assoc, b.inv_hom_id_assoc,
    Category.assoc, hg, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Compose two geometric units on sections through an arrow carrying
the product generators to the iterated generators. -/
theorem normalQuotientUnitOnSections_iterate {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K : Type*} [Category* K] {tests : D ⥤ Over U}
    {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (P : NormalQuotientPointModel δ d tests geom picard) (z w : K)
    (unit : (geom.obj z).fiber.E ⟶ (geom.obj w).fiber.E)
    {pushed : (abelianQuotientStack J B₀ B₁ d).obj ⟨op (picard.obj z).base⟩}
    (cell : (⟨(picard.obj z).base, pushed⟩ :
      (abelianQuotientStack J B₀ B₁ d).CoGrothendieck) ⟶ picard.obj w)
    (extend : ∀ W : Over (picard.obj z).base,
      (picard.obj z).fiber.torsor.sheaf.obj.obj (op W) → pushed.torsor.sheaf.obj.obj (op W))
    (h : normalQuotientUnitOnSections P z w unit cell extend)
    (w' : K) (unit' : (geom.obj w).fiber.E ⟶ (geom.obj w').fiber.E)
    {pushed' : (abelianQuotientStack J B₀ B₁ d).obj ⟨op (picard.obj w).base⟩}
    (cell' : (⟨(picard.obj w).base, pushed'⟩ :
      (abelianQuotientStack J B₀ B₁ d).CoGrothendieck) ⟶ picard.obj w')
    (extend' : ∀ W : Over (picard.obj w).base,
      (picard.obj w).fiber.torsor.sheaf.obj.obj (op W) → pushed'.torsor.sheaf.obj.obj (op W))
    (h' : normalQuotientUnitOnSections P w w' unit' cell' extend')
    {prod : (abelianQuotientStack J B₀ B₁ d).obj ⟨op (picard.obj z).base⟩}
    (link : (⟨(picard.obj z).base, prod⟩ :
      (abelianQuotientStack J B₀ B₁ d).CoGrothendieck) ⟶ ⟨(picard.obj w).base, pushed'⟩)
    (gen : ∀ W : Over (picard.obj z).base,
      (picard.obj z).fiber.torsor.sheaf.obj.obj (op W) → prod.torsor.sheaf.obj.obj (op W))
    (hb : link.base = cell.base)
    (hl : ∀ W p, HEq (link.fiber.toIso.hom.hom.hom.app (op W) (gen W p))
      (extend' ((Over.map cell.base).obj W) (cell.fiber.toIso.hom.hom.hom.app (op W) (extend W p)))) :
    normalQuotientUnitOnSections P z w' (unit ≫ unit') (link ≫ cell') gen := by
  obtain ⟨b,cf⟩ := cell
  obtain ⟨b',lf⟩ := link
  change b' = b at hb
  subst b'
  let link : (⟨(picard.obj z).base, prod⟩ :
      (abelianQuotientStack J B₀ B₁ d).CoGrothendieck) ⟶ ⟨(picard.obj w).base, pushed'⟩ := ⟨b,lf⟩
  intro W e
  obtain ⟨u, hu, h₁⟩ := h W e
  obtain ⟨v, hv, h₂⟩ := h' _ u
  let W₁ := (Over.map (b ≫ cell'.base)).obj W
  let W₂ := (Over.map cell'.base).obj ((Over.map b).obj W)
  have he : W₁ = W₂ := Functor.congr_obj (Over.mapComp_eq b cell'.base) W
  let p := (P.sections z).hom.app (op W) (ULift.up e)
  let q := (link ≫ cell').fiber.toIso.hom.hom.hom.app (op W) (gen W p)
  have hq : HEq q ((P.sections w').hom.app (op W₂) (ULift.up v)) := by
    refine (quotientTotalSection_comp link cell' W (gen W p)).trans (heq_of_eq ?_)
    have hh := (eq_of_heq (hl W p)).trans (congrArg (extend' ((Over.map b).obj W)) h₁.symm)
    exact (congrArg (fun t => cell'.fiber.toIso.hom.hom.hom.app
      (op ((Over.map b).obj W)) t) hh).trans h₂.symm
  have aux : ∀ (X : Over (picard.obj w').base) (l : W₁ = X)
      (b : (Over.post tests ⋙ Over.map (P.base.inv.app w')).obj X ⟶ Over.mk (geom.obj w').fiber.π),
      HEq q ((P.sections w').hom.app (op X) (ULift.up b)) →
      ∃ b' : (Over.post tests ⋙ Over.map (P.base.inv.app w')).obj W₁ ⟶ Over.mk (geom.obj w').fiber.π,
        HEq b'.left b.left ∧ (P.sections w').hom.app (op W₁) (ULift.up b') = q := by
    rintro _ rfl b hb
    exact ⟨b, HEq.rfl, (eq_of_heq hb).symm⟩
  obtain ⟨b, hb, hb'⟩ := aux W₂ he v hq
  refine ⟨b, (eq_of_heq hb).trans (hv.trans ?_), hb'⟩
  erw [hu, Category.assoc]


universe w

set_option backward.isDefEq.respectTransparency false in
/-- A vertical arrow of the total quotient acts on a section by the
original fibre morphism, up to the identity change of base. -/
theorem chartScalarMul_vertical {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {V : C}
    {x y : sliceQuotientObjects J A B d V} (f : x ⟶ y)
    (W : Over V) (p : x.torsor.sheaf.obj.obj (op W)) :
    HEq (((Pseudofunctor.CoGrothendieck.ι (abelianQuotientStack J A B d) V).map f).fiber.toIso.hom.hom.hom.app (op W) p)
      (f.toIso.hom.hom.hom.app (op W) p) := by
  let i := (QuotientObject.pullbackIdIso J A B d V).app y
  let q := f.toIso.hom.hom.hom.app (op W) p
  let t := i.inv.toIso.hom.hom.hom.app (op W) q
  have h : HEq (i.hom.toIso.hom.hom.hom.app (op W) t) t := by
    have h₀ : i.hom.toIso.hom.hom = (J.overMapPullbackId (Type w) V).hom.app y.torsor.sheaf :=
      QuotientObject.pullbackIdIso_hom_app_sheaf J A B d V y
    rw [h₀, GrothendieckTopology.overMapPullbackId_hom_app_hom_app]
    have e : W = (Over.map (𝟙 V)).obj W := (Functor.congr_obj (Over.mapId_eq V) W).symm
    have he : (Over.mapId V).inv.app W = eqToHom e := by
      apply Over.OverMorphism.ext
      rw [Over.eqToHom_left]
      rfl
    rw [he]
    have aux : ∀ {X Y : Over V} (e : X = Y) (q : y.torsor.sheaf.obj.obj (op Y)),
        HEq (y.torsor.sheaf.obj.map (eqToHom e).op q) q := by
      rintro X _ rfl q
      simp
    exact aux e t
  have e := congrArg (fun m => m.toIso.hom.hom.hom.app (op W) q) i.inv_hom_id
  exact h.symm.trans (heq_of_eq e)

section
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
/-- Scaling an arrow carries each transferred generator to the
generator of its image on the corresponding open of the target. -/
theorem chartScalarMul_scaledGen (hl : QuotientScalarLaws O d.hom L l)
    {x y : (Quot(J, O, d)).CoGrothendieck} (f : x ⟶ y)
    (s : O.obj.obj (op y.base)) (r : O.obj.obj (op x.base)) (hr : r = O.obj.map f.base.op s)
    (W : Over x.base) (p : x.fiber.torsor.sheaf.obj.obj (op W)) :
    HEq (Sec((normalPicardScaledArrowFrom L f s r hr).fiber, W) (Gen(x.base, r, x.fiber, W, p)))
      (Gen(y.base, s, y.fiber, (Over.map f.base).obj W, Sec(f.fiber, W) p)) := by
  subst r
  rw [normalPicardScaledArrowFrom_eq]
  simp only [eqToHom_refl, Category.id_comp]
  have h := quotientScalar_map_gen O d L l x.base (O.obj.map f.base.op s) f.fiber W p
  have k := quotientScalarRestriction_gen O d L l hl f.base s y.fiber W (Sec(f.fiber, W) p)
  let e := (L.scalarRestriction f.base s).app y.fiber
  let q := Gen(y.base, s, y.fiber, (Over.map f.base).obj W, Sec(f.fiber, W) p)
  have hi := congrArg (fun m => Sec(m, W) q) e.hom_inv_id
  exact heq_of_eq ((congrArg (Sec(e.inv, W)) (h.trans k.symm)).trans hi)

set_option backward.isDefEq.respectTransparency false in
/-- The product comparison followed by the scaled arrow sends the
generator at the product to the iterated generator over the base map. -/
theorem chartScalarMul_gen (hl : QuotientScalarLaws O d.hom L l)
    (x y : (Quot(J, O, d)).CoGrothendieck)
    (s t u : O.obj.obj (op x.base)) (hu : u = s * t)
    (f : (⟨x.base, (L.scalar x.base t).obj x.fiber⟩ : (Quot(J, O, d)).CoGrothendieck) ⟶ y)
    (r : O.obj.obj (op y.base)) (hr : s = O.obj.map f.base.op r) :
    let scaled (a : O.obj.obj (op x.base)) : (Quot(J, O, d)).CoGrothendieck :=
      ⟨x.base, (L.scalar x.base a).obj x.fiber⟩
    let IP := Pseudofunctor.CoGrothendieck.ι (Quot(J, O, d)) x.base
    let k := (eqToHom (congrArg scaled hu) ≫ IP.map ((L.scalarMul x.base s t).hom.app x.fiber)) ≫
      normalPicardScaledArrowFrom L f r s hr
    k.base = f.base ∧ ∀ (W : Over x.base) (p : x.fiber.torsor.sheaf.obj.obj (op W)),
      HEq (Sec(k.fiber, W) (Gen(x.base, u, x.fiber, W, p)))
        (Gen(y.base, r, y.fiber, (Over.map f.base).obj W, Sec(f.fiber, W) (Gen(x.base, t, x.fiber, W, p)))) := by
  subst u
  intro scaled IP k
  let m := (L.scalarMul x.base s t).hom.app x.fiber
  let a := normalPicardScaledArrowFrom L f r s hr
  have ha : a.base = f.base := by
    dsimp only [a]
    rw [normalPicardScaledArrowFrom_eq]
  have ek : k = IP.map m ≫ a := by
    change (𝟙 _ ≫ IP.map m) ≫ a = _
    rw [Category.id_comp]
  erw [ek]
  constructor
  · change 𝟙 x.base ≫ a.base = _
    rw [Category.id_comp, ha]
  intro W p
  let q := Gen(x.base, t, x.fiber, W, p)
  let v := Gen(x.base, s * t, x.fiber, W, p)
  have hm := quotientScalarCompat_mul_gen O (ringCatSheaf O).property d.hom x.base
    (l.comm x.base) (L.scalar x.base) (l.chi x.base) (L.scalarMul x.base)
    (hl.operations x.base).2.2.1 s t x.fiber W p
  have h₁ := chartScalarMul_vertical m W v
  have h₂ := chartScalarMul_scaledGen O d L l hl f r s hr W q
  have h₃ : HEq (Sec((IP.map m).fiber, W) v) (Gen(x.base, s, (L.scalar x.base t).obj x.fiber, W, q)) :=
    h₁.trans (heq_of_eq hm)
  have aux : ∀ (W' : Over x.base) (z : ((L.scalar x.base s).obj ((L.scalar x.base t).obj x.fiber)).torsor.sheaf.obj.obj (op W')),
      W' = W → HEq z (Gen(x.base, s, (L.scalar x.base t).obj x.fiber, W, q)) →
      HEq (Sec(a.fiber, W') z) (Gen(y.base, r, y.fiber, (Over.map f.base).obj W, Sec(f.fiber, W) q)) := by
    rintro _ z rfl h
    exact (heq_of_eq (congrArg (Sec(a.fiber, _)) (eq_of_heq h))).trans h₂
  exact (quotientTotalSection_comp (IP.map m) a W v).trans
    (aux _ _ (Functor.congr_obj (Over.mapId_eq x.base) W) h₃)

end

set_option backward.isDefEq.respectTransparency false in
/-- Expand scalar associativity into a scalar equality, its restriction,
and the square of total category arrows. -/
theorem normalScalarMulEquation_iff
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
    normalScalarMulEquation action linearFlat normalModel normalScalar normalScalarCmp ↔
  (∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
    let y := normalModel.obj z
    let zt : N.toSchPseudofunctor.CoGrothendieck :=
      ⟨z.base, (action.m z.base t).obj z.fiber⟩
    let IN := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base
    let IP := Pseudofunctor.CoGrothendieck.ι Pflat y.base
    let scaled (a : O.obj.obj (op y.base)) : Pflat.CoGrothendieck :=
      ⟨y.base, (linearFlat.scalar y.base a).obj y.fiber⟩
    ∃ (hm : normalScalar z (s * t) = normalScalar z s * normalScalar z t)
      (hRes : normalScalar zt s =
        O.obj.map (normalScalarCmp z t).hom.base.op (normalScalar z s)),
      (normalScalarCmp z (s * t)).hom ≫ eqToHom (congrArg scaled hm) ≫
          IP.map ((linearFlat.scalarMul y.base (normalScalar z s)
            (normalScalar z t)).hom.app y.fiber) =
        normalModel.map (IN.map ((action.assocIso z.base s t).hom.app z.fiber)) ≫
          (normalScalarCmp zt s).hom ≫
          normalPicardScaledArrowFrom linearFlat (normalScalarCmp z t).hom
            (normalScalar z s) (normalScalar zt s) hRes) := Iff.rfl

/-- The comparison for the inverse map cancels the forward scalar comparison. -/
theorem chartScalarMul_back {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    {x y : P.CoGrothendieck} (e : x ≅ y)
    (s : O.obj.obj (op y.base)) (t : O.obj.obj (op x.base))
    (h : t = O.obj.map e.hom.base.op s) :
    ∃ back : s = O.obj.map e.inv.base.op t, normalPicardScaledArrowFrom L e.inv t s back ≫
      normalPicardScaledArrowFrom L e.hom s t h = 𝟙 _ := by
  have back : s = O.obj.map e.inv.base.op t := by
    rw [h, ← CommRingCat.comp_apply, ← Functor.map_comp]
    change s = O.obj.map (e.inv ≫ e.hom).base.op s
    rw [Iso.inv_hom_id]
    change s = O.obj.map (𝟙 (op y.base)) s
    rw [CategoryTheory.Functor.map_id]
    rfl
  have aux {p q : P.CoGrothendieck} (a : p ⟶ q) (b : q ⟶ p) (he : a ≫ b = 𝟙 p)
      (u : O.obj.obj (op p.base)) (v : O.obj.obj (op q.base))
      (ha : u = O.obj.map a.base.op v) (hb : v = O.obj.map b.base.op u) :
      normalPicardScaledArrowFrom L a v u ha ≫ normalPicardScaledArrowFrom L b u v hb = 𝟙 _ := by
    have hi : u = O.obj.map (𝟙 p : p ⟶ p).base.op u := by
      change u = O.obj.map (𝟙 (op p.base)) u
      rw [CategoryTheory.Functor.map_id]
      rfl
    have hab : u = O.obj.map (a ≫ b).base.op u := by rw [he]; exact hi
    refine (normalPicardScaledArrowFrom_comp L a b u v u hb ha hab).symm.trans ?_
    exact (show ∀ (k : p ⟶ p) (hk : u = O.obj.map k.base.op u), k = 𝟙 p →
      normalPicardScaledArrowFrom L k u u hk = 𝟙 _ from
      fun k hk eq => by subst k; exact normalPicardScaledArrowFrom_id L _ _ hi) _ hab he
  exact ⟨back, aux _ _ e.inv_hom_id s t back h⟩

end HodgeAtoms.Stack.CotangentLocal
