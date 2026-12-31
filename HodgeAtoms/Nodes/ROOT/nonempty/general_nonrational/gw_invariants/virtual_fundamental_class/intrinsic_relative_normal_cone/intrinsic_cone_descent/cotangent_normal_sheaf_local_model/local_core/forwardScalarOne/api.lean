module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitOnSections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitOnSections

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSectionExt.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarExtensionUnits
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

universe u

namespace HodgeAtoms.Stack.CotangentLocal

def chartUnitTriangle
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (M : StructureSheafLinearPicardStack J O P)
    {K : Type*} [Category* K] (G : K ⥤ P.CoGrothendieck)
    (z w : K) (u : z ⟶ w) (t : O.obj.obj (op (G.obj z).base)) (ht : t = 1)
    (c : G.obj w ≅ ⟨(G.obj z).base, (M.scalar (G.obj z).base t).obj (G.obj z).fiber⟩) : Prop :=
    let y := G.obj z
    let IP := Pseudofunctor.CoGrothendieck.ι P y.base
    let scaled (a : O.obj.obj (op y.base)) : P.CoGrothendieck :=
      ⟨y.base, (M.scalar y.base a).obj y.fiber⟩
    G.map u ≫ c.hom ≫ eqToHom (congrArg scaled ht) ≫
      IP.map ((M.scalarOne y.base).hom.app y.fiber) = 𝟙 (G.obj z)

theorem chartUnitTriangle_iff
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (M : StructureSheafLinearPicardStack J O P)
    {K : Type*} [Category* K] (G : K ⥤ P.CoGrothendieck)
    (z w : K) (u : z ⟶ w) (t : O.obj.obj (op (G.obj z).base)) (ht : t = 1)
    (c : G.obj w ≅ ⟨(G.obj z).base, (M.scalar (G.obj z).base t).obj (G.obj z).fiber⟩) :
    chartUnitTriangle M G z w u t ht c ↔
    (let y := G.obj z
     let IP := Pseudofunctor.CoGrothendieck.ι P y.base
     let scaled (a : O.obj.obj (op y.base)) : P.CoGrothendieck :=
       ⟨y.base, (M.scalar y.base a).obj y.fiber⟩
     G.map u ≫ c.hom ≫ eqToHom (congrArg scaled ht) ≫
       IP.map ((M.scalarOne y.base).hom.app y.fiber) = 𝟙 (G.obj z)) := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The one diagram for a comparison between a geometric scalar action and
the action on a linear Picard stack, expressed in the total category. -/
theorem normalScalarOneEquation_iff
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
    normalScalarOneEquation action linearFlat normalModel normalScalar normalScalarCmp ↔
  (∀ z : N.toSchPseudofunctor.CoGrothendieck,
    let IN := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base
    ∃ h1 : normalScalar z 1 = 1,
      chartUnitTriangle linearFlat normalModel z ⟨z.base, (action.m z.base 1).obj z.fiber⟩
        (IN.map ((action.unitIso z.base).hom.app z.fiber))
        (normalScalar z 1) h1 (normalScalarCmp z 1)) :=
  Iff.rfl

universe schemeLevel sheafLevel
set_option backward.isDefEq.respectTransparency false in
theorem normalPointSection_vertical {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K : Type*} [Category* K] {tests : D ⥤ Over U}
    {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    [∀ V : D, HasWeakSheafify (J.over V) (Type (max schemeLevel sheafLevel))]
    [∀ V : D, (J.over V).WEqualsLocallyBijective (Type (max schemeLevel sheafLevel))]
    (P : NormalQuotientPointModel δ d tests geom picard) (z w : K)
    (unit : (geom.obj z).fiber.E ⟶ (geom.obj w).fiber.E)
    {T : Type*} (S : T → (abelianQuotientStack J B₀ B₁ d).obj ⟨op (picard.obj z).base⟩)
    (t t₀ : T) (ht : t = t₀)
    (cell : (⟨(picard.obj z).base, S t⟩ :
      (abelianQuotientStack J B₀ B₁ d).CoGrothendieck) ⟶ picard.obj w)
    (gen : ∀ t, ∀ W : Over (picard.obj z).base,
      (picard.obj z).fiber.torsor.sheaf.obj.obj (op W) → (S t).torsor.sheaf.obj.obj (op W))
    (f : z ⟶ w) (i : S t₀ ⟶ (picard.obj z).fiber)
    (hb : cell.base = (picard.map f).base)
    (hu : unit = normalQuotientCarrierMap (geom.map f))
    (h : normalQuotientUnitOnSections P z w unit cell (gen t))
    (hi : ∀ W p, i.toIso.hom.hom.hom.app (op W) (gen t₀ W p) = p) :
    cell = eqToHom (congrArg (fun a => (⟨(picard.obj z).base, S a⟩ :
      (abelianQuotientStack J B₀ B₁ d).CoGrothendieck)) ht) ≫
      (Pseudofunctor.CoGrothendieck.ι (abelianQuotientStack J B₀ B₁ d)
      (picard.obj z).base).map i ≫ picard.map f := by
  subst t
  rw [eqToHom_refl, Category.id_comp]
  let pushed := S t₀
  let extend := gen t₀
  let k : (⟨(picard.obj z).base, pushed⟩ :
      (abelianQuotientStack J B₀ B₁ d).CoGrothendieck) ⟶ picard.obj w :=
    ⟨(picard.map f).base, i ≫ (picard.map f).fiber⟩
  have hk := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_fiber_comp_cartesianLift k
  change (Pseudofunctor.CoGrothendieck.ι _ (picard.obj z).base).map (i ≫ (picard.map f).fiber) ≫
    Pseudofunctor.CoGrothendieck.cartesianLift (picard.obj w).fiber (picard.map f).base = k at hk
  rw [Functor.map_comp, Category.assoc,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_fiber_comp_cartesianLift (picard.map f)] at hk
  rw [hk]
  refine normalPointSection_ext P z w unit cell k extend hb h ?_
  intro W e
  obtain ⟨v, hv, he⟩ := P.naturality f W e
  refine ⟨v, hv.trans (by rw [hu]), he.trans ?_⟩
  exact congrArg (fun t => (picard.map f).fiber.toIso.hom.hom.hom.app (op W) t)
    (hi W _).symm

open HodgeAtoms.Cones
set_option backward.isDefEq.respectTransparency false in
theorem normalScalarUnitAtOne {U B : Scheme.{0}} (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (d : M ⟶ G)
    {A : PointedContractingA1Action (schemeStack U) (conormalTranslationQuotient d).X
      (conormalTranslationQuotient d).toBase (schemeStackMap ground)}
    (scale : conormalQuotientScalarModel d A) (laws : quotientScalarUnitLaws ground d scale)
    (x : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck)
    (u : x ⟶ (⟨x.base, (A.m x.base 1).obj x.fiber⟩ :
      (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck))
    (hu : u = (Pseudofunctor.CoGrothendieck.ι (conormalTranslationQuotient d).X.toSchPseudofunctor x.base).map
        ((A.unitIso x.base).hom.app x.fiber)) :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
    scale.unit x 1 = normalQuotientCarrierMap ((conormalQuotientTotal d).map u) := by
  subst u
  exact laws.1.1 x

end HodgeAtoms.Stack.CotangentLocal
