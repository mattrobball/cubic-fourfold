module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroFibre.fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroFibre.mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalScalarZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack.CotangentLocal
set_option backward.isDefEq.respectTransparency false

theorem chartZeroCarrierFactor {U B : Scheme.{0}} (ground : U ⟶ B) {E H : QuasicoherentSheaf U}
    (d : E ⟶ H)
    {A : PointedContractingA1Action (schemeStack U) (conormalTranslationQuotient d).X
      (conormalTranslationQuotient d).toBase (schemeStackMap ground)}
    (sm : conormalQuotientScalarModel d A) (h : quotientScalarUnitLaws ground d sm) :
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
    let Q := conormalQuotientTotal d
    let p := map (conormalTranslationQuotient d).toBase
    let S := map A.zeroSection
    ∃ t : ∀ w, (Q.obj (S.obj w)).base ⟶ (Q.obj (S.obj w)).fiber.E,
    ∀ x, ∃ a : (Q.obj x).base ⟶ (Q.obj (S.obj (p.obj x))).base,
      a.left = eqToHom (x.fiber.2.trans (S.obj (p.obj x)).fiber.2.symm) ∧
      sm.unit x 0 ≫ normalQuotientCarrierMap (Q.map
        ((Pseudofunctor.CoGrothendieck.ι (conormalTranslationQuotient d).X.toSchPseudofunctor x.base).map
          ((A.zeroIso x.base).hom.app x.fiber))) =
        (Q.obj x).fiber.π ≫ a ≫ t (p.obj x) :=
  h.2

theorem chartZeroFibrePoints {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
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
      ∀ (z : W),
      let w : W := ⟨z.base, (A.m z.base 0).obj z.fiber⟩
      let y := G.obj z
      let u : w ⟶ (map A.zeroSection).obj ((map π).obj z) :=
        (Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base).map ((A.zeroIso z.base).hom.app z.fiber)
      ∀ (v : (geom.obj z).fiber.E ⟶ (geom.obj w).fiber.E),
      normalQuotientUnitOnSections g z w v (a z 0).inv (fun W t' =>
        ((l.chi y.base (r z 0)).inv.app y.fiber).toIso.hom.hom.hom.app (op W)
          ((y.fiber.torsor.toMap ((abelianSheafToGrpSheaf _).map
            (_root_.SheafOfModules.sliceSMul dual.left y.base (r z 0)))).hom.app (op W) t')) →
      normalQuotientUnitOnSections g z ((map A.zeroSection).obj ((map π).obj z))
        (v ≫ normalQuotientCarrierMap (geom.map u)) (d₀ z).inv
        (fun W _ => transportedQuotientUnitSection ad.hom y.base (M.monoidal y.base) (l.mon y.base) W) := by
  intro ad K W G g M l hl r a d₀ hz z w y u v ha
  obtain ⟨h, hs⟩ := hz z
  refine chartZeroMarkPost g z w _ v (fun s : O.obj.obj (op y.base) =>
      (M.scalar y.base s).obj y.fiber) (r z 0) 0 h (a z 0)
    (fun s W t' =>
      ((l.chi y.base s).inv.app y.fiber).toIso.hom.hom.hom.app (op W)
        ((y.fiber.torsor.toMap ((abelianSheafToGrpSheaf _).map
          (_root_.SheafOfModules.sliceSMul dual.left y.base s))).hom.app (op W) t'))
    (fun W => transportedQuotientUnitSection ad.hom y.base (M.monoidal y.base) (l.mon y.base) W)
    ((M.scalarZero y.base).hom.app y.fiber) u (d₀ z) ha ?_ hs
  exact scalarPushforwardInterchange_zero_section O dual.hom M l hl y.base y.fiber

end HodgeAtoms.Stack.CotangentLocal
