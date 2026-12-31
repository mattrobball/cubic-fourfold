module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.mul_pasting.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Snd(" B ", " b ", " π ")" =>
  TauCeti.Stack.twoFiberProduct.snd.{1,0} (TauCeti.Stack.twoFiberProduct.snd.{1,0}
    (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} B ↘ B)) b) π
set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a
set_option quotPrecheck false in
set_option hygiene false in
local notation "pt(" z ", " s ")" =>
  (⟨(z).base, (scalarSectionOnTest π p (z).base s).obj (z).fiber⟩ :
    (actionDomain X N π p).CoGrothendieck)
set_option quotPrecheck false in
local notation "R(" B ")" => (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf B)).obj
open Pseudofunctor.CoGrothendieck (map forget)
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- To check multiplication one may use the three explicit comparisons on test sections. -/
theorem normalMulAtOfSections {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X (schemeStack Base)}
    {π : StackInGroupoids.Hom N X}
    (act : HodgeAtoms.Cones.PointedContractingA1Action X N π p)
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck)
    {E : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck}
    (C : IntrinsicConeActionComparisonMaps act L E m)
    (h : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r t : Γ(z.base, ⊤)),
      let zt : N.toSchPseudofunctor.CoGrothendieck := ⟨z.base, (act.m z.base t).obj z.fiber⟩
      MulClauseAt L (i := m.functor.obj z) (n := m.functor.obj zt)
        (p := m.functor.obj ⟨z.base, (act.m z.base (r*t)).obj z.fiber⟩)
        (t := m.functor.obj ⟨zt.base, (act.m zt.base r).obj zt.fiber⟩)
        ⟨C.domain.functor.obj pt(z,t), C.actedOn.app pt(z,t), C.action.app pt(z,t)⟩
        ⟨C.domain.functor.obj pt(z,r*t), C.actedOn.app pt(z,r*t), C.action.app pt(z,r*t)⟩
        ⟨C.domain.functor.obj pt(zt,r), C.actedOn.app pt(zt,r), C.action.app pt(zt,r)⟩
        (m.functor.map ((Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base).map
          ((act.assocIso z.base r t).hom.app z.fiber))) z.base r) :
    intrinsicConeScalarMulComparison C := by
  apply intrinsicConeScalarMul_of_clauseAt
  intro T y r t
  rw [intrinsicConeActionCompareAt_eq, intrinsicConeActionCompareAt_eq,
    intrinsicConeActionCompareAt_eq]
  exact h ⟨T,y⟩ r t

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The flattened product and iterated comparisons commute with a specified multiplication arrow, with the outer scalar restricted along the inner comparison. -/
structure normalMulEquation
    {B : Type*} [Category* B] (Rng : Bᵒᵖ ⥤ CommRingCat.{1})
    {Fbig : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((forget Fbig).op ⋙ Rng)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    {W : Type*} [Category* W]
    (T : W ⥤ P.CoGrothendieck) {i j p t : W} (cell : p ⟶ t)
    (s r d : Rng.obj (op (T.obj i).base.base)) (v : Rng.obj (op (T.obj j).base.base))
    (F : T.obj j ⟶ (⟨(T.obj i).base, (L.scalar (T.obj i).base r).obj (T.obj i).fiber⟩ : P.CoGrothendieck))
    (G : T.obj p ⟶ (⟨(T.obj i).base, (L.scalar (T.obj i).base d).obj (T.obj i).fiber⟩ : P.CoGrothendieck))
    (K : T.obj t ⟶ (⟨(T.obj j).base, (L.scalar (T.obj j).base v).obj (T.obj j).fiber⟩ : P.CoGrothendieck)) : Prop where
  formula :
    let x := T.obj i
    let scaled (u : Rng.obj (op x.base.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base u).obj x.fiber⟩
    ∃ (hm : d = s * r) (hr : v = Rng.map F.base.base.op s),
      G ≫ eqToHom (congrArg scaled hm) ≫ (Pseudofunctor.CoGrothendieck.ι P x.base).map
        ((L.scalarMul x.base s r).hom.app x.fiber) =
        T.map cell ≫ K ≫ normalPicardScaledArrowFrom L F s v hr

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Express the section multiplication equation using the flattened image of the mapped associator. -/
theorem normalMulCoherenceAt {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X (schemeStack Base)}
    {π : StackInGroupoids.Hom N X}
    (act : HodgeAtoms.Cones.PointedContractingA1Action X N π p)
    {B : Type*} [Category* B] (Rng : Bᵒᵖ ⥤ CommRingCat.{1})
    {Fbig : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((forget Fbig).op ⋙ Rng)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    {W : Type*} [Category* W]
    (m : N.toSchPseudofunctor.CoGrothendieck ⥤ W) (T : W ⥤ P.CoGrothendieck) :
      ∀ (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
          Rng.obj (op (T.obj (m.obj z)).base.base))
        (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
          let y := T.obj (m.obj z)
          T.obj (m.obj ⟨z.base, (act.m z.base r).obj z.fiber⟩) ≅
            ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩),

        normalGlobalScalarUnitMulCoherence act L (m ⋙ T) s c →
        ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r t : Γ(z.base, ⊤)),
          let zt : N.toSchPseudofunctor.CoGrothendieck := ⟨z.base, (act.m z.base t).obj z.fiber⟩
          normalMulEquation Rng L T (i := m.obj z) (j := m.obj zt)
            (p := m.obj ⟨z.base, (act.m z.base (r*t)).obj z.fiber⟩)
            (t := m.obj ⟨zt.base, (act.m zt.base r).obj zt.fiber⟩)
            (m.map ((Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base).map
                ((act.assocIso z.base r t).hom.app z.fiber)))
            (s z r) (s z t) (s z (r*t)) (s zt r) (c z t).hom (c z (r*t)).hom (c zt r).hom := by
  intro s c hu z r t zt
  constructor
  exact ((normalGlobalScalarUnitMulCoherence_iff act L (m ⋙ T) s c).mp hu).2 z r t

open Pseudofunctor.CoGrothendieck (ι)
set_option hygiene false in
set_option quotPrecheck false in
local notation "NQ" => (map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P)))
set_option hygiene false in
set_option quotPrecheck false in
local notation "NA" => (map (nativeScalarAction L))
set_option hygiene false in
set_option quotPrecheck false in
local notation "NT" => (totalStackComparison P)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- It suffices to exhibit the projection transports and the two scalar equations on the three section points. -/
theorem normalNativeMulOfWitnesses {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    {i j p t : (totalStack P).CoGrothendieck}
    (a b c : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P)).CoGrothendieck)
    (pa : i ≅ (NQ).obj a) (pb : i ≅ (NQ).obj b) (pc : j ≅ (NQ).obj c)
    (f : j ≅ (NA).obj a) (g : p ≅ (NA).obj b) (k : t ≅ (NA).obj c)
    (cell : p ⟶ t) (U : Scheme.{0}) (u : Γ(U, ⊤)) :
    let x := (NT).obj i
    let y := (NT).obj j
    let scaled (r : R(Base).obj (op x.base.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base r).obj x.fiber⟩
    ∀ (s r d : R(Base).obj (op x.base.base)) (v : R(Base).obj (op y.base.base))
      (F : y ⟶ scaled r) (G : (NT).obj p ⟶ scaled d)
      (K : (NT).obj t ⟶ (⟨y.base, (L.scalar y.base v).obj y.fiber⟩ : P.CoGrothendieck)),
      (∃ ea : (NQ).obj a = i, pa.inv = eqToHom ea) →
      (∃ eb : (NQ).obj b = i, pb.inv = eqToHom eb) →
      (∃ ec : (NQ).obj c = j, pc.inv = eqToHom ec) →
      HEq s.down u →
      HEq a.fiber.fst.1.as.down r.down → HEq b.fiber.fst.1.as.down d.down →
      HEq c.fiber.fst.1.as.down v.down →
      HEq ((NT).map f.hom) F → HEq ((NT).map g.hom) G → HEq ((NT).map k.hom) K →
      normalMulEquation (R(Base)) L (totalStackComparison P) (i := i) (j := j) cell s r d v F G K →
      MulClauseAt L (i := i) (n := j) (p := p) (t := t) ⟨a,pa,f⟩ ⟨b,pb,g⟩ ⟨c,pc,k⟩ cell U u := by
  intro x y scaled s r d v F G K ha hb hc hs ha' hb' hc' hf hg hk H
  have h := H.formula
  exact normalNativeMulPasting L ⟨a,pa,f⟩ ⟨b,pb,g⟩ ⟨c,pc,k⟩ cell U u
    ha.choose hb.choose hc.choose s r d v F G K h.choose h.choose_spec.choose
    ha.choose_spec hb.choose_spec hc.choose_spec hs ha' hb' hc' hf hg hk h.choose_spec.choose_spec

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The sectionwise multiplication law gives the multiplication clause for any family of strictly projected native points and action comparisons. -/
theorem normalSectionMulClause {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X (schemeStack Base)}
    {π : StackInGroupoids.Hom N X}
    (act : HodgeAtoms.Cones.PointedContractingA1Action X N π p)
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck)
    (d : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
      (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
        (scalarProdSnd (R(Base)) Fbig) (totalStackProj P)).CoGrothendieck)
    (q : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      m.functor.obj z ≅ (NQ).obj (d z r))
    (f : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      m.functor.obj ⟨z.base, (act.m z.base r).obj z.fiber⟩ ≅ (NA).obj (d z r)) :
        ∀ (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj.obj
            (op ((totalStackComparison P).obj (m.functor.obj z)).base.base))
        (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
          let y := (totalStackComparison P).obj (m.functor.obj z)
          (totalStackComparison P).obj (m.functor.obj ⟨z.base, (act.m z.base r).obj z.fiber⟩) ≅
            ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩),
        (∀ z r, HEq (s z r).down r) →
        (∀ z r, HEq (d z r).fiber.fst.1.as.down (s z r).down) →
        (∀ z r, ∃ e : (map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P))).obj (d z r) = m.functor.obj z,
          (q z r).inv = eqToHom e) →
        (∀ z r, HEq ((totalStackComparison P).map ((f z r).hom)) (c z r).hom) →
        normalGlobalScalarUnitMulCoherence act L (m.functor ⋙ totalStackComparison P) s c →
        ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r t : Γ(z.base, ⊤)),
          let zt : N.toSchPseudofunctor.CoGrothendieck := ⟨z.base, (act.m z.base t).obj z.fiber⟩
          MulClauseAt L (i := m.functor.obj z) (n := m.functor.obj zt)
            (p := m.functor.obj ⟨z.base, (act.m z.base (r*t)).obj z.fiber⟩)
            (t := m.functor.obj ⟨zt.base, (act.m zt.base r).obj zt.fiber⟩)
            ⟨d z t, q z t, f z t⟩ ⟨d z (r*t), q z (r*t), f z (r*t)⟩ ⟨d zt r, q zt r, f zt r⟩
            (m.functor.map ((ι N.toSchPseudofunctor z.base).map
              ((act.assocIso z.base r t).hom.app z.fiber))) z.base r := by
  intro s c hs hsc hd ha hu z r t zt
  exact normalNativeMulOfWitnesses L
    (i := m.functor.obj z) (j := m.functor.obj zt)
    (p := m.functor.obj ⟨z.base, (act.m z.base (r*t)).obj z.fiber⟩)
    (t := m.functor.obj ⟨zt.base, (act.m zt.base r).obj zt.fiber⟩)
    (d z t) (d z (r*t)) (d zt r)
    (q z t) (q z (r*t)) (q zt r)
    (f z t) (f z (r*t)) (f zt r)
    (m.functor.map ((ι N.toSchPseudofunctor z.base).map ((act.assocIso z.base r t).hom.app z.fiber)))
    z.base r
    (s z r) (s z t) (s z (r*t)) (s zt r) (c z t).hom (c z (r*t)).hom (c zt r).hom
    (hd z t) (hd z (r*t)) (hd zt r) (hs z r) (hsc z t) (hsc z (r*t)) (hsc zt r)
    (ha z t) (ha z (r*t)) (ha zt r) (normalMulCoherenceAt act (R(Base)) L m.functor (totalStackComparison P) s c hu z r t)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The given comparisons on sections imply the multiplication diagram for the lifted action. -/
theorem normalActionMultiplication {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X (schemeStack Base)}
    {π : StackInGroupoids.Hom N X}
    (act : HodgeAtoms.Cones.PointedContractingA1Action X N π p)
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck)
    {E : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck}
    (C : IntrinsicConeActionComparisonMaps act L E m) :
        ∀ (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj.obj
            (op ((totalStackComparison P).obj (m.functor.obj z)).base.base))
        (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
          let y := (totalStackComparison P).obj (m.functor.obj z)
          (totalStackComparison P).obj (m.functor.obj ⟨z.base, (act.m z.base r).obj z.fiber⟩) ≅
            ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩),
        (∀ z r, HEq (s z r).down r) →
        (∀ z r, HEq ((C.domain.functor).obj pt(z,r)).fiber.fst.1.as.down (s z r).down) →
        (∀ z r, ∃ e : (map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P))).obj ((C.domain.functor).obj pt(z,r)) = m.functor.obj z,
          (C.actedOn.app pt(z,r)).inv = eqToHom e) →
        (∀ z r, HEq ((totalStackComparison P).map ((C.action.app pt(z,r)).hom)) (c z r).hom) →
        normalGlobalScalarUnitMulCoherence act L (m.functor ⋙ totalStackComparison P) s c →
        intrinsicConeScalarMulComparison C := by
  intro s c hs hsc hd ha hu
  apply normalMulAtOfSections act L m C
  exact normalSectionMulClause act L m (fun z r => C.domain.functor.obj pt(z,r))
    (fun z r => C.actedOn.app pt(z,r)) (fun z r => C.action.app pt(z,r))
    s c hs hsc hd ha hu

end HodgeAtoms.Stack
