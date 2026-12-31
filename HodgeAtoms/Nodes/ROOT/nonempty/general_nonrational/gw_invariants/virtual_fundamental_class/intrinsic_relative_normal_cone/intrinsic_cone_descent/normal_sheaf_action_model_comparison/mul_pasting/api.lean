module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.mul_arrows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack
section

universe vc uc w

variable {C : Type uc} [Category.{vc} C] {R : Cᵒᵖ ⥤ CommRingCat.{w}}
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)

set_option hygiene false in
set_option quotPrecheck false in
local notation "SND" => Pseudofunctor.CoGrothendieck.map
  (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P))

set_option hygiene false in
set_option quotPrecheck false in
local notation "ACT" => Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)

attribute [local irreducible] CategoryTheory.Pseudofunctor.CoGrothendieck.map

/-- The two prescribed projected lifts and their cell equality give the native pasting. -/
theorem normalMulPastingOf {i j p t : (totalStack P).CoGrothendieck}
    (a : ScalarActionComparisonAt SND ACT i j) (b : ScalarActionComparisonAt SND ACT i p)
    (c : ScalarActionComparisonAt SND ACT j t) (cell : p ⟶ t)
    {r : R.obj (op a.point.base)} (n : ScalarMultiplicationAt L a.point r)
    (h : ∃ (v : b.point ≅ n.product) (u : c.point ≅ n.iterated),
      (SND).map v.hom = b.projection.inv ≫ a.projection.hom ≫ eqToHom n.productProjection ∧
      (SND).map u.hom = c.projection.inv ≫ a.action.hom ≫ eqToHom n.iteratedProjection ∧
      cell ≫ c.action.hom ≫ (ACT).map u.hom = b.action.hom ≫ (ACT).map v.hom ≫ n.cell) :
    scalarMultiplicationComparisonPasting a b c cell n := h
end
set_option quotPrecheck false in
local notation "R(" B ")" => (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf B)).obj
open Pseudofunctor.CoGrothendieck (map)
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
/-- It suffices to provide the multiplication pasting for arbitrary native endpoints at the prescribed scalar. -/
theorem normalMulClauseAtOfPasting {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    {i j p t : (totalStack P).CoGrothendieck}
    (a : ScalarActionComparisonAt NQ NA i j) (b : ScalarActionComparisonAt NQ NA i p)
    (c : ScalarActionComparisonAt NQ NA j t) (cell : p ⟶ t) (U : Scheme.{0}) (u : Γ(U, ⊤)) 
    (s : R(Base).obj (op a.point.base)) (hs : HEq s.down u)
    (h : ∀ n : ScalarMultiplicationAt L a.point s,
      scalarMultiplicationComparisonPasting a b c cell n) :
    MulClauseAt L a b c cell U u := by
  constructor
  intro hU
  have aux {V W : Scheme.{0}} (e : V = W) (v : Γ(V, ⊤)) (w : Γ(W, ⊤)) (h : HEq v w) :
      e ▸ v = w := by subst W; exact eq_of_heq h
  refine ⟨s, aux hU _ _ hs, h _⟩

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- For strictly projected comparisons it suffices to lift the two paths for any native multiplication endpoints at the given outer scalar. -/
theorem normalMulClauseAtOf {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    {p t : (totalStack P).CoGrothendieck}
    (a b c : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P)).CoGrothendieck)
    (pa : (NQ).obj a ≅ (NQ).obj a) (pb : (NQ).obj a ≅ (NQ).obj b) (pc : (NQ).obj c ≅ (NQ).obj c)
    (f : (NQ).obj c ≅ (NA).obj a) (g : p ≅ (NA).obj b) (k : t ≅ (NA).obj c)
    (cell : p ⟶ t)
    (eb : (NQ).obj b = (NQ).obj a) (s : R(Base).obj (op a.base))
    (ha : pa.inv = 𝟙 _) (hb : pb.inv = eqToHom eb) (hc : pc.inv = 𝟙 _)
    (h : ∀ n : ScalarMultiplicationAt L a s,
      ∃ (j : b ≅ n.product) (v : c ≅ n.iterated),
        (NQ).map j.hom = eqToHom eb ≫ eqToHom n.productProjection ∧
        (NQ).map v.hom = f.hom ≫ eqToHom n.iteratedProjection ∧
        cell ≫ k.hom ≫ (NA).map v.hom = g.hom ≫ (NA).map j.hom ≫ n.cell) :
    ∀ n : ScalarMultiplicationAt L a s, scalarMultiplicationComparisonPasting (L := L)
      (input := (NQ).obj a) (inner := (NQ).obj c) (product := p) (iterated := t)
      ⟨a,pa,f⟩ ⟨b,pb,g⟩ ⟨c,pc,k⟩ cell n := by
  intro n
  have hpa : pa.hom = 𝟙 _ := by
    have hi : pa.inv = 𝟙 _ := ha
    exact (Category.comp_id _).symm.trans ((congrArg (pa.hom ≫ ·) hi.symm).trans pa.hom_inv_id)
  apply normalMulPastingOf L
  dsimp only
  simp only [hb,hpa,hc,Category.id_comp]
  exact h n

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A flattened multiplication equation and strict projected components imply the multiplication clause. -/
theorem normalNativeMulPasting {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    {i j p t : (totalStack P).CoGrothendieck}
    (a : ScalarActionComparisonAt NQ NA i j) (b : ScalarActionComparisonAt NQ NA i p)
    (c : ScalarActionComparisonAt NQ NA j t) (cell : p ⟶ t) (U : Scheme.{0}) (u : Γ(U, ⊤)) :
    let x := (NT).obj i
    let y := (NT).obj j
    let scaled (r : R(Base).obj (op x.base.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base r).obj x.fiber⟩
    ∀ (ea : (NQ).obj a.point = i) (eb : (NQ).obj b.point = i) (ec : (NQ).obj c.point = j)
      (s r d : R(Base).obj (op x.base.base)) (v : R(Base).obj (op y.base.base))
      (F : y ⟶ scaled r) (G : (NT).obj p ⟶ scaled d)
      (K : (NT).obj t ⟶ (⟨y.base, (L.scalar y.base v).obj y.fiber⟩ : P.CoGrothendieck))
      (hm : d = s * r) (hr : v = R(Base).map F.base.base.op s),
      a.projection.inv = eqToHom ea → b.projection.inv = eqToHom eb → c.projection.inv = eqToHom ec →
      HEq s.down u →
      HEq a.point.fiber.fst.1.as.down r.down → HEq b.point.fiber.fst.1.as.down d.down →
      HEq c.point.fiber.fst.1.as.down v.down →
      HEq ((NT).map a.action.hom) F → HEq ((NT).map b.action.hom) G → HEq ((NT).map c.action.hom) K →
      G ≫ eqToHom (congrArg scaled hm) ≫ (ι P x.base).map ((L.scalarMul x.base s r).hom.app x.fiber) =
        (NT).map cell ≫ K ≫ normalPicardScaledArrowFrom L F s v hr →
      MulClauseAt L a b c cell U u := by
  obtain ⟨a,pa,f⟩ := a
  obtain ⟨b,pb,g⟩ := b
  obtain ⟨c,pc,k⟩ := c
  intro x y scaled ea eb ec
  change (NQ).obj a = i at ea
  change (NQ).obj b = i at eb
  change (NQ).obj c = j at ec
  subst i j
  intro s r d v F G K hm hr ha hb hc hs har hbd hcv hf hg hk h
  refine normalMulClauseAtOfPasting L _ _ _ cell U u s hs ?_
  exact normalMulClauseAtOf L a b c pa pb pc f g k cell eb s ha hb hc
    (fun n => normalNativeMulArrows L a b c p t cell eb f g.hom k.hom
      s r d v F G K hm hr n har hbd hcv hf hg hk h)

end HodgeAtoms.Stack
