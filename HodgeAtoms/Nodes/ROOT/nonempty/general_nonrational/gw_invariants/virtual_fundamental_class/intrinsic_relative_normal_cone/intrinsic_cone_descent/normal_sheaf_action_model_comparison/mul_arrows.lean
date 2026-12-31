module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.mul_diagram
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.mul_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_lemmas
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack
set_option quotPrecheck false in
local notation "R(" B ")" => (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf B)).obj
open Pseudofunctor.CoGrothendieck (map)
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- At the product point lift transport of the underlying object and retain the flattened arrow. -/
theorem normalProductPointLift {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (a b : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P)).CoGrothendieck)
    (p : (totalStack P).CoGrothendieck) :
    let Q := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P))
    let A := map (nativeScalarAction L)
    let T := totalStackComparison P
    let x := T.obj (Q.obj a)
    let scaled (r : R(Base).obj (op x.base.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base r).obj x.fiber⟩
    ∀ (e : Q.obj b = Q.obj a) (g : p ⟶ A.obj b)
      (s r d : R(Base).obj (op x.base.base)) (G : T.obj p ⟶ scaled d)
      (_hm : d = s * r) (n : ScalarMultiplicationAt L a s),
      HEq n.product.fiber.fst.1.as (s * r) → HEq b.fiber.fst.1.as.down d.down →
      HEq (T.map g) G →
      ∃ j : b ≅ n.product, Q.map j.hom = eqToHom e ≫ eqToHom n.productProjection ∧
        HEq (T.map g ≫ T.map (A.map j.hom)) G := by
  intro Q A T x scaled e g s r d G hm n hp hb hg
  have down {b₁ b₂ : Over Base} {r₁ : R(Base).obj (op b₁)} {r₂ : R(Base).obj (op b₂)}
      (i : b₁ = b₂) (j : HEq r₁ r₂) : HEq r₁.down r₂.down := by
    subst b₂
    cases eq_of_heq j
    rfl
  have hs : HEq b.fiber.fst.1.as.down n.product.fiber.fst.1.as.down := by
    have hp' := down (b₁ := n.product.base) (b₂ := x.base.base) (r₁ := n.product.fiber.fst.1.as) (r₂ := s * r)
      (congrArg (fun z => z.base) n.productProjection.symm) hp
    rw [← hm] at hp'
    exact hb.trans hp'.symm
  let ep := e.trans n.productProjection
  obtain ⟨j,hj⟩ := normalNativeSectionLift (totalStackProj P) b n.product ep hs
  have hprod := (normalNativeSectionCompare L b n.product j.hom ep hj hs g).trans hg
  exact ⟨j,hj.trans (eqToHom_trans e n.productProjection).symm,hprod⟩

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Lift the comparison of the inner outputs to the iteration point at the outer scalar. -/
theorem normalIteratedPointLift {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (a c : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P)).CoGrothendieck)
    (t : (totalStack P).CoGrothendieck) :
    let Q := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P))
    let A := map (nativeScalarAction L)
    let T := totalStackComparison P
    let x := T.obj (Q.obj a)
    let y := T.obj (Q.obj c)
    let scaled (r : R(Base).obj (op x.base.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base r).obj x.fiber⟩
    ∀ (f : Q.obj c ≅ A.obj a) (k : t ⟶ A.obj c)
      (s r : R(Base).obj (op x.base.base)) (v : R(Base).obj (op y.base.base))
      (F : y ⟶ scaled r)
      (K : T.obj t ⟶ (⟨y.base, (L.scalar y.base v).obj y.fiber⟩ : P.CoGrothendieck))
      (hr : v = R(Base).map F.base.base.op s) (n : ScalarMultiplicationAt L a s),
      HEq n.iterated.fiber.fst.1.as s → HEq a.fiber.fst.1.as.down r.down →
      HEq c.fiber.fst.1.as.down v.down → HEq (T.map f.hom) F → HEq (T.map k) K →
      ∃ u : c ≅ n.iterated, Q.map u.hom = f.hom ≫ eqToHom n.iteratedProjection ∧
        HEq (T.map k ≫ T.map (A.map u.hom)) (K ≫ normalPicardScaledArrowFrom L F s v hr) := by
  intro Q A T x y scaled f k s r v F K hr n hi ha hc hf hk
  have htc : c.fiber.fst.1.as = v := ULift.ext (eq_of_heq hc)
  have hx : T.obj (Q.obj n.iterated) = scaled r :=
    (congrArg T.obj n.iteratedProjection.symm).trans (normalNativeScaledObject L a x r rfl ha).2
  let i := f ≪≫ eqToIso n.iteratedProjection
  have aux {l m w : (totalStack P).CoGrothendieck} (j : l ≅ m) (q : m = w) :
      HEq (T.map (j ≪≫ eqToIso q).hom) (T.map j.hom) := by
    subst w
    simp
  obtain ⟨u,hu,hiter⟩ := normalNativeLiftScaled L c n.iterated i y (scaled r) F v s hr t k K
    rfl hx ((aux f n.iteratedProjection).trans hf) (heq_of_eq htc) hi hk
  exact ⟨u,hu,hiter⟩

/-- Combine lifts of the product and iteration points when the two paths agree
after applying a faithful functor. -/
theorem normalMulLiftCriterion {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (F : A ⥤ B) [F.Faithful] (Q V : D ⥤ A) {p t : A} {b c x y : D}
    (f : p ⟶ t) (g : t ⟶ V.obj c) (i : p ⟶ V.obj b) (k : V.obj x ⟶ V.obj y)
    (q : Q.obj b ⟶ Q.obj x) (s : Q.obj c ⟶ Q.obj y)
    {a b' c' : B} (l : F.obj t ⟶ c') (r : F.obj p ⟶ a) (w : b' ⟶ c')
    (e : a = b') (ex : F.obj (V.obj x) = b') (ey : F.obj (V.obj y) = c')
    (hw : HEq (F.map k) w) (he : r ≫ eqToHom e ≫ w = F.map f ≫ l)
    (hp : ∃ j : b ≅ x, Q.map j.hom = q ∧ HEq (F.map i ≫ F.map (V.map j.hom)) r)
    (hi : ∃ u : c ≅ y, Q.map u.hom = s ∧ HEq (F.map g ≫ F.map (V.map u.hom)) l) :
    ∃ (j : b ≅ x) (u : c ≅ y), Q.map j.hom = q ∧ Q.map u.hom = s ∧
      f ≫ g ≫ V.map u.hom = i ≫ V.map j.hom ≫ k := by
  obtain ⟨j,hj,hp'⟩ := hp
  obtain ⟨u,hu,hi'⟩ := hi
  exact ⟨j,u,hj,hu,normalMulDiagram F f g (V.map u.hom) i (V.map j.hom) k e ex ey hi' hp' hw he⟩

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
/-- The multiplication equation on flattened arrows provides the two native lifts
and their pasting. The input and inner objects are the actual projected points. -/
theorem normalNativeMulArrows {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (a b c : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P)).CoGrothendieck)
    (p t : (totalStack P).CoGrothendieck) (cell : p ⟶ t) :
    let x := (NT).obj ((NQ).obj a)
    let y := (NT).obj ((NQ).obj c)
    let scaled (r : R(Base).obj (op x.base.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base r).obj x.fiber⟩
    ∀ (e : (NQ).obj b = (NQ).obj a) (f : (NQ).obj c ≅ (NA).obj a) (g : p ⟶ (NA).obj b) (k : t ⟶ (NA).obj c)
      (s r d : R(Base).obj (op x.base.base)) (v : R(Base).obj (op y.base.base))
      (F : y ⟶ scaled r) (G : (NT).obj p ⟶ scaled d)
      (K : (NT).obj t ⟶ (⟨y.base, (L.scalar y.base v).obj y.fiber⟩ : P.CoGrothendieck))
      (hm : d = s * r) (hr : v = R(Base).map F.base.base.op s)
      (n : ScalarMultiplicationAt L a s),
      HEq a.fiber.fst.1.as.down r.down → HEq b.fiber.fst.1.as.down d.down →
      HEq c.fiber.fst.1.as.down v.down →
      HEq ((NT).map f.hom) F → HEq ((NT).map g) G → HEq ((NT).map k) K →
      G ≫ eqToHom (congrArg scaled hm) ≫ (ι P x.base).map ((L.scalarMul x.base s r).hom.app x.fiber) =
        (NT).map cell ≫ K ≫ normalPicardScaledArrowFrom L F s v hr →
      ∃ (j : b ≅ n.product) (u : c ≅ n.iterated),
        (NQ).map j.hom = eqToHom e ≫ eqToHom n.productProjection ∧
        (NQ).map u.hom = f.hom ≫ eqToHom n.iteratedProjection ∧
        cell ≫ k ≫ (NA).map u.hom = g ≫ (NA).map j.hom ≫ n.cell := by
  intro x y scaled e f g k s r d v F G K hm hr n ha hb hc hf hg hk h
  let _ : (NT).IsEquivalence := totalStackComparison_isEquivalence P
  let ar : R(Base).obj (op x.base.base) := a.fiber.fst.1.as
  have hta : ar = r := ULift.ext (eq_of_heq ha)
  have H :=  normalMulCoordinates L a s n x s r rfl HEq.rfl (heq_of_eq hta)
  exact normalMulLiftCriterion NT NQ NA (p := p) (t := t) (b := b) (c := c)
    (x := n.product) (y := n.iterated) (a := scaled d) (b' := scaled (s * r))
    (c' := ⟨x.base, (L.scalar x.base s).obj ((L.scalar x.base r).obj x.fiber)⟩)
    cell k g n.cell
    (eqToHom e ≫ eqToHom n.productProjection) (f.hom ≫ eqToHom n.iteratedProjection)
    (K ≫ normalPicardScaledArrowFrom L F s v hr) G
    ((ι P x.base).map ((L.scalarMul x.base s r).hom.app x.fiber))
    (congrArg scaled hm) H.2.2.1 H.2.2.2.1 H.2.2.2.2 h
    (normalProductPointLift L a b p e g s r d G hm n H.1 hb hg)
    (normalIteratedPointLift L a c t f k s r v F K hr n H.2.1 ha hc hf hk)

end HodgeAtoms.Stack
