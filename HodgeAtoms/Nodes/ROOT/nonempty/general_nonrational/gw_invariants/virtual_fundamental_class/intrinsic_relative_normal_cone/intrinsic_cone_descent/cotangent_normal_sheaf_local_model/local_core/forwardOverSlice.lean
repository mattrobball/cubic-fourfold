module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardOfSlice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map ι forget)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- A chart map `φ` into a fibre product, read on total categories, is the comparison
`c` of a stack on a slice with the restriction of `P`. The identification keeps the
arrow to the chart point and the underlying scheme. -/
structure IsForwardOverSlice {U : Scheme.{0}} {N X Z : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (u : StackInGroupoids.Hom (schemeStack U) X)
    {D : Type 1} [Category.{1} D] (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1,2})
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
    (b : X.toSchPseudofunctor.CoGrothendieck ⥤ D)
    (B : D ⥤ Scheme.{0}) (s : n ⋙ forget P ≅ map π ⋙ b)
    (θ : b ⋙ B ≅ forget X.toSchPseudofunctor)
    {q : D} {K : LocallyDiscrete (Over q)ᵒᵖ ⥤ᵖ Cat.{1,2}}
    (G : Z.toSchPseudofunctor.CoGrothendieck ⥤ K.CoGrothendieck)
    (z : G ⋙ forget K ⋙ Over.forget q ⋙ B ≅ forget Z.toSchPseudofunctor)
    (c : K ⟶ (Over.forget q).op.toPseudofunctor.comp P)
    (i : b.obj ((map u).obj (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)) ≅ q)
    (φ : StackInGroupoids.Hom Z (twoFibreProductStack π u)) : Prop where
  exists_iso :
    let t : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    let L := map (TauCeti.Stack.twoFiberProduct.fst.{1,0} π u)
    let R := map (TauCeti.Stack.twoFiberProduct.snd.{1,0} π u)
    ∃ α : map φ ⋙ L ⋙ n ≅
        (G ⋙ map c ⋙ sliceTotalComparison P q) ⋙ CostructuredArrow.proj (forget P) q,
      ∀ x, let y := (map φ).obj x
           (∀ f : R.obj y ⟶ t, (α.hom.app x).base ≫ (G.obj x).base.hom =
             s.hom.app (L.obj y) ≫ b.map
               ((ι X.toSchPseudofunctor y.base).map y.fiber.iso.hom ≫ (map u).map f) ≫ i.hom) ∧
           B.map (α.inv.app x).base ≫ B.map (s.hom.app (L.obj y)) ≫
             θ.hom.app ((map π).obj (L.obj y)) = z.hom.app x

set_option backward.isDefEq.respectTransparency false in
/-- A fibrewise equivalence on the slice gives a chart map over it. -/
theorem exists_isForwardOverSlice {U : Scheme.{0}} {N X Z : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (u : StackInGroupoids.Hom (schemeStack U) X)
    (d : StackInGroupoids.Hom Z (schemeStack U))
    {D : Type 1} [Category.{1} D] (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1,2})
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [n.IsEquivalence]
    (b : X.toSchPseudofunctor.CoGrothendieck ⥤ D) [b.IsEquivalence]
    (B : D ⥤ Scheme.{0}) (s : n ⋙ forget P ≅ map π ⋙ b)
    (θ : b ⋙ B ≅ forget X.toSchPseudofunctor)
    {q : D} {K : LocallyDiscrete (Over q)ᵒᵖ ⥤ᵖ Cat.{1,2}}
    (G : Z.toSchPseudofunctor.CoGrothendieck ≌ K.CoGrothendieck)
    (z : G.functor ⋙ forget K ⋙ Over.forget q ⋙ B ≅ forget Z.toSchPseudofunctor)
    (c : K ⟶ (Over.forget q).op.toPseudofunctor.comp P)
    (hc : ∀ a, (c.app a).toFunctor.IsEquivalence)
    (i : b.obj ((map u).obj (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)) ≅ q)
    (hi : ∀ x, z.inv.app x ≫ B.map (G.functor.obj x).base.hom ≫ B.map i.inv ≫
        θ.hom.app ((map u).obj ⟨U, ⟨⟨𝟙 U⟩⟩⟩) = ((map d).obj x).fiber.down.as) :
    ∃ φ : StackInGroupoids.Hom Z (twoFibreProductStack π u), φ.IsFiberwiseEquiv ∧
      Nonempty (φ ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π u ≅ d) ∧
      IsForwardOverSlice π u P n b B s θ G.functor z c i φ := by
  obtain ⟨φ, hφ, hb, α, hα⟩ := chartForwardOfSlice π u d P n b B s θ K G z c hc i hi
  exact ⟨φ, hφ, hb, ⟨⟨α, hα⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The representation on total categories, read in the pseudofunctor underlying the
stack attached to a stack on a slice. -/
theorem IsForwardOverSlice.exists_iso_sliceExtension {Base U : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩)) (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    {N Z : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N (StackOver.ofSlice F hF hStk).X)
    (u : StackInGroupoids.Hom (schemeStack U) (StackOver.ofSlice F hF hStk).X)
    {D : Type 1} [Category.{1} D] (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1,2})
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
    (b C : (sliceExtension F).CoGrothendieck ⥤ D) (j : b ≅ C)
    (B : D ⥤ Scheme.{0}) (h : n ⋙ forget P = map π ⋙ b)
    (θ : b ⋙ B ≅ forget (sliceExtension F)) :
    let idU : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    let w := (map u).obj idU
    let q := C.obj w
    ∀ {K : LocallyDiscrete (Over q)ᵒᵖ ⥤ᵖ Cat.{1,2}}
      (G : Z.toSchPseudofunctor.CoGrothendieck ≌ K.CoGrothendieck)
      (z : G.functor ⋙ forget K ⋙ Over.forget q ⋙ B ≅ forget Z.toSchPseudofunctor)
      (c : K ⟶ (Over.forget q).op.toPseudofunctor.comp P)
      (φ : StackInGroupoids.Hom Z (twoFibreProductStack π u)),
      IsForwardOverSlice π u P n b B (eqToIso h) θ G.functor z c (j.app w) φ →
    let L := map (TauCeti.Stack.twoFiberProduct.fst.{1,0} π u)
    let R := map (TauCeti.Stack.twoFiberProduct.snd.{1,0} π u)
    let s := eqToIso h
    let V := G.functor ⋙ map c ⋙ sliceTotalComparison P q
    ∃ α : map φ ⋙ L ⋙ n ≅ V ⋙ CostructuredArrow.proj (forget P) q,
      ∀ x, let y := (map φ).obj x
           (∀ f : R.obj y ⟶ idU, (α.hom.app x).base ≫ (G.functor.obj x).base.hom =
             s.hom.app (L.obj y) ≫ b.map
               ((ι (sliceExtension F) y.base).map y.fiber.iso.hom ≫ (map u).map f) ≫ j.hom.app w) ∧
           B.map (α.inv.app x).base ≫ B.map (s.hom.app (L.obj y)) ≫
             θ.hom.app ((map π).obj (L.obj y)) = z.hom.app x := by
  intro idU w q K G z c φ hφ
  exact hφ.exists_iso

end HodgeAtoms.Stack.CotangentLocal
