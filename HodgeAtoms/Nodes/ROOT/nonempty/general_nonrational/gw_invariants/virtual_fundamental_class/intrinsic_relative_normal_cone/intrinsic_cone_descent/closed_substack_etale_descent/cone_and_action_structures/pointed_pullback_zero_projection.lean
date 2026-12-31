module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry Bicategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Zero-section first-projection comparison 2-isomorphism for the pullback of a
pointed contracting affine-line action: the first-projection component of the
two-fibre-product lift defining the base-changed zero section. -/
@[blueprint "pointed_pullback_zero_projection"]
def PointedContractingA1Action.pullbackZeroProjection {S : Scheme.{u}}
    {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    (A.pullback g pY gOver).zeroSection ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g ≅
      g ≫ A.zeroSection :=
  twoFibreProductLift_fstIso.{u, u + 1} q g (g ≫ A.zeroSection) (𝟙 _)
    (α_ g A.zeroSection q ≪≫ whiskerLeftIso g A.zeroSection_over ≪≫ ρ_ g ≪≫ (λ_ g).symm)

open Limits Bicategory Opposite

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩

set_option backward.isDefEq.respectTransparency false in
/-- The zero-section first-projection comparison is the unique 2-isomorphism from the
pulled-back zero section followed by the first projection to `g` followed by the zero
section of `A` satisfying the zero compatibility with the scalar comparison at `0`. -/
private theorem PointedContractingA1Action.pullbackZeroProjection_unique {S : Scheme.{u}}
    {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY)
    (e : (A.pullback g pY gOver).zeroSection ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g ≅
      g ≫ A.zeroSection)
    (he : ∀ (T : Scheme.{u}) (w : fibre(twoFibreProductStack q g, T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map
          (((A.pullback g pY gOver).zeroIso T).hom.app w) ≫
        (e.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
      (A.pullbackActionProjectionCanonical g pY gOver T 0).hom.app w ≫
        (A.zeroIso T).hom.app w.fst ≫
        atTest(A.zeroSection, T).map w.iso.hom) :
    e = A.pullbackZeroProjection g pY gOver := by
  have h0 : ∀ (T : Scheme.{u}) (w : fibre(twoFibreProductStack q g, T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map
          (((A.pullback g pY gOver).zeroIso T).hom.app w) ≫
        ((A.pullbackZeroProjection g pY gOver).hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
      (A.pullbackActionProjectionCanonical g pY gOver T 0).hom.app w ≫
        (A.zeroIso T).hom.app w.fst ≫
        atTest(A.zeroSection, T).map w.iso.hom :=
    (A.pullbackCanonicalComparisons g pY gOver).2.2.2.2.2.1
  have hEq : ∀ (T : Scheme.{u}) (w : fibre(twoFibreProductStack q g, T)),
      (e.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
        ((A.pullbackZeroProjection g pY gOver).hom.as.app ⟨op T⟩).toNatTrans.app w.snd := by
    intro T w
    have h := congrArg
      (fun k => ((atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T)).mapIso
        (((A.pullback g pY gOver).zeroIso T).app w)).inv ≫ k)
      ((he T w).trans (h0 T w).symm)
    simp only [← Category.assoc, Functor.mapIso_inv,
      ← Functor.map_comp, ← Iso.app_hom, Iso.inv_hom_id] at h
    simpa using h
  apply Iso.ext
  apply CategoryTheory.Pseudofunctor.StrongTrans.homCategory.ext
  intro b
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext y
  have hw := hEq b.as.unop
    ⟨(A.zeroSection.app b).toFunctor.obj ((g.app b).toFunctor.obj y), y,
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.zeroSection_over b)).app
        ((g.app b).toFunctor.obj y)⟩
  simpa using hw

end HodgeAtoms.Cones
