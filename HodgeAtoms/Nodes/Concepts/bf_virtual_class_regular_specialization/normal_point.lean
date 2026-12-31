module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.corrected_point
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_normalPoint {K : Type} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {d : ℕ}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (G : RefinedGysinGeometry i g d hW) (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Y')
    (hi : IsClosedImmersion i.left) :
    let e := G.embed.left
    let b := G.toOriginalCone.left
    let p := G.bundle.proj
    let π := G.baseDeformation.zeroProjection.left
    let t' := (StackOver.twoFibreProductSnd g i).left
    let w := (StackOver.twoFibreProductFst g i).left
    let v' := (G.baseDeformation.zero.inclusionOver G.baseDeformation.total).left
    let P := G.baseDeformation.projection.left
    ∃ θ : (y : G.bundle.total.toSchPseudofunctor.CoGrothendieck) →
      (map P).obj ((map v').obj ((map b).obj y)) ⟶ (map g.left).obj ((map w).obj ((map p).obj y)),
    ∀ {T₀ T : Over (Spec (CommRingCat.of K))}
    {t₀ : StackOver.Hom (schemeOverStack T₀) Y} {t : StackOver.Hom (schemeOverStack T) Z}
    {U₀ U : Scheme.{0}} {k₀ : U₀ ⟶ T₀.left} {k : U ⟶ T.left}
    [AlgebraicGeometry.IsClosedImmersion k₀] [AlgebraicGeometry.IsClosedImmersion k]
    {r : T.left ⟶ T₀.left} {h : U ⟶ U₀} (sq : IsPullback k h r k₀)
    (_er : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp t₀.left) (t.left.vcomp g.left))
      (s : k.normalCone ⟶ (Scheme.IdealSheafData.deformationSpace k.ker).left) (s₀ : k₀.normalCone ⟶ (Scheme.IdealSheafData.deformationSpace k₀.ker).left)
      (_ : IsCanonicalDeformationSpecialFibre k s) (_ : IsCanonicalDeformationSpecialFibre k₀ s₀)
      (a : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace k.ker).left) G.deformation.total.X)
      (a₀ : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace k₀.ker).left) G.baseDeformation.total.X)
      (_ : IsTwoCartesian a (schemeStackMap ((Scheme.IdealSheafData.deformationSpace k.ker).hom ≫ (𝔸(PUnit.{1}; T.left) ↘ T.left))) G.deformation.projection.left t.left)
      (_ : a.vcomp G.deformation.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace k.ker).hom ≫ AffineSpace.map PUnit.{1} T.hom))
      (_ : IsTwoCartesian a₀ (schemeStackMap ((Scheme.IdealSheafData.deformationSpace k₀.ker).hom ≫ (𝔸(PUnit.{1}; T₀.left) ↘ T₀.left))) G.baseDeformation.projection.left t₀.left)
      (_ : a₀.vcomp G.baseDeformation.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace k₀.ker).hom ≫ AffineSpace.map PUnit.{1} T₀.hom))
      (c : StackInGroupoids.Hom (schemeStack k.normalCone) G.deformation.zero.toStack)
      (c₀ : StackInGroupoids.Hom (schemeStack k₀.normalCone) G.baseDeformation.zero.toStack)
      (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (c.vcomp (G.deformation.zero.inclusionOver G.deformation.total).left) ((schemeStackMap s).vcomp a))
      (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (c₀.vcomp (G.baseDeformation.zero.inclusionOver G.baseDeformation.total).left) ((schemeStackMap s₀).vcomp a₀))
      (j : StackInGroupoids.Hom (schemeStack U) (StackOver.twoFibreProduct g i).X)
      (j₀ : StackInGroupoids.Hom (schemeStack U₀) Y'.X)
      (_ : IsTwoCartesian j (schemeStackMap k) (StackOver.twoFibreProductFst g i).left t.left)
      (_ : IsTwoCartesian j₀ (schemeStackMap k₀) i.left t₀.left)
      (_ : IsTwoCartesian c (schemeStackMap k.normalConeToBase) G.deformation.zeroProjection.left j)
      (_ : IsTwoCartesian c₀ (schemeStackMap k₀.normalConeToBase) G.baseDeformation.zeroProjection.left j₀)
      {V : Scheme.{0}} (n : StackInGroupoids.Hom (schemeStack V) G.bundle.total) (v : V ⟶ U)
      (_ : IsTwoCartesian n (schemeStackMap v) G.bundle.proj j),
      ∀ (R : (map g.left).obj (schemePointObject t.left) ⟶ schemePointObject t₀.left), R.base = r →
      ∃ (x : V ⟶ k₀.normalCone) (δ : k.normalCone ⟶ V), IsPullback x v k₀.normalConeToBase h ∧
        δ ≫ x = Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _ ∧
        δ ≫ v = k.normalConeToBase ∧ IsTwoCartesian c (schemeStackMap δ) G.embed.left n ∧
        ∃ (β : (map w).obj ((map p).obj (schemePointObject n)) ⟶ schemePointObject t.left)
          (l₀ : (map P).obj (schemePointObject a₀) ⟶ schemePointObject t₀.left)
          (X : (map v').obj ((map b).obj (schemePointObject n)) ⟶ schemePointObject a₀),
          β.base = v ≫ k ∧ X.base = x ≫ s₀ ∧
          l₀.base = (Scheme.IdealSheafData.deformationSpace k₀.ker).hom ≫ (𝔸(PUnit.{1}; T₀.left) ↘ T₀.left) ∧
          Nonempty (IsTerminal (CostructuredArrow.mk l₀)) ∧
          ∀ (y : G.bundle.total.toSchPseudofunctor.CoGrothendieck) (f : y ⟶ schemePointObject n),
            (θ y).base = 𝟙 _ ∧
            (map P).map ((map v').map ((map b).map f) ≫ X) ≫ l₀ =
              θ y ≫ (map g.left).map ((map w).map ((map p).map f) ≫ β) ≫ R := by
  intro e b p π t' w v' P
  obtain ⟨A,B,V',μ,hA,hB,hV,hμ,charts⟩ := regularSpecialization_normalEmbedding G hsep hi
  have choosePoint (y : G.bundle.total.toSchPseudofunctor.CoGrothendieck) :
      ∃ θ : (map P).obj ((map v').obj ((map b).obj y)) ⟶ (map g.left).obj ((map w).obj ((map p).obj y)),
        ∀ {U T : Scheme.{0}} (k : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion k]
          {J : StackInGroupoids.Hom (schemeStack U) (StackOver.twoFibreProduct g i).X}
          {c : StackInGroupoids.Hom (schemeStack k.normalCone) G.deformation.zero.toStack}
          (a : (map (e.vcomp p)).obj (schemePointObject c) ⟶ schemePointObject J),
          a.base = k.normalConeToBase → ((map p).obj y ⟶ schemePointObject J) →
      θ.base = 𝟙 _ ∧ ∀ {n : G.bundle.total.toSchPseudofunctor.CoGrothendieck} {j : (StackOver.twoFibreProduct g i).X.toSchPseudofunctor.CoGrothendieck}
        {z : Z.X.toSchPseudofunctor.CoGrothendieck} {u : Y.X.toSchPseudofunctor.CoGrothendieck}
        {d : G.baseDeformation.total.X.toSchPseudofunctor.CoGrothendieck}
        (m : (map p).obj n ⟶ j) (β : (map w).obj j ⟶ z) (R : (map g.left).obj z ⟶ u)
        (l : (map P).obj d ⟶ u) (X : (map v').obj ((map b).obj n) ⟶ d)
        (γ : (map t').obj j ⟶ (map t').obj j),
        (map P).map X ≫ l = V'.inv.app ((map b).obj n) ≫
          (map i.left).map (A.hom.app n ≫ (map t').map m ≫ γ) ≫ B.inv.app j ≫ (map g.left).map β ≫ R →
        (∀ (x : G.deformation.zero.toStack.toSchPseudofunctor.CoGrothendieck) (s : (map (e.vcomp p)).obj x ⟶ j),
          μ.app x ≫ (map t').map s = (map t').map s ≫ γ) →
        ∀ f : y ⟶ n,
          (map P).map ((map v').map ((map b).map f) ≫ X) ≫ l =
            θ ≫ (map g.left).map ((map w).map ((map p).map f ≫ m) ≫ β) ≫ R := by
    classical
    by_cases H : ∃ (U T : Scheme.{0}) (k : U ⟶ T) (_ : AlgebraicGeometry.IsClosedImmersion k)
          (J : StackInGroupoids.Hom (schemeStack U) (StackOver.twoFibreProduct g i).X)
          (c : StackInGroupoids.Hom (schemeStack k.normalCone) G.deformation.zero.toStack)
          (a : (map (e.vcomp p)).obj (schemePointObject c) ⟶ schemePointObject J),
          a.base = k.normalConeToBase ∧ Nonempty ((map p).obj y ⟶ schemePointObject J)
    · obtain ⟨U,T,k,hk,J,c,a,ha,⟨r⟩⟩ := H
      obtain ⟨θ,hθ,eq⟩ := regularSpecialization_correctedPoint (e.vcomp p) b p π t' i.left w g.left v' P
        A hA B hB V' hV μ hμ k a ha y r
      exact ⟨θ,@fun _ _ _ _ _ _ _ _ _ => ⟨hθ,@eq⟩⟩
    · refine ⟨V'.inv.app ((map b).obj y) ≫ (map i.left).map (A.hom.app y) ≫ B.inv.app ((map p).obj y),?_⟩
      intro U T k hk J c a ha r
      exact (H ⟨U,T,k,hk,J,c,a,ha,⟨r⟩⟩).elim
  choose θ eq using choosePoint
  refine ⟨θ,?_⟩
  intro T₀ T t₀ t U₀ U k₀ k _ _ r h sq er s s₀ hs hs₀ a a₀ ha pa ha₀ pa₀ c c₀ hc hc₀ j j₀ hj hj₀ cj cj₀ V n v hn R hR
  obtain ⟨x,δ,hx,ex,ed,cp,m,β,l,X,γ,hm,hβ,hX,hl,tl,hproj,hγ⟩ :=
    charts sq er s s₀ hs hs₀ a a₀ ha pa ha₀ pa₀ c c₀ hc hc₀ j j₀ hj hj₀ cj cj₀ n v hn R hR
  refine ⟨x,δ,hx,ex,ed,cp,(map w).map m ≫ β,l,X,?_,hX,hl,tl,?_⟩
  · change m.base ≫ β.base = _
    rw [hm,hβ]
  intro y f
  have cart : IsTwoCartesian c (schemeStackMap k.normalConeToBase) (e.vcomp p) j :=
    isTwoCartesian_swap (isTwoCartesian_of_iso_bottom G.embedOverCentre.some.symm (isTwoCartesian_swap cj))
  obtain ⟨a',ha',_⟩ := cart.exists_terminal_arrow
  obtain ⟨base,E'⟩ := eq y k a' ha' ((map p).map f ≫ m)
  refine ⟨base,?_⟩
  have E := E' m β R l X γ hproj hγ f
  rw [Functor.map_comp (map w),Category.assoc ((map w).map _)] at E
  exact E
end HodgeAtoms.Stack
