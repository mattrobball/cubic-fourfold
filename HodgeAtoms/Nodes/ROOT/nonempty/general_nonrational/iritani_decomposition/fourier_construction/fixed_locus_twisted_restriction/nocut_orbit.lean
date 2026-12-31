module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_centre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_centre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_orbit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_orbit

public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
local notation "St" => StackInGroupoids.toSchPseudofunctor
open CategoryTheory.Bicategory MarkedCurveSections

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "pr[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) {Y : SmoothProjectiveComplexVariety}
    (Z : D[schemeStack Y.scheme]) {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
    (hW : IsDeligneMumford GP(J,Y))
    (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj Z ⟶
      (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj Z)
    {W₀ : StackInGroupoids.{0}} (pr₀ : St W₀ ⟶ St Q.X)
    {L₀ : Over base} [GrpObj L₀]
    {actY : DmStackGroupAction (G := L₀) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t₀ : St W₀ ⟶ St (schemeStack L₀.left))
    (w₀ : St Q.X ⟶ St W₀)
    {s₀ : St Q.X ⟶ St W₀} (us : s₀ ≫ pr₀ ≅ 𝟙 (St Q.X))
    (hZ : IsBundleComplex Z)

include hZ in
seal stableMapDMRealization in
set_option cleanup.letToHave false in
/-- The component form of the zero-arm comparison. The identity is a chosen
loop, and one isomorphism compares the section operators on all weights. -/
theorem bigJFixed_nocut_orbit {F : SmoothProjectiveComplexVariety}
    (i : F.over ⟶ Y.over)
    (hfix : ∀ (V : Scheme.{0}) (y : (St GP(L₀,Y)).obj ⟨op V⟩) (f : V ⟶ F.scheme),
      y.snd.down.as = f ≫ i.left →
        (((actY.smul.app ⟨op V⟩).toFunctor).obj y).down.as = y.snd.down.as)
    {k m : ℕ} {δ : H₂(Y)} {β : H₂(F)}
    (x₁ : StackOver.Hom Q M(Y,k,δ)) (x₂ : StackOver.Hom Q M(F,m,β))
    (ρ : Fin k → Fin m)
    (P : PrestableTheory Y k δ) (μ : P.CurveModel)
    {V : Cell(Q.X,P.B;x₁.left.vcomp P.p,x₁.left.vcomp P.p) → Prop}
    (loops : bigJFixed_section_loops pr₀ w₀ us actY t₀ x₁ P V)
    (E₂ : D[Q.X]) (a₂ : E₂ ⟶ E₂)
    (v₂ : ∀ (j : Fin m) (t : I(Q,Y)),
      Cell(Q.X,schemeStack Y.scheme;x₂.left.vcomp ev(F,m,β,i,j),t) → (E₂ ⟶ tg(Y,hQ,Z,t)))
    (cent : bigJFixed_centre_orbit hQ Z pt hW act α i x₂ E₂ a₂ v₂)
    (C : Fin m → StackFiniteLocallyFreeModule M(F,m,β).X)
    (hC : ∀ j, Nonempty (stackFiniteLocallyFree_toEtale (C j) ≅ stableMapPsiPowerCotangentModule F m β
      (stableMapDMRealization_dm F m β).1
      (chosenStableMapMarkedCotangentPresentation F m β (stableMapDMRealization_dm F m β).1) j))
    (E : Fin m → StackFiniteLocallyFreeModule Q.X)
    (he : ∀ j, Nonempty ((E j).carrier ≅ (stackFiniteLocallyFree_pullback x₂.left (C j)).carrier)) :
    let L := CoGrothendieck.map x₁.left
    let R := CoGrothendieck.map x₂.left
    (∃ u : L ⋙ stableMapCurve Y k δ ≅ R ⋙ stableMapCurve F m β,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L.obj z)) ∧
      (∀ z, u.hom.app z ≫ ((stableMapFamily F m β).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k δ).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
      ∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) (R.obj z)).1) →
    V (Iso.refl _) ∧
    (∀ j, BigJFixedSurvivor (x₁.left.vcomp P.p) (Iso.refl _) μ.b j (E (ρ j)) (fun _ _ => 1)) ∧
    ∀ (E₁ : D[Q.X]) (a₁ : E₁ ⟶ E₁)
      (v₁ : ∀ (j : Fin k) (t : I(Q,Y)),
        Cell(Q.X,schemeStack Y.scheme;x₁.left.vcomp ev(Y,k,δ,𝟙 Y.over,j),t) → (E₁ ⟶ tg(Y,hQ,Z,t))),
      bigJFixed_marked_orbit hQ Z pt hW act α x₁ P μ (Iso.refl _) E₁ a₁ v₁ →
      ∃ j : E₁ ≅ E₂, a₁ ≫ j.hom = j.hom ≫ a₂ := by
  intro L R h
  obtain ⟨u,hb,ht,hm⟩ := h
  refine ⟨bigJFixed_section_centre pr₀ w₀ us actY t₀ x₁ P V μ loops F.scheme i.left
    (fun z => ⟨u.hom.app z ≫ ((stableMapFamily F m β).obj (R.obj z)).fiber.of.obj.map ≫
      pullback.fst _ _, by rw [Category.assoc,Category.assoc]; exact ht z⟩) hfix,?_,?_⟩
  · intro j
    have w := bigJFixed_survivor_centre x₁ x₂ μ ρ u hb hm j (C (ρ j)) (hC (ρ j)).some
    obtain ⟨hg,hs,A,rep,⟨e⟩,sc⟩ := (BigJFixedSurvivor_iff ..).mp w
    exact (BigJFixedSurvivor_iff ..).mpr ⟨hg,hs,A,rep,⟨(he (ρ j)).some ≪≫ e⟩,sc⟩
  · intro E₁ a₁ v₁ orb
    obtain ⟨P₂,μ₂,e₂,m₂,law⟩ := (bigJFixed_centre_orbit_iff ..).mp cent
    obtain ⟨j,hj,_⟩ := bigJFixed_single_orbit hQ i x₁ x₂ Z hZ pt hW act α
      E₁ v₁ E₂ v₂ P P₂ μ μ₂ ρ u hb ht hm e₂ m₂ a₁ a₂ orb law
    exact ⟨j,hj⟩

end HodgeAtoms.Stack
