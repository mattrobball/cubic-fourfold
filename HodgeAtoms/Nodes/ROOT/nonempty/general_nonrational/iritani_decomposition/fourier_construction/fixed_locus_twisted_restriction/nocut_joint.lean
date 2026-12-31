module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_unique

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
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
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
attribute [local irreducible] RelativeDmCotangentPresentation.ofSmoothAtlas inducedEtaleRingedToposMorphism
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "Us(" p "," q ")" => twoFibreProductStack p q
open CategoryTheory.Limits
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Tor" S:max r:max => splitTorusOver S (ULift.{0} (Fin r))

local notation "Res(" F "," hF "," N ")" =>
  EquivariantActionGroupoidDescent _ (Tor _ 1).X hF (trivialDmStackGroupAction (Tor _ 1) F)
    N (groupSchemeActionProduct_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _) (groupSchemeActionTriple_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _)




open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "WG(" Q ")" => (groupSchemeActionProduct (Tor base 1).X Q).X
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z


variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (P : PrestableTheory Y k Δ) (μ : P.CurveModel)
    {W : StackOver base} (hQ : IsSeparatedDMFiniteType W) (x : StackOver.Hom W M(Y,k,Δ))
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {G : Over base} (pt : Over.mk (𝟙 base) ⟶ G)
      (hT : IsDeligneMumford (groupSchemeActionProduct G YS(Y)).X)
      (act : StackInGroupoids.Hom (groupSchemeActionProduct G YS(Y)).X (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback pr[G,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
    {N K₀ L : D[M(Y,k,Δ).X]}
    (r : N ⟶ K₀) (a : N ⟶ DerivedCategory.Q.obj P.theory.pot.resolution)
    (tr : P.theory.pot.presentation.cotangentObject P.theory.hM P.theory.hB ⟶ L⟦(1 : ℤ)⟧)
    (out : L⟦(1 : ℤ)⟧ ⟶ N⟦(1 : ℤ)⟧)
    (F : FppfSliceStack base) (hF : IsDeligneMumford (OnBase F).X)
    (i₀ : St (OnBase F).X ⟶ St M(Y,k,Δ).X) (w₁ : St W.X ⟶ St (OnBase F).X)
    (c₁ : w₁ ≫ i₀ ≅ x.left) (g₁ : St W.X ⟶ St (schemeStack (Tor base 1).X.left))
    (e₁ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj N)))
    (e₂ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj (DerivedCategory.Q.obj P.theory.pot.resolution))))
    (e₃ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj K₀)))

    {L₀ : Over base} [GrpObj L₀]
    {actY : DmStackGroupAction (G := L₀) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t₀ : St WG(W) ⟶ St (schemeStack L₀.left))
    (w₀ : St W.X ⟶ St WG(W))
    {s₀ : St W.X ⟶ St WG(W)} (us : s₀ ≫ pr[(Tor base 1).X,W] ≅ 𝟙 (St W.X))
    {V : Cell(W.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p) → Prop}

/-- With no nodes, the fixed comparison uses the identity loop and gives the
trivial characters at surviving markings and the dual spectral summands together. -/
theorem bigJFixed_nocut_joint
    (hK : IsBundleComplex K)
    (hw : w₀.vcomp (actFst (G := (Tor base 1).X) W.toBase) =
      W.toBase.vcomp (schemeStackMap (MonObj.one (X := (Tor base 1).X)).left))
    (hw' : w₀.vcomp pr[(Tor base 1).X,W] = Pseudofunctor.StrongTrans.id (St W.X))
    (loops : bigJFixed_section_loops pr[(Tor base 1).X,W] w₀ us actY t₀ x P V)
    (v : Cell(W.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p)) (hv : V v)
    (test : bigJFixed_point_output P μ hQ x A₀ φ₀ pt hT act α v r a tr out F hF i₀ w₁ c₁ g₁ e₁ e₂ e₃)
    {C₀ : SmoothProjectiveComplexVariety}
    (i : C₀.over ⟶ Y.over)
    (hfix : ∀ (V : Scheme.{0}) (y : (St GP(L₀,Y)).obj ⟨op V⟩) (f : V ⟶ C₀.scheme),
      y.snd.down.as = f ≫ i.left →
        (((actY.smul.app ⟨op V⟩).toFunctor).obj y).down.as = y.snd.down.as)
    {m : ℕ} {β : H₂(C₀)} (x₂ : StackOver.Hom W M(C₀,m,β))
    (ρ : Fin k → Fin m)
    (E₂ : D[W.X]) (a₂ : E₂ ⟶ E₂)
    (v₂ : ∀ (j : Fin m) (t : I(W,Y)),
      Cell(W.X,schemeStack Y.scheme;x₂.left.vcomp ev(C₀,m,β,i,j),t) → (E₂ ⟶ tg(Y,hQ,(complexDual K),t)))
    (cent : bigJFixed_centre_orbit hQ (complexDual K) pt hT act α i x₂ E₂ a₂ v₂)
    (C : Fin m → StackFiniteLocallyFreeModule M(C₀,m,β).X)
    (hC : ∀ j, Nonempty (stackFiniteLocallyFree_toEtale (C j) ≅ stableMapPsiPowerCotangentModule C₀ m β
      (stableMapDMRealization_dm C₀ m β).1
      (chosenStableMapMarkedCotangentPresentation C₀ m β (stableMapDMRealization_dm C₀ m β).1) j))
    (E : Fin m → StackFiniteLocallyFreeModule W.X)
    (he : ∀ j, Nonempty ((E j).carrier ≅ (stackFiniteLocallyFree_pullback x₂.left (C j)).carrier)) :
    let L := CoGrothendieck.map x.left
    let R := CoGrothendieck.map x₂.left
    (∃ u : L ⋙ stableMapCurve Y k Δ ≅ R ⋙ stableMapCurve C₀ m β,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L.obj z)) ∧
      (∀ z, u.hom.app z ≫ ((stableMapFamily C₀ m β).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k Δ).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
      ∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) (R.obj z)).1) →
    V (Iso.refl _) ∧
    (∀ j, BigJFixedSurvivor (x.left.vcomp P.p) (Iso.refl _) μ.b j (E (ρ j)) (fun _ _ => 1)) ∧
    let H := dmStackDerivedPullback i₀ P.theory.hM hF
    ∀ (W₁ : SplitTorusWeightSummandsObjData 1 F hF (H.obj N) e₁)
      (_W₂ : SplitTorusWeightSummandsObjData 1 F hF (H.obj (DerivedCategory.Q.obj P.theory.pot.resolution)) e₂)
      (_W₃ : SplitTorusWeightSummandsObjData 1 F hF (H.obj K₀) e₃)
      (χ : TauCeti.SplitTorus.characterGroup (Fin 1)),
    let σ := dmMonomialEndo g₁ χ
    (∀ A : D[W.X], IsIso (𝟙 A - derivedUnitAction (Z := W.X) σ A)) →
    ∀ {U : D[W.X]} (R : Retract U E₂),
      bigJFixed_spectral_retract (a₂ - derivedUnitAction (Z := W.X) σ E₂) R →
      Nonempty ((dmStackDerivedPullback w₁ hF hQ.1).obj (W₁.summand χ) ≅ complexDual U) := by
  intro L₁ R₁ eq
  obtain ⟨id,marks,cent'⟩ := bigJFixed_nocut_orbit hQ (complexDual K) pt hT act α
    pr[(Tor base 1).X,W] t₀ w₀ us (complexDual_isBundleComplex hK) i hfix x x₂ ρ P μ loops
    E₂ a₂ v₂ cent C hC E he eq
  have hv' := bigJFixed_section_unique μ pr[(Tor base 1).X,W] w₀ hw hw' us loops v _ hv id
  subst v
  refine ⟨id,marks,?_⟩
  exact bigJFixed_nocut_compare P μ hQ x A₀ φ₀ pt hT act α r a tr out F hF i₀ w₁ c₁ g₁
    e₁ e₂ e₃ test E₂ a₂ cent'

end HodgeAtoms.Stack
