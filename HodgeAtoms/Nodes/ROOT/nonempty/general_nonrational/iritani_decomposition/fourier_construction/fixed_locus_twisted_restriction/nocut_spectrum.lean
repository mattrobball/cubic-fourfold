module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_joint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_joint

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans ZeroObject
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

local notation "Sg(" X ")" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0
local notation "idx" χ:max j:max => Finsupp.embDomain
  (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-((j : ℤ) • χ))
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))

/-- **The spectrum with no nodes.** With the data of the comparison with no nodes, the
operator `l` of the point action on the pullback of the dual of `K` to the fixed locus `C₀`,
with its transposed spectral summands, and an isogeny `τ` of the torus that reindexes the
weights by `emb`: the identity loop is admissible, every marking survives with trivial
character, and for every nonzero weight `j` the pullback along `w₁` of the weight `j` summand
of `N` is the pullback along `gm` of the padded dual index complex of the universal curve `U`
at the weight `emb j`. -/
theorem bigJFixed_nocut_spectrum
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
    (C : Fin m → StackFiniteLocallyFreeModule M(C₀,m,β).X)
    (hC : ∀ j, Nonempty (stackFiniteLocallyFree_toEtale (C j) ≅ stableMapPsiPowerCotangentModule C₀ m β
      (stableMapDMRealization_dm C₀ m β).1
      (chosenStableMapMarkedCotangentPresentation C₀ m β (stableMapDMRealization_dm C₀ m β).1) j))
    (E : Fin m → StackFiniteLocallyFreeModule W.X)
    (he : ∀ j, Nonempty ((E j).carrier ≅ (stackFiniteLocallyFree_pullback x₂.left (C j)).carrier))
    (P₂ : PrestableTheory C₀ m β) (U : StableMapUniversalCurve C₀ m β)
    (hM : IsDeligneMumford M(C₀,m,β).X)
    (gm : StackInGroupoids.Hom W.X M(C₀,m,β).X) (c : Cell(W.X, M(C₀,m,β).X; x₂.left, gm))
    (z : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial base v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (Vn : Wt → FiniteLocallyFreeSheaf C₀.scheme)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (τ : Torus ⟶ Torus) (hτ : TauCeti.GroupScheme.IsIsogeny τ)
    (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) (hemb0 : emb 0 = 0)
    (hemb : ∀ i : Fin 1 →₀ ℤ, τ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-(emb i))))
    (w : StackOver.Hom W (OnBase F)) (hw₁ : w₁ = w.left)
    (hg : g₁ = w.left.vcomp ((OnBase F).toBase.vcomp (schemeStackMap
      (((z ≫ (Iso₀).hom.hom.hom) ≫ τ.hom.hom) ≫ (Iso₀).inv.hom.hom).left))) :
    let j : StackInGroupoids.Hom (schemeStack C₀.scheme) (schemeStack Y.scheme) := schemeStackMap i.left
    let Kc := (dmStackDerivedPullback j (SDM Y.scheme) (SDM C₀.scheme)).obj (complexDual K)
    let point := (schemeStackMap C₀.structureMap).vcomp (schemeStackMap pt.left)
    ∀ l : Kc ⟶ Kc,
      bigJFixed_node_action (SDM C₀.scheme) (SDM Y.scheme) hT pr[G,YS(Y)] act
        (actFst (G := G) YS(Y).toBase) point (complexDual K) α j l →
      (∀ a : Wt, ∃ R : Retract (complexDual ((Sg(schemeStack C₀.scheme)).obj
          ((normalChartEtaleModule C₀.scheme).obj (Vn a).dual.obj))) Kc,
        bigJFixed_spectral_retract (l - derivedUnitAction (Z := schemeStack C₀.scheme)
          (dmMonomialEndo ((schemeStackMap C₀.structureMap).vcomp (schemeStackMap z.left))
            (idx χ a)) Kc) R) →
      (∀ v : Fin 1 →₀ ℤ, v ≠ 0 → v ∉ Set.range (fun a : Wt => idx χ a) →
        ∃ R : Retract (complexDual (0 : D[schemeStack C₀.scheme])) Kc,
        bigJFixed_spectral_retract (l - derivedUnitAction (Z := schemeStack C₀.scheme)
          (dmMonomialEndo ((schemeStackMap C₀.structureMap).vcomp (schemeStackMap z.left))
            v) Kc) R) →
      (let Lx := CoGrothendieck.map x.left
       let Rx := CoGrothendieck.map x₂.left
       ∃ u : Lx ⋙ stableMapCurve Y k Δ ≅ Rx ⋙ stableMapCurve C₀ m β,
        (∀ z, u.hom.app z ≫ stableMapCurveBase (Rx.obj z) = stableMapCurveBase (Lx.obj z)) ∧
        (∀ z, u.hom.app z ≫ ((stableMapFamily C₀ m β).obj (Rx.obj z)).fiber.of.obj.map ≫
          pullback.fst _ _ ≫ i.left =
          ((stableMapFamily Y k Δ).obj (Lx.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
        ∀ z l, (stableMapCurveMark l (Lx.obj z)).1 ≫ u.hom.app z =
          (stableMapCurveMark (ρ l) (Rx.obj z)).1) →
      let Ax : Wt → D[M(C₀,m,β).X] := fun a =>
        complexDual ((R*(U.proj,hM,U.isDeligneMumford)).obj
          ((dmStackDerivedPullback U.f (SDM C₀.scheme) U.isDeligneMumford).obj
            ((Sg(schemeStack C₀.scheme)).obj ((normalChartEtaleModule C₀.scheme).obj (Vn a).obj))))
      let Zp : (Fin 1 →₀ ℤ) → D[M(C₀,m,β).X] :=
        Function.extend (fun a : Wt => idx χ a) Ax (fun _ => 0)
      V (Iso.refl _) ∧
      (∀ j, BigJFixedSurvivor (x.left.vcomp P.p) (Iso.refl _) μ.b j (E (ρ j)) (fun _ _ => 1)) ∧
      ∀ (W₁ : SplitTorusWeightSummandsObjData 1 F hF
          ((dmStackDerivedPullback i₀ P.theory.hM hF).obj N) e₁)
        (_W₂ : SplitTorusWeightSummandsObjData 1 F hF ((dmStackDerivedPullback i₀ P.theory.hM hF).obj
          (DerivedCategory.Q.obj P.theory.pot.resolution)) e₂)
        (_W₃ : SplitTorusWeightSummandsObjData 1 F hF
          ((dmStackDerivedPullback i₀ P.theory.hM hF).obj K₀) e₃)
        (j : Fin 1 →₀ ℤ), j ≠ 0 →
        Nonempty ((dmStackDerivedPullback w₁ hF hQ.1).obj (W₁.summand (Multiplicative.ofAdd j)) ≅
          (dmStackDerivedPullback gm hM hQ.1).obj (Zp (emb j))) := by
  intro j Kc point l hl H1 H0 eq Ax Zp
  subst hw₁
  subst hg
  obtain ⟨⟨v₂, cent⟩, hsp⟩ := bigJFixed_centre_joint hQ (complexDual K) pt hT act α x₂ P₂ i U hM
    gm c z hWt Vn χ hχ l hl H1 H0
  obtain ⟨id, marks, hcmp⟩ := bigJFixed_nocut_joint P μ hQ x A₀ φ₀ pt hT act α r a tr out F hF i₀
    _ c₁ _ e₁ e₂ e₃ t₀ w₀ us hK hw hw' loops v hv test i hfix x₂ ρ _ _ v₂ cent C hC E he eq
  refine ⟨id, marks, fun W₁ W₂ W₃ => ?_⟩
  exact bigJFixed_nocut_reindex hQ.1 w z hz τ hτ emb hemb0 _ _
    (fun v => (dmStackDerivedPullback gm hM hQ.1).obj (Zp v))
    (fun j => (dmStackDerivedPullback w.left hF hQ.1).obj (W₁.summand (Multiplicative.ofAdd j)))
    hemb (fun j => hcmp W₁ W₂ W₃ (Multiplicative.ofAdd j)) hsp

end HodgeAtoms.Stack
