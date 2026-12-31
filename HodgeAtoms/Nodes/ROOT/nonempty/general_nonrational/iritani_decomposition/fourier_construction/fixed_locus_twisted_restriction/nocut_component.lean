module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_marked
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_projector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_strict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_separating_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.factor_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_product_exists
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

set_option quotPrecheck false
local notation "base₀" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "h₀" => (schemeStack_isDeligneMumford S).isAlgebraicStack

open CategoryTheory.Limits Opposite AlgebraicTopology.Singular
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "pt" => base₀
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "G₁" => GTor(1)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pr[" T "," M "]" => groupSchemeActionProjectionPseudofunctor T M
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "cochr" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
  (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "G₂" => splitTorusOver S (ULift.{0} (Fin 1))
attribute [local instance] degreeStableMapProperty_isClosed
attribute [local irreducible] TauCeti.Stack.twoFiberProduct.fst TauCeti.Stack.twoFiberProduct.snd
attribute [local irreducible] instCategoryDerivedCategory
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- The fixed chart of the restricted action supplies the no-arm splitting at
one point separating both the fixed weights and the normal weights. -/
theorem bigJFixed_nocut_component
    {X U : StackOver S₀}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (j : StackOver.Hom U X)
    (hj : representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left)
    {κ : ℤ} (A : rationalChowGroup X.X κ)
    (hB : SmoothAlgebraicStackOfDimension pt 0) {r₁ r₀ : ℕ}
    {D : FppfSliceStack S} (hY : IsSeparatedDMFiniteType (OnBase D))
    (z : StackOver.Hom (OnBase D) pt) (l : StackOver.Hom U (OnBase D))
    (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) (OnBase D).X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (rep : SpaceRep l.left v)
    (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk rep.toBase))
    (F : RelativePerfectObstructionTheory (X := (OnBase D).X) (Y := schemeStack S₀) z.left hY.1 hB.1)
    (HG : BehrendFantechiConeWitness hY hB z F r₁ r₀)
    (flat : IsFlatMorphismDMStacks l.left) (pure : IsPureRelativeDimensionDMStacks l.left 0)
    (_x : GeometricPoint U.X)
    (p : StackOver.Hom U pt)
    (_e₀ : (l.left ≫ z.left : U.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)))

    (Y₀ F₀ : SmoothProjectiveComplexVariety) [ModObj (T₀).X Y₀.over]
    (i : F₀.over ⟶ Y₀.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (Vn : Wt → FiniteLocallyFreeSheaf F₀.scheme)
    (hV : IsNormalWeightDecomposition Y₀ F₀ i Wt Vn)
    [MulAction ℂˣ (ComplexPoint Y₀.over)] (hi₀ : IsTorusFixedComponent Y₀ F₀ i)
    (b : G₁ ⟶ G₁) (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (hb : b ≫ chr = TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ)
    (hT : IsSplitTorusOver G₁) {n : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint Y₀.over)}
    {β₂ : IntegralSingularHomology 2 (ComplexPoint F₀.over)}
    (A₂ : PrestableTheory F₀ n β₂) :
    let M := stableMapDMRealization Y₀ n β
    let W := stableMapDMRealization F₀ n β₂
    let p₂ := A₂.p
    let D₂ := A₂.theory
    let ρ : G₁ ⟶ T₀ := b ≫ chr ≫ cochr
    letI : ModObj (G₁).X Y₀.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y₀.over
    ∀ (actual : TorusStableMapPostcompositionAction Y₀ G₁ hT n β)
    {act : DmStackGroupAction (G := (G₁).X) (M).X
      (M).toBase}
    {actS : DmStackGroupAction (G := (G₁).X) (base₀).X (base₀).toBase}
    {m : EquivariantDmStackMorphism (M).X (base₀).X
      (M).toBase (base₀).toBase (M).toBase act actS}
    (E : EquivariantPerfectObstructionTheory (X := M) (Y := base₀)
      m (stableMapDMRealization_properties.{0} Y₀ n β).2.2.2.1 h₀
      (groupSchemeActionProduct_isDeligneMumford (G₁) (M)
        (stableMapDMRealization_properties.{0} Y₀ n β).2.2.2.1)
      (groupSchemeActionProduct_isDeligneMumford (G₁) base₀ (schemeStack_isDeligneMumford S)).isAlgebraicStack
      (inferInstance : Flat (G₁).X.hom))
    (_h : IsMarkedNaturalStableMapObstructionTheory Y₀ (G₁) hT (𝟙 _) n β E)
    (_ha : act.smul = actual.descendedAction.smul)
    {u₁ u₀ : ℕ} (_ranks : E.underlying.HasRanks u₁ u₀)
    (hQ : IsSeparatedDMFiniteType W)
    (ho : ∀ (T : Scheme.{0}) (x : W.X.toSchPseudofunctor.obj (.mk (op T))),
      A₂.base.str ((p₂.app (.mk (op T))).toFunctor.obj x) = W.str x)
    {s₁ s₀ : ℕ}
    (J : BehrendFantechiConeWitness (E := D₂.pot) hQ D₂.hB_dim
      (StackOver.Hom.mk' (𝒳 := W) (𝒴 := A₂.base) p₂ ho) s₁ s₀)
    (e : StackOver.Hom X W) (_ee : e.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hX hQ e)
    (hk : κ = ((n : ℤ) - 3) + s₀ - s₁)
    (_model : chowProperPushforward ℂ _ hX hQ e hp (rationalChowReindex hk A) =
      behrendFantechiVirtualClass hQ D₂.hB_dim
        (StackOver.Hom.mk' (𝒳 := W) (𝒴 := A₂.base) p₂ ho) D₂.pot J)
    (τ : StackInGroupoids.Hom W.X M.X)
    (_geom : ∀ B : PrestableTheory Y₀ n β, BigJFixedNocutGeometry i B A₂ τ),
    let Z : FppfSliceStack S := ⟨(degreeStableMapProperty Y₀ n β).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y₀ n β,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} Y₀ n β⟩
    let hM := (stableMapDMRealization_properties.{0} Y₀ n β).2.2.2.1
    let hG := groupSchemeActionProduct_isDeligneMumford G₁ M hM
    let hD := groupSchemeActionProduct_isDeligneMumford G₂ (OnBase D) hY.1
    let hDD := groupSchemeActionTriple_isDeligneMumford G₂ (OnBase D) hY.1
    ∀ (inc : StackOver.Hom (OnBase D) M)
      (_ct : Cell(U.X,M.X;(j.left.vcomp e.left).vcomp τ,l.left.vcomp inc.left))
      {aX : StackInGroupoids.Hom (groupSchemeActionProduct (G₁).X M).X M.X}
      (fix : Cell((groupSchemeActionProduct (G₁).X (OnBase D)).X,M.X;
        (pr[(G₁).X,(OnBase D)]).vcomp inc.left,(groupSchemeActionProductMap (G₁).X inc).left.vcomp aX))
      (θ : Cell((groupSchemeActionProduct (G₁).X M).X,M.X;aX,act.smul))
      (_hu : ∀ (V : Scheme.{0}) (y : (groupSchemeActionProduct (G₁).X (OnBase D)).X.toSchPseudofunctor.obj ⟨op V⟩),
        y.fst.down.as = y.fst.down.as ≫ (G₁).X.hom ≫ (MonObj.one (X := (G₁).X)).left →
          ∃ e, cellAt (fix ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
            (groupSchemeActionProductMap (G₁).X inc).left θ).hom ⟨op V⟩ y = eqToHom e)
      (desc : EquivariantActionGroupoidDescent S (G₂).X hY.1 (trivialDmStackGroupAction G₂ D)
        ((dmStackDerivedPullback inc.left hM hY.1).obj E.E) hD (smallEtaleHasDerivedCategory _) hDD
        (smallEtaleHasDerivedCategory _))
      (_hd : @IsChangeGroupDescent S G₂ G₁ (Iso₀).hom.hom.hom D Z inc act aX fix θ hM hY.1 hG hD
        E.E E.sourceDescent.descentIso desc.descentIso)
      (L : SplitTorusWeightSummandsObjData 1 D hY.1 ((dmStackDerivedPullback inc.left hM hY.1).obj E.E) desc)
      (_iso : DerivedCategory.Q.obj F.resolution ≅ L.summand 1),
      BigJFixedNocutInput hX hU j hj A hB hY z l I v hv hs rep split F HG flat pure := by
  intro M W p₂ D₂ ρ actual act actS m E h ha u₁ u₀ ranks hQ ho s₁ s₀ J e ee hp hk model τ geom
    Z hM hG hD hDD inc ct aX fix θ hu desc hd L iso
  let : ModObj (G₁).X Y₀.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y₀.over
  obtain ⟨t,ht,hpow⟩ := bigJFixed_lifted_separating_point
  let σ := (Iso₀).hom.hom.hom
  have ht' : ∀ j : Wt, (ClosedPointAction.pointsEquiv ((t ≫ σ) ≫ ρ.hom.hom)).val ^ (j : ℤ) ≠ 1 :=
    fun j => hpow b χ hχ hb _ (fun he => hWt (he ▸ j.property))
  have hfix : ∀ {V : Over S} (l : V ⟶ (G₁).X) (x : V ⟶ F₀.over), l • (x ≫ i) = x ≫ i := bigJFixed_scalar_fix hi₀ G₁ ρ
  have hS := (groupSchemeActionProduct_isDeligneMumford G₁ base₀ (schemeStack_isDeligneMumford S)).isAlgebraicStack
  obtain ⟨R⟩ := bigJFixed_product_presentation m.onProduct hG hS
  refine bigJFixed_nocut_marked (X := X) (U := U) (Y := OnBase D) hX hU j hj A hB hY z l I v hv hs rep
    split F HG flat pure _x p _e₀ Y₀ F₀ i hWt Vn hV ρ (t ≫ σ) ht' hT (β := β) A₂ hfix actual
    (act := act) E h ha R ranks hQ ho J e ee hp hk model τ geom (l.left.vcomp inc.left) ct ?_
  intro B g p' ψ hi
  obtain ⟨C⟩ := exists_prestableTheory Y₀ n β
  have hf := ((bigJFixedNocutGeometry_iff i C A₂ τ).mp (geom C)).2.1
  have hh := bigJFixed_factor_pull (Y := Y₀) (n := n) (β := β) (W := W.X) (U := U.X) i.left
    (j.left.vcomp e.left) τ (l.left.vcomp inc.left) ct.symm hf
  have he := bigJFixed_nocut_strict Y₀ G₁ hT F₀.over i hfix n β actual l inc hh
  rw [← ha] at he
  obtain ⟨k,jp,ja,hfst,hc,P,_,rest⟩ := bigJFixed_nocut_projector (T := G₁) D Z inc act fix θ hM hY.1 hG
    E.E E.sourceDescent.descentIso σ desc hd L iso t ht (U := U) hU.1 l (B := B) ψ hi
    (stableMapDMRealization_properties.{0} Y₀ n β).2.2.2.2.1 hT hu he
  refine ⟨k,jp,ja,?_,hc,P,rest⟩
  have hbase : (l.left.vcomp inc.left).vcomp M.toBase = l.left.vcomp (OnBase D).toBase :=
    (Category.assoc (obj := StackInGroupoids.{0}) l.left inc.left M.toBase).trans
      (congrArg (Pseudofunctor.StrongTrans.vcomp l.left) (Over.w inc))
  exact hfst.trans (congrArg (fun x => Pseudofunctor.StrongTrans.vcomp x (schemeStackMap (t.left ≫ σ.left))) hbase.symm)
end HodgeAtoms.Stack
