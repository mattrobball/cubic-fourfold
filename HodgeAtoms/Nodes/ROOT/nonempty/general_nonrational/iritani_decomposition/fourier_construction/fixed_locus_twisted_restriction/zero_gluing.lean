module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_gluing
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_product_exists

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack HodgeAtoms.BigJAssembly

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans Classical
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] degreeStableMapProperty_isClosed

local notation "Laur" => LaurentPolynomial ℂ
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "pt₀" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "out(" Z ")" => (StackOver.Hom.mk' (Z).toBase (fun _ _ => rfl) : StackOver.Hom Z pt₀)
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "cochr" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
  (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)

local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory
local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p

/-- If `e` followed by `w` is the identity, then `e` followed by `w` and `r` is isomorphic
to anything isomorphic to `r`. -/
theorem BigJAssembly.zeroCentreCell {B : Type*} [Bicategory B] {X W M : B}
    (e : X ⟶ W) (w : W ⟶ X) (r k : X ⟶ M) (h1 : e ≫ w = 𝟙 X) (h2 : Nonempty (k ≅ r)) :
    Nonempty (e ≫ (w ≫ r) ≅ k) := by
  obtain ⟨c⟩ := h2
  exact ⟨(α_ e w r).symm ≪≫ Bicategory.whiskerRightIso (eqToIso h1) r ≪≫ λ_ r ≪≫ c.symm⟩

/-- A right inverse `w` of a map `k` of slice stacks composes with the map of slice
models of `k` to a map isomorphic to the identity. -/
theorem BigJAssembly.zeroInverseCell {Fs Hs : FppfSliceStack S}
    (w : StackOver.Hom (OnBase Hs) (OnBase Fs)) (k : StackOver.Hom (OnBase Fs) (OnBase Hs))
    (h : cmp w k = 𝟙 (OnBase Hs).toOver) :
    Nonempty (Cell((OnBase Hs).X, (OnBase Hs).X;
      (cmp w (StackOver.ofSliceMap Fs.property.1 Hs.property.1 Fs.property.2 Hs.property.2
        (sliceMapOfStackOverHom (F := Fs) (H := Hs) k))).left,
      𝟙 (OnBase Hs).X.toSchPseudofunctor)) := by
  obtain ⟨c⟩ := ofSliceMap_sliceMapOfStackOverHom_iso (F := Fs) (H := Hs) (f := k)
  have h' : (w.left ≫ k.left : (OnBase Hs).X.toSchPseudofunctor ⟶ (OnBase Hs).X.toSchPseudofunctor) =
      𝟙 _ := congrArg Over.Hom.left h
  exact ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w.left c ≪≫ eqToIso h'⟩

/-- The class input of the case of no arm, from the evaluation of the fixed component, the
comparison of the tower with the stable maps to the centre and the ordered gluing with no arm. -/
theorem BigJAssembly.zeroClassOfGluing
    (Y F : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    [MulAction ℂˣ (ComplexPoint Y.over)] (hfix : IsTorusFixedComponent Y F i)
    (b : T' ⟶ T') (hb : TauCeti.GroupScheme.IsIsogeny b) (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (hχ : b ≫ chr = TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ)
    (hT : IsSplitTorusOver T') {m₀ sn : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {β₂ : IntegralSingularHomology 2 (ComplexPoint F.over)}
    [inst : ModObj (T').X Y.over]
    (hinst : inst = CategoryTheory.Mod.scalarRestriction (b ≫ chr ≫ cochr).hom.hom Y.over) :
    let X := stableMapEquivariantChowStack Y T' hT (m₀+1) β (𝟙 T')
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T' hT (m₀+1) β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T' base
      (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let W := stableMapDMRealization F (sn+1) β₂
    let hW := stableMapDMRealization_dm F (sn+1) β₂
    let CH : FppfSliceStack S := ⟨(degreeStableMapProperty F (sn+1) β₂).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (sn+1) β₂,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F (sn+1) β₂⟩
    ∀ {actS : DmStackGroupAction (G := (T').X) base.X base.toBase}
      {m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS}
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T').X.hom))
      (_ : IsMarkedNaturalStableMapObstructionTheory Y T' hT (𝟙 T') (m₀+1) β E)
      {u₁ u₀ : ℕ} (_ : E.underlying.HasRanks u₁ u₀)
      {R : StackOver S} {toM : StackOver.Hom R M} {c : ConnectedComponents (StackPoints R.X)}
      (I : FixedComponentLocalizationInclusion X toM c)
      {x : LocalizedEquivariantChow (trivialEquivariantDMStack I.stack I.isDM 1)}
      (hx : CoherentFixedComponentContribution 1 I.stack I.isDM X.stack rfl X.isDM.1 hS
        X.action (degreeStableMapStrictSliceAction Y T' hT (m₀+1) β) act hGX I.equivariant
        E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso
        (trivialEquivariantDMStack I.stack I.isDM 1) x)
      (proper : dmFiniteTypeProperStacks.IsProperStack (OnBase I.stack))
      {U : Over (AlgSpace.ofScheme.obj S)}
      (π : StackOver.Hom (OnBase I.stack) (StackOver.ofAlgSpace U))
      (hc : coarseModuliSpaceDMStack (OnBase I.stack) I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left)
      (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
      (poly : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj U) ℂ))
      (word : Module.End (Localization (equivariantChowDenominators.{0} 1))
        (LocalizedEquivariantChow (trivialEquivariantDMStack I.stack I.isDM 1)))
      {fixed : Fixed R c}
      (_ : ComponentEvaluation E.sourceDescent hx proper π hc coeff poly word I.component
        I.isComponent fixed)
      {r : Request} {a : Tower r} {ψ : StackOver.Hom (OnBase a.X) R} {p : Part a fixed ψ}
      (endpoint : Split p)
      (A₂ : PrestableTheory F (sn+1) β₂)
      (ho : ∀ (T₁ : Scheme.{0}) (x : W.X.toSchPseudofunctor.obj (.mk (op T₁))),
        A₂.base.str ((A₂.p.app (.mk (op T₁))).toFunctor.obj x) = W.str x)
      {s₁ s₀ : ℕ}
      (J : BehrendFantechiConeWitness (E := A₂.theory.pot) hW A₂.theory.hB_dim
        (StackOver.Hom.mk' (𝒳 := W) (𝒴 := A₂.base) A₂.p ho) s₁ s₀)
      (e : StackOver.Hom (OnBase a.X) W) (_ : e.left.IsFiberwiseEquiv)
      (he : IsProperMorphismDMStacks a.hX hW e)
      (hk : a.k = (((sn+1 : ℕ) : ℤ) - 3) + s₀ - s₁)
      (_ : chowProperPushforward ℂ _ a.hX hW e he (rationalChowReindex hk a.V) =
        behrendFantechiVirtualClass hW A₂.theory.hB_dim
          (StackOver.Hom.mk' (𝒳 := W) (𝒴 := A₂.base) A₂.p ho) A₂.theory.pot J)
      (w : StackOver.Hom W (OnBase a.X)) (_ : cmp e w = 𝟙 (OnBase a.X).toOver)
      (k : StackOver.Hom (OnBase a.X) (OnBase CH)) (_ : cmp w k = 𝟙 W.toOver)
      (u : Fin 0 ↪ Fin sn) (σ : Fin m₀ → Fin sn)
      (βs : Fin 0 → IntegralSingularHomology 2 (ComplexPoint Y.over))
      (q : ∀ j, a.X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, βs j))
      (α : a.X.val ⟶ Degree(Y, m₀+1, β))
      (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S)
        ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
      (lift : ∀ (U₁ : Over S) j, MarkedMapObject Y.over.hom U₁.hom
        ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
      (_ : bigJFixed_isOrderedGluing i u σ β₂ βs β a.X
        (sliceMapOfStackOverHom (F := a.X) (H := CH) k) q α tag lift)
      (_ : (show IntegralSingularHomology 2 (ComplexPoint Y.over) from
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i) β₂) + ∑ j, βs j = β)
      (_ : ∀ i, (Finset.univ.filter fun a => σ a = i).card = 1)
      (_ : Nonempty (Cell((OnBase a.X).X, M.X; ψ.left.vcomp toM.left,
        real(a.X,Y,m₀+1,β,α).left))),
      endpoint.ClassInput := by
  refine fun {actS} {m} E hE {u₁ u₀} ranks {R} {toM} {c} I {x} hx proper {U} π hc coeff poly word
    {fixed} hev {r} {a} {ψ} {p} endpoint A₂ ho {s₁ s₀} J e ee he hk model w hew k hwk u σ βs q α
    tag lift glued eq free hα => ?_
  have cw := BigJAssembly.zeroInverseCell (Fs := a.X)
    (Hs := ⟨(degreeStableMapProperty F (sn+1) β₂).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (sn+1) β₂,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F (sn+1) β₂⟩) w k hwk
  obtain ⟨cw⟩ := cw
  have hg := bigJFixed_nocut_gluing i u σ β₂ βs β a.X _ q α tag lift glued eq free w cw
  obtain ⟨C₁⟩ := Stack.exists_prestableTheory Y (m₀+1) β
  have hmn : m₀ + 1 = sn + 1 := ((Stack.bigJFixedNocutGeometry_iff i C₁ A₂ _).mp (hg C₁ A₂)).1
  have hτ := BigJAssembly.zeroCentreCell (B := SchPseudofunctor.{0}) e.left w.left
    real(a.X,Y,m₀+1,β,α).left (ψ.left.vcomp toM.left) (congrArg Over.Hom.left hew) hα
  obtain rfl : sn = m₀ := (Nat.succ.inj hmn).symm
  exact BigJAssembly.zeroClassOfEvaluation Y F i hw V hV hfix b hb χ hχ hT hinst E hE ranks I hx
    proper π hc coeff poly word hev endpoint A₂ ho J e ee he hk model _ (fun B => hg B A₂) hτ

end HodgeAtoms
