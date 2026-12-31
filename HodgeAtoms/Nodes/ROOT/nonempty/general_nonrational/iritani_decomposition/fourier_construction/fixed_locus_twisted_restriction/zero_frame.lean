module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_centre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_marked
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_marked.api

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

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)

set_option linter.concreteInstances false in
/-- The class input of the case of no arm, from a marked degree frame, the zero geometry of
the tower and the ordered gluing with no arm. -/
theorem BigJAssembly.zeroClassOfFrame
    (Y F : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (hfix : IsTorusFixedComponent Y F i)
    (b : T' ⟶ T') (hb : TauCeti.GroupScheme.IsIsogeny b)
    (hT : IsSplitTorusOver T') [IsFiltered (TorusReparametrizations T')]
    [inst : ModObj (T').X Y.over]
    (hinst : inst = CategoryTheory.Mod.scalarRestriction (b ≫ chr ≫ cochr).hom.hom Y.over)
    (req : Request) {m₀ : ℕ} {total : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (e₀ : effectiveNumericalCurveClasses F.over.hom) (σ : Fin m₀ → Fin req.s)
    (d₁ : Fin req.s → effectiveNumericalCurveClasses Y.over.hom)
    {B : Type} {useC : B → Prop} {valC : B → Laur}
    (fr : DegreeFrame Y hT F i m₀ total e₀ σ d₁ B useC valC)
    (hχ : b ≫ chr = TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) fr.χ)
    {N : ℕ} (basis : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (z : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (idx₀ : Fin m₀ → Fin N) (k₀ : Fin (m₀+1) → ℕ)
    (hm : fr.IsMarked basis z idx₀ k₀)
    (β₂ : IntegralSingularHomology 2 (ComplexPoint F.over))
    (src₀ : Fin (req.s+1) → Polynomial (CohomologyRing F))
    (inv : ℕ) (ζ : ULift.{0} (Fin 1) →₀ ℤ) (coeffZ : Λ →+* Laur)
    (target : StackOver S)
    (proj : StackOver.Hom target
      (let s := req.s;
        let H : FppfSliceStack S := ⟨(degreeStableMapProperty F (s+1) β₂).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (s+1) β₂,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} F (s+1) β₂⟩
        OnBase H))
    (a : Tower req) (ee : StackOver.Hom (OnBase a.X) target)
    (geomZ : ZeroGeometry req F V β₂ src₀ inv ζ coeffZ target proj a ee)
    (ψ : StackOver.Hom (OnBase a.X) fr.R.stackOver)
    (u : Fin 0 ↪ Fin req.s)
    (βs : Fin 0 → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (q : ∀ j, a.X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, βs j))
    (α : a.X.val ⟶ Degree(Y, m₀+1, total))
    (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S)
      ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
    (lift : ∀ (U₁ : Over S) j, MarkedMapObject Y.over.hom U₁.hom
      ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
    (glued : bigJFixed_isOrderedGluing i u σ β₂ βs total a.X
      (sliceMapOfStackOverHom (F := a.X)
        (H := ⟨(degreeStableMapProperty F (req.s+1) β₂).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (req.s+1) β₂,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} F (req.s+1) β₂⟩) (cmp ee proj))
      q α tag lift)
    (eq : (show IntegralSingularHomology 2 (ComplexPoint Y.over) from
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i) β₂) + ∑ j, βs j = total)
    (free : ∀ i, (Finset.univ.filter fun a => σ a = i).card = 1)
    (hα : Nonempty (Cell((OnBase a.X).X,
      (stableMapEquivariantChowStack Y T' hT (m₀+1) total (𝟙 T')).toStackOver.X;
      ψ.left.vcomp fr.R.toOriginalOver.left, real(a.X,Y,m₀+1,total,α).left)))
    (c : B) (g : _) (p : Part a (fr.f c g) ψ) (endpoint : Split p) :
    endpoint.ClassInput := by
  have zc := BigJAssembly.zeroCentre req F V β₂ src₀ inv ζ coeffZ target proj a ee geomZ
  refine zc.elim fun A zc => ?_
  refine zc.elim fun ho zc => ?_
  refine zc.elim fun s₁ zc => ?_
  refine zc.elim fun s₀ zc => ?_
  refine zc.elim fun J zc => ?_
  refine zc.elim fun e zc => ?_
  refine zc.elim fun he zc => ?_
  refine zc.elim fun hk zc => ?_
  refine zc.elim fun w zc => ?_
  have hfe := zc.1
  have hew := zc.2.2.1
  have hwk := zc.2.2.2.1
  have model := zc.2.2.2.2
  clear zc
  have y := (DegreeFrame.isMarked_iff fr basis z idx₀ k₀).mp hm
  have y := y.2
  have y := y.2
  refine y.elim fun actS y => ?_
  refine y.elim fun _hactS y => ?_
  refine y.elim fun m y => ?_
  refine y.elim fun E y => ?_
  refine y.elim fun r₁ y => ?_
  refine y.elim fun r₀ y => ?_
  have hE := y.1
  have ranks := y.2.1
  have y := y.2.2
  have y := y.2
  refine y.elim fun x y => ?_
  refine y.elim fun hx y => ?_
  refine y.elim fun summand y => ?_
  have y := y.2
  have y := y c
  refine y.elim fun proper y => ?_
  refine y.elim fun U y => ?_
  refine y.elim fun π y => ?_
  refine y.elim fun hc y => ?_
  refine y.elim fun hequiv y => ?_
  have hev := y.2 g
  exact BigJAssembly.zeroClassOfGluing Y F i hw V hV hfix b hb fr.χ hχ hT hinst E hE ranks
    (fr.I (fr.num c)) (hx (fr.num c)) proper π hc fr.coeff _ _ hev endpoint A ho J e hfe he hk
    model w hew (cmp ee proj) hwk u σ βs q α tag lift glued eq free hα

end HodgeAtoms
