module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_marked.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open Finset
open scoped Classical

open AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

local notation "Laur" => LaurentPolynomial ℂ
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


/-- Obtain the actual marked localization data before making any choice
of matching model or a common refinement of the characters. -/
theorem frameOfShape :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
      ∀ {N : ℕ} (basis : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
        (z : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
        (m₀ : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
        {s₀ : ℕ} (e₀ : effectiveNumericalCurveClasses F₀.over.hom) (σ₀ : Fin m₀ → Fin s₀)
        (d₁ : Fin s₀ → effectiveNumericalCurveClasses Y.over.hom)
        (idx₀ : Fin m₀ → Fin N) (k₀ : Fin (m₀+1) → ℕ),
    ∀ (B : Type) (useC : B → Prop) (valC : B → Laur),
    bigJFixed_shapeComponents Y F₀ i₀ basis z m₀ β e₀ σ₀ d₁ idx₀ k₀ B useC valC →
    let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI := (torusReparametrizations_isFiltered hT).1
    ∃ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    ∃ fr : DegreeFrame Y hT F₀ i₀ m₀ β e₀ σ₀ d₁ B useC valC,
      b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ)) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) fr.χ ∧
      fr.IsMarked basis z idx₀ k₀ := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix N basis z m₀ β s₀ e₀ σ₀ d₁ idx₀ k₀ B useC valC data hT
  let := (torusReparametrizations_isFiltered hT).1
  refine fixedSide Y F₀ i₀ hfix basis z m₀ β e₀ σ₀ d₁ idx₀ k₀ B useC valC data ?_
  intro b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro X M act₀ base hS hGX hGS
  let := (torusReparametrizations_isFiltered hT).1
  intro R hR ff stage eq actS ha m E r₁ r₀ hE hr v hv C fin I F x L coeff χ hx hL hχ hcoeff
    summand cap eqv hval pt q₀ g geom selected zero pick
  refine pick.elim fun f h => ?_
  have inc : ∀ a g, (f a g).Z = OnBase (I (eqv a)).stack ∧ HEq (f a g).ι (I (eqv a)).component := by
    intro a hgeom
    obtain ⟨proper,U,π,hc,he,hs,full⟩ := h.2 a
    exact (full hgeom).inclusion
  let fr : DegreeFrame Y hT F₀ i₀ m₀ β e₀ σ₀ d₁ B useC valC :=
    ⟨R,hR,I,L,hL,coeff,χ,hcoeff,eqv,selected,zero,f,h.1,inc⟩
  refine ⟨b,fr,hχ,?_⟩
  apply (fr.isMarked_iff basis z idx₀ k₀).mpr
  exact ⟨ff,eq,actS,ha,m,E,r₁,r₀,hE,hr,hv,x,hx,summand,hval,h.2⟩

end HodgeAtoms.BigJAssembly
