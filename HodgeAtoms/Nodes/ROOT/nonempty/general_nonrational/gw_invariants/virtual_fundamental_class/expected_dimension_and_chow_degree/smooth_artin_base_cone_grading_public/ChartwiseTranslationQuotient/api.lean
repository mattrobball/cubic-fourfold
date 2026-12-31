module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Constructor for the chartwise translation quotient condition: the data of an
étale surjective representable atlas, finite locally free sheaves on it, and the
two fiberwise equivalences over the atlas assemble into the condition. -/
theorem chartwiseTranslationQuotient_of_exists {S : Scheme.{u}} {X Ecal G₁ : StackOver S}
    {toX : StackOver.Hom Ecal X} {proj : StackOver.Hom G₁ X}
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X.X)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (F₀ F₁ : FiniteLocallyFreeSheaf T) (δ : F₀ ⟶ F₁)
    (hAmb : ∃ e : StackOver.Hom (vectorBundleTranslationQuotient δ)
        ⟨twoFibreProductStack toX.left t,
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} toX.left t⟩,
      e.left.IsFiberwiseEquiv)
    (hBun : ∃ e : StackOver.Hom
        ⟨_, HodgeAtoms.schemeStackMap
          ((vectorBundleTranslationAction δ).2.X).hom⟩
        ⟨twoFibreProductStack proj.left t,
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} proj.left t⟩,
      e.left.IsFiberwiseEquiv) :
    ChartwiseTranslationQuotient X Ecal G₁ toX proj :=
  ⟨T, t, hEtale, hSurj, F₀, F₁, δ, hAmb, hBun⟩

/-- From the chartwise normal-cone condition, every relative cone embedding chart admits a
local subcone-to-ambient morphism together with an equivalence between the local subcone
total category and that of the chosen relative cone chart quotient. -/
theorem chartwiseNormalCone_nonempty_chart_identification
    {S : Scheme.{0}}
    {B : StackOver S}
    {X : StackOver S}
    {hB : IsAlgebraicStack B.X}
    {atlas : SmoothAtlas B.X.toSchPseudofunctor}
    {p : StackInGroupoids.Hom X.X B.X}
    {Ecal : StackOver S}
    {coneData : PresentationCompatibleClosedSubconeStack X Ecal.X}
    {G₁ : StackOver S}
    {quotient : StackOver.Hom G₁ Ecal}
    {proj : StackOver.Hom G₁ X}
    {N : StackInGroupoids.{0}}
    {projN : StackInGroupoids.Hom N X.X}
    {toAmbient : StackInGroupoids.Hom N Ecal.X}
    {toAmbientOver : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := N.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (toAmbient.vcomp coneData.p) projN}
    (h : ChartwiseNormalCone hB atlas p Ecal coneData G₁ quotient proj
      N projN toAmbient toAmbientOver)
    (W : RelativeConeEmbeddingChart p) :
    let toC : (coneData.subcone.toStackOver Ecal).X.toSchPseudofunctor ⟶
        X.X.toSchPseudofunctor :=
      (ClosedSubstack.inclusionOver Ecal coneData.subcone).left.vcomp coneData.p
    Nonempty (
      StackInGroupoids.Hom (twoFibreProductStack toC W.toSource)
          (twoFibreProductStack coneData.p W.toSource) ×
        ((twoFibreProductStack toC W.toSource).toSchPseudofunctor.CoGrothendieck ≌
          (chosenRelativeConeChartQuotient hB atlas W).CoGrothendieck)) := by
  obtain ⟨_, hW⟩ := h
  obtain ⟨_, _, _, _, cW, _, _, _, subconeEquivalence, _, _⟩ := hW W
  exact ⟨⟨cW, subconeEquivalence⟩⟩

end HodgeAtoms.Stack
