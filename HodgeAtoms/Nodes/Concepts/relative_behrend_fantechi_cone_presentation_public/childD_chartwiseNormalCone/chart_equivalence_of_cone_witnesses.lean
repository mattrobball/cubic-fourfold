module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.graded_cone_chart_identification.api
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childD_chartwiseNormalCone.realized_chart_equivalence
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childD_chartwiseNormalCone.subcone_equiv_of_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.cone_consequences
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart_fields
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.presentation_compatible_closed_subcone_stack
public import HodgeAtoms.Nodes.def.stack_finite_locally_free_module
public import HodgeAtoms.Nodes.def.algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data

/-!
# Charts from the realized obstruction-arrow witnesses

The two lemmas proved here are the last geometric inputs for the chartwise normal-cone
condition from a realized obstruction arrow, stated for a general base scheme and a general
slice model: they take the witnesses extracted from the realization by hand and produce, for
every relative cone embedding chart `W` of `p : X ⟶ B`, an equivalence between the total
categories of `C ×_X U` and of the chosen relative cone chart quotient `Q_W`, commuting with
the projections to `Over W.U`; and the projection compatibility of the quotient map of a
Behrend–Fantechi quotient part over a cone over its ambient. No derived categories, Picard
stacks or obstruction-theory data occur.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Isomorphism in the category of 2-cells of the pseudofunctor bicategory, with the
instance written out explicitly: instance synthesis cannot find `StrongTrans.homCategory`
on its own. -/
local notation:50 a:50 " ≅[" FF ", " GG "] " b:50 =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := FF) (G := GG)) a b

/-- The quotient map of a Behrend–Fantechi quotient part, composed with the projection of a
presentation-compatible closed subcone over its ambient, is 2-isomorphic to the bundle
projection over `X`. The argument is the three lines of `quotientPart_coneProjectionAgreement`,
without the separatedness and finite-type hypotheses, which they do not use. -/
theorem exists_quotient_left_comp_coneProjection_of_isDeligneMumford
    {S : Scheme.{0}} {X : StackOver S} (hX : IsDeligneMumford X.X)
    {M₀ M₁ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier} {r₁ : ℕ}
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX M₀ M₁ δ V₁)
    (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X)
    (hp : cone.p = Q.ambientProj) :
    Nonempty ((Q.quotient.left ≫ cone.p :
      Q.bundle.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ Q.projection.left) := by
  rw [hp]
  obtain ⟨i⟩ := (nonempty_iso_comp_left_bundleEq Q.bundleEq Q.quotient
    Q.ambientProj V₁.proj).mp ⟨Q.quotientTriangle⟩
  exact ⟨i.trans (eqToIso (bundleEq_symm_transported_left Q.bundleEq Q.projection
    V₁.proj (congrArg (fun π => π.left) Q.projectionEq)))⟩

/-- From the witnesses extracted from a realization of the obstruction arrow (the intrinsic
cone package over the slice model, an equivalence from it to the inverse image of the ambient
equivalence, and the graded cone chart identification over the ambient of the marked cone),
every relative cone embedding chart `W` of `p : X ⟶ B` admits an equivalence of total
categories between `C ×_X U` and the chosen relative cone chart quotient `Q_W`, commuting with
the projections to `Over W.U`. -/
theorem exists_chart_equivalence_of_cone_witnesses
    {S : Scheme.{0}} {X B : StackOver S}
    (hX : IsDeligneMumford X.X) (hB : IsAlgebraicStack B.X) (p : StackOver.Hom X B)
    {r₁ : ℕ} (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX M₀ M₁ δ V₁)
    (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X)
    (M : StackOver S)
    (e : Bicategory.Equivalence M.X.toSchPseudofunctor X.X.toSchPseudofunctor)
    (overBase : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.X.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (e.inv ≫ M.toBase) X.toBase)
    (a : SmoothAtlas B.X.toSchPseudofunctor)
    {Ecal : StackInGroupoids.{0}} (image : PresentationCompatibleClosedSubconeStack M Ecal)
    (K : StackInGroupoids.{0}) (πK : StackInGroupoids.Hom K M.X)
    (chartModel : CotangentNormalSheafCharts (e.hom ≫ p.left) M.toBase)
    (loc : RelativeConeLocalInclusions chartModel)
    (hAtlas : chartModel.targetAtlas = a)
    (ι : StackInGroupoids.Hom K chartModel.normal)
    (act : HodgeAtoms.Cones.PointedContractingA1Action M.X K πK M.toBase)
    (hdesc : realizesIntrinsicConeDescent.{0, 0} chartModel loc πK ι act)
    (κ : Bicategory.Equivalence K.toSchPseudofunctor
      image.subcone.toStack.toSchPseudofunctor)
    (hκproj : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := K.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
      ((κ.hom ≫
        (ClosedSubstack.inclusionOver ⟨Ecal, image.p.vcomp M.toBase⟩ image.subcone).left)
        ≫ image.p) πK))
    (chart : (t : StackInGroupoids.Hom V₁.total Ecal) →
      @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := V₁.total.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
        (t.vcomp image.p) (V₁.proj.vcomp e.inv) → Prop)
    (hExtra : HasGradedConeChartIdentification e.inv overBase cone image V₁.proj
      (Q.bundleEq ▸ Q.quotient).left chart) :
    ∀ W : RelativeConeEmbeddingChart p.left,
      ∃ e' : (twoFibreProductStack
          ((ClosedSubstack.inclusionOver Q.ambient cone.subcone).left.vcomp cone.p)
          W.toSource).toSchPseudofunctor.CoGrothendieck ≌
          (chosenRelativeConeChartQuotient hB a W).CoGrothendieck,
        Nonempty (e'.functor ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅
          Pseudofunctor.CoGrothendieck.map
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
              ((ClosedSubstack.inclusionOver Q.ambient cone.subcone).left.vcomp cone.p)
              W.toSource) ⋙
            { obj := fun x => Over.mk (pt (yoneda.obj W.U) x.fiber)
              map := fun f => Over.homMk f.base (hom_eq (yoneda.obj W.U) f.fiber).symm
              map_id := fun _ => Over.OverMorphism.ext rfl
              map_comp := fun _ _ => Over.OverMorphism.ext rfl }) := by
  intro W
  letI : cone.subcone.objects.IsClosedUnderMapObj := cone.subcone.isClosedUnderMapObj
  letI : image.subcone.objects.IsClosedUnderMapObj := image.subcone.isClosedUnderMapObj
  have hbridgeI :
      (ClosedSubstack.inclusionOver ⟨Ecal, image.p.vcomp M.toBase⟩ image.subcone).left
        = (Pseudofunctor.ObjectProperty.ι image.subcone.objects) := rfl
  have hbridgeQ :
      (ClosedSubstack.inclusionOver Q.ambient cone.subcone).left
        = (Pseudofunctor.ObjectProperty.ι cone.subcone.objects) := rfl
  obtain ⟨w, graded, -, hinv, hcell, -⟩ := HasGradedConeChartIdentification.unpack hExtra
  obtain ⟨hcell⟩ := hcell
  obtain ⟨hκproj⟩ := hκproj
  have hκp : ((κ.hom ≫
        (ClosedSubstack.inclusionOver ⟨Ecal, image.p.vcomp M.toBase⟩ image.subcone).left)
        ≫ image.p) ≅[K.toSchPseudofunctor, M.X.toSchPseudofunctor] πK := hκproj
  have hCounit : (κ.inv ≫ κ.hom) ≅[image.subcone.toStack.toSchPseudofunctor,
        image.subcone.toStack.toSchPseudofunctor] 𝟙 _ := κ.counit
  have hκpI : ((κ.hom ≫ (Pseudofunctor.ObjectProperty.ι image.subcone.objects)) ≫ image.p)
      ≅[K.toSchPseudofunctor, M.X.toSchPseudofunctor] πK := by
    rw [← hbridgeI]
    exact hκp
  obtain ⟨l, hl_equiv, hleq⟩ :=
    exists_fiberwiseEquiv_of_inverseImage_eq w cone.subcone image.subcone hinv
  have hleq' : (l.vcomp (Pseudofunctor.ObjectProperty.ι image.subcone.objects) :
      cone.subcone.toStack.toSchPseudofunctor ⟶ Ecal.toSchPseudofunctor) =
      Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.ObjectProperty.ι cone.subcone.objects) w.hom := hleq
  have hs : StackInGroupoids.Hom.IsFiberwiseEquiv (X := cone.subcone.toStack) (Y := K)
      (l.vcomp κ.inv) :=
    StackInGroupoids.Hom.IsFiberwiseEquiv.comp hl_equiv
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff
        (X := image.subcone.toStack) (Y := K) κ.inv).mpr
        fun T => bicategoryEquivalence_app_isEquivalence κ.symm ⟨op T⟩)
  have hl : (l.vcomp (Pseudofunctor.ObjectProperty.ι image.subcone.objects))
      ≅[cone.subcone.toStack.toSchPseudofunctor, Ecal.toSchPseudofunctor]
      (Pseudofunctor.ObjectProperty.ι cone.subcone.objects).vcomp w.hom := by
    rw [hleq']
  have w_image_iso :
      (w.hom.vcomp image.p) ≅[Q.ambient.X.toSchPseudofunctor, M.X.toSchPseudofunctor]
        (cone.p.vcomp e.inv) := by
    calc w.hom.vcomp image.p
        ≅[Q.ambient.X.toSchPseudofunctor, M.X.toSchPseudofunctor]
          (graded.φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} image.p
            e.inv)).vcomp image.p :=
          Bicategory.whiskerRightIso hcell.symm image.p
      _ ≅[Q.ambient.X.toSchPseudofunctor, M.X.toSchPseudofunctor]
          graded.φ.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} image.p
            e.inv).vcomp image.p) :=
          α_ graded.φ _ image.p
      _ ≅[Q.ambient.X.toSchPseudofunctor, M.X.toSchPseudofunctor]
          graded.φ.vcomp ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} image.p
            e.inv).vcomp e.inv) :=
          Bicategory.whiskerLeftIso graded.φ (twoFibreProductComm image.p e.inv)
      _ ≅[Q.ambient.X.toSchPseudofunctor, M.X.toSchPseudofunctor]
          (graded.φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} image.p
            e.inv)).vcomp e.inv :=
          (α_ graded.φ _ e.inv).symm
      _ ≅[Q.ambient.X.toSchPseudofunctor, M.X.toSchPseudofunctor]
          cone.p.vcomp e.inv :=
          Bicategory.whiskerRightIso graded.overX e.inv
  have hθ : ((l.vcomp κ.inv).vcomp πK) ≅[cone.subcone.toStack.toSchPseudofunctor,
        M.X.toSchPseudofunctor] (((ClosedSubstack.inclusionOver Q.ambient cone.subcone).left).vcomp cone.p).vcomp e.inv := by
    show (l ≫ κ.inv) ≫ πK ≅[cone.subcone.toStack.toSchPseudofunctor,
        M.X.toSchPseudofunctor] (((ClosedSubstack.inclusionOver Q.ambient cone.subcone).left).vcomp cone.p).vcomp e.inv
    calc (l ≫ κ.inv) ≫ πK
        ≅[cone.subcone.toStack.toSchPseudofunctor, M.X.toSchPseudofunctor]
          l ≫ (κ.inv ≫ πK) := by
            have h := α_ l κ.inv πK
            exact h
      _ ≅[cone.subcone.toStack.toSchPseudofunctor, M.X.toSchPseudofunctor]
          l ≫ (κ.inv ≫ ((κ.hom ≫ (Pseudofunctor.ObjectProperty.ι image.subcone.objects)) ≫ image.p)) := by
            have hinner := Bicategory.whiskerLeftIso κ.inv hκpI.symm
            have h := Bicategory.whiskerLeftIso l hinner
            exact h
      _ ≅[cone.subcone.toStack.toSchPseudofunctor, M.X.toSchPseudofunctor]
          l ≫ (κ.inv ≫ (κ.hom ≫ ((Pseudofunctor.ObjectProperty.ι image.subcone.objects) ≫ image.p))) := by
            have hinner := Bicategory.whiskerLeftIso κ.inv (α_ κ.hom (Pseudofunctor.ObjectProperty.ι image.subcone.objects) image.p)
            have h := Bicategory.whiskerLeftIso l hinner
            exact h
      _ ≅[cone.subcone.toStack.toSchPseudofunctor, M.X.toSchPseudofunctor]
          l ≫ ((κ.inv ≫ κ.hom) ≫ ((Pseudofunctor.ObjectProperty.ι image.subcone.objects) ≫ image.p)) := by
            have h := Bicategory.whiskerLeftIso l
              ((α_ κ.inv κ.hom ((Pseudofunctor.ObjectProperty.ι image.subcone.objects) ≫ image.p)).symm)
            exact h
      _ ≅[cone.subcone.toStack.toSchPseudofunctor, M.X.toSchPseudofunctor]
          l ≫ (𝟙 _ ≫ ((Pseudofunctor.ObjectProperty.ι image.subcone.objects) ≫ image.p)) := by
            have h := Bicategory.whiskerLeftIso l
              (Bicategory.whiskerRightIso hCounit ((Pseudofunctor.ObjectProperty.ι image.subcone.objects) ≫ image.p))
            exact h
      _ ≅[cone.subcone.toStack.toSchPseudofunctor, M.X.toSchPseudofunctor]
          l ≫ ((Pseudofunctor.ObjectProperty.ι image.subcone.objects) ≫ image.p) := by
            have h := Bicategory.whiskerLeftIso l
              (Bicategory.leftUnitor ((Pseudofunctor.ObjectProperty.ι image.subcone.objects) ≫ image.p))
            exact h
      _ ≅[cone.subcone.toStack.toSchPseudofunctor, M.X.toSchPseudofunctor]
          (l ≫ (Pseudofunctor.ObjectProperty.ι image.subcone.objects)) ≫ image.p := by
            have h := (α_ l (Pseudofunctor.ObjectProperty.ι image.subcone.objects) image.p).symm
            exact h
      _ ≅[cone.subcone.toStack.toSchPseudofunctor, M.X.toSchPseudofunctor]
          (l.vcomp (Pseudofunctor.ObjectProperty.ι image.subcone.objects)) ≫ image.p := Iso.refl _
      _ ≅[cone.subcone.toStack.toSchPseudofunctor, M.X.toSchPseudofunctor]
          (Pseudofunctor.ObjectProperty.ι cone.subcone.objects).vcomp w.hom ≫ image.p := by
            have h := Bicategory.whiskerRightIso hl image.p
            exact h
      _ ≅[cone.subcone.toStack.toSchPseudofunctor, M.X.toSchPseudofunctor]
          (Pseudofunctor.ObjectProperty.ι cone.subcone.objects) ≫ (w.hom ≫ image.p) := by
            have h := α_ (Pseudofunctor.ObjectProperty.ι cone.subcone.objects) w.hom image.p
            exact h
      _ ≅[cone.subcone.toStack.toSchPseudofunctor, M.X.toSchPseudofunctor]
          (Pseudofunctor.ObjectProperty.ι cone.subcone.objects) ≫ (cone.p ≫ e.inv) := by
            have hcompat : (w.hom ≫ image.p : Q.ambient.X.toSchPseudofunctor ⟶
                M.X.toSchPseudofunctor) ≅ (cone.p ≫ e.inv) := w_image_iso
            have h := Bicategory.whiskerLeftIso (Pseudofunctor.ObjectProperty.ι cone.subcone.objects) hcompat
            exact h
      _ ≅[cone.subcone.toStack.toSchPseudofunctor, M.X.toSchPseudofunctor]
          ((Pseudofunctor.ObjectProperty.ι cone.subcone.objects) ≫ cone.p) ≫ e.inv := by
            have h := (α_ (Pseudofunctor.ObjectProperty.ι cone.subcone.objects) cone.p e.inv).symm
            exact h
  exact exists_chart_equivalence_of_descent (A := cone.subcone.toStack) e hB p.left a
    (((ClosedSubstack.inclusionOver Q.ambient cone.subcone).left).vcomp cone.p) πK (l.vcomp κ.inv) hs hθ
    chartModel hAtlas loc ι act hdesc W

end HodgeAtoms.Stack
