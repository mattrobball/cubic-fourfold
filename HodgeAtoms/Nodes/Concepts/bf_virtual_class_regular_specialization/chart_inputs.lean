module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.transported_cone

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_orders

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frames
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.change_flat

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_cover
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_local
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack Order Opposite

attribute [local instance] smallEtaleHasDerivedCategory

theorem regularSpecialization_chartInputs
    {K : Type} [Field K]
    {X B T' T : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ c : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (t : StackOver.Hom B T) (i : StackOver.Hom T' T)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (p' : StackOver.Hom
      (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t)
        i)
      (StackOver.twoFibreProduct t i))
    (e : ((StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).left ≫
        p.left : (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).X.toSchPseudofunctor ⟶
        B.X.toSchPseudofunctor) ≅
      p'.left ≫ (StackOver.twoFibreProductFst t i).left)
    (cartesian : IsObstructionBaseChangeSquare p p'
      (StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i)
      (StackOver.twoFibreProductFst t i) e) :
    let test : StackOver.Hom X T := @CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t
    let X' := StackOver.twoFibreProduct test i
    let B' := StackOver.twoFibreProduct t i
    let g : StackOver.Hom X' X := StackOver.twoFibreProductFst test i
    let j : StackOver.Hom B' B := StackOver.twoFibreProductFst t i
    ∀ (Q : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
      (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale hE.M₁) ≅ Q.neg.dual),
      IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.lift.{1, 0} p.left j.left g.left p'.left e) ∧
      IsRepresentableWith (HoldsViaSome (⊤ : MorphismProperty Scheme.{0})) j.left ∧
      ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
        ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
          ∃ (W : RelativeConeEmbeddingChart p.left) (n : ℕ)
            (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
            (s : Fin n → hE.M₁.carrier.val.obj (op W.point)),
            IsConormalFrame hX.1 hB.1 E.presentation Q.differential
              (Q.iso.hom ≫ E.morphism) hE.M₁ b₁ W w s ∧ Nonempty (restrictPoint x f ⟶ W.point) := by
  intro test X' B' g j Q b₁
  obtain ⟨sq, ha, hf, hs, hc⟩ := cartesian
  refine ⟨isRepresentableEtale_lift_of_square p.left j.left g.left p'.left e sq ha hf hs hc, ?_, ?_⟩
  · have hci := ((isStackRegularClosedImmersionOfCodimension_iff c i.left).mp hi).1
    have hr := twoFibreProductFst_isRepresentableWith t.left i.left
      ((isClosedImmersion_iff_isRepresentableWith i.left).mp hci)
    refine ⟨hr.1, hr.2.1, fun U u => ?_⟩
    obtain ⟨A, _⟩ := hr.2.2 U u
    obtain ⟨V, v, hv⟩ := A.isAlgebraicSpace.exists_etaleAtlas
    exact ⟨A, (holdsViaSome_iff_exists _).mpr ⟨⟨V, v, hv⟩, trivial⟩⟩
  · exact fun x => exists_isConormalFrame hX.1 hB.1
      (fun T t => ((sliceModel_baseChange p.left (Over.w p) hX.1 hX.2.2 hB.1).1 T t).2)
      E.presentation Q E.morphism hE.M₁ b₁ x

end HodgeAtoms.Stack
