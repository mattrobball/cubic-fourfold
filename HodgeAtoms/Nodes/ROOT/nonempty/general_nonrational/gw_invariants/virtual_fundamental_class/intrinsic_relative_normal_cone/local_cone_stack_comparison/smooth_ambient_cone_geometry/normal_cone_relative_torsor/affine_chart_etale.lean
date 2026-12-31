module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local instance affineOpenStrongTransHomCategory {X Y : SchPseudofunctor.{0}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

/-- Associator isomorphism for vertical composition of strong transformations
between pseudofunctors on schemes. -/
def affineChartStrongTransAssociator {F G H K : SchPseudofunctor.{0}}
    (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K) :
    (f ≫ g) ≫ h ≅ f ≫ (g ≫ h) :=
  Bicategory.associator f g h

/-- Left whiskering by a strong transformation of an isomorphism of strong
transformations between pseudofunctors on schemes. -/
def affineChartStrongTransWhiskerLeft {F G H : SchPseudofunctor.{0}}
    (f : F ⟶ G) {g h : G ⟶ H} (e : g ≅ h) : f ≫ g ≅ f ≫ h :=
  Bicategory.whiskerLeftIso f e

/-- Given a map `q : P' ⟶ P` and affine opens `V` of `P`, `Q` of `P'` with
`Q ≤ q ⁻¹ᵁ V`, the open immersion `Q ↪ q ⁻¹ᵁ V` gives a morphism of stacks
`h_Q ⟶ h_{P'} ×_{h_P} h_V` whose two projections are the maps induced by
`Q ↪ P'` and `q|_Q : Q ⟶ V`, and which is representable with étale
projections on some étale presentation. -/
theorem affineOpen_etaleChart
    {P P' : Scheme.{0}} (q : P' ⟶ P) (V : P.affineOpens) (Q : P'.affineOpens)
    (hVQ : Q.1 ≤ q ⁻¹ᵁ V.1) :
    ∃ (chart : StackInGroupoids.Hom (schemeStack Q.1.toScheme)
        (twoFibreProductStack (schemeStackMap q) (schemeStackMap V.1.ι))),
      IsRepresentableWith (HoldsViaSome @Etale) chart ∧
      Nonempty (chart ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} (schemeStackMap q)
        (schemeStackMap V.1.ι) ≅ schemeStackMap Q.1.ι) ∧
      Nonempty (chart ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} (schemeStackMap q)
        (schemeStackMap V.1.ι) ≅ schemeStackMap (q.resLE V.1 Q.1 hVQ)) := by
  let T : P'.Opens := q ⁻¹ᵁ V.1
  let f₁ : T.toScheme ⟶ P' := T.ι
  let f₂ : T.toScheme ⟶ V.1.toScheme := q.resLE V.1 T le_rfl
  let j : Q.1.toScheme ⟶ T.toScheme := P'.homOfLE hVQ
  have hpb : IsPullback f₁ f₂ q V.1.ι :=
    (AlgebraicGeometry.Scheme.Hom.isPullback_resLE_of_eq q V.1 (V := T) rfl).flip
  have hcart : IsTwoCartesian (schemeStackMap f₁) (schemeStackMap f₂)
      (schemeStackMap q) (schemeStackMap V.1.ι) :=
    HodgeAtoms.Stack.schemePullbackIsTwoCartesian hpb
  obtain ⟨cell, hcell⟩ := HodgeAtoms.Stack.IsTwoCartesian.exists_lift_isEquivalence hcart
  let H : SchPseudofunctor.{0} :=
    TauCeti.Stack.twoFiberProduct (schemeStackMap q) (schemeStackMap V.1.ι)
  let chartT : (schemeStack T.toScheme).toSchPseudofunctor ⟶ H :=
    TauCeti.Stack.twoFiberProduct.lift.{1, 0} (schemeStackMap q)
      (schemeStackMap V.1.ι) (schemeStackMap f₁) (schemeStackMap f₂) cell
  haveI : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ, (chartT.app a).toFunctor.IsEquivalence :=
    fun ⟨b⟩ => hcell b
  let chart0 : (schemeStack Q.1.toScheme).toSchPseudofunctor ⟶ H :=
    (schemeStackMap j).vcomp chartT
  have hrep0 : IsRepresentableWith (HoldsViaSome @Etale) chart0 := by
    have hj : IsOpenImmersion j := inferInstance
    have h1 : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap j) :=
      @HodgeAtoms.Stack.schemeStackMap_openImmersion_representableEtale
        Q.1.toScheme T.toScheme j hj
    have h2 := (HodgeAtoms.Stack.isRepresentableWith_vcomp_equivalence_hom_iff
      (HoldsViaSome @Etale)
      (CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence chartT)
      (schemeStackMap j)).mp h1
    simpa [chart0] using h2
  have hjf₂ : j ≫ f₂ = q.resLE V.1 Q.1 hVQ := by
    apply (cancel_mono V.1.ι).mp
    calc
      (j ≫ f₂) ≫ V.1.ι = j ≫ (f₂ ≫ V.1.ι) := Category.assoc _ _ _
      _ = j ≫ (T.ι ≫ q) := by
        rw [show f₂ ≫ V.1.ι = T.ι ≫ q from
          AlgebraicGeometry.Scheme.Hom.resLE_comp_ι (f := q) (U := V.1) (V := T) le_rfl]
      _ = (j ≫ T.ι) ≫ q := (Category.assoc _ _ _).symm
      _ = Q.1.ι ≫ q := by rw [AlgebraicGeometry.Scheme.homOfLE_ι P' hVQ]
      _ = (q.resLE V.1 Q.1 hVQ) ≫ V.1.ι :=
        (AlgebraicGeometry.Scheme.Hom.resLE_comp_ι (f := q) (U := V.1) (V := Q.1) hVQ).symm
  let fstH : H ⟶ (schemeStack P').toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} (schemeStackMap q)
      (schemeStackMap V.1.ι)
  have hfst0 : Nonempty (chart0 ≫ fstH ≅ schemeStackMap Q.1.ι) := by
    let e1 : ((schemeStackMap j).vcomp chartT) ≫ fstH ≅
        (schemeStackMap j) ≫ (chartT ≫ fstH) :=
      affineChartStrongTransAssociator (schemeStackMap j) chartT fstH
    let e2 : (schemeStackMap j) ≫ (chartT ≫ fstH) ≅
        (schemeStackMap j) ≫ (schemeStackMap f₁) :=
      affineChartStrongTransWhiskerLeft (schemeStackMap j)
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} (schemeStackMap q)
          (schemeStackMap V.1.ι) (schemeStackMap f₁) (schemeStackMap f₂) cell)
    let e3 :
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap j) (schemeStackMap f₁) :
          Pseudofunctor.StrongTrans
            (schemeStack Q.1.toScheme).toSchPseudofunctor
            (schemeStack P').toSchPseudofunctor) ≅
        (schemeStackMap Q.1.ι :
          Pseudofunctor.StrongTrans
            (schemeStack Q.1.toScheme).toSchPseudofunctor
            (schemeStack P').toSchPseudofunctor) := by
      refine eqToIso ?_
      exact (HodgeAtoms.Stack.schemeStackMap_comp_eq j f₁).symm.trans
        (congrArg schemeStackMap (AlgebraicGeometry.Scheme.homOfLE_ι P' hVQ))
    exact ⟨e1 ≪≫ e2 ≪≫ e3⟩
  let sndH : H ⟶ (schemeStack V.1.toScheme).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} (schemeStackMap q)
      (schemeStackMap V.1.ι)
  have hsnd0 : Nonempty (chart0 ≫ sndH ≅ schemeStackMap (q.resLE V.1 Q.1 hVQ)) := by
    let e1 : ((schemeStackMap j).vcomp chartT) ≫ sndH ≅
        (schemeStackMap j) ≫ (chartT ≫ sndH) :=
      affineChartStrongTransAssociator (schemeStackMap j) chartT sndH
    let e2 : (schemeStackMap j) ≫ (chartT ≫ sndH) ≅
        (schemeStackMap j) ≫ (schemeStackMap f₂) :=
      affineChartStrongTransWhiskerLeft (schemeStackMap j)
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} (schemeStackMap q)
          (schemeStackMap V.1.ι) (schemeStackMap f₁) (schemeStackMap f₂) cell)
    let e3 :
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap j) (schemeStackMap f₂) :
          Pseudofunctor.StrongTrans
            (schemeStack Q.1.toScheme).toSchPseudofunctor
            (schemeStack V.1.toScheme).toSchPseudofunctor) ≅
        (schemeStackMap (q.resLE V.1 Q.1 hVQ) :
          Pseudofunctor.StrongTrans
            (schemeStack Q.1.toScheme).toSchPseudofunctor
            (schemeStack V.1.toScheme).toSchPseudofunctor) := by
      refine eqToIso ?_
      exact (HodgeAtoms.Stack.schemeStackMap_comp_eq j f₂).symm.trans
        (congrArg schemeStackMap hjf₂)
    exact ⟨e1 ≪≫ e2 ≪≫ e3⟩
  let chart : StackInGroupoids.Hom (schemeStack Q.1.toScheme)
      (twoFibreProductStack (schemeStackMap q) (schemeStackMap V.1.ι)) := chart0
  refine ⟨chart, ?_, ?_, ?_⟩
  · change IsRepresentableWith (HoldsViaSome @Etale) chart0
    exact hrep0
  · change Nonempty (chart0 ≫ fstH ≅ schemeStackMap Q.1.ι)
    exact hfst0
  · change Nonempty (chart0 ≫ sndH ≅ schemeStackMap (q.resLE V.1 Q.1 hVQ))
    exact hsnd0

end HodgeAtoms.Stack
