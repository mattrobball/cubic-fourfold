module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_theta

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- A representable étale map between the stacks of two schemes comes from an étale map of schemes. -/
theorem etale_of_representableEtale_schemeStack {U T : Scheme.{u}}
    (s : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
    (hs : IsRepresentableWith (HoldsViaSome @Etale) s) :
    Etale (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T) s)) := by
  have h : s = HodgeAtoms.schemeStackMap
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T) s)) := by
    apply strongTrans_eq_of_pt
    intro V x
    have h : (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T) s).app (op V) x.down.as =
        x.down.as ≫ yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T) s) := by
      conv_lhs => rw [← yoneda.map_preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T) s)]
      rfl
    exact h
  exact etale_of_isRepresentableWith_etale_schemeStackMap _
    ((congrArg (fun k => IsRepresentableWith (HoldsViaSome @Etale) k) h).mp hs)

/-- A representable étale map of stacks is flat of pure relative dimension zero. -/
theorem flat_pure_zero_of_representableEtale {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f) :
    IsFlatMorphismDMStacks f ∧ IsPureRelativeDimensionDMStacks f 0 := by
  refine ⟨isFlatMorphismDMStacks_of_isRepresentableWith f (isRepresentableFlat_of_isRepresentableEtale hf),
    fun T t => ⟨?_, fun U p hpE _ => ?_⟩⟩
  · obtain ⟨R, _⟩ := hf.2.2 T t
    obtain ⟨U, a, hAtlas⟩ := R.isAlgebraicSpace.exists_etaleAtlas
    let π : EtalePresentation R.space := ⟨U, a, hAtlas⟩
    have hπ := etalePresentation_representable π
    let p : (schemeStack U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t) :=
      (Pseudofunctor.ofPresheafMap.{u + 1} π.a).vcomp R.bicategoricalEquivalence.hom
    refine ⟨U, p, ?_, ?_⟩
    · exact (isRepresentableWith_vcomp_equivalence_hom_iff
        (HoldsViaSome @Etale) R.bicategoricalEquivalence _).mp hπ.1
    · exact (isRepresentableWith_vcomp_equivalence_hom_iff
        (HoldsViaSome @Surjective) R.bicategoricalEquivalence _).mp hπ.2
  · have hsnd : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) :=
      isRepresentableWith_fst_of_isTwoCartesian
        (isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian f t)) hf
    have het : Etale (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)))) :=
      etale_of_representableEtale_schemeStack _ (compositionRepresentableEtale p
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) hpE hsnd)
    exact PureRelativeDimension.of_locallyQuasiFinite _

end HodgeAtoms.Stack
