module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
public import HodgeAtoms.Nodes.def.stack_layer.of_alg_space
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

/-!
# Étale cancellation along a section

If `RU` and `RV` are étale over a scheme `T`, a map `ψ : RU ⟶ RV` over `T` and a section
`σ : T ⟶ RV` have a fibre product étale over `T`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- A morphism `h_Y ⟶ W` from a scheme to an algebraic space that is representable by schemes
with étale base changes induces a morphism of stacks that is representable by algebraic spaces
with étale projections. -/
theorem isRepresentableEtale_of_presheaf {Y : Scheme.{u}} {W : AlgSpace.{u}}
    (a : yoneda.obj Y ⟶ W.obj) (ha : MorphismProperty.presheaf @Etale a) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (show (ofAlgSpace (AlgSpace.ofScheme.obj Y)).toSchPseudofunctor ⟶
          (ofAlgSpace W).toSchPseudofunctor from
        HodgeAtoms.Stack.ofPresheafHom a) := by
  refine ⟨fun T => (ofAlgSpace (AlgSpace.ofScheme.obj Y)).isGroupoid T,
    fun T => (ofAlgSpace W).isGroupoid T, fun T t => ?_⟩
  let τ : yoneda.obj T ⟶ W.obj := homOfStrongTrans t
  have hpb := ha.rep.isPullback' τ
  have hE : Etale (ha.rep.snd τ) := ha.property_snd τ
  obtain ⟨R, e, hb⟩ := exists_spaceRep_toBase_eq (X := AlgSpace.ofScheme.obj Y) (Y := W)
    (m := HodgeAtoms.Stack.ofPresheafHom a) (t := t)
    (IsAlgebraicSpace.yoneda_obj (ha.rep.pullback τ)) hpb
  refine ⟨R, ?_⟩
  have key : ∀ {S : SchemePresheaf.{u}} (e : S = yoneda.obj (ha.rep.pullback τ)),
      HoldsViaSome @Etale (eqToHom e ≫ yoneda.map (ha.rep.snd τ)) := by
    rintro S rfl
    rw [eqToHom_refl, Category.id_comp]
    exact (holdsViaSome_etale_iff_scheme_etale_component _).2 hE
  rw [hb]
  exact key e


end HodgeAtoms.Stack
