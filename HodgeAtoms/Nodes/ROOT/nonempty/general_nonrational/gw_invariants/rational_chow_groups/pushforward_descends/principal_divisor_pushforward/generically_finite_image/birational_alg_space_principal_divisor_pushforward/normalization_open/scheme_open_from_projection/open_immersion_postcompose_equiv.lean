module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Postcomposing a representable open immersion with a fibrewise equivalence preserves the
representable open immersion property. -/
@[blueprint "birational_alg_space.scheme_open_from_projection.open_immersion_postcompose_equiv"]
theorem representableOpenImmersion_vcomp_of_isFiberwiseEquiv_right
    {A V Y : StackInGroupoids.{u}} (j : StackInGroupoids.Hom A V)
    (hj : representableOpenImmersion V.toSchPseudofunctor A.toSchPseudofunctor j)
    (k : StackInGroupoids.Hom V Y) (hk : k.IsFiberwiseEquiv) :
    representableOpenImmersion Y.toSchPseudofunctor A.toSchPseudofunctor (j.vcomp k) := by
  refine (representableOpenImmersion_iff (j.vcomp k)).mpr ?_
  have hf : IsRepresentableWith
      (fun Z _ q => ∃ (U : Scheme.{u}) (e : Z ≅ yoneda.obj U),
        IsOpenImmersion (yoneda.preimage (e.inv ≫ q)))
      (F := A.toSchPseudofunctor) (G := V.toSchPseudofunctor) j :=
    (representableOpenImmersion_iff j).mp hj
  have hg : IsRepresentableWith
      (fun Z _ q => ∃ (U : Scheme.{u}) (e : Z ≅ yoneda.obj U),
        IsOpenImmersion (yoneda.preimage (e.inv ≫ q)))
      (F := V.toSchPseudofunctor) (G := Y.toSchPseudofunctor) k :=
    IsRepresentableWith.of_fiberwiseEquiv k hk _
      (fun S => ⟨S, Iso.refl _, by
        simpa using (inferInstance : IsOpenImmersion (𝟙 S))⟩)
  refine ⟨A.isGroupoid, Y.isGroupoid, fun T t => ?_⟩
  obtain ⟨R, hPR⟩ := hg.2.2 T t
  obtain ⟨Q, φ, hQtoBase, hQpull⟩ := spaceRep_vcomp_of_representable j k t hf R
  obtain ⟨U, e, he⟩ := hPR
  obtain ⟨W, a, qW, hpull, hPW⟩ := hQpull U e.inv
  obtain ⟨U', e', he'⟩ := hPW
  have ha : IsIso a := by
    refine ⟨hpull.lift (𝟙 Q.space) (φ ≫ e.hom) ?_, ?_, ?_⟩
    · simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · apply hpull.hom_ext
      · simp [Category.assoc]
      · simp only [Category.assoc, IsPullback.lift_snd]
        rw [← Category.assoc, hpull.w]
        simp [Category.assoc]
    · simp
  refine ⟨Q, U', (asIso a).symm ≪≫ e', ?_⟩
  have h1 : ((asIso a).symm ≪≫ e').inv ≫ Q.toBase =
      (e'.inv ≫ qW) ≫ (e.inv ≫ R.toBase) := by
    have hainv : ((asIso a).symm ≪≫ e').inv = e'.inv ≫ a := rfl
    rw [hainv, hQtoBase, Category.assoc e'.inv a (φ ≫ R.toBase),
      ← Category.assoc a φ R.toBase, hpull.w]
    simp [Category.assoc]
  rw [h1, yoneda.preimage_comp]
  haveI := he
  haveI := he'
  exact IsOpenImmersion.comp _ _

end HodgeAtoms.Stack
