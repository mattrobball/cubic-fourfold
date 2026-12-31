module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.coproduct_incl_presheaf_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.coproduct_atlas_jointly_surjective
import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleCover
import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A morphism from a coproduct of algebraic spaces to `h_T` is étale, read on an étale
presentation, as soon as each of its restrictions to the summands is. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep_etale_of_coproduct"]
theorem holdsViaSome_etale_of_cofan {I : Type} [Small.{u} I] {T : Scheme.{u}}
    {Z : I → AlgSpace.{u}} {W : AlgSpace.{u}} (ι : ∀ i, Z i ⟶ W)
    (hι : IsColimit (Cofan.mk W ι)) (f : W.obj ⟶ yoneda.obj T)
    (h : ∀ i, HoldsViaSome @Etale ((ι i).hom ≫ f)) :
    HoldsViaSome @Etale f := by
  classical
  -- Choose, for each summand, an étale presentation on which the restriction is étale.
  have hπ : ∀ i, ∃ π : EtalePresentation (Z i).obj,
      Etale (yoneda.preimage ((π.a ≫ (ι i).hom) ≫ f)) := by
    intro i
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists ((ι i).hom ≫ f)).1 (h i)
    exact ⟨π, by simpa [Category.assoc] using hπ⟩
  choose π hπ using hπ
  -- The coproduct cocone reindexed along `ULift I ≃ I`.
  have hι' : IsColimit (Cofan.mk W (fun j : ULift.{u} I => ι j.down)) := by
    refine Cofan.IsColimit.mk (Cofan.mk W (fun j : ULift.{u} I => ι j.down)) (fun s => ?_)
      (fun s => ?_) (fun s m hm => ?_)
    · exact hι.desc (Cocone.mk s.pt
        (Discrete.natTrans fun k => s.ι.app ⟨ULift.up k.as⟩))
    · intro j
      have hj := hι.fac (Cocone.mk s.pt
        (Discrete.natTrans fun k => s.ι.app ⟨ULift.up k.as⟩)) (⟨j.down⟩ : Discrete I)
      exact hj
    · apply hι.uniq (Cocone.mk s.pt
        (Discrete.natTrans fun k => s.ι.app ⟨ULift.up k.as⟩)) m
      intro i
      have hi := hm (ULift.up i.as)
      exact hi
  -- The composite presentations are representable by étale morphisms.
  haveI : MorphismProperty.IsStableUnderComposition
      (@Etale : MorphismProperty Scheme.{u}) :=
    AlgebraicGeometry.Etale.instIsMultiplicativeScheme.toIsStableUnderComposition
  haveI : (MorphismProperty.presheaf @Etale).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition
      (P := (@Etale : MorphismProperty Scheme.{u})) (F := CategoryTheory.yoneda)
  have ha' : ∀ j : ULift.{u} I,
      MorphismProperty.presheaf @Etale ((π j.down).a ≫ (ι j.down).hom) := fun j =>
    MorphismProperty.comp_mem _ _ _ (π j.down).isEtaleAtlas.etale
      (coproductIncl_presheaf_etale ι hι j.down)
  -- Glue the composite presentations to a morphism from the coproduct of the presenting
  -- schemes, using that `W.obj` is a Zariski sheaf.
  have hZ : Presieve.IsSheaf Scheme.zariskiTopology W.obj :=
    Presieve.isSheaf_of_le _ (Precoverage.toGrothendieck_mono
      Scheme.zariskiPrecoverage_le_fppfPrecoverage)
      ((isSheaf_iff_isSheaf_of_type _ _).1 W.property.isSheaf)
  obtain ⟨b, hab⟩ := exists_yoneda_sigma_desc hZ
    (fun j : ULift.{u} I => (π j.down).a ≫ (ι j.down).hom)
  have hb : yoneda.relativelyRepresentable b :=
    W.property.representableDiagonal.relativelyRepresentable b
  have hs : ∀ ⦃T' : Scheme.{u}⦄ (g : yoneda.obj T' ⟶ W.obj) (t : T'),
      ∃ j : ULift.{u} I, t ∈ Set.range ((ha' j).rep.snd g) := by
    intro T' g t
    obtain ⟨j, hj⟩ := coproductAtlas_jointlySurjective (I := ULift.{u} I)
      (Z := fun j : ULift.{u} I => Z j.down) (W := W) (T := T')
      (fun j : ULift.{u} I => ι j.down) hι' (fun j : ULift.{u} I => π j.down) ha' g t
    exact ⟨j, hj⟩
  have hatlas : EtaleAtlas b := EtaleAtlas.of_sigma hb hab ha' hs
  refine (holdsViaSome_iff_exists f).2
    ⟨⟨∐ (fun j : ULift.{u} I => (π j.down).U), b, hatlas⟩, ?_⟩
  -- The scheme morphism induced by `b ≫ f` is the coproduct descent of the components.
  have hdesc_eq : yoneda.preimage (b ≫ f) =
      Limits.Sigma.desc (fun j : ULift.{u} I =>
        yoneda.preimage (((π j.down).a ≫ (ι j.down).hom) ≫ f)) := by
    apply (coproductIsCoproduct _).hom_ext
    intro j
    change Sigma.ι (fun j : ULift.{u} I => (π j.down).U) j.as ≫ yoneda.preimage (b ≫ f) =
      Sigma.ι (fun j : ULift.{u} I => (π j.down).U) j.as ≫ Limits.Sigma.desc _
    rw [Sigma.ι_comp_desc]
    apply yoneda.map_injective
    simp [← Category.assoc, hab j.as]
  show Etale (yoneda.preimage (b ≫ f))
  rw [hdesc_eq]
  exact Stacks.AlgebraicGeometry.etale_sigmaDesc _ (fun j : ULift.{u} I => hπ j.down)

end HodgeAtoms.Stack
