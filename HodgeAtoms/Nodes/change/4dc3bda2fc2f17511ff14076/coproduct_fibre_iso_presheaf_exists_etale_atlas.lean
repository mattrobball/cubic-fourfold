module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_summand_incl_exists
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_summand_incl_etale
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».space_rep_space_iso_fibre_iso_presheaf
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_joint_surj
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf_is_sheaf
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».representable_diagonal_of_etale_family
import TauCeti.AlgebraicGeometry.Sites.Zariski.Coproduct
import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleCover
import Mathlib.CategoryTheory.MorphismProperty.Representable
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- The iso-class presheaf of the fibre over the coproduct admits an etale atlas: the
coproduct of etale atlases of the representing algebraic spaces of the summands, mapped
through the summand inclusions. -/
@[blueprint "coproduct_fibre_iso_presheaf_exists_etale_atlas"]
theorem coproductFibreIsoPresheaf_exists_etaleAtlas (X : StackInGroupoids.{u}) {I : Type v}
    [Small.{u} I] (U : I → Scheme.{u})
    (q : ∀ i, (schemeStack (U i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (qσ : (schemeStack (∐ U)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hcompat : ∀ i, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (U i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι U i)) qσ) (q i)))
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hRi : ∀ i, SpaceRep (q i) t) :
    ∃ (A : Scheme.{u}) (a : yoneda.obj A ⟶ coproductFibreIsoPresheaf qσ t), EtaleAtlas a := by
  classical
  let η := fun i => Classical.choice (hcompat i)
  choose A aA haA using fun i => (hRi i).isAlgebraicSpace.exists_etaleAtlas
  let e : ∀ i, (hRi i).space ≅ coproductFibreIsoPresheaf (q i) t := fun i =>
    Classical.choice (spaceRep_space_iso_coproductFibreIsoPresheaf (q i) t (hRi i))
  choose m hm using fun i =>
    coproductFibreSummandIncl_exists U (q i) qσ (η i) t
  have ha : ∀ i, MorphismProperty.presheaf @Etale (aA i ≫ (e i).hom ≫ m i) := by
    intro i
    haveI : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition _
    have h := MorphismProperty.comp_mem _ _ _
      ((haA i).comp_iso (e i)).etale
      (coproductFibreSummandIncl_etale U (q i) qσ (η i) t (m i) (hm i))
    simpa [CategoryStruct.comp_assoc] using h
  have hs : ∀ {S : Scheme.{u}} (g : yoneda.obj S ⟶ coproductFibreIsoPresheaf qσ t) (x : S),
      ∃ i, x ∈ Set.range ((ha i).rep.snd g) :=
    coproductFibre_jointSurj U q qσ η t hRi aA haA e m hm ha
  -- Reindex the family by a `Type u` equivalent to `I`, as `EtaleAtlas.of_sigma`
  -- takes an index type in universe `u`.
  let eI : Shrink.{u} I ≃ I := (equivShrink.{u} I).symm
  let A' : Shrink.{u} I → Scheme.{u} := fun j => A (eI j)
  let a' : ∀ j, yoneda.obj (A' j) ⟶ coproductFibreIsoPresheaf qσ t :=
    fun j => aA (eI j) ≫ (e (eI j)).hom ≫ m (eI j)
  let ha' : ∀ j, MorphismProperty.presheaf @Etale (a' j) := fun j => ha (eI j)
  have hs' : ∀ ⦃S : Scheme.{u}⦄ (g : yoneda.obj S ⟶ coproductFibreIsoPresheaf qσ t)
      (x : S), ∃ j, x ∈ Set.range ((ha' j).rep.snd g) := by
    intro S g x
    obtain ⟨i, hi⟩ := hs g x
    refine ⟨eI.symm i, ?_⟩
    show x ∈ Set.range ((ha (eI (eI.symm i))).rep.snd g)
    rw [Equiv.apply_symm_apply]
    exact hi
  have hSheafZ : Presieve.IsSheaf Scheme.zariskiTopology
      (coproductFibreIsoPresheaf qσ t) :=
    Presieve.isSheaf_of_le _ (Precoverage.toGrothendieck_mono
      Scheme.zariskiPrecoverage_le_fppfPrecoverage)
      ((CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).1
        (coproductFibreIsoPresheaf_isSheaf qσ t))
  obtain ⟨b, hab⟩ := exists_yoneda_sigma_desc hSheafZ a'
  have hP : Presieve.IsSheaf Scheme.fppfTopology (coproductFibreIsoPresheaf qσ t) :=
    (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).1
      (coproductFibreIsoPresheaf_isSheaf qσ t)
  have hΔ := representableDiagonal_of_etale_family hP a' ha' hs'
  exact ⟨∐ A', b, EtaleAtlas.of_sigma (hΔ.relativelyRepresentable b) hab ha' hs'⟩

end HodgeAtoms.Stack
