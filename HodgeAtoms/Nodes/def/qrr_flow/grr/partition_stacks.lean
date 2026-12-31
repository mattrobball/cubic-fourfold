module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».qrr_flow.grr.partition_schemes
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- A point of a scheme test lifts to the scheme representing the pullback exactly when its image belongs to the essential image on that fibre. -/
theorem qrrPartitionPoint {X Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X Y}
    {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) Y}
    (R : SpaceRep p t) {U : Scheme.{0}} (q : U ⟶ T) (e : yoneda.obj U ≅ R.space)
    (he : e.hom ≫ R.toBase = yoneda.map q)
    (V : Scheme.{0}) (a : V ⟶ T) :
    (∃ b : V ⟶ U, b ≫ q = a) ↔ (p.app ⟨op V⟩).toFunctor.essImage
      ((t.app ⟨op V⟩).toFunctor.obj ((Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj T) (op V)).symm a)) := by
  let E := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op V)
  have law (b : V ⟶ U) : E (R.objOf (e.hom.app (op V) b)).snd = b ≫ q := by
    rw [show E = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op V) from rfl,
      ← R.toBase_app]
    exact congrArg (fun f : yoneda.obj U ⟶ yoneda.obj T => f.app (op V) b) he
  constructor
  · rintro ⟨b,rfl⟩
    let c := R.objOf (e.hom.app (op V) b)
    have eq : c.snd = E.symm (b ≫ q) := E.eq_symm_apply.mpr (law b)
    exact ⟨c.fst, ⟨c.iso ≪≫ eqToIso (congrArg (t.app ⟨op V⟩).toFunctor.obj eq)⟩⟩
  · rintro ⟨x,⟨i⟩⟩
    let c : CategoricalPullback (p.app ⟨op V⟩).toFunctor (t.app ⟨op V⟩).toFunctor :=
      ⟨x,E.symm a,i⟩
    let b := e.inv.app (op V) (R.pointOf c)
    have hb : e.hom.app (op V) b = R.pointOf c := 
      congrArg (fun f : R.space ⟶ R.space => f.app (op V) (R.pointOf c)) e.inv_hom_id
    obtain ⟨j⟩ := R.objOf_pointOf_iso c
    refine ⟨b, (law b).symm.trans ?_⟩
    rw [hb]
    exact (hom_eq (yoneda.obj T) (T := V) j.hom.snd).trans (E.apply_symm_apply a)

/-- A finite family of closed immersions partitioning the objects over every connected test scheme consists of representable open immersions. -/
theorem qrrPartitionStacks {I : Type*} [Finite I] {Y : StackInGroupoids.{0}}
    (X : I → StackInGroupoids.{0}) (p : ∀ i, StackInGroupoids.Hom (X i) Y)
    (hc : ∀ i, Stack.IsClosedImmersion (p i))
    (h : ∀ V : Scheme.{0}, ConnectedSpace V → ∀ w : Y.toSchPseudofunctor.obj ⟨op V⟩,
      ∃! i, ((p i).app ⟨op V⟩).toFunctor.essImage w)
    (i : I) : representableOpenImmersion Y.toSchPseudofunctor (X i).toSchPseudofunctor (p i) := by
  classical
  obtain ⟨hX,hY,_⟩ := (isRepresentableWith_iff _).mp
    ((isClosedImmersion_iff_isRepresentableWith _).mp (hc i))
  refine (representableOpenImmersion_iff _).mpr ((isRepresentableWith_iff _).mpr ⟨hX,hY,?_⟩)
  intro T t
  choose R hr using fun j => (hc j).exists_spaceRep T t
  choose U q e hq he using fun j => exists_scheme_of_presheaf_closedImmersion (hr j)
  refine ⟨R i,U i,(e i).symm,?_⟩
  change IsOpenImmersion (yoneda.preimage ((e i).hom ≫ (R i).toBase))
  rw [he, Functor.preimage_map]
  apply qrrPartitionSchemes U q _ i
  intro V hv a
  simp_rw [qrrPartitionPoint (R _) _ (e _) (he _) V a]
  exact h V hv _

end HodgeAtoms
