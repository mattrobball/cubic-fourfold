module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.punctured_test
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

local notation "Cell(" f ", " g ")" =>
  Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory f g)

/-- Pull an étale deformation chart back along a smooth map of schemes.
The projection, parameter and chosen map of the special fibre all agree. -/
theorem regularSpecialization_stackRees {B : Scheme.{0}} {W V : StackOver B}
    {w : StackOver.Hom W V} (D : StackDeformationSpace w)
    {T A C R H G : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) V.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (a : StackInGroupoids.Hom (schemeStack A) D.total.X)
    (c : StackInGroupoids.Hom (schemeStack C) D.zero.toStack)
    (π : A ⟶ T) (p : A ⟶ 𝔸(PUnit.{1}; B)) (s : C ⟶ A)
    (sq : IsTwoCartesian a (schemeStackMap π) D.projection.left t)
    (hp : a.vcomp D.parameter = schemeStackMap p)
    (hc : Cell(c.vcomp (D.zero.inclusionOver D.total).left, (schemeStackMap s).vcomp a))
    (q : H ⟶ A) [Smooth q] (r : R ⟶ T) (b : H ⟶ R) (l : G ⟶ C) (e : G ⟶ H)
    (h : q ≫ π = b ≫ r) (h' : l ≫ s = e ≫ q) :
    let u := (schemeStackMap q).vcomp a
    IsRepresentableWith (HoldsViaSome @Smooth) u ∧
    Cell(u.vcomp D.projection.left, (schemeStackMap b).vcomp ((schemeStackMap r).vcomp t)) ∧
    u.vcomp D.parameter = schemeStackMap (q ≫ p) ∧
    Cell(((schemeStackMap l).vcomp c).vcomp (D.zero.inclusionOver D.total).left,
      (schemeStackMap e).vcomp u) := by
  intro u
  have transfer {X Y : StackInGroupoids.{0}} {P Q M N : Scheme.{0}}
      (x : StackInGroupoids.Hom (schemeStack P) X)
      (y : StackInGroupoids.Hom (schemeStack Q) Y)
      (f : StackInGroupoids.Hom X Y) (g : P ⟶ Q)
      (d : Cell(x.vcomp f, (schemeStackMap g).vcomp y))
      (j : M ⟶ P) (k : M ⟶ N) (n : N ⟶ Q) (w : j ≫ g = k ≫ n) :
      Cell(((schemeStackMap j).vcomp x).vcomp f,
        (schemeStackMap k).vcomp ((schemeStackMap n).vcomp y)) := by
    let j' : (schemeStack M).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor := schemeStackMap j
    let x' : (schemeStack P).toSchPseudofunctor ⟶ X.toSchPseudofunctor := x
    let f' : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := f
    let g' : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack Q).toSchPseudofunctor := schemeStackMap g
    let y' : (schemeStack Q).toSchPseudofunctor ⟶ Y.toSchPseudofunctor := y
    suffices eq : Cell(((schemeStackMap j).vcomp x).vcomp f,
        ((schemeStackMap j).vcomp (schemeStackMap g)).vcomp y) by
      rw [← schemeStackMap_comp_eq, w, schemeStackMap_comp_eq] at eq
      let k' : (schemeStack M).toSchPseudofunctor ⟶ (schemeStack N).toSchPseudofunctor := schemeStackMap k
      let n' : (schemeStack N).toSchPseudofunctor ⟶ (schemeStack Q).toSchPseudofunctor := schemeStackMap n
      exact ⟨eq.some ≪≫ α_ k' n' y'⟩
    exact ⟨(α_ j' x' f') ≪≫ Bicategory.whiskerLeftIso j' d.some ≪≫ (α_ j' g' y').symm⟩
  obtain ⟨cell, -⟩ := sq.exists_lift_isEquivalence
  refine ⟨compositionRepresentableSmooth _ _ (schemeStackMap_isRepresentableWith_smooth q)
    (isRepresentableWith_smooth_of_etale (isRepresentableWith_fst_of_isTwoCartesian sq ht)),
    transfer a t _ π ⟨cell⟩ q b r h, ?_, transfer c a _ s hc l e q h'⟩
  rw [schemeStackMap_comp_eq, ← hp]
  apply HodgeAtoms.hom_schemeStack_eq_of_iso
  let q' : (schemeStack H).toSchPseudofunctor ⟶ (schemeStack A).toSchPseudofunctor := schemeStackMap q
  let a' : (schemeStack A).toSchPseudofunctor ⟶ D.total.X.toSchPseudofunctor := a
  let p' : D.total.X.toSchPseudofunctor ⟶ (schemeStack (𝔸(PUnit.{1}; B))).toSchPseudofunctor := D.parameter
  exact α_ q' a' p'

end HodgeAtoms.Stack
