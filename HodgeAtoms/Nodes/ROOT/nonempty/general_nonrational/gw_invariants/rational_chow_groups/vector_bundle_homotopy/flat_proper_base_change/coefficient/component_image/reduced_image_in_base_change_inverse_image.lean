module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- In a 2-base-change square, compatible factorizations through the reduced images make every
point of `Z` land in the inverse image of `V`. -/
private theorem reducedImageBaseChangePointwise
    {B : Scheme.{u}} {X Y Y' : StackOver B}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (W : ClosedSubstack X.X)
    (Z : ClosedSubstack (StackOver.twoFibreProduct p g).X)
    (V : ClosedSubstack Y.X) (T : ClosedSubstack Y'.X)
    (factorW : StackOver.Hom (W.toStackOver X) (V.toStackOver Y))
    (hfactorWcomm : Nonempty (((show W.toStack.toSchPseudofunctor ⟶
        V.toStack.toSchPseudofunctor from factorW.left) ≫
      (show V.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        (V.inclusionOver Y).left)) ≅
      (show W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        (W.inclusionOver X).left) ≫
      (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)))
    (factorZ : StackOver.Hom
      (Z.toStackOver (StackOver.twoFibreProduct p g)) (T.toStackOver Y'))
    (hfactorZcomm : Nonempty (((show Z.toStack.toSchPseudofunctor ⟶
        T.toStack.toSchPseudofunctor from factorZ.left) ≫
      (show T.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
        (T.inclusionOver Y').left)) ≅
      (show Z.toStack.toSchPseudofunctor ⟶
        (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
        (Z.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
      (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
        Y'.X.toSchPseudofunctor from (StackOver.twoFibreProductSnd p g).left)))
    (hZ : IsContainedInInverseImage g'.left W Z)
    (S : Scheme.{u})
    (z : (Z.toStackOver (StackOver.twoFibreProduct p g)).X.toSchPseudofunctor.obj
      ⟨op S⟩) :
    V.objects.prop ⟨op S⟩
      ((g.left.app ⟨op S⟩).toFunctor.obj
        (((T.inclusionOver Y').left.app ⟨op S⟩).toFunctor.obj
          ((factorZ.left.app ⟨op S⟩).toFunctor.obj z))) := by
  obtain ⟨eW⟩ := hfactorWcomm
  obtain ⟨eZ⟩ := hfactorZcomm
  let zX' : (StackOver.twoFibreProduct p g).X.toSchPseudofunctor.obj ⟨op S⟩ :=
    ((Z.inclusionOver (StackOver.twoFibreProduct p g)).left.app ⟨op S⟩).toFunctor.obj z
  let eZ_S : ((T.inclusionOver Y').left.app ⟨op S⟩).toFunctor.obj
      ((factorZ.left.app ⟨op S⟩).toFunctor.obj z) ≅
      ((StackOver.twoFibreProductSnd p g).left.app ⟨op S⟩).toFunctor.obj zX' :=
    { hom := (eZ.hom.as.app ⟨op S⟩).toNatTrans.app z
      inv := (eZ.inv.as.app ⟨op S⟩).toNatTrans.app z
      hom_inv_id := congrArg (fun m => (m.as.app ⟨op S⟩).toNatTrans.app z) eZ.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app ⟨op S⟩).toNatTrans.app z) eZ.inv_hom_id }
  have hW_mem : W.objects.prop ⟨op S⟩ ((g'.left.app ⟨op S⟩).toFunctor.obj zX') :=
    isContainedInInverseImage_apply hZ ⟨op S⟩ z.obj z.property
  have hW_fst : W.objects.prop ⟨op S⟩ zX'.fst := by
    rw [hg'proj] at hW_mem
    exact hW_mem
  let w : (W.toStackOver X).X.toSchPseudofunctor.obj ⟨op S⟩ := ⟨zX'.fst, hW_fst⟩
  let eW_S : ((V.inclusionOver Y).left.app ⟨op S⟩).toFunctor.obj
      ((factorW.left.app ⟨op S⟩).toFunctor.obj w) ≅
      (p.left.app ⟨op S⟩).toFunctor.obj zX'.fst :=
    { hom := (eW.hom.as.app ⟨op S⟩).toNatTrans.app w
      inv := (eW.inv.as.app ⟨op S⟩).toNatTrans.app w
      hom_inv_id := congrArg (fun m => (m.as.app ⟨op S⟩).toNatTrans.app w) eW.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app ⟨op S⟩).toNatTrans.app w) eW.inv_hom_id }
  let iso1 := (g.left.app ⟨op S⟩).toFunctor.mapIso eZ_S
  let iso2 : (g.left.app ⟨op S⟩).toFunctor.obj
      (((StackOver.twoFibreProductSnd p g).left.app ⟨op S⟩).toFunctor.obj zX') ≅
      (p.left.app ⟨op S⟩).toFunctor.obj zX'.fst := zX'.iso.symm
  let isoAll := iso1 ≪≫ iso2 ≪≫ eW_S.symm
  have := V.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S⟩
  exact (V.objects.prop ⟨op S⟩).prop_of_iso isoAll.symm
    ((factorW.left.app ⟨op S⟩).toFunctor.obj w).property

/-- A dense factorization whose source points map into a closed substack forces every target
field point to map into that substack. Density is taken in the point space
`dmFiniteTypeProperStacks.points T.toStack` (the space of field-point equivalence classes
supplied by `def.stack_layer.users.dm_realization.v1`) with the topology
`dmFiniteTypeProperStacks.pointsTopology T.toStack` supplied by the same realization. -/
private theorem denseFactorization_mem_of_closed
    {B : Scheme.{u}} {X Y : StackOver B}
    (T : ClosedSubstack Y.X) (Z : ClosedSubstack X.X)
    (r : StackOver.Hom (Z.toStackOver X) (T.toStackOver Y))
    (hdense : @Dense (dmFiniteTypeProperStacks.points T.toStack)
      (dmFiniteTypeProperStacks.pointsTopology T.toStack)
      {y | ∃ a : StackFieldPoint Z.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points T.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    {G : StackOver B} (f : StackInGroupoids.Hom T.toStack G.X)
    (V : ClosedSubstack G.X)
    (h : ∀ a : StackFieldPoint Z.toStack.toSchPseudofunctor,
      V.objects.prop ⟨op a.S⟩
        ((f.app ⟨op a.S⟩).toFunctor.obj ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x)))
    (a : StackFieldPoint T.toStack.toSchPseudofunctor) :
    V.objects.prop ⟨op a.S⟩ ((f.app ⟨op a.S⟩).toFunctor.obj a.x) := by
  obtain ⟨fmap, hfmap, hfv⟩ := stackPoints_map_continuous (X := T.toStack) (Y := G.X) f
  let : TopologicalSpace (dmFiniteTypeProperStacks.points T.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology T.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points G.X) :=
    dmFiniteTypeProperStacks.pointsTopology G.X
  let C : Set (dmFiniteTypeProperStacks.points T.toStack) := fmap ⁻¹' Set.range V.pointsMap
  have hC : IsClosed C := V.pointsMap_isClosed_range.preimage hfmap
  have hsub : {y | ∃ b : StackFieldPoint Z.toStack.toSchPseudofunctor,
      y = (show dmFiniteTypeProperStacks.points T.toStack from
        Quot.mk _ ⟨b.S, b.isSpecOfField, (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)} ⊆ C := by
    rintro y ⟨b, rfl⟩
    change fmap (Quot.mk _ ⟨b.S, b.isSpecOfField, (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩) ∈
      Set.range V.pointsMap
    rw [hfv ⟨b.S, b.isSpecOfField, (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩]
    refine ⟨Quot.mk _ ⟨b.S, b.isSpecOfField,
      ⟨(f.app ⟨op b.S⟩).toFunctor.obj ((r.left.app ⟨op b.S⟩).toFunctor.obj b.x), h b⟩⟩, rfl⟩
  have hCuniv : C = Set.univ := Set.univ_subset_iff.mp (hdense.closure_eq ▸ closure_minimal hsub hC)
  have haC : (show dmFiniteTypeProperStacks.points T.toStack from
      Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ C := by
    rw [hCuniv]
    trivial
  change fmap (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ Set.range V.pointsMap at haC
  rw [hfv a] at haC
  obtain ⟨w, hw⟩ := haC
  refine Quot.inductionOn w (fun b hb => ?_) hw
  exact V.mem_of_points_eq
    ⟨a.S, a.isSpecOfField, (f.app ⟨op a.S⟩).toFunctor.obj a.x⟩
    ⟨b.S, b.isSpecOfField, b.x.obj⟩
    hb.symm b.x.property

/-- The reduced image of a substack lying over `W` lies in the inverse image of the reduced
image of `W` in a base-change square. -/
@[blueprint "HodgeAtoms.Stack.reducedImageInBaseChangeInverseImage"]
theorem reducedImageInBaseChangeInverseImage {B : Scheme.{u}}
    {X Y Y' : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (W : IntegralClosedSubstack X)
    (Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g))
    (hZ : IsContainedInInverseImage g'.left W.W Z.W) :
    IsContainedInInverseImage g.left
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W
      (Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z)).W := by
  classical
  let h₁ := reducedImageFactorization hX hY p hp W
  let h₂ := reducedImageFactorization hX' hY' (StackOver.twoFibreProductSnd p g) hp' Z
  let V := Classical.choose h₁
  let T := Classical.choose h₂
  obtain ⟨hW₁, hV₁, factorW, hfactorWproper, hfactorWcomm, hdenseW⟩ :=
    Classical.choose_spec h₁
  obtain ⟨hZ₁, hT₁, factorZ, hfactorZproper, hfactorZcomm, hdenseZ⟩ :=
    Classical.choose_spec h₂
  change IsContainedInInverseImage g.left V.W T.W
  let fT : StackInGroupoids.Hom T.W.toStack Y.X :=
    (T.W.inclusionOver Y').left ≫ g.left
  have hfield : ∀ a : StackFieldPoint T.W.toStack.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ ((fT.app ⟨op a.S⟩).toFunctor.obj a.x) := by
    intro a
    apply denseFactorization_mem_of_closed T.W Z.W factorZ hdenseZ fT V.W
    intro b
    exact reducedImageBaseChangePointwise p g g' hg'proj W.W Z.W V.W T.W factorW
      hfactorWcomm factorZ hfactorZcomm hZ b.S b.x
  apply (isContainedInInverseImage_iff g.left V.W T.W).mpr
  intro S z hz
  exact IntegralClosedSubstack.map_mem_of_fieldPoints T fT V.W hfield S ⟨z, hz⟩

end HodgeAtoms.Stack
