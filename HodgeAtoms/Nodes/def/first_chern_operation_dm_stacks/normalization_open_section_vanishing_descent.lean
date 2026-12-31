module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.birational_open_dense_descent
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_pullback_germ_zero

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Vanishing of a pulled-back representative on a dense open of the normalization descends to
vanishing of the representative on a dense open of the original substack. -/
@[blueprint "normalization_open_section_vanishing_descent"]
theorem normalization_openSection_vanishing_descent
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (hWDM : IsDeligneMumford W.W.toStack)
    (M : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (fPts : dmFiniteTypeProperStacks.points a.source.X →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) a.source.X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t a.nu.left) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) (fPts ⁻¹' A))
    (r : rationalSectionRepresentative W.W.toStack M) :
    let N := rationalSectionPullbackTarget
      (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
      a.sourceWhole.isDeligneMumford hWDM M
    let r' := rationalSectionRepresentative.pullback
      (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
      a.sourceWhole.isDeligneMumford hWDM M fPts hfPts hfPtsEq hPullDense r
    ∀ (B' : {s : Set (dmFiniteTypeProperStacks.points a.source.X) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) s ∧
          @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) s})
      (hB' : B'.1 ⊆ r'.1.1)
      (hVanish' : ∀ (V : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor)
        (hV : ∀ (T : Scheme.{u})
          (g : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
          dmFiniteTypeProperStacks.pointOfScheme a.source.X T
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈ B'.1),
        (r'.2.1 (Opposite.op ⟨V, fun T g t => hB' (hV T g t)⟩) :
          N.val.presheaf.obj (Opposite.op V)) = (0 : N.val.presheaf.obj (Opposite.op V))),
    ∃ C : {s : Set (dmFiniteTypeProperStacks.points W.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s},
      ∃ hC : C.1 ⊆ r.1.1,
        ∀ (U : AlgebraicSpaceEtaleObject W.W.toStack.toSchPseudofunctor)
          (hU : ∀ (T : Scheme.{u})
            (g : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ U.V) (t : T),
            dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
              (Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom g.hom) U.v) t ∈ C.1),
          (r.2.1 (Opposite.op ⟨U, fun T g t => hC (hU T g t)⟩) :
            M.val.presheaf.obj (Opposite.op U)) =
          (0 : M.val.presheaf.obj (Opposite.op U)) := by
  intro N r' B' hB' hVanish'
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology a.source.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  -- The point map of the birational open, as chosen in the datum.
  set jPts := Classical.choose
    (points_map_continuous (φ := a.birationalOpenMap.left)) with hjPtsDef
  obtain ⟨hjPtsCont, hjPtsEq⟩ := Classical.choose_spec
    (points_map_continuous (φ := a.birationalOpenMap.left))
  have hjDense : @DenseRange _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      _ jPts := by
    exact a.birationalDense
  have hVDM : IsDeligneMumford a.birationalOpen.X :=
    a.birationalOpenImmersion.2.1
  have hj : representableOpenImmersion W.W.toStack.toSchPseudofunctor
      a.birationalOpen.X.toSchPseudofunctor a.birationalOpenMap.left :=
    a.birationalOpenImmersion.2.2.2.2.2.2
  have hEq : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.nu.left
        a.birationalOpenMap.left).app ⟨b⟩).toFunctor.IsEquivalence := by
    intro b
    obtain ⟨T⟩ := b
    exact (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
      a.birationalProjectionEquivalence T
  obtain ⟨Bset, hBopen, hBdense, hBrange, hBpre⟩ :=
    HodgeAtoms.Stack.birational_open_dense_descent
      a.sourceWhole.isDeligneMumford hWDM hVDM a.nu.left a.birationalOpenMap.left
      hj hEq fPts hfPts hfPtsEq jPts hjPtsEq hjDense B'.1 B'.2.1 B'.2.2
  -- The descended open, intersected with the domain of `r`.
  have hCopen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (Bset ∩ r.1.1) := hBopen.inter r.1.2.1
  have hCdense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (Bset ∩ r.1.1) :=
    hBdense.inter_of_isOpen_right r.1.2.2 r.1.2.1
  refine ⟨⟨Bset ∩ r.1.1, hCopen, hCdense⟩, Set.inter_subset_right, ?_⟩
  intro U hU
  have h := HodgeAtoms.Stack.openEquivalence_section_vanishing_descent
    a.sourceWhole.isDeligneMumford hWDM hVDM a.nu.left a.birationalOpenMap.left
    hj hEq fPts hfPtsEq jPts hjPtsEq M r.1.1 r.1.2.1
    (rationalSectionRepresentative.toSubterminalHom hWDM M r)
    (Bset ∩ r.1.1) Set.inter_subset_right
    (fun _ hx => hBrange hx.1) (by
      intro W' hW'
      exact hVanish' W' (fun T g t => hBpre (hW' T g t).1)) U hU
  exact h

end HodgeAtoms.Stack.IntegralSubstack
